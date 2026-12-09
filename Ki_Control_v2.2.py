#!/usr/bin/env python3
"""NT REST/API multi KI PRO Controller (AJA) by นวปฎล ทับคำ  v 2.i
KiControl.py - the whole Ki Pro controller in one file (Python 3.8+, standard library only).

    python KiControl.py --init                       # write an example devices.json
    python KiControl.py                              # serve on http://127.0.0.1:5556 (DRY RUN) and open the UI;
                                                        # in a Chrome app window (no tabs/address bar);
                                                        # closing that window exits the program
    python KiControl.py --live --host 0.0.0.0 --token SECRET
    python KiControl.py --params [FILTER] [--unit KP1]   # list a unit's parameters (desc.json)
    python KiControl.py --enum TransportState [--unit KP1]
    python KiControl.py --cue-check [--unit KP1]          # which parameter holds the cue timecode

Put index.html next to this file (or pass --ui). Contents, top to bottom: constants, Status,
KiPro (one unit), ACTIONS (command catalogue), Fleet (groups, parallel commands, polling,
events), Bridge (HTTP + Server-Sent Events). Use it as a library with `import kipro_bridge`.

HTTP API: GET /api/health /devices /groups /status[?refresh=1] /actions /config /events (SSE);
POST /api/command {"action", "targets" | "group" | "all", "args", "wait": false, "id"}; POST /api/mode {"live"};
PUT /api/config {"devices": [...], "interval": 1.0}; POST /api/shutdown;
GET/PUT /api/network {"lan_access": true, "token": "..."} (listen on 0.0.0.0 / 127.0.0.1).
"""
import argparse
import contextlib
import hmac
import http.client
import ipaddress
import json
import logging
import math
import mimetypes
import os
import queue
import re
import select
import shutil
import socket
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, replace
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple, Union
from urllib.parse import parse_qs, unquote, urlparse

__version__ = "0.4.8"

MAX_REPLY = 8 * 1024 * 1024          # a unit's reply is never read beyond this many bytes
MAX_UNITS = 24
_NAME_RE = re.compile(r"^[^\x00-\x1f\x7f<>\"'&]{1,40}$")
_HOST_RE = re.compile(r"^(?=.{1,253}$)[A-Za-z0-9]([A-Za-z0-9-]{0,61}[A-Za-z0-9])?"
                      r"(\.[A-Za-z0-9]([A-Za-z0-9-]{0,61}[A-Za-z0-9])?)*$")


TOKEN_MIN = 8


def valid_token(value: Any) -> bool:
    """A bridge token: 8-128 printable ASCII characters, no spaces."""
    return (isinstance(value, str) and TOKEN_MIN <= len(value) <= 128
            and all(33 <= ord(c) <= 126 for c in value))


def parse_network(cfg: Dict[str, Any]) -> Dict[str, Any]:
    """The optional "network" block of the config: {"lan_access": bool, "token": str}."""
    net = cfg.get("network", {})
    if not isinstance(net, dict):
        raise ConfigError("'network' must be an object")
    extra = set(net) - {"lan_access", "token"}
    if extra:
        raise ConfigError(f"network: unknown key(s): {', '.join(sorted(extra))}")
    lan, token = net.get("lan_access", False), net.get("token") or ""
    if not isinstance(lan, bool):
        raise ConfigError("network.lan_access must be true or false")
    if token and not valid_token(token):
        raise ConfigError(f"network.token must be {TOKEN_MIN}-128 characters with no spaces")
    return {"lan_access": lan, "token": token}


def _lan_ips() -> List[str]:
    """This computer's likely LAN addresses (for showing the user where to browse to)."""
    ips: List[str] = []
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sk:
            sk.connect(("192.0.2.1", 9))                # sends nothing; just picks the outgoing interface
            ips.append(sk.getsockname()[0])
    except OSError:
        pass
    try:
        for ip in socket.gethostbyname_ex(socket.gethostname())[2]:
            if ip not in ips and not ip.startswith("127."):
                ips.append(ip)
    except OSError:
        pass
    return ips


_NUMERIC_RE = re.compile(r"^[0-9.]+$")
_IPV4_RE = re.compile(r"^(?:(?:25[0-5]|2[0-4][0-9]|1[0-9]{2}|[1-9]?[0-9])\.){3}(?:25[0-5]|2[0-4][0-9]|1[0-9]{2}|[1-9]?[0-9])$")


def valid_host(value: Any) -> bool:
    """True for an IPv4/IPv6 literal or a plain DNS hostname (no scheme, path, port or credentials)."""
    if not isinstance(value, str):
        return False
    if _NUMERIC_RE.match(value):                 # looks like a dotted IPv4: it must really be one
        return bool(_IPV4_RE.match(value))       # 4 octets, 0-255, no leading zeros (010 is ambiguous octal)
    try:
        ipaddress.ip_address(value.strip("[]"))
        return True
    except ValueError:
        return bool(_HOST_RE.match(value))


def _write_private(path: str, text: str) -> None:
    """Write a file readable only by its owner (the config holds unit passwords)."""
    tmp = f"{path}.tmp"
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        fh.write(text)
        fh.flush()
        try:
            os.fsync(fh.fileno())
        except OSError:
            pass
    try:
        os.chmod(tmp, 0o600)
    except OSError:
        pass
    os.replace(tmp, path)

# ========================================================================
# constants: parameter ids and value tables
# ========================================================================

PREFIX = "eParamID_"
STATE_PARAM = PREFIX + "TransportState"
SPEED_PARAM = PREFIX + "TransportCurrentSpeed"
COMMAND_PARAM = PREFIX + "TransportCommand"

# eParamID_TransportCommand values (from the unit's own parameter export, menu 125.1).
# Not exposed: 11 Variable Speed Play, 12 Preroll, 13 Assemble Edit, 14 Cue, 15 Shutdown,
# 16/17 Play/Record At System Time (they need extra setup, and Shutdown is risky).
TRANSPORT_COMMANDS = {
    "play": 1,
    "record": 3,
    "stop": 4,
    "ff": 5,
    "rew": 6,
    "step": 7,
    "stepback": 8,
    "next": 9,
    "prev": 10,
    "idle": 18,
}

# Transport command 14 = Cue. It moves a unit to the timecode held in its "cue / go-to timecode"
# parameter. The name of that parameter differs between Ki Pro models and firmware, so it is
# found in the unit's own /desc.json (see KiPro.cue_param) or pinned with $KIPRO_CUE_PARAM.
# Run  --cue-check  to see what each unit offers.
CUE_COMMAND = 14
CUE_PARAM_OVERRIDE = os.environ.get("KIPRO_CUE_PARAM", "").strip() or None

# "Primer" cue. A Ki Pro keeps reading Cue-to-Timecode with the drop-frame / non-drop setting of the clip it last
# cued in; loading a clip (GoToClip) does not update that. So the first real cue on a clip whose drop flag differs
# from the last one cued (e.g. a 23.976 clip after a 29.97 / 59.94 DF clip) lands a few frames off. Before such a cue
# the clip's own first frame is cued once, so the unit adopts the new flag. $KIPRO_CUE_PRIME=off disables it.
CUE_PRIME = os.environ.get("KIPRO_CUE_PRIME", "on").strip().lower() not in ("off", "0", "no", "false")
CUE_PRIME_SETTLE = 0.5      # seconds the unit gets to process the primer before the real cue is written

# Menu 15.1 "Play Media": One (single clip) / All / Playlist. It decides what Cue-to-Timecode refers to, so it is
# read from the unit before every cue. The reading is matched on the unit's own label, not on a number.
# Pin another parameter with $KIPRO_PLAYMODE_PARAM. Run  --cue-check  to see what each unit reports.
PLAYMODE_PARAM = PREFIX + "PlayMedia"
PLAYMODE_PARAM_OVERRIDE = os.environ.get("KIPRO_PLAYMODE_PARAM", "").strip() or None


def parse_play_mode(label: Any) -> Optional[str]:
    """'one' | 'all' | 'playlist' from the unit's label for Play Media; None if it is not one of these."""
    t = re.sub(r"[^a-z]", "", str(label or "").lower())
    if t in ("one", "single", "singleclip", "oneclip"):
        return "one"
    if t in ("all", "allclips"):
        return "all"
    return "playlist" if t == "playlist" else None


# Where the clip list is read from. AJA does not document this for the Ki Pro Ultra family, so a few
# likely addresses are tried in turn and the first one that returns clip names is remembered.
# Pin one with $KIPRO_CLIPS_URL (a path such as /clips?action=get_clips). Run  --clips  to see raw replies.
CLIPS_URL_OVERRIDE = os.environ.get("KIPRO_CLIPS_URL", "").strip() or None
CLIP_LIST_PATHS = ("/clips?action=get_clips", "/clips?action=get_clips&playlist=All%20Clips", "/clips")


def parse_clip_names(text: str) -> List[str]:
    """Clip names from whatever the unit returned: JSON (list of names, list of objects, or {'clips': [...]})
    or plain text with one name per line. Anything that looks like a web page gives no names."""
    text = (text or "").strip()
    if not text or text.startswith("<"):
        return []
    names: List[str] = []

    def walk(x: Any) -> None:
        if isinstance(x, str):
            names.append(x.strip())
        elif isinstance(x, list):
            for i in x:
                walk(i)
        elif isinstance(x, dict):
            for k in ("clipname", "clip_name", "clipName", "name", "clip", "title"):
                if isinstance(x.get(k), str):
                    names.append(x[k].strip())
                    return
            for k in ("clips", "items", "list", "value", "data"):
                if k in x:
                    walk(x[k])
                    return

    try:
        walk(json.loads(text))
    except ValueError:
        names = [ln.strip() for ln in re.split(r"[\r\n]+", text)]
    seen: set = set()
    return [n for n in names if n and not (n in seen or seen.add(n))]


# ---- per-clip metadata (from the clip list) and timecode arithmetic, used to validate a cue before it is sent
@dataclass
class ClipMeta:
    name: str
    start_tc: str        # the clip's own "Starting TC", separator exactly as the unit reports it
    frames: int          # framecount: the number of frames in the clip (NOT the 'duration' string, which is wall-clock)
    nominal: int         # timecode counts per second: 24 for 23.98/24, 30 for 29.97/30, 60 for 59.94 ...
    drop: bool           # drop-frame: only 29.97 / 59.94 clips whose start TC uses ';'
    rate: float


_CLIP_TC = re.compile(r"(\d\d):(\d\d):(\d\d)([:;.,])(\d\d)")


def _tc_parts(tc: str) -> Tuple[int, int, int, int, str]:
    m = _CLIP_TC.fullmatch(str(tc).strip())
    if not m:
        raise ValueError(f"'{tc}' is not a timecode")
    return int(m[1]), int(m[2]), int(m[3]), int(m[5]), m[4]


def _drop_count(nominal: int) -> int:
    return 2 if nominal == 30 else 4        # 29.97 drops 2 frame numbers a minute, 59.94 drops 4


def _tc_to_frames(h: int, m: int, s: int, f: int, nominal: int, drop: bool) -> int:
    n = (h * 3600 + m * 60 + s) * nominal + f
    if drop:
        tm = h * 60 + m
        n -= _drop_count(nominal) * (tm - tm // 10)
    return n


def _frames_to_tc(n: int, nominal: int, drop: bool) -> str:
    n = n % _frames_per_day(nominal, drop)
    if drop:
        d = _drop_count(nominal)
        per_min, per_10 = nominal * 60 - d, nominal * 600 - d * 9
        blocks, rem = divmod(n, per_10)
        n += d * 9 * blocks + (d * ((rem - d) // per_min) if rem >= d else 0)
    f, sec = n % nominal, n // nominal
    return f"{sec // 3600 % 24:02d}:{sec // 60 % 60:02d}:{sec % 60:02d}{';' if drop else ':'}{f:02d}"


def _frames_per_day(nominal: int, drop: bool) -> int:
    return 144 * (nominal * 600 - _drop_count(nominal) * 9) if drop else 86400 * nominal


def parse_clip_meta(text: str) -> Dict[str, ClipMeta]:
    """clip name -> ClipMeta, from the JSON clip list ({"clips":[{clipname, framecount, framerate, format,
    attributes:{"Starting TC": ...}}]}). Clips that lack a start TC, frame count or rate are left out."""
    try:
        data = json.loads((text or "").strip())
    except ValueError:
        return {}
    clips = data.get("clips") if isinstance(data, dict) else data
    out: Dict[str, ClipMeta] = {}
    for c in clips if isinstance(clips, list) else []:
        if not isinstance(c, dict) or not isinstance(c.get("clipname"), str):
            continue
        attrs = c.get("attributes") if isinstance(c.get("attributes"), dict) else {}
        start = next((str(v) for k, v in list(attrs.items()) + list(c.items())
                      if re.fullmatch(r"(?i)\s*(start(ing)?[\s_-]*(tc|time[\s_-]*code)|starttc)\s*", str(k))), None)
        try:
            frames = int(str(c.get("framecount")).strip())
            _tc_parts(start or "")
        except (TypeError, ValueError):
            continue
        m = _RATE_RE.search(str(c.get("framerate") or ""))
        rate = _RATE_VALUE[m.group(1)] if m else _parse_rate(c.get("format"))
        if not rate or frames <= 0:
            continue
        sep = _tc_parts(start)[4]
        drop = round(rate, 2) in (29.97, 59.94) and sep in ";."
        out[c["clipname"].strip()] = ClipMeta(c["clipname"].strip(), start.strip(), frames,
                                              int(round(rate)), drop, rate)
    return out


def check_cue_in_clip(tc: str, meta: ClipMeta, fix: bool = False) -> str:
    """Raise ValueError unless `tc` is a real frame inside the clip; return it written with the clip's own
    separator (';' only for a drop-frame clip). The clip may run past midnight."""
    h, m, s, f, _ = _tc_parts(tc)
    if f >= meta.nominal:
        raise ValueError(f"frame {f:02d} does not exist at {meta.rate:g} fps")
    if meta.drop and s == 0 and f < _drop_count(meta.nominal) and m % 10:
        if not fix:
            raise ValueError(f"{tc[:-3]};{f:02d} is a dropped frame number in drop-frame timecode")
        f = _drop_count(meta.nominal)                   # cue the first frame that really exists in that minute
        tc = f"{tc[:-2]}{f:02d}"
    sh, sm, ss, sf, _ = _tc_parts(meta.start_tc)
    start = _tc_to_frames(sh, sm, ss, sf, meta.nominal, meta.drop)
    off = (_tc_to_frames(h, m, s, f, meta.nominal, meta.drop) - start) % _frames_per_day(meta.nominal, meta.drop)
    if off >= meta.frames:
        first = _frames_to_tc(start, meta.nominal, meta.drop)
        last = _frames_to_tc(start + meta.frames - 1, meta.nominal, meta.drop)
        raise ValueError(f"{tc} is outside clip '{meta.name}', which runs {first} to {last} ({meta.frames} frames)")
    return f"{tc[:-3]}{';' if meta.drop else ':'}{tc[-2:]}"


def _cue_kind(meta: "ClipMeta") -> Tuple[int, bool, bool]:
    """What decides how the unit reads a Cue-to-Timecode value for a clip: its timecode rate, whether it is drop-frame,
    and whether it is an NTSC rate (29.97 / 59.94, which the unit counts drop-frame style even when the clip is not DF,
    whenever the first clip on the drive is 23.976/24). Two clips of the same kind need no primer between them."""
    return meta.nominal, meta.drop, round(meta.rate, 2) in (29.97, 59.94)


def cue_tape_value(clip_list: str, meta: ClipMeta, tc: str) -> str:
    """What to write to Cue-to-Timecode so the unit lands on `tc` inside clip `meta`.

    Observed on a Ki Pro Ultra: the parameter is not searched against the clip's own timecode. The unit treats the
    clips, in clip-list order, as one continuous tape that starts at the FIRST clip's Starting TC, one tape count per
    recorded frame, counted at the first clip's rate. Depending on the clip loaded, it also reads the values
    drop-frame style (numbers skipped each minute except every tenth). Skipped per minute, as measured:

      first clip     loaded clip
      23.98/24       29.97 or 59.94: 2      others: 0
      25             drop-frame: 2          others: 0
      29.97 DF       drop-frame: 2          23.98: 0        others: not measured
      29.97 NDF      29.97 NDF / 23.98: 0   29.97 DF: 2     others: not measured   (all assumed, not yet measured)
      50             59.94 drop-frame: 4    23.98/24/25/50: 0   others: not measured
      59.94          drop-frame clip: 4 (assumed by analogy with 29.97 DF, not yet measured)   others: 0

    Where it is not measured, the cue is only sent if the answer would be the same either way.
    `tc` must already have passed check_cue_in_clip. Raises ValueError if the value cannot be worked out."""
    metas = parse_clip_meta(clip_list)
    names = parse_clip_names(clip_list)
    if meta.name not in names:
        raise ValueError(f"'{meta.name}' is not in the clip list")
    ahead = names[:names.index(meta.name)]
    first = metas.get(names[0])
    base = first.nominal if first else None
    if not ahead and (base != 60 or meta.drop):
        return tc                                       # first clip: the tape and the clip agree
    unknown = [n for n in ahead if n not in metas]
    if unknown:
        raise ValueError(f"the length of '{unknown[0]}' is not in the clip list, so the position of "
                         f"'{meta.name}' cannot be worked out")
    if base not in (24, 25, 30, 50, 60):
        raise ValueError(f"the first clip on the drive is {first.rate:g} fps; cueing later clips has only been "
                         "worked out for a drive whose first clip is 23.98/24, 25, 29.97 (drop-frame or not), 50 or 59.94")
    ntsc = round(meta.rate, 2) in (29.97, 59.94)
    skip: Optional[int] = 0                             # see the table above; None = not measured
    if base == 24:
        skip = 2 if ntsc else 0
    elif base == 25:
        skip = 2 if meta.drop else 0
    elif base == 30 and first.drop:
        skip = 2 if meta.drop else 0 if meta.nominal == 24 else None
    elif base == 30:                                    # 29.97 NDF (or 30) first clip: the tape itself is non-drop
        skip = 2 if meta.drop and meta.nominal == 30 else 0 if not meta.drop and meta.nominal in (24, 30) else None
    elif base == 50:
        skip = 4 if meta.drop and meta.nominal == 60 else None if ntsc else 0
    elif base == 60:
        skip = 4 if meta.drop else 0                    # 59.94 DF first clip: DF clips are counted drop-frame

    def count(value: str, skip: int) -> int:
        h, m, s, f, _ = _tc_parts(value)
        minutes = h * 60 + m
        return (minutes * 60 + s) * base + f - skip * (minutes - minutes // 10)

    def digits(value: str) -> int:
        return _tc_to_frames(*_tc_parts(value)[:4], meta.nominal, meta.drop)

    offset = (digits(tc) - digits(meta.start_tc)) % _frames_per_day(meta.nominal, meta.drop)
    frames_ahead = sum(metas[name].frames for name in ahead) + offset

    def value_for(skip: int) -> str:
        n = count(first.start_tc, skip) + frames_ahead
        if skip:                                            # put the skipped numbers back
            per_min, per_10 = base * 60 - skip, base * 600 - skip * 9
            blocks, rem = divmod(n, per_10)
            n += skip * 9 * blocks + (skip * ((rem - skip) // per_min) if rem >= skip else 0)
        sec, f = divmod(n, base)
        sep = ";" if meta.drop else ":"                   # the unit wants ";" when the loaded clip is drop-frame
        return f"{sec // 3600 % 24:02d}:{sec // 60 % 60:02d}:{sec % 60:02d}{sep}{f:02d}"

    if skip is None:
        if len({value_for(n) for n in (0, 2, 4)}) > 1:
            raise ValueError(f"cueing a {meta.rate:g} fps {'drop-frame ' if meta.drop else ''}clip this far past a "
                             f"{first.rate:g} fps first clip has not been tested yet")
        skip = 0
    return value_for(skip)


TRANSPORT_HELP = {
    "play": "Play",
    "record": "Record",
    "stop": "Stop (pauses a playing clip; send twice to stop)",
    "ff": "Fast forward",
    "rew": "Fast reverse",
    "step": "Single step forward",
    "stepback": "Single step reverse",
    "next": "Next clip",
    "prev": "Previous clip",
    "idle": "Go to idle",
}

# eParamID_TransportState values, as used by the Bitfocus Companion module for this
# device. Used only when a unit's /desc.json doesn't supply labels.
TRANSPORT_STATES = {
    0: "UNKNOWN", 1: "IDLE", 2: "RECORDING", 3: "FORWARD", 8: "FORWARD_STEP",
    14: "REVERSE_STEP", 15: "PAUSED", 16: "IDLE_ERROR", 17: "RECORD_ERROR",
    18: "PLAY_ERROR", 19: "PAUSE_ERROR", 20: "SHUTDOWN",
}
# In these states the real speed is in eParamID_TransportCurrentSpeed.
SPEED_STATES = {3, 4, 5, 6, 7, 9, 10, 11, 12, 13}
SPEEDS = {
    2: "FORWARD_2X", 4: "FORWARD_4X", 8: "FORWARD_8X", 16: "FORWARD_16X", 32: "FORWARD_32X",
    -1: "REVERSE", -2: "REVERSE_2X", -4: "REVERSE_4X", -8: "REVERSE_8X",
    -16: "REVERSE_16X", -32: "REVERSE_32X",
}

# After a transport command the state label is checked against these keywords.
# Stop accepts PAUSED because Stop on a playing clip pauses it first.
EXPECTED_STATE = {
    "record": ("record",),
    "play": ("forward", "play"),
    "stop": ("idle", "stop", "pause"),
    "idle": ("idle",),
}

MEDIA_MODES = {"0": "record", "1": "lan"}   # eParamID_MediaState

# Timecode rate a unit can be pinned to in Settings ("auto" = read it from the unit).
# value -> (frames per second, drop-frame). Drop-frame only exists at 29.97 and 59.94.
TC_RATES: Dict[str, Optional[Tuple[float, bool]]] = {
    "auto": None,
    "23.976": (23.976, False), "24": (24.0, False), "25": (25.0, False),
    "29.97-df": (29.97, True), "29.97-ndf": (29.97, False), "30": (30.0, False),
    "50": (50.0, False),
    "59.94-df": (59.94, True), "59.94-ndf": (59.94, False), "60": (60.0, False),
}
_RATE_RE = re.compile(r"(?<![\d.])(23\.976|23\.98|29\.97|47\.95|59\.94|24|25|30|48|50|60)(?!\d|\.\d)")
_RATE_VALUE = {"23.976": 23.976, "23.98": 23.976, "29.97": 29.97, "47.95": 47.952, "59.94": 59.94,
               "24": 24.0, "25": 25.0, "30": 30.0, "48": 48.0, "50": 50.0, "60": 60.0}
_TC_DF_SEP = re.compile(r"\d[;.]\d\d$")      # 00:00:00;00 - the semicolon (or dot) marks drop-frame


def _parse_rate(text: Any) -> Optional[float]:
    """Frame rate named in a unit's format label, e.g. '1080p 29.97' -> 29.97, '1080i 59.94' -> 29.97."""
    t = str(text or "")
    m = _RATE_RE.search(t)
    if m:
        fps = _RATE_VALUE[m.group(1)]
        if fps >= 47 and re.search(r"\d{3,4}\s*i(?![a-z])", t, re.I):     # interlaced: the number is the field rate
            fps = round(fps / 2, 3)
        return fps
    low = t.lower()
    return 29.97 if re.search(r"\bntsc\b", low) else 25.0 if re.search(r"\bpal\b", low) else None


def _parse_df(label: Any, raw: Any) -> Optional[bool]:
    """Read a drop-frame on/off setting from its label ('Drop Frame', 'Non-Drop', 'On'...) or raw value."""
    t = str(label or "").lower()
    if re.search(r"non.?drop|\bndf\b|\boff\b|disable|\bno\b", t):
        return False
    if re.search(r"drop|\bdf\b|\bon\b|enable|\byes\b", t):
        return True
    return {"1": True, "true": True, "0": False, "false": False}.get(str(raw).strip().lower())

# ========================================================================
# models: Status
# ========================================================================

@dataclass
class Status:
    """A point-in-time snapshot of one unit. JSON-friendly via to_dict()."""
    name: str
    online: bool = False
    state: Optional[str] = None          # e.g. "RECORDING" (label from the unit or built-in table)
    state_raw: Optional[str] = None      # the raw enum value as the unit reports it
    timecode: Optional[str] = None
    clip: Optional[str] = None
    free_percent: Optional[int] = None
    system_name: Optional[str] = None
    media_mode: Optional[str] = None     # "record" (play/record) | "lan" (data)
    fps: Optional[float] = None          # timecode frame rate (23.976, 25, 29.97, ...) if known
    drop_frame: Optional[bool] = None    # True = DF, False = NDF, None = unknown
    fps_source: Optional[str] = None     # "manual" | "unit:<param id>" - where fps came from
    error: Optional[str] = None          # why the unit is offline
    simulated: bool = False              # True when shown from dry-run simulation
    updated: float = 0.0                 # unix time of this snapshot

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)

    def changed_from(self, other: Optional["Status"]) -> bool:
        """True if anything other than the 'updated' timestamp differs."""
        if other is None:
            return True
        a, b = asdict(self), asdict(other)
        a.pop("updated"), b.pop("updated")
        return a != b

    def summary(self) -> str:
        if not self.online:
            return f"OFFLINE ({self.error})" if self.error else "OFFLINE"
        state = self.state or "?"
        if self.state_raw is not None:
            state += f" [{self.state_raw}]"
        free = f"{self.free_percent}%" if self.free_percent is not None else "?"
        return "  |  ".join([state, f"tc {self.timecode or '?'}", f"clip {self.clip or '?'}",
                             f"free {free}", f"name {self.system_name or '?'}"])

    __str__ = summary

# ========================================================================
# client: one Ki Pro unit (REST)
# ========================================================================

class KiProError(Exception):
    """Base class for everything this library raises about a unit."""


class KiProConnectionError(KiProError):
    """The unit couldn't be reached, timed out, or answered with an HTTP error."""


class KiProDropped(KiProConnectionError):
    """A command was abandoned because its unit stopped answering (the rest of that command is skipped)."""


class KiProAuthError(KiProError):
    """Login to a password-protected unit failed."""


_NET_ERRORS = (urllib.error.URLError, OSError, http.client.HTTPException)


def _to_int(value: Any) -> Optional[int]:
    try:
        return int(float(value))
    except (TypeError, ValueError, OverflowError):
        return None


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    """A unit must never be able to bounce us (and our session cookie) to another host."""
    def redirect_request(self, *args: Any, **kwargs: Any) -> None:
        return None


_OPENER = urllib.request.build_opener(_NoRedirect, urllib.request.ProxyHandler({}))


class KiPro:
    def __init__(self, name: str, ip: str, port: int = 80, timeout: float = 3.0,
                 password: Optional[str] = None, enabled: bool = True, monitor: bool = False,
                 tc_rate: str = "auto"):
        if not isinstance(name, str) or not _NAME_RE.match(name):
            raise ValueError(f"invalid unit name {name!r} (1-40 characters, no control characters or <>\"'&)")
        ip = ip.strip() if isinstance(ip, str) else ip
        if ip != "" and not valid_host(ip):          # a blank IP is allowed: the unit is parked (Off)
            raise ValueError(f"{name}: invalid IP address or hostname {ip!r}")
        if isinstance(port, bool) or not isinstance(port, (int, str)) or not 1 <= int(port) <= 65535:
            raise ValueError(f"{name}: port must be 1-65535")
        timeout = float(timeout)
        if not (math.isfinite(timeout) and 0.2 <= timeout <= 30):
            raise ValueError(f"{name}: timeout must be between 0.2 and 30 seconds")
        tc_rate = str(tc_rate or "auto").strip().lower()
        if tc_rate not in TC_RATES:
            raise ValueError(f"{name}: tc_rate must be one of {', '.join(TC_RATES)}")
        self.tc_rate = tc_rate
        # A unit with no IP address can never be contacted, so it is always Off (never enabled / monitored).
        self.enabled = ip != "" and enabled is not False and enabled not in (0, "false", "False")
        # monitor-only: polled and shown, but never sent a command (only meaningful when not enabled)
        self.monitor = monitor is True and not self.enabled and ip != ""
        self.name, self.ip, self.port, self.timeout = name, ip.strip("[]"), int(port), timeout
        self.password = password if isinstance(password, str) and password else None
        self.lock = threading.RLock()          # serialises commands to this unit
        # Unresponsive-unit protection: a unit that stops answering must never hold up commands for the others.
        self.fails = 0                         # consecutive requests with no reply (0 = answering)
        self.epoch = 0                         # bumped when a command's request gets no reply: queued commands are dropped
        self.pending = 0                       # regular commands queued or running for this unit
        self.safe_pending = 0                  # STOP / IDLE commands in flight for this unit
        self._gate = threading.Lock()          # guards the two counters above
        self._tls = threading.local()          # per-thread: which command (epoch) this request belongs to
        self.poll_lock = threading.Lock()      # serialises status polls (a slow poll must never delay STOP)
        self._auth_lock = threading.Lock()     # guards login / cookie
        self._cookie: Optional[str] = None
        self._desc: Optional[Dict[str, dict]] = None
        self._tb: Optional[Dict[str, Any]] = None                  # discovered frame-rate / drop-frame params
        self._tb_cache: Tuple[Optional[float], Optional[bool], Optional[str]] = (None, None, None)
        self._recheck = False                 # re-read clip/free space once more right after a state change
        self._cue_kind: Optional[Tuple[int, bool, bool]] = None  # (nominal fps, drop, NTSC rate) of the last clip a cue was processed on (None = unknown)

    def __repr__(self) -> str:
        return f"KiPro({self.name!r}, {self.ip}:{self.port})"

    # ------------------------------------------------------------ HTTP layer
    def _url(self, path: str) -> str:
        host = f"[{self.ip}]" if ":" in self.ip else self.ip
        return f"http://{host}:{self.port}{path}"

    @staticmethod
    def _read(resp: Any) -> str:
        data = resp.read(MAX_REPLY + 1)
        if len(data) > MAX_REPLY:
            raise KiProConnectionError("reply too large")
        return data.decode("utf-8", "replace")

    def _login(self) -> None:
        data = urllib.parse.urlencode({"password_provided": self.password}).encode()
        req = urllib.request.Request(
            self._url("/authenticator/login"), data=data,
            headers={"Content-Type": "application/x-www-form-urlencoded"})
        with _OPENER.open(req, timeout=self.timeout) as resp:
            body = self._read(resp)
            cookie = resp.headers.get("Set-Cookie")
        try:
            result = json.loads(body).get("login")
        except (ValueError, AttributeError):
            result = None
        if result != "success" or not cookie:
            raise KiProAuthError(f"{self.name}: login failed ({result or 'no response'})")
        self._cookie = cookie.split(";")[0]

    def _open(self, path: str, timeout: Optional[float] = None, retry: bool = True) -> str:
        ep = getattr(self._tls, "epoch", None)
        if ep is not None and ep != self.epoch:        # this command's unit stopped answering: skip the rest of it
            raise KiProDropped(f"{self.name}: not responding - command dropped")
        try:
            if self.password and not self._cookie:
                with self._auth_lock:
                    if not self._cookie:
                        self._login()
            req = urllib.request.Request(self._url(path))
            if self._cookie:
                req.add_header("Cookie", self._cookie)
            with _OPENER.open(req, timeout=timeout or self.timeout) as resp:
                body = self._read(resp)
            self.fails = 0                             # it answered
            return body
        except urllib.error.HTTPError as exc:
            self.fails = 0                             # an HTTP error is still an answer
            if exc.code in (401, 403) and self.password and retry:
                self._cookie = None            # session expired: log in again, retry once
                return self._open(path, timeout, retry=False)
            raise KiProConnectionError(f"{self.name}: HTTP {exc.code}") from exc
        except _NET_ERRORS as exc:
            self.fails += 1
            if getattr(self._tls, "active", False):    # a command got no reply: flush this unit's queued commands
                self.epoch += 1
            raise KiProConnectionError(f"{self.name}: {getattr(exc, 'reason', exc)}") from exc

    def _json(self, path: str, timeout: Optional[float] = None) -> Dict[str, Any]:
        body = self._open(path, timeout)
        try:
            data = json.loads(body)
        except ValueError:
            return {"raw": body.strip()}
        return data if isinstance(data, dict) else {"raw": data}

    # ------------------------------------------------------------ parameters
    @staticmethod
    def pid(paramid: str) -> str:
        """Accept 'SysName' or 'eParamID_SysName'."""
        return paramid if paramid.startswith(PREFIX) else PREFIX + paramid

    def get(self, paramid: str) -> Dict[str, Any]:
        q = urllib.parse.urlencode({"action": "get", "paramid": self.pid(paramid)})
        return self._json(f"/config?{q}")

    def set(self, paramid: str, value: Any, **extra: Any) -> Dict[str, Any]:
        q = urllib.parse.urlencode({"action": "set", "paramid": self.pid(paramid),
                                    "value": value, **extra})
        return self._json(f"/config?{q}")

    def value(self, paramid: str, default: Any = None) -> Any:
        """Just the value of a parameter, or `default` if it can't be read."""
        try:
            r = self.get(paramid)
        except KiProDropped:
            raise                                      # the command was abandoned: don't keep retrying
        except KiProError:
            return default
        v = r.get("value", r.get("raw"))
        return default if v in (None, "") else v

    def set_checked(self, paramid: str, value: Any, readback: Optional[str] = None,
                    **extra: Any) -> Dict[str, Any]:
        """Set a parameter, then report what it reads back as (informational only)."""
        self.set(paramid, value, **extra)
        time.sleep(0.2)
        return {"sent": True, "readback": self.value(readback or paramid)}

    def descriptors(self) -> Dict[str, dict]:
        """Parameter descriptors from the unit's own /desc.json, keyed by param_id (cached)."""
        if self._desc is None:
            try:
                data = json.loads(self._open("/desc.json", self.timeout * 3))
                self._desc = {d.get("param_id"): d for d in data}
            except (ValueError, AttributeError, TypeError) as exc:
                raise KiProError(f"{self.name}: unreadable desc.json") from exc
        return self._desc

    def enum_label(self, paramid: str, value: Any) -> Optional[str]:
        try:
            desc = self.descriptors().get(paramid, {})
        except KiProError:
            return None
        for e in desc.get("enum_values", []):
            if str(e.get("value")) == str(value):
                return e.get("text")
        return None

    # ------------------------------------------------------------ transport
    def state_parts(self) -> Tuple[Optional[str], Optional[str]]:
        """(raw state value, best label). Raises KiProError if the unit can't be read."""
        r = self.get(STATE_PARAM)
        raw = r.get("value", r.get("raw"))
        label = r.get("value_name") or self.enum_label(STATE_PARAM, raw)
        n = _to_int(raw)
        label = label or TRANSPORT_STATES.get(n)
        if n in SPEED_STATES:
            speed = _to_int(self.value(SPEED_PARAM))
            label = SPEEDS.get(speed, label)
        return (None if raw is None else str(raw)), label

    def transport(self, command: str, settle: float = 0.3, patience: float = 2.0) -> Dict[str, Any]:
        """Send a transport command, wait `settle` seconds, and read the state back.

        If the state doesn't match yet it is re-read for up to `patience` seconds (a unit can
        take a moment to enter RECORDING), so a slow unit isn't reported as a failure.
        `matched` is True/False when the label could be compared with what the command
        should produce, or None when there's nothing to compare (e.g. 'ff', 'next').
        """
        if command in ("stop", "idle"):      # safety commands never wait for a cue / clip load that holds the lock
            self.set(COMMAND_PARAM, TRANSPORT_COMMANDS[command])
        else:
            with self.lock:                  # only the send is serialised; the read-back below must not
                self.set(COMMAND_PARAM, TRANSPORT_COMMANDS[command])   # hold up a STOP sent a moment later
        want = EXPECTED_STATE.get(command)
        deadline = time.monotonic() + (patience if want else 0.0)
        time.sleep(settle)
        while True:
            raw, label = self.state_parts()
            matched = any(w in label.lower() for w in want) if (label and want) else None
            if matched is not False or time.monotonic() >= deadline:
                break
            time.sleep(0.3)
        return {"state": label, "raw": raw, "matched": matched,
                "expected": list(want) if want else None}

    # ------------------------------------------------------------ cue
    def play_mode(self) -> Tuple[Optional[str], Optional[str]]:
        """(mode, label) of the unit's Play Media setting, read now (never cached: it can be changed on the unit
        at any time). mode is 'one', 'all', 'playlist', or None if it cannot be read or is not recognised."""
        pid = self.pid(PLAYMODE_PARAM_OVERRIDE or PLAYMODE_PARAM)
        try:
            r = self.get(pid)
        except KiProDropped:
            raise
        except KiProError:
            return None, None
        raw = r.get("value", r.get("raw"))
        label = r.get("value_name") or self.enum_label(pid, raw)
        if label is None and raw not in (None, ""):
            label = str(raw)
        return parse_play_mode(label), label

    def cue_candidates(self) -> List[str]:
        """Parameters in this unit's /desc.json that look like a cue / go-to timecode, best first."""
        scored: List[Tuple[int, str]] = []
        for pid, d in self.descriptors().items():
            if not isinstance(pid, str):
                continue
            hay = f"{pid} {d.get('param_name', '')}".lower()
            if "display" in hay or not re.search(r"time.?code|\btc\b", hay):
                continue
            if re.search(r"cue", hay):
                scored.append((0, pid))
            elif re.search(r"go.?to|goto|locate|jump|seek|search|preroll", hay):
                scored.append((1, pid))
        return [pid for _, pid in sorted(scored)]

    def cue_param(self) -> Optional[str]:
        """The parameter that holds the cue timecode: $KIPRO_CUE_PARAM, else the best match (cached)."""
        if CUE_PARAM_OVERRIDE:
            return self.pid(CUE_PARAM_OVERRIDE)
        found = getattr(self, "_cue_id", None)
        if found is None:
            cands = self.cue_candidates()
            found = cands[0] if cands else ""
            if found:
                self._cue_id = found           # not cached when nothing was found: try again next time
        return found or None

    def _cue_command(self) -> Optional[str]:
        """TransportCommand value whose label says 'cue', if this unit's firmware has one (else None)."""
        for e in self.descriptors().get(COMMAND_PARAM, {}).get("enum_values", []):
            if "cue" in str(e.get("text", "")).lower():
                return str(e.get("value"))
        return None

    def _wait_display_tc(self, tc: str, wait: float, clip0: Optional[str] = None,
                         trace: Optional[list] = None) -> Tuple[bool, Optional[str], Optional[str]]:
        """Poll until the unit's display timecode equals `tc` (separators ignored) or `wait` seconds pass.
        Returns (reached, display timecode, current clip). `trace` collects (seconds, display, clip) per poll."""
        want = re.sub(r"\D", "", tc)
        t0 = time.monotonic()
        deadline = t0 + wait
        while True:
            v = self.value("DisplayTimecode")
            shown = None if v is None else str(v)
            c = self.value("CurrentClip") if (clip0 is not None or trace is not None) else None
            clip = None if c is None else str(c)
            if trace is not None:
                trace.append((time.monotonic() - t0, shown, clip))
            if shown is not None and re.sub(r"\D", "", shown) == want and trace is None:
                if clip0 is not None:                       # a clip change can register a moment after the timecode
                    time.sleep(0.3)
                    c2 = self.value("CurrentClip")
                    clip = None if c2 is None else str(c2)
                return True, shown, clip
            if time.monotonic() >= deadline:
                ok = shown is not None and re.sub(r"\D", "", shown) == want
                return ok, shown, clip
            time.sleep(0.25)

    def _cue_target(self, timecode: str) -> Tuple[str, str, str, Optional[str], ClipMeta]:
        """(cue parameter, wanted clip timecode, value to write, play mode, loaded clip's metadata). In Play Media "One" the value written is
        the clip timecode itself; otherwise it is worked out by cue_tape_value. Before anything is written, the loaded clip's metadata is read from
        the clip list (Starting TC, frame count, rate) and the cue is refused unless that exact timecode is a real
        frame inside that clip. The separator is the clip's own: ';' for a drop-frame clip, ':' otherwise."""
        pid = self.cue_param()
        if not pid:
            raise KiProError(f"{self.name}: no cue timecode parameter found in this unit's /desc.json - "
                             "run with --cue-check, then set KIPRO_CUE_PARAM to the right parameter")
        clip = self.value("CurrentClip")
        clip = "" if clip is None else str(clip).strip()
        if not clip:
            raise KiProError(f"{self.name}: no clip is loaded, so the cue was not sent")
        meta = self.clip_meta(clip)
        if meta is None:
            raise KiProError(f"{self.name}: could not read the start timecode and length of '{clip}' from the clip "
                             f"list ({getattr(self, '_clip_problem', '')}), so the cue was not sent")
        try:
            tc = check_cue_in_clip(timecode, meta, fix=True)
        except ValueError as exc:
            raise KiProError(f"{self.name}: {exc} - cue not sent") from exc
        # The display only says anything about the clip's timecode format while the playhead is inside the clip;
        # parked or idle it can show a running/live timecode in some other format, so then it is not compared.
        shown = self._display_tc()
        if shown and meta.rate in (29.97, 59.94):
            try:
                check_cue_in_clip(shown.replace(";", ":"), meta)
                in_clip = True
            except ValueError:
                in_clip = False
            if in_clip and meta.drop != bool(_TC_DF_SEP.search(shown)):
                raise KiProError(f"{self.name}: '{clip}' starts at {meta.start_tc} but the unit is displaying "
                                 f"{shown} inside it - the drop-frame format disagrees, so the cue was not sent")
        mode, _ = self.play_mode()
        if mode == "one":
            # The unit searches only the loaded clip: send the clip's own timecode. check_cue_in_clip has already
            # moved a dropped frame number to the next real one and set ';' (drop-frame) or ':' from the clip.
            return pid, tc, tc, mode, meta
        try:
            send = cue_tape_value(self._clip_body, meta, tc)
        except ValueError as exc:
            raise KiProError(f"{self.name}: {exc} - cue not sent") from exc
        return pid, tc, send, mode, meta

    def _prime_cue_flag(self, pid: str, meta: ClipMeta, mode: Optional[str]) -> bool:
        """Make the unit adopt the loaded clip's drop-frame / non-drop flag for Cue-to-Timecode.

        The unit keeps reading the cue value with the flag of the clip it last processed a cue on, so when the loaded
        clip's flag differs (or is not known, e.g. right after start-up or a reconnect) the clip's own first frame is
        cued once first. Returns True if a primer was sent. Skipped while recording, or when the value cannot be worked
        out. If the primer moves the unit onto another clip (the cue value is read with the old flag, and in All mode
        the clips form one tape), the intended clip is loaded again before anything else happens."""
        if not CUE_PRIME or self._cue_kind == _cue_kind(meta):
            return False
        _, label = self.state_parts()
        if label and re.search(r"record", str(label), re.I):
            return False                                    # never touch a recording unit
        try:
            first = check_cue_in_clip(meta.start_tc, meta)
            send = first if mode == "one" else cue_tape_value(self._clip_body, meta, first)
        except ValueError:
            return False
        self.set(pid, send)
        time.sleep(CUE_PRIME_SETTLE)
        key = lambda n: re.sub(r"\.[^.]+$", "", str(n).strip()).lower()
        now = self.value("CurrentClip")
        if now is not None and key(now) != key(meta.name):
            self.set_checked("GoToClip", meta.name, readback="CurrentClip")
            end = time.monotonic() + 3.0
            while True:
                c = self.value("CurrentClip")
                if c is not None and key(c) == key(meta.name):
                    break
                if time.monotonic() >= end:
                    raise KiProError(f"{self.name}: the primer cue moved the unit to '{now}' and '{meta.name}' "
                                     "could not be loaded again - cue not sent")
                time.sleep(0.25)
        self._cue_kind = _cue_kind(meta)                    # the unit has now processed a cue of this kind
        return True

    def _display_tc(self) -> Optional[str]:
        v = self.value("DisplayTimecode")
        return None if v is None else str(v)

    def _find_clip(self, timecode: str) -> Tuple[Optional[str], str]:
        """Find the clip on this unit that holds `timecode`, and load it unless it is already the loaded one.
        Returns (name of the clip that was loaded, or None if nothing was loaded; the clip that was loaded before).
        Refused while recording, when no clip holds the timecode, or when several do and none is the loaded one."""
        _, label = self.state_parts()
        if label and re.search(r"record", str(label), re.I):
            raise KiProError(f"{self.name}: unit is recording - cue not sent")
        metas = self.clip_metas()
        if not metas:
            raise KiProError(f"{self.name}: could not read the clip list ({getattr(self, '_clip_problem', '')}), "
                             "so no clip could be chosen - cue not sent")
        key = lambda n: re.sub(r"\.[^.]+$", "", str(n).strip()).lower()
        cur = self.value("CurrentClip")
        cur = "" if cur is None else str(cur).strip()
        hits: List[str] = []
        for name, meta in metas.items():
            try:
                check_cue_in_clip(timecode, meta, fix=True)
            except ValueError:
                continue
            hits.append(name)
        if not hits:
            raise KiProError(f"{self.name}: no clip on this unit holds {timecode} - cue not sent")
        if cur and key(cur) in {key(h) for h in hits}:
            return None, cur
        if len(hits) > 1:
            raise KiProError(f"{self.name}: {len(hits)} clips hold {timecode} ({', '.join(hits[:4])}"
                             f"{', ...' if len(hits) > 4 else ''}) - load the right one first, cue not sent")
        target = hits[0]
        self.set_checked("GoToClip", target, readback="CurrentClip")
        end = time.monotonic() + 3.0
        while True:
            c = self.value("CurrentClip")
            if c is not None and key(c) == key(target):
                return target, cur
            if time.monotonic() >= end:
                raise KiProError(f"{self.name}: could not load '{target}' - cue not sent")
            time.sleep(0.25)

    def cue(self, timecode: str, wait: float = 2.5, find: bool = False) -> Dict[str, Any]:
        """Cue to a timecode. With find=True the clip holding that timecode is looked up in this unit's clip list and
        loaded first (so units with differently named clips can all be cued to the same timecode); if the cue then
        fails, the clip that was loaded before is loaded again."""
        if not find:
            return self._cue(timecode, wait)
        loaded, before = self._find_clip(timecode)
        try:
            res = self._cue(timecode, wait)
        except KiProError as exc:
            restored = False
            if loaded and before:
                try:
                    self.set_checked("GoToClip", before, readback="CurrentClip")
                    restored = True
                except KiProError:
                    pass
            if restored:
                raise KiProError(f"{exc}; '{before}' was loaded again") from exc
            raise
        if loaded:
            res["loaded"], res["was"] = loaded, before
        return res

    def _cue(self, timecode: str, wait: float = 2.5) -> Dict[str, Any]:
        """Write the unit's Cue-to-Timecode parameter, then check where the unit's display timecode ended up.
        Judged by the timecode, not by the clip name the unit reports:
          - at the cue timecode, same clip       -> done
          - at the cue timecode, different clip  -> done, with a note (that clip holds this timecode too)
          - not at the cue timecode, and the unit moved to a different clip -> the original clip is loaded
            again and the cue is reported as failed
        A transport 'Cue' command is only sent if this unit's firmware lists one."""
        pid, tc, send, mode, meta = self._cue_target(timecode)
        asked = _tc_parts(timecode)
        fixed = (asked[3] != int(tc[-2:]))                  # a dropped frame number was moved to the next real one
        primed = self._prime_cue_flag(pid, meta, mode)      # first cue after the drop flag changed: let the unit adopt it
        before = self.value("DisplayTimecode")
        clip0 = self.value("CurrentClip")
        clip0 = None if clip0 in (None, "") else str(clip0)
        self.set(pid, send)
        self._cue_kind = _cue_kind(meta)
        ok, shown, clip = self._wait_display_tc(tc, wait, clip0)
        sent = None
        if not ok:
            sent = self._cue_command()
            if sent is not None:
                self.set(COMMAND_PARAM, sent)
                ok, shown, clip = self._wait_display_tc(tc, wait, clip0)
        changed = bool(clip0 and clip and clip != clip0)
        if changed and not ok:
            try:
                self.set_checked("GoToClip", clip0, readback="CurrentClip")
                back = f"it was sent back to '{clip0}'"
            except KiProError as exc:
                back = f"it could NOT be sent back to '{clip0}' ({exc})"
            raise KiProError(f"{self.name}: {tc} was not reached - the unit moved to '{clip}' (display {shown}), {back}")
        note = (f"{self.name}: cued to {tc}, but the unit is now on '{clip}' (was '{clip0}') - that clip holds this timecode too"
                if changed else None)
        if fixed:
            fixnote = f"{self.name}: {timecode} does not exist in drop-frame - cued {tc} instead"
            note = f"{note}; {fixnote}" if note else fixnote
        # All is the case the calculation was built for. Say so when it was applied without knowing the mode is All.
        if mode != "all" and send != tc:
            why = "Play Media is Playlist" if mode == "playlist" else "Play Media could not be read"
            modenote = f"{self.name}: {why}, so the All-clips calculation was used - check the position"
            note = f"{note}; {modenote}" if note else modenote
        raw, label = self.state_parts()
        return {"sent": True, "param": pid, "timecode": tc, "written": send, "readback": self.value(pid),
                "play_mode": mode, "primed": primed, "before": before, "display": shown, "command": sent,
                "clip": clip or clip0, "note": note,
                "state": label, "raw": raw, "matched": ok if shown is not None else None}

    def cue_trace(self, timecode: str, seconds: float = 4.0) -> Dict[str, Any]:
        """For --cue-test: send the cue and record display timecode and clip for a few seconds. Never reverts.
        No primer is sent here, so this shows the unit's raw behaviour (run it twice to see the stale-flag effect)."""
        pid, tc, send, mode, _ = self._cue_target(timecode)
        clip0 = self.value("CurrentClip")
        trace: list = []
        self.set(pid, send)
        self._wait_display_tc(tc, seconds, None if clip0 is None else str(clip0), trace)
        return {"param": pid, "timecode": tc, "written": send, "play_mode": mode, "clip0": clip0, "trace": trace}

    def discover_clip_paths(self) -> List[str]:
        """Clip-list addresses found in the unit's own web pages (its page and the scripts it loads)."""
        try:
            html = self._open("/")
        except (KiProError, OSError):
            return []
        texts = [html]
        for src in re.findall(r"""src=["']([^"']+\.js[^"']*)["']""", html)[:12]:
            if re.match(r"[a-z]+://", src):
                continue
            try:
                texts.append(self._open(src if src.startswith("/") else "/" + src))
            except (KiProError, OSError):
                continue
        found: List[str] = []
        for t in texts:
            for m in re.findall(r"""["'`]([^"'`\r\n]*(?:clips|playlist)[^"'`\r\n]*)["'`]""", t, re.I):
                if re.search(r"\.(js|css|png|gif|jpg|html?)(\?|$)", m, re.I) or len(m) > 120:
                    continue
                if "action=" in m or m.lstrip("/").startswith(("clips", "playlist")):
                    path = (m if m.startswith("/") else "/" + m).strip().replace(" ", "%20")
                    if path not in found:
                        found.append(path)
        return found[:10]

    def clips(self) -> Dict[str, Any]:
        """The clips on this unit, plus the current one. Tries the known list addresses, then any the unit's own
        web pages mention, until one answers; the one that worked is remembered."""
        cached = getattr(self, "_clips_path", None)

        def attempt(paths: List[str]) -> Optional[Dict[str, Any]]:
            for path in paths:
                try:
                    names = parse_clip_names(self._open(path))
                except (KiProError, OSError):
                    continue
                if names:
                    self._clips_path = path
                    cur = self.value("CurrentClip")
                    return {"clips": names, "current": None if cur is None else str(cur), "source": path}
            return None

        first = [CLIPS_URL_OVERRIDE] if CLIPS_URL_OVERRIDE else ([cached] if cached else []) + list(CLIP_LIST_PATHS)
        got = attempt(first)
        if got is None and not CLIPS_URL_OVERRIDE:
            got = attempt([p for p in self.discover_clip_paths() if p not in first])
        if got is not None:
            return got
        raise KiProError(f"{self.name}: could not read the clip list from this unit - run with --clips and send the output")

    def clip_meta(self, name: str) -> Optional[ClipMeta]:
        """Metadata of one clip, read from the unit's clip list right now (never cached: a clip can be overwritten
        under the same name). An empty reply is tried again (up to 3 times, 0.4 s apart). None if no clip-list
        address gives start TC, frame count and rate for that clip; self._clip_problem then says why."""
        cached = getattr(self, "_clips_path", None)
        paths = [CLIPS_URL_OVERRIDE] if CLIPS_URL_OVERRIDE else ([cached] if cached else []) + list(CLIP_LIST_PATHS)
        problems: List[str] = []
        for path in dict.fromkeys(paths):
            for attempt in range(3):
                try:
                    body = self._open(path)
                except (KiProError, OSError) as exc:
                    problems.append(f"{path}: {exc}")
                    break
                if not (body or "").strip():
                    if attempt < 2:
                        time.sleep(0.4)
                        continue
                    problems.append(f"{path}: empty reply")
                    break
                meta = parse_clip_meta(body)
                if name in meta:
                    self._clip_problem = ""
                    self._clip_body = body
                    return meta[name]
                problems.append(f"{path}: no start timecode / length for this clip")
                break
        self._clip_problem = "; ".join(problems) or "no clip-list address to try"
        return None

    def clip_metas(self) -> Dict[str, ClipMeta]:
        """Metadata of every clip on the unit that has a start TC, length and rate, read from the clip list right now
        (same addresses and retries as clip_meta). Empty if the list cannot be read."""
        cached = getattr(self, "_clips_path", None)
        paths = [CLIPS_URL_OVERRIDE] if CLIPS_URL_OVERRIDE else ([cached] if cached else []) + list(CLIP_LIST_PATHS)
        for path in dict.fromkeys(paths):
            for attempt in range(3):
                try:
                    body = self._open(path)
                except (KiProError, OSError):
                    break
                if not (body or "").strip():
                    if attempt < 2:
                        time.sleep(0.4)
                        continue
                    break
                metas = parse_clip_meta(body)
                if metas:
                    self._clip_body = body
                    return metas
                break
        return {}

    def set_clipname(self, name: str) -> Dict[str, Any]:
        self.set("UseCustomClipName", 1)
        return self.set_checked("CustomClipName", name)

    # ------------------------------------------------------------ timecode rate
    def _timebase_ids(self) -> Dict[str, Any]:
        """Find the unit's frame-rate and drop-frame parameters by searching its own /desc.json."""
        if self._tb is not None:
            return self._tb
        try:
            descs = self.descriptors()
        except KiProError:
            return {"rate": [], "df": None}                # not cached: try again on the next refresh
        scored: List[Tuple[int, str]] = []
        dfid: Optional[str] = None
        for pid, d in sorted(descs.items()):
            hay = f"{pid} {d.get('param_name', '')}".lower()
            if re.search(r"drop", hay) and not re.search(r"dropped|dropout", hay):
                dfid = dfid or pid
            elif re.search(r"frame.?rate|\bfps\b", hay):
                scored.append((0, pid))
            elif re.search(r"(record|system|timecode|tc).*(format|standard|rate)|(format|standard).*(record|system)", hay):
                scored.append((1, pid))
            elif re.search(r"format|standard", hay):
                scored.append((2, pid))
        self._tb = {"rate": [pid for _, pid in sorted(scored)][:12], "df": dfid}
        return self._tb

    def _param_label(self, pid: str, r: Dict[str, Any]) -> Optional[str]:
        raw = r.get("value", r.get("raw"))
        label = r.get("value_name") or self.enum_label(pid, raw)
        if label is None and not (self.descriptors().get(pid, {}).get("enum_values")):
            label = None if raw is None else str(raw)       # a plain numeric/text parameter
        return label

    def _read_timebase(self) -> Tuple[Optional[float], Optional[bool], Optional[str]]:
        """(fps, drop_frame, source) as the unit itself reports them; any part may be None."""
        ids = self._timebase_ids()
        fps = df = src = None
        for pid in list(ids["rate"]):
            try:
                fps = _parse_rate(self._param_label(pid, self.get(pid)))
            except KiProError:
                continue
            if fps:
                src, ids["rate"] = f"unit:{pid}", [pid]      # remember the one that worked
                break
        if ids["df"]:
            try:
                r = self.get(ids["df"])
                df = _parse_df(self._param_label(ids["df"], r), r.get("value", r.get("raw")))
            except KiProError:
                pass
        return fps, df, src

    def timebase(self, tc: Optional[str], refresh: bool) -> Tuple[Optional[float], Optional[bool], Optional[str]]:
        """Frame rate and drop-frame flag for the timecode display: manual setting, else the unit's own."""
        manual = TC_RATES.get(self.tc_rate)
        if manual:
            return manual[0], manual[1], "manual"
        if refresh:
            self._tb_cache = self._read_timebase()
        fps, df, src = self._tb_cache
        if tc and _TC_DF_SEP.search(tc):
            df = True                                        # a ';' in the timecode is proof of drop-frame
        if fps is not None and round(fps, 2) not in (29.97, 59.94):
            df = False                                       # drop-frame only exists at 29.97 / 59.94
        return fps, df, src

    def _apply_clip_rate(self, st: Status, reread: bool) -> None:
        """While a clip is on screen, show that clip's rate instead of the unit's system format. Left alone when the
        rate is set by hand, while recording, in data-LAN mode, or when idle with a timecode outside the clip."""
        if TC_RATES.get(self.tc_rate) or not st.clip or st.media_mode == "lan":
            return
        state = str(st.state or "").lower()
        if "record" in state:
            return
        cached = getattr(self, "_rate_meta", None)
        if reread or cached is None or cached.name != st.clip.strip():
            cached = self.clip_meta(st.clip.strip())
            self._rate_meta = cached                        # None (not readable) is tried again next time
        if cached is None:
            return
        if "idle" in state:
            try:
                check_cue_in_clip(str(st.timecode).replace(";", ":"), cached)
            except ValueError:
                return
        st.fps, st.drop_frame, st.fps_source = cached.rate, cached.drop, "clip"

    def snapshot(self, previous: Optional[Status] = None, slow: bool = True) -> Status:
        """Read the unit's current status.

        State and timecode are read every time. The slower-changing fields (clip, free
        space, system name, media mode) are only re-read when `slow` is True; otherwise
        they're carried over from `previous`. Raises KiProError if the unit is unreachable.
        """
        raw, label = self.state_parts()
        tc = self.value("DisplayTimecode")
        if previous is None or not previous.online:
            self._cue_kind = None             # unit just (re)appeared: it may have been restarted, its cue state is unknown
        changed = previous is not None and previous.online and previous.state_raw != raw
        # A new state (record / stop / play...) usually means a new clip, so read the slow fields at once,
        # and once more on the next poll in case the unit names the clip a moment after the state flips.
        fresh = slow or previous is None or not previous.online or changed or self._recheck
        self._recheck = changed
        fps, df, fps_src = self.timebase(None if tc is None else str(tc), fresh)
        st = Status(name=self.name, online=True, state=label, state_raw=raw,
                    timecode=None if tc is None else str(tc), fps=fps, drop_frame=df, fps_source=fps_src,
                    updated=time.time())
        if fresh:
            clip, sysname = self.value("CurrentClip"), self.value("SysName")
            st.clip = None if clip is None else str(clip)
            st.free_percent = _to_int(self.value("CurrentMediaAvailable"))
            st.system_name = None if sysname is None else str(sysname)
            st.media_mode = MEDIA_MODES.get(str(self.value("MediaState")))
        else:
            st.clip, st.free_percent = previous.clip, previous.free_percent
            st.system_name, st.media_mode = previous.system_name, previous.media_mode
        self._apply_clip_rate(st, changed)
        return st

# ========================================================================
# actions: the command catalogue
# ========================================================================

class ActionError(ValueError):
    """Unknown action, or bad/missing arguments."""


# ---- argument parsers (raise ValueError with a human-readable message)
def int_range(lo: int, hi: int) -> Callable[[Any], int]:
    def parse(value: Any) -> int:
        if isinstance(value, bool):
            raise ValueError("expected a whole number")
        try:
            n = int(value)
        except (TypeError, ValueError):
            raise ValueError(f"'{value}' is not a whole number")
        if not lo <= n <= hi:
            raise ValueError(f"{n} is outside {lo}-{hi}")
        return n
    parse.range = (lo, hi)  # type: ignore[attr-defined]
    return parse


def choice(*options: str) -> Callable[[Any], str]:
    def parse(value: Any) -> str:
        s = str(value).strip().lower()
        if s not in options:
            raise ValueError(f"must be one of: {', '.join(options)}")
        return s
    parse.choices = options  # type: ignore[attr-defined]
    return parse


def timecode() -> Callable[[Any], str]:
    """HH:MM:SS:FF (also HH:MM:SS;FF, or 8 digits). Frame range is checked per unit, against its own rate."""
    def parse(value: Any) -> str:
        s = str(value).strip()
        if re.fullmatch(r"\d{8}", s):
            s = f"{s[0:2]}:{s[2:4]}:{s[4:6]}:{s[6:8]}"
        m = re.fullmatch(r"(\d\d)[:;.](\d\d)[:;.](\d\d)([:;.,])(\d\d)", s)
        if not m:
            raise ValueError("expected a timecode like 01:00:00:00")
        h, mi, sec = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if h > 23 or mi > 59 or sec > 59:
            raise ValueError(f"'{s}' is not a valid time of day")
        return f"{m.group(1)}:{m.group(2)}:{m.group(3)}{';' if m.group(4) == ';' else ':'}{m.group(5)}"
    return parse


def text(max_len: int = 200) -> Callable[[Any], str]:
    def parse(value: Any) -> str:
        s = str(value)
        if not s.strip():
            raise ValueError("must not be empty")
        if len(s) > max_len:
            raise ValueError(f"longer than {max_len} characters")
        return s
    return parse


@dataclass(frozen=True)
class Arg:
    name: str
    parse: Callable[[Any], Any]
    help: str = ""
    optional: bool = False

    @property
    def choices(self) -> Optional[Tuple[str, ...]]:
        return getattr(self.parse, "choices", None)

    @property
    def range(self) -> Optional[Tuple[int, int]]:
        return getattr(self.parse, "range", None)

    @property
    def metavar(self) -> str:
        if self.choices:
            return "{" + "|".join(self.choices) + "}"
        if self.range:
            return f"{self.range[0]}-{self.range[1]}"
        return self.name

    def describe(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {"name": self.name, "help": self.help, "optional": self.optional}
        if self.choices:
            d["choices"] = list(self.choices)
        if self.range:
            d["min"], d["max"] = self.range
        return d


@dataclass(frozen=True)
class Action:
    name: str
    help: str
    args: Tuple[Arg, ...]
    run: Callable[[KiPro, Dict[str, Any]], Any]
    raw: bool = False        # raw parameter access; the bridge hides these unless allowed

    def describe(self) -> Dict[str, Any]:
        return {"name": self.name, "help": self.help, "raw": self.raw,
                "args": [a.describe() for a in self.args]}

    def validate(self, supplied: Dict[str, Any]) -> Dict[str, Any]:
        known = {a.name for a in self.args}
        unknown = set(supplied) - known
        if unknown:
            raise ActionError(f"{self.name}: unknown argument(s): {', '.join(sorted(unknown))}")
        clean: Dict[str, Any] = {}
        for a in self.args:
            value = supplied.get(a.name)
            if value is None:
                if not a.optional:
                    raise ActionError(f"{self.name}: missing argument '{a.name}'")
                continue
            try:
                clean[a.name] = a.parse(value)
            except ValueError as exc:
                raise ActionError(f"{self.name}: {a.name}: {exc}") from exc
        return clean


ACTIONS: Dict[str, Action] = {}


def _add(action: Action) -> None:
    ACTIONS[action.name] = action


_add(Action("status", "Read state, timecode, clip, free space", (),
            lambda d, a: d.snapshot()))
for _name in TRANSPORT_COMMANDS:
    _add(Action(_name, TRANSPORT_HELP[_name], (),
                (lambda n: lambda d, a: d.transport(n))(_name)))

_add(Action("cue", "Cue playback to a timecode (HH:MM:SS:FF)",
            (Arg("timecode", timecode(), "e.g. 01:00:00:00"),
             Arg("find", choice("on", "off"), "on = find the clip that holds this timecode, load it, then cue",
                 optional=True)),
            lambda d, a: d.cue(a["timecode"], find=a.get("find") == "on")))
_add(Action("clips", "List the clips on the unit", (),
            lambda d, a: d.clips()))
_add(Action("clipname", "Set the custom clip name",
            (Arg("name", text(), "Clip name"),),
            lambda d, a: d.set_clipname(a["name"])))
_add(Action("take", "Set the custom take number",
            (Arg("number", int_range(0, 999), "Take number"),),
            lambda d, a: d.set_checked("CustomTake", a["number"], configid=0)))
_add(Action("load", "Go to a clip by name",
            (Arg("clip", text(), "Clip name"),),
            lambda d, a: d.set_checked("GoToClip", a["clip"], readback="CurrentClip")))
_add(Action("loop", "Loop play on/off",
            (Arg("state", choice("on", "off")),),
            lambda d, a: d.set_checked("LoopPlay", 1 if a["state"] == "on" else 0)))
_add(Action("tc", "Timecode preset: hour value (0-23 gives HH:00:00:00)",
            (Arg("hour", int_range(0, 23)),),
            lambda d, a: d.set_checked("TimecodeValue", a["hour"])))
_add(Action("media", "Media state: 'record' (play/record) or 'lan' (data)",
            (Arg("mode", choice("record", "lan")),),
            lambda d, a: d.set_checked("MediaState", 0 if a["mode"] == "record" else 1)))
_add(Action("get", "Read any parameter (raw)",
            (Arg("paramid", text(120), "e.g. SysName or eParamID_SysName"),),
            lambda d, a: d.get(a["paramid"]), raw=True))
_add(Action("set", "Write any parameter (raw)",
            (Arg("paramid", text(120), "e.g. eParamID_LoopPlay"),
             Arg("value", text(500), "Value to write"),
             Arg("configid", int_range(0, 99), "Extra configid, if the parameter needs one",
                 optional=True)),
            lambda d, a: d.set(a["paramid"], a["value"],
                               **({"configid": a["configid"]} if "configid" in a else {})),
            raw=True))

# ========================================================================
# fleet: many units, groups, polling, events
# ========================================================================

class FleetError(Exception):
    """Bad device/group selection."""


class ConfigError(FleetError):
    """Problem with the devices configuration."""


SIM_STATE = {"record": "RECORDING", "play": "FORWARD", "stop": "IDLE", "idle": "IDLE",
             "ff": "FORWARD_4X", "rew": "REVERSE_4X"}
READ_ONLY = ("status", "get", "clips")     # allowed in dry-run mode
SAFETY_ACTIONS = ("stop", "idle")           # never queued behind other commands, never refused for load
MAX_PENDING_PER_UNIT = 3                    # regular commands queued/running per unit; more are dropped
MAX_SAFE_PER_UNIT = 1                       # STOP / IDLE in flight per unit; repeats are merged into it, never queued


def jsonable(value: Any) -> Any:
    return value.to_dict() if hasattr(value, "to_dict") else value


@dataclass
class Result:
    """Outcome of one action on one unit."""
    ok: bool
    value: Any = None
    error: Optional[str] = None

    def to_dict(self) -> Dict[str, Any]:
        return {"ok": True, "value": jsonable(self.value)} if self.ok else \
               {"ok": False, "error": self.error}


class Fleet:
    """
    >>> fleet = Fleet.from_config("devices.json")
    >>> fleet.perform("record", group="stage")          # parallel, one Result per unit
    >>> fleet.start_polling(); q = fleet.subscribe()    # live status events
    """

    def __init__(self, devices: Sequence[KiPro], groups: Optional[Dict[str, List[str]]] = None,
                 poll_interval: float = 1.0, slow_interval: float = 5.0,
                 offline_interval: float = 5.0, live: bool = True):
        if not devices:
            raise ConfigError("no devices configured")
        self._devices: Dict[str, KiPro] = {}
        self._by_key: Dict[str, KiPro] = {}
        for d in devices:
            if d.name.lower() in self._by_key:
                raise ConfigError(f"duplicate device name '{d.name}'")
            self._devices[d.name] = d
            self._by_key[d.name.lower()] = d
        # The same IP:port on two units is a mistake. The first unit keeps it; later ones are switched
        # Off so two cards can never drive one machine. (The web UI clears their IP on Save & apply.)
        seen: Dict[Tuple[str, int], str] = {}
        for d in devices:
            if not d.ip:
                continue
            first = seen.setdefault((d.ip.lower(), d.port), d.name)
            if first != d.name:
                log.warning("%s repeats the IP address of %s (%s) - switched Off", d.name, first, d.ip)
                d.enabled = d.monitor = False
        self.groups: Dict[str, List[str]] = {}
        for g, members in (groups or {}).items():
            bad = [m for m in members if m.lower() not in self._by_key]
            if bad:
                raise ConfigError(f"group '{g}' lists unknown device(s): {', '.join(bad)}")
            self.groups[g] = [self._by_key[m.lower()].name for m in members]
        self.poll_interval, self.slow_interval = poll_interval, slow_interval
        self.offline_interval = offline_interval
        self._status: Dict[str, Status] = {}
        self._lock = threading.Lock()
        self._cmd_slots = threading.BoundedSemaphore(96)     # background commands in flight at once
        self._safe_slots = threading.BoundedSemaphore(16)    # reserved for STOP / IDLE: never refused because other commands are stuck
        self._subs: set = set()
        self._stop = threading.Event()
        self._threads: List[threading.Thread] = []
        self.live = live              # False = dry run: writes are simulated, never sent
        self._sim: Dict[str, str] = {}
        self.selected: set = set()    # GANG selection, shared by every connected browser

    # ------------------------------------------------------------ construction
    @classmethod
    def from_config(cls, source: Union[str, os.PathLike, Dict[str, Any]]) -> "Fleet":
        """Build from a devices.json path or an already-loaded dict."""
        if isinstance(source, (str, os.PathLike)):
            try:
                cfg = json.loads(Path(source).read_text(encoding="utf-8"))
            except FileNotFoundError:
                raise ConfigError(f"config file not found: {source}")
            except (ValueError, OSError) as exc:
                raise ConfigError(f"{source}: cannot read ({exc})")
        else:
            cfg = source
        if not isinstance(cfg, dict):
            raise ConfigError("config must be a JSON object")
        allowed = {"name", "ip", "port", "timeout", "password", "enabled", "monitor", "tc_rate"}
        raw_devices = cfg.get("devices", [])
        if not isinstance(raw_devices, list):
            raise ConfigError("'devices' must be a list")
        if len(raw_devices) > MAX_UNITS:
            raise ConfigError(f"at most {MAX_UNITS} units are supported")
        devices = []
        for i, d in enumerate(raw_devices):
            if not isinstance(d, dict) or "name" not in d or "ip" not in d:
                raise ConfigError(f"devices[{i}] needs at least 'name' and 'ip'")
            extra = set(d) - allowed
            if extra:
                raise ConfigError(f"devices[{i}] ({d['name']}): unknown key(s): "
                                  f"{', '.join(sorted(extra))}")
            try:
                devices.append(KiPro(**d))
            except (TypeError, ValueError) as exc:
                raise ConfigError(f"devices[{i}]: {exc}")
        poll = cfg.get("poll", {})
        groups = cfg.get("groups")
        if not isinstance(poll, dict) or not (groups is None or isinstance(groups, dict)):
            raise ConfigError("'poll' and 'groups' must be objects")
        if groups and not all(isinstance(m, list) and all(isinstance(x, str) for x in m)
                              for m in groups.values()):
            raise ConfigError("each group must be a list of unit names")
        times = []
        for key, default in (("interval", 1.0), ("slow_interval", 5.0), ("offline_interval", 5.0)):
            try:
                v = float(poll.get(key, default))
            except (TypeError, ValueError):
                raise ConfigError(f"poll.{key} must be a number")
            if not (math.isfinite(v) and 0.2 <= v <= 300):
                raise ConfigError(f"poll.{key} must be between 0.2 and 300 seconds")
            times.append(v)
        return cls(devices, groups, poll_interval=times[0], slow_interval=times[1],
                   offline_interval=times[2])

    # ------------------------------------------------------------ selection
    @property
    def devices(self) -> List[KiPro]:
        return list(self._devices.values())

    def device(self, name: str) -> KiPro:
        try:
            return self._by_key[name.lower()]
        except KeyError:
            raise FleetError(f"unknown device '{name}'")

    def groups_of(self, name: str) -> List[str]:
        return [g for g, members in self.groups.items() if name in members]

    def select(self, names: Optional[Sequence[str]] = None,
               group: Optional[str] = None) -> List[KiPro]:
        """names=None and group=None means every unit. Names and a group are combined."""
        if names is None and group is None:
            return self.devices
        wanted = list(names or [])
        if group is not None:
            if group not in self.groups:
                raise FleetError(f"unknown group '{group}'"
                                 f" (groups: {', '.join(self.groups) or 'none'})")
            wanted += self.groups[group]
        if not wanted:
            raise FleetError("no devices selected")
        missing = [n for n in wanted if n.lower() not in self._by_key]
        if missing:
            raise FleetError(f"unknown device(s): {', '.join(missing)}")
        picked: Dict[str, KiPro] = {}
        for n in wanted:
            d = self._by_key[n.lower()]
            picked.setdefault(d.name, d)
        return list(picked.values())

    # ------------------------------------------------------------ commands
    def perform(self, action: str, args: Optional[Dict[str, Any]] = None,
                names: Optional[Sequence[str]] = None, group: Optional[str] = None,
                publish: bool = True, tag: Optional[str] = None, stream: bool = False) -> Dict[str, Result]:
        """Run an action (see actions.ACTIONS) on the selected units, in parallel.

        One unit failing never stops the others: you get a Result per unit.
        Raises ActionError / FleetError for a bad action, arguments or selection.
        """
        act = ACTIONS.get(action)
        if act is None:
            raise ActionError(f"unknown action '{action}'")
        clean = act.validate(args or {})
        devices = self.select(names, group)

        def do_one(dev: KiPro) -> Result:
            if not dev.enabled and not (dev.monitor and act.name in READ_ONLY):
                return Result(False, error=f"{dev.name}: unit is " +
                              ("monitor-only (no commands)" if dev.monitor else "disabled"))
            if not self.live and act.name not in READ_ONLY:
                return self._simulate(dev, act.name)
            safety = act.name in SAFETY_ACTIONS
            # Gate: a unit that is not answering gets one attempt at a time; further commands for it are dropped at
            # once (not queued), so it can never hold up the other units, the command slots or the web page.
            with dev._gate:
                if safety:
                    busy = dev.safe_pending >= MAX_SAFE_PER_UNIT
                else:
                    busy = dev.pending >= MAX_PENDING_PER_UNIT or (dev.fails > 0 and dev.pending >= 1)
                if busy and safety:                            # a STOP is already on its way to this unit: merge, don't queue
                    return Result(True, {"coalesced": True, "sent": False,
                                         "note": f"{dev.name}: {act.name.upper()} already being sent"})
                if busy:
                    return Result(False, error=f"{dev.name}: not responding - command dropped" if dev.fails
                                  else f"{dev.name}: still busy with earlier commands - command dropped")
                if safety:
                    dev.safe_pending += 1
                else:
                    dev.pending += 1
                epoch = dev.epoch
            try:
                # Transport commands take the unit's lock themselves, just around the send.
                with (contextlib.nullcontext() if act.name in TRANSPORT_COMMANDS else dev.lock):
                    if not safety and dev.epoch != epoch:      # the unit stopped answering while this waited its turn
                        return Result(False, error=f"{dev.name}: not responding - command dropped")
                    dev._tls.active = True
                    dev._tls.epoch = None if safety else epoch   # STOP / IDLE are never abandoned half-way
                    try:
                        return Result(True, act.run(dev, clean))
                    except KiProError as exc:
                        return Result(False, error=str(exc))
                    except Exception as exc:  # a bug or odd reply from one unit must not sink the batch
                        return Result(False, error=f"{type(exc).__name__}: {exc}")
                    finally:
                        dev._tls.active = False
                        dev._tls.epoch = None
            finally:
                with dev._gate:
                    if safety:
                        dev.safe_pending -= 1
                    else:
                        dev.pending -= 1

        def run_one(dev: KiPro) -> Result:
            res = do_one(dev)
            if stream:        # tell the browser about this unit now, without waiting for the slowest one
                self._publish({"type": "result", "id": tag, "action": action, "device": dev.name,
                               "result": res.to_dict()})
            return res

        with ThreadPoolExecutor(max_workers=len(devices)) as pool:
            futures = [(d.name, pool.submit(run_one, d)) for d in devices]
        results = {name: fut.result() for name, fut in futures}
        if publish:
            self._publish({"type": "command", "action": action, "args": clean, "id": tag,
                           "results": {n: r.to_dict() for n, r in results.items()}})
        return results

    def perform_async(self, action: str, args: Optional[Dict[str, Any]] = None,
                      names: Optional[Sequence[str]] = None, group: Optional[str] = None,
                      tag: Optional[str] = None) -> List[str]:
        """Start an action on the selected units and return at once with the unit names.

        Bad actions / arguments / selections raise here, like perform(). Each unit's outcome is
        published as a "result" event the moment that unit finishes (a slow or dead unit only
        delays its own result), followed by one "command" event with every result.
        """
        act = ACTIONS.get(action)
        if act is None:
            raise ActionError(f"unknown action '{action}'")
        act.validate(args or {})
        targets = [d.name for d in self.select(names, group)]
        slots = self._safe_slots if action in ("stop", "idle") else self._cmd_slots
        if not slots.acquire(blocking=False):
            raise FleetError("too many commands still in progress (a unit is not answering?) - wait a moment")

        def work() -> None:
            try:
                self.perform(action, args, names=targets, tag=tag, stream=True)
            except Exception:
                log.exception("background %s failed", action)
            finally:
                slots.release()
        threading.Thread(target=work, name=f"cmd-{action}", daemon=True).start()
        return targets

    # ------------------------------------------------------------ dry run / config
    def _overlay(self, st: Status) -> Status:
        sim = None if self.live else self._sim.get(st.name)
        if sim:
            st = replace(st, online=True, state=sim, state_raw=None, error=None, simulated=True)
        return st

    def _simulate(self, dev: KiPro, action: str) -> Result:
        state = SIM_STATE.get(action)
        if state:
            with self._lock:
                self._sim[dev.name] = state
                prev = self._status.get(dev.name) or Status(name=dev.name, updated=time.time())
                st = self._overlay(prev)
                self._status[dev.name] = st
            if st.changed_from(prev):
                self._publish({"type": "status", "device": dev.name, "status": st.to_dict()})
        return Result(True, {"simulated": True, "state": state, "matched": True} if state
                      else {"simulated": True, "sent": False})

    def selection(self) -> List[str]:
        """Names of the ganged units, in unit order."""
        with self._lock:
            return [d.name for d in self.devices if d.name in self.selected]

    def set_selection(self, names: Sequence[str]) -> List[str]:
        """Replace the GANG selection (only units that can be controlled) and tell every browser."""
        wanted = {self._by_key[n.lower()].name for n in names if n.lower() in self._by_key}
        with self._lock:
            self.selected = {n for n in wanted if self._devices[n].enabled}
        sel = self.selection()
        self._publish({"type": "selection", "selected": sel})
        return sel

    def set_live(self, live: bool) -> None:
        self.live = bool(live)
        if self.live:
            with self._lock:
                self._sim.clear()
        self._publish({"type": "mode", "live": self.live})

    def to_config(self) -> Dict[str, Any]:
        devices = []
        for d in self.devices:
            e: Dict[str, Any] = {"name": d.name, "ip": d.ip, "port": d.port, "enabled": d.enabled}
            if d.monitor:
                e["monitor"] = True
            if d.password:
                e["password"] = d.password
            if d.timeout != 3.0:
                e["timeout"] = d.timeout
            if d.tc_rate != "auto":
                e["tc_rate"] = d.tc_rate
            devices.append(e)
        return {"devices": devices, "groups": {g: list(m) for g, m in self.groups.items()},
                "poll": {"interval": self.poll_interval, "slow_interval": self.slow_interval,
                         "offline_interval": self.offline_interval}}

    # ------------------------------------------------------------ status
    def _snapshot(self, dev: KiPro, slow: bool) -> Status:
        with self._lock:
            prev = self._status.get(dev.name)
        with dev.poll_lock:          # not dev.lock: a slow poll must never delay a STOP command
            try:
                st = dev.snapshot(previous=prev, slow=slow)
            except KiProError as exc:
                st = Status(name=dev.name, online=False, error=str(exc), updated=time.time())
            except Exception as exc:
                st = Status(name=dev.name, online=False, updated=time.time(),
                            error=f"{type(exc).__name__}: {exc}")
        with self._lock:
            st = self._overlay(st)
            self._status[dev.name] = st
        # Every successful poll is published (not only changes): the browser counts frames between
        # polls and needs to know whether the timecode advanced since the last sample.
        if st.online or st.changed_from(prev):
            self._publish({"type": "status", "device": dev.name, "status": st.to_dict()})
        return st

    def statuses(self) -> Dict[str, Status]:
        """Latest known status of every unit (from the poller or earlier refreshes)."""
        with self._lock:
            return {d.name: self._status.get(d.name) or
                    Status(name=d.name, online=False, error="not polled yet")
                    for d in self.devices}

    def refresh(self, names: Optional[Sequence[str]] = None,
                group: Optional[str] = None) -> Dict[str, Status]:
        """Read fresh status from the selected units now (in parallel)."""
        devices = [d for d in self.select(names, group) if d.enabled or d.monitor]
        if not devices:
            return {}
        with ThreadPoolExecutor(max_workers=len(devices)) as pool:
            futures = [(d.name, pool.submit(self._snapshot, d, True)) for d in devices]
        return {name: fut.result() for name, fut in futures}

    # ------------------------------------------------------------ polling
    def start_polling(self) -> None:
        if self._threads:
            return
        self._stop = threading.Event()
        for dev in (d for d in self.devices if d.enabled or d.monitor):
            t = threading.Thread(target=self._poll_loop, args=(dev, self._stop),
                                 name=f"poll-{dev.name}", daemon=True)
            t.start()
            self._threads.append(t)

    def stop_polling(self, wait: float = 2.0) -> None:
        """Signal the poll threads and wait up to `wait` seconds in total (they are daemon threads)."""
        self._stop.set()
        deadline = time.monotonic() + wait
        for t in self._threads:
            t.join(timeout=max(0.0, deadline - time.monotonic()))
        self._threads = []

    def _poll_loop(self, dev: KiPro, stop: threading.Event) -> None:
        last_slow = 0.0
        while not stop.is_set():
            slow = (time.monotonic() - last_slow) >= self.slow_interval
            st = self._snapshot(dev, slow)
            if slow and st.online:
                last_slow = time.monotonic()
            stop.wait(self.poll_interval if st.online else self.offline_interval)

    def close(self) -> None:
        self.stop_polling()

    def __enter__(self) -> "Fleet":
        return self

    def __exit__(self, *exc: Any) -> None:
        self.close()

    # ------------------------------------------------------------ events
    def subscribe(self, maxsize: int = 500) -> "queue.Queue[Dict[str, Any]]":
        """Get a queue of events: {'type': 'status'|'command', ...}. Call unsubscribe() when done.

        A consumer that falls behind loses events rather than blocking the poller.
        """
        q: "queue.Queue[Dict[str, Any]]" = queue.Queue(maxsize)
        with self._lock:
            self._subs.add(q)
        return q

    def unsubscribe(self, q: "queue.Queue[Dict[str, Any]]") -> None:
        with self._lock:
            self._subs.discard(q)

    def _publish(self, event: Dict[str, Any]) -> None:
        event["ts"] = time.time()
        with self._lock:
            subs = list(self._subs)
        for q in subs:
            try:
                q.put_nowait(event)
            except queue.Full:
                pass

# ========================================================================
# bridge: HTTP + Server-Sent Events
# ========================================================================

log = logging.getLogger("kipro.bridge")
MAX_BODY = 64 * 1024
DEFAULT_PORT = 5556
PORT_TRIES = 20          # how many consecutive ports to try if the requested one is busy
MAX_CONNECTIONS = 64          # simultaneous HTTP connections (each one costs a thread)
MAX_EVENT_STREAMS = 16        # simultaneous browser tabs listening for live status
AUTH_FAIL_LIMIT, AUTH_FAIL_WINDOW = 10, 60.0
LOOPBACK = ("127.0.0.1", "localhost", "::1")
STATIC_TYPES = {".html", ".css", ".js", ".svg", ".png", ".jpg", ".jpeg", ".gif", ".ico", ".webp",
                ".woff", ".woff2", ".txt", ".map"}


class _HttpError(Exception):
    def __init__(self, status: int, message: str):
        super().__init__(message)
        self.status, self.message = status, message


class _Server(ThreadingHTTPServer):
    daemon_threads = True
    # On Windows SO_REUSEADDR lets another program bind the same port and steal connections.
    allow_reuse_address = os.name != "nt"

    def __init__(self, *args: Any, **kwargs: Any):
        self._slots = threading.BoundedSemaphore(MAX_CONNECTIONS)
        self._conns: set = set()                         # sockets of requests in progress (incl. event streams)
        self._conns_lock = threading.Lock()
        super().__init__(*args, **kwargs)

    def server_bind(self) -> None:
        if os.name == "nt" and hasattr(socket, "SO_EXCLUSIVEADDRUSE"):
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
        super().server_bind()

    def process_request(self, request: Any, client_address: Any) -> None:
        if not self._slots.acquire(blocking=False):      # too many open connections: drop this one
            self.shutdown_request(request)
            return
        super().process_request(request, client_address)

    def process_request_thread(self, request: Any, client_address: Any) -> None:
        with self._conns_lock:
            self._conns.add(request)
        try:
            super().process_request_thread(request, client_address)
        finally:
            with self._conns_lock:
                self._conns.discard(request)
            self._slots.release()

    def close_connections(self) -> None:
        """Cut every open connection (event streams included) so no handler thread is left waiting on a socket."""
        with self._conns_lock:
            conns = list(self._conns)
        for c in conns:
            try:
                c.shutdown(socket.SHUT_RDWR)
            except OSError:
                pass


def _host_only(header: str) -> str:
    """'localhost:5556' -> 'localhost', '[::1]:5556' -> '::1'."""
    h = header.strip().lower()
    if h.startswith("["):
        return h[1:h.find("]")] if "]" in h else h
    return h.rsplit(":", 1)[0] if h.count(":") == 1 else h


class Bridge:
    def __init__(self, fleet: Fleet, host: str = "127.0.0.1", port: int = DEFAULT_PORT, *,
                 token: Optional[str] = None, cors_origin: Optional[str] = None,
                 static_dir: Optional[str] = None, allow_raw: bool = False,
                 keepalive: float = 15.0, config_path: Optional[str] = None,
                 exit_when_ui_closes: bool = False, exit_grace: float = 2.0,
                 allowed_hosts: Sequence[str] = (), insecure: bool = False,
                 network: Optional[Dict[str, Any]] = None, host_locked: bool = False,
                 token_locked: bool = False):
        self.fleet, self.host, self.port = fleet, host, port
        self.token, self.cors_origin, self.allow_raw = token or None, cors_origin, allow_raw
        self.static_dir = Path(static_dir or Path(__file__).with_name("index.html")).resolve()
        self.config_path = config_path
        self.keepalive = keepalive
        self.stopping = threading.Event()
        self.exit_event = threading.Event()        # set when the program should quit
        self.exit_reason = ""
        # Only a loopback-bound bridge may quit when its tab closes: a remote viewer closing
        # their tab must not shut down the machine that controls the units.
        self.exit_grace = exit_grace
        self._ui_exit_wanted, self._extra_hosts, self.insecure = exit_when_ui_closes, tuple(allowed_hosts), insecure
        # What the config file holds, and what the command line fixed (those can't be changed in the UI).
        self.net_cfg = dict(network or {"lan_access": False, "token": ""})
        self.host_locked, self.token_locked = host_locked, token_locked
        self._cli_token = self.token if token_locked else None
        self._handler: Any = None
        self._exit_timer: Optional[threading.Timer] = None
        self._apply_security()
        self._clients, self._local_clients, self._ever_connected = 0, 0, False
        self._clients_lock = threading.Lock()
        self._reload_lock = threading.Lock()
        self._auth_fails: Dict[str, List[float]] = {}
        self._auth_lock = threading.Lock()
        self._exit_timer: Optional[threading.Timer] = None
        self._server: Optional[_Server] = None
        self._thread: Optional[threading.Thread] = None

    def auth_blocked(self, ip: str) -> bool:
        now = time.monotonic()
        with self._auth_lock:
            fails = [t for t in self._auth_fails.get(ip, []) if now - t < AUTH_FAIL_WINDOW]
            self._auth_fails[ip] = fails
            return len(fails) >= AUTH_FAIL_LIMIT

    def auth_failed(self, ip: str) -> None:
        with self._auth_lock:
            if len(self._auth_fails) > 1000:
                self._auth_fails.clear()
            self._auth_fails.setdefault(ip, []).append(time.monotonic())

    @property
    def url(self) -> str:
        host = f"[{self.host}]" if ":" in self.host else self.host
        return f"http://{host}:{self.port}"

    def _apply_security(self) -> None:
        """Work out loopback-only behaviour from the current host and token."""
        self.loopback = self.host in LOOPBACK
        # A token typed on the command line is always enforced. One stored in the config is enforced only
        # while the bridge listens beyond this computer, so a local-only bridge needs no login.
        stored = self._cli_token or self.net_cfg.get("token") or None
        self.token = stored if (self._cli_token or not self.loopback) else None
        self.exit_when_ui_closes = self._ui_exit_wanted and self.loopback
        if not self.loopback and self._exit_timer:
            self._exit_timer.cancel()
            self._exit_timer = None
        # DNS-rebinding defence: with no token, only answer requests addressed to these hosts.
        self.allowed_hosts = None if (self.token or self.insecure or not self.loopback) else \
            {h.lower() for h in (*LOOPBACK, self.host, *self._extra_hosts)}

    def _with_network(self, cfg: Dict[str, Any], net: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
        net = net if net is not None else self.net_cfg
        out = dict(cfg)
        out["network"] = {"lan_access": bool(net.get("lan_access"))}
        if net.get("token"):
            out["network"]["token"] = net["token"]
        return out

    def network_info(self) -> Dict[str, Any]:
        lan = self.host not in LOOPBACK
        return {"lan_access": lan, "host": self.host, "port": self.port, "token_set": bool(self._cli_token or self.net_cfg.get("token")),
                "token_required": bool(self.token),
                "host_locked": self.host_locked, "token_locked": self.token_locked,
                "editable": bool(self.config_path),
                "urls": [f"http://{ip}:{self.port}/" for ip in _lan_ips()] if lan else []}

    def set_network(self, lan_access: bool, token: Optional[str] = None) -> None:
        """Save the network settings and move the listener (0.0.0.0 <-> 127.0.0.1) shortly afterwards."""
        if not self.config_path:
            raise ConfigError("bridge was started without a config file; settings are read-only")
        with self._reload_lock:
            if token:
                if self.token_locked:
                    raise ConfigError("the token was set on the command line / KIPRO_TOKEN; restart without it to change it here")
                if not valid_token(token):
                    raise ConfigError(f"token must be {TOKEN_MIN}-128 characters with no spaces")
            cfg_token = token or self.net_cfg.get("token", "")
            effective = self._cli_token or cfg_token
            old_host = self.host
            if self.host_locked:
                if lan_access != (old_host not in LOOPBACK):
                    raise ConfigError("the listen address was set with --host; restart without it to change it here")
                new_host = old_host
            else:
                new_host = "0.0.0.0" if lan_access else "127.0.0.1"
            if new_host not in LOOPBACK and not effective and not self.insecure:
                raise ConfigError("set a token before turning on network access")
            net = {"lan_access": new_host not in LOOPBACK, "token": cfg_token}
            _write_private(self.config_path, json.dumps(self._with_network(self.fleet.to_config(), net), indent=2))
            self.net_cfg, self.host = net, new_host
            self._apply_security()
            job = (self._rebind, (new_host, old_host)) if new_host != old_host else (self._announce_reload, ())
            t = threading.Timer(0.5, job[0], job[1])      # after this HTTP reply has gone out
            t.daemon = True
            t.start()

    def _announce_reload(self) -> None:
        self.fleet._publish({"type": "reload"})           # open pages reconnect (and pick up a new token)

    def _rebind(self, new_host: str, old_host: str) -> None:
        """Close the listening socket and open it again on another address, same port."""
        if self.stopping.is_set() or self._server is None:
            return
        self._server.shutdown()
        self._server.server_close()
        server, last = None, None
        for host in (new_host, old_host):
            for _ in range(10):                           # Windows can take a moment to free the port
                try:
                    server = _Server((host, self.port), self._handler)
                    break
                except OSError as exc:
                    last = exc
                    time.sleep(0.3)
            if server:
                break
        if not server:
            print(f"error: cannot listen again on port {self.port}: {last}", file=sys.stderr)
            self.request_exit("the listening port could not be reopened")
            return
        if host != new_host:                              # couldn't bind the new address: keep the old one
            print(f"warning: could not listen on {new_host}:{self.port} ({last}); still on {old_host}", file=sys.stderr)
            self.host = old_host
            self.net_cfg["lan_access"] = old_host not in LOOPBACK
            self._apply_security()
            try:
                _write_private(self.config_path, json.dumps(self._with_network(self.fleet.to_config()), indent=2))
            except OSError:
                pass
        self._server = server
        self._thread = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.05},
                                        name="kipro-bridge", daemon=True)
        self._thread.start()
        print(f"Bridge now listening on {self.url}")
        self._announce_reload()

    def start(self) -> None:
        """Start polling and serving in background threads."""
        bridge = self

        class Handler(_Handler):
            pass
        Handler.bridge = bridge
        self._handler = Handler
        # If the port is taken (e.g. another copy is running), try the next ones: 5556, 5557, 5558, ...
        wanted, last_exc = self.port, None
        for port in ([wanted] if wanted == 0 else range(wanted, min(wanted + PORT_TRIES, 65536))):
            try:
                self._server = _Server((self.host, port), Handler)
                break
            except OSError as exc:
                last_exc = exc
        else:
            raise last_exc
        self.port = self._server.server_address[1]      # real port if 0 was requested
        if wanted and self.port != wanted:
            print(f"Port {wanted} is in use - using {self.port} instead.")
        self.stopping.clear()
        self.fleet.start_polling()
        self._thread = threading.Thread(target=self._server.serve_forever, kwargs={"poll_interval": 0.05},
                                        name="kipro-bridge", daemon=True)
        self._thread.start()

    def reload(self, cfg: Dict[str, Any]) -> None:
        """Validate and save a new device config, then swap in a fresh Fleet."""
        with self._reload_lock:                       # two saves at once must not interleave
            new = Fleet.from_config(cfg)              # raises ConfigError before anything changes
            new.live = self.fleet.live
            new.selected = {n for n in self.fleet.selected if n in new._devices and new._devices[n].enabled}
            if self.config_path:
                _write_private(self.config_path, json.dumps(self._with_network(cfg), indent=2))
            old, self.fleet = self.fleet, new
            old._publish({"type": "reload"})          # tells open event streams to reconnect
            old.stop_polling(wait=0.5)
            new.start_polling()

    def stop(self) -> None:
        """Close the listening socket and stop polling. Safe to call twice."""
        if self.stopping.is_set():
            return
        self.stopping.set()
        if self._exit_timer:
            self._exit_timer.cancel()
        if self._server:
            self._server.shutdown()
            self._server.server_close()
            self._server.close_connections()
        self.fleet.stop_polling(wait=0.3)      # daemon threads; one blocked on an offline unit must not delay exit

    def request_exit(self, reason: str = "") -> None:
        """Ask whoever runs the bridge (main loop) to shut down."""
        self.exit_reason = self.exit_reason or reason
        self.exit_event.set()

    def client_connected(self, local: bool = True) -> bool:
        """Register a live-status stream. False if too many are already open.
        Only streams from this computer count towards "exit when the UI closes"; remote ones never do."""
        with self._clients_lock:
            if self._clients >= MAX_EVENT_STREAMS:
                return False
            self._clients += 1
            if local:
                self._local_clients += 1
                self._ever_connected = True
                if self._exit_timer:
                    self._exit_timer.cancel()
                    self._exit_timer = None
            return True

    def client_disconnected(self, local: bool = True, grace: Optional[float] = None) -> None:
        """When the last local web UI goes away, exit after `exit_grace` seconds (a page reload reconnects)."""
        with self._clients_lock:
            self._clients = max(0, self._clients - 1)
            if not local:
                return                                  # a remote browser closing never affects the bridge
            self._local_clients = max(0, self._local_clients - 1)
            if self._local_clients or self.stopping.is_set() or not (self.exit_when_ui_closes and self._ever_connected):
                return
            self._exit_timer = threading.Timer(self.exit_grace if grace is None else grace, self._exit_if_idle)
            self._exit_timer.daemon = True
            self._exit_timer.start()

    def _exit_if_idle(self) -> None:
        with self._clients_lock:
            idle = self._local_clients == 0
        if idle:
            self.request_exit("the web UI was closed")


class _Handler(BaseHTTPRequestHandler):
    bridge: Bridge
    server_version = "KiProBridge/2.0"
    timeout = 30            # a client that stalls mid-request can't hold a thread forever

    def log_message(self, fmt: str, *args: Any) -> None:
        line = re.sub(r"(token=)[^&\s]*", r"\1***", fmt % args)    # never log the bearer token
        log.debug("%s - %s", self.address_string(), line)

    def _security_headers(self) -> None:
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")                # no clickjacking of REC/STOP/Exit
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Content-Security-Policy",
                         "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; "
                         "connect-src 'self'; img-src 'self' data:; base-uri 'none'; "
                         "form-action 'none'; frame-ancestors 'none'")

    def _guard(self, method: str) -> None:
        """Reject requests a malicious web page could cause the user's browser to make."""
        b = self.bridge
        host = self.headers.get("Host", "")
        if b.allowed_hosts is not None and _host_only(host) not in b.allowed_hosts:
            raise _HttpError(403, "unexpected Host header")        # DNS rebinding
        origin = self.headers.get("Origin")
        if origin:                                                  # browsers always send it cross-origin
            allowed = b.cors_origin
            same = urlparse(origin).netloc.lower() == host.strip().lower()
            if not same and not (allowed and (allowed == "*" or allowed == origin)):
                raise _HttpError(403, "cross-origin request refused")   # CSRF
        if method in ("POST", "PUT"):
            ctype = (self.headers.get("Content-Type") or "").split(";")[0].strip().lower()
            if ctype != "application/json":
                raise _HttpError(415, "Content-Type must be application/json")

    # ---- plumbing
    def do_GET(self) -> None:
        self._handle("GET")

    def do_POST(self) -> None:
        self._handle("POST")

    def do_PUT(self) -> None:
        self._handle("PUT")

    def do_OPTIONS(self) -> None:
        self._handle("OPTIONS")

    def _cors(self) -> None:
        origin = self.bridge.cors_origin
        if origin:
            self.send_header("Access-Control-Allow-Origin", origin)
            self.send_header("Access-Control-Allow-Headers", "Content-Type, Authorization")
            self.send_header("Access-Control-Allow-Methods", "GET, POST, PUT, OPTIONS")
            if origin != "*":
                self.send_header("Vary", "Origin")

    def _send_json(self, status: int, obj: Any) -> None:
        body = json.dumps(obj).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self._security_headers()
        self._cors()
        self.end_headers()
        self.wfile.write(body)

    def _read_json(self) -> Dict[str, Any]:
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            raise _HttpError(400, "bad Content-Length")
        if length < 0:                      # read(-1) would block until the client hangs up
            raise _HttpError(400, "bad Content-Length")
        if length > MAX_BODY:
            raise _HttpError(413, "request body too large")
        raw = self.rfile.read(length) if length else b""
        try:
            data = json.loads(raw or b"{}")
        except ValueError:
            raise _HttpError(400, "body must be valid JSON")
        if not isinstance(data, dict):
            raise _HttpError(400, "body must be a JSON object")
        return data

    def _check_token(self, query: Dict[str, Any]) -> None:
        expected = self.bridge.token
        if not expected:
            return
        ip = self.client_address[0]
        if self.bridge.auth_blocked(ip):
            raise _HttpError(429, "too many failed attempts; wait a minute")
        supplied = ""
        auth = self.headers.get("Authorization", "")
        if auth.lower().startswith("bearer "):
            supplied = auth[7:].strip()
        elif "token" in query:                      # EventSource can't set headers
            supplied = query["token"][0]
        if not hmac.compare_digest(supplied.encode(), expected.encode()):
            self.bridge.auth_failed(ip)
            raise _HttpError(401, "missing or invalid token")

    def _handle(self, method: str) -> None:
        parsed = urlparse(self.path)
        path, query = parsed.path, parse_qs(parsed.query)
        try:
            if method == "OPTIONS":
                self.send_response(204)
                self._cors()
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            self._guard(method)
            if not path.startswith("/api/"):
                if method != "GET":
                    raise _HttpError(405, "method not allowed")
                return self._static(path)
            routes: Dict[tuple, Callable[[Dict[str, Any]], None]] = {
                ("GET", "/api/health"): self._health,
                ("GET", "/api/devices"): self._devices,
                ("GET", "/api/groups"): self._groups,
                ("GET", "/api/status"): self._status,
                ("GET", "/api/actions"): self._actions,
                ("GET", "/api/events"): self._events,
                ("POST", "/api/command"): self._command,
                ("GET", "/api/config"): self._config_get,
                ("PUT", "/api/config"): self._config_put,
                ("GET", "/api/network"): self._network_get,
                ("PUT", "/api/network"): self._network_put,
                ("POST", "/api/mode"): self._mode,
                ("POST", "/api/selection"): self._selection,
                ("POST", "/api/shutdown"): self._shutdown,
            }
            handler = routes.get((method, path))
            if handler is None:
                if any(p == path for _, p in routes):
                    raise _HttpError(405, "method not allowed")
                raise _HttpError(404, "not found")
            if path != "/api/health":
                self._check_token(query)
            handler(query)
        except _HttpError as exc:
            self._send_json(exc.status, {"error": exc.message})
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception:
            log.exception("unhandled error for %s %s", method, self.path)
            try:
                self._send_json(500, {"error": "internal error"})
            except OSError:
                pass

    # ---- endpoints
    def _health(self, query: Dict[str, Any]) -> None:
        self._send_json(200, {"ok": True, "devices": len(self.bridge.fleet.devices)})

    def _devices(self, query: Dict[str, Any]) -> None:
        fleet = self.bridge.fleet
        statuses = fleet.statuses()
        self._send_json(200, {"devices": [
            {"name": d.name, "ip": d.ip, "port": d.port, "auth": bool(d.password), "enabled": d.enabled, "monitor": d.monitor,
             "groups": fleet.groups_of(d.name), "status": statuses[d.name].to_dict()}
            for d in fleet.devices], "selected": fleet.selection()})

    def _groups(self, query: Dict[str, Any]) -> None:
        self._send_json(200, {"groups": self.bridge.fleet.groups})

    def _status(self, query: Dict[str, Any]) -> None:
        fleet = self.bridge.fleet
        statuses = fleet.refresh() if query.get("refresh", ["0"])[0] in ("1", "true") \
            else fleet.statuses()
        self._send_json(200, {"statuses": {n: s.to_dict() for n, s in statuses.items()}})

    def _actions(self, query: Dict[str, Any]) -> None:
        self._send_json(200, {"actions": [a.describe() for a in ACTIONS.values()
                                          if self.bridge.allow_raw or not a.raw]})

    def _command(self, query: Dict[str, Any]) -> None:
        body = self._read_json()
        action = body.get("action")
        if not isinstance(action, str) or action not in ACTIONS:
            raise _HttpError(400, f"unknown action {action!r}")
        if ACTIONS[action].raw and not self.bridge.allow_raw:
            raise _HttpError(403, f"'{action}' (raw parameter access) is disabled on this bridge")
        targets, group, everyone = body.get("targets"), body.get("group"), body.get("all") is True
        if targets is not None and (not isinstance(targets, list) or
                                    not all(isinstance(t, str) for t in targets)):
            raise _HttpError(400, "'targets' must be a list of device names")
        if group is not None and not isinstance(group, str):
            raise _HttpError(400, "'group' must be a string")
        if not (targets or group or everyone):
            raise _HttpError(400, "choose 'targets', 'group', or set \"all\": true")
        if everyone and (targets or group):
            raise _HttpError(400, "'all' can't be combined with 'targets' or 'group'")
        args = body.get("args") or {}
        if not isinstance(args, dict):
            raise _HttpError(400, "'args' must be an object")
        wait, tag = body.get("wait", True), body.get("id")
        if not isinstance(wait, bool):
            raise _HttpError(400, "'wait' must be true or false")
        if tag is not None and not (isinstance(tag, str) and re.fullmatch(r"[\w.-]{1,64}", tag)):
            raise _HttpError(400, "'id' must be 1-64 letters, digits, '.', '_' or '-'")
        if not wait:
            # Answer straight away; each unit's result arrives on the event stream as it finishes.
            try:
                units = self.bridge.fleet.perform_async(action, args, names=None if everyone else
                                                        (targets or None), group=group, tag=tag)
            except (ActionError, FleetError) as exc:
                raise _HttpError(400, str(exc))
            self._send_json(202, {"accepted": True, "action": action, "id": tag, "units": units})
            return
        try:
            results = self.bridge.fleet.perform(action, args, names=None if everyone else
                                                (targets or None), group=group, tag=tag)
        except (ActionError, FleetError) as exc:
            raise _HttpError(400, str(exc))
        self._send_json(200, {"action": action, "ok": all(r.ok for r in results.values()),
                              "results": {n: r.to_dict() for n, r in results.items()}})

    def _config_get(self, query: Dict[str, Any]) -> None:
        fleet = self.bridge.fleet
        cfg = fleet.to_config()
        for d in cfg["devices"]:
            d["has_password"] = "password" in d
            d.pop("password", None)                     # passwords are never sent to the browser
        cfg.update(live=fleet.live, editable=bool(self.bridge.config_path), max_units=MAX_UNITS)
        self._send_json(200, cfg)

    def _config_put(self, query: Dict[str, Any]) -> None:
        if not self.bridge.config_path:
            raise _HttpError(409, "bridge was started without a config file; settings are read-only")
        body = self._read_json()
        devs = body.get("devices")
        if not isinstance(devs, list) or not all(isinstance(d, dict) for d in devs):
            raise _HttpError(400, "'devices' must be a list of objects")
        if not 1 <= len(devs) <= MAX_UNITS:
            raise _HttpError(400, f"configure between 1 and {MAX_UNITS} units")
        cfg = self.bridge.fleet.to_config()
        old = {d["name"]: d for d in cfg["devices"]}
        new_devs = []
        seen: Dict[Tuple[str, int], str] = {}
        blanked: List[str] = []
        renamed: Dict[str, str] = {}
        for i, d in enumerate(devs):
            name, ip, port, enabled = d.get("name"), d.get("ip"), d.get("port", 80), d.get("enabled", True)
            monitor = d.get("monitor", False)
            if not isinstance(name, str) or not _NAME_RE.match(name):
                raise _HttpError(400, f"unit {i + 1}: name must be 1-40 characters without control characters or <>\"'&")
            if not isinstance(ip, str) or (ip.strip() and not valid_host(ip.strip())):
                raise _HttpError(400, f"{name}: IP address must be blank, a valid IPv4 address (four numbers 0-255, no leading zeros), or a hostname (no http://, path or port)")
            if isinstance(port, bool) or not isinstance(port, int) or not 1 <= port <= 65535:
                raise _HttpError(400, f"{name}: port must be a whole number from 1 to 65535")
            if not isinstance(enabled, bool) or not isinstance(monitor, bool):
                raise _HttpError(400, f"{name}: 'enabled' and 'monitor' must be true or false")
            ip = ip.strip().strip("[]")
            # Blank IP = parked unit. A repeat of an earlier unit's IP:port is blanked too (first one wins).
            if ip:
                first = seen.setdefault((ip.lower(), port), name)
                if first != name:
                    ip = ""
                    blanked.append(name)
            if not ip:
                enabled = monitor = False
            # The UI sends 'orig' = the unit's name before editing, so renaming keeps its settings.
            orig = d.get("orig") if isinstance(d.get("orig"), str) else name
            keep = old.get(orig, {})
            if orig != name and orig in old:
                renamed[orig] = name
            entry = {"name": name, "ip": ip, "port": port, "enabled": enabled}
            if monitor and not enabled:
                entry["monitor"] = True
            tc_rate = d.get("tc_rate", "auto")
            if not isinstance(tc_rate, str) or tc_rate.strip().lower() not in TC_RATES:
                raise _HttpError(400, f"{name}: tc_rate must be one of {', '.join(TC_RATES)}")
            if tc_rate.strip().lower() != "auto":
                entry["tc_rate"] = tc_rate.strip().lower()
            pw = d.get("password")
            if pw is not None and not isinstance(pw, str):
                raise _HttpError(400, f"{name}: password must be text")
            # Blank = keep the stored password, but never hand it to a different host:
            # changing the IP/port requires typing the password again.
            if not pw and keep.get("ip") == ip and keep.get("port") == port:
                pw = keep.get("password")
            if pw:
                entry["password"] = pw
            if "timeout" in keep:
                entry["timeout"] = keep["timeout"]
            new_devs.append(entry)
        names = {d["name"] for d in new_devs}
        cfg["devices"] = new_devs
        cfg["groups"] = {g: [renamed.get(m, m) for m in ms if renamed.get(m, m) in names]
                         for g, ms in cfg["groups"].items()}
        try:
            if "interval" in body:
                iv = float(body["interval"])
                if not math.isfinite(iv):
                    raise ValueError("poll interval must be a finite number")
                cfg["poll"]["interval"] = min(60.0, max(0.2, iv))
            self.bridge.reload(cfg)
        except (ConfigError, ValueError, TypeError) as exc:
            raise _HttpError(400, str(exc))
        except OSError as exc:
            raise _HttpError(500, f"could not save the config file: {exc}")
        self._send_json(200, {"ok": True, "blanked": blanked})

    def _network_get(self, query: Dict[str, Any]) -> None:
        self._send_json(200, {**self.bridge.network_info(), "local_client": self._is_local()})   # never the token itself

    def _network_put(self, query: Dict[str, Any]) -> None:
        body = self._read_json()
        lan, token = body.get("lan_access"), body.get("token")
        if not isinstance(lan, bool):
            raise _HttpError(400, "'lan_access' must be true or false")
        if token is not None and not isinstance(token, str):
            raise _HttpError(400, "'token' must be text")
        try:
            self.bridge.set_network(lan, token.strip() if token else None)
        except ConfigError as exc:
            raise _HttpError(400, str(exc))
        except OSError as exc:
            raise _HttpError(500, f"could not save the config file: {exc}")
        self._send_json(200, {**self.bridge.network_info(), "ok": True})

    def _selection(self, query: Dict[str, Any]) -> None:
        names = self._read_json().get("selected")
        if not isinstance(names, list) or not all(isinstance(n, str) for n in names) or len(names) > MAX_UNITS:
            raise _HttpError(400, "'selected' must be a list of unit names")
        self._send_json(200, {"selected": self.bridge.fleet.set_selection(names)})

    def _mode(self, query: Dict[str, Any]) -> None:
        live = self._read_json().get("live")
        if not isinstance(live, bool):
            raise _HttpError(400, "'live' must be true or false")
        self.bridge.fleet.set_live(live)
        self._send_json(200, {"live": live})

    def _is_local(self) -> bool:
        """True when this request comes from the computer running the bridge (loopback, or its own LAN address)."""
        def plain(a: str) -> str:
            a = a.split("%")[0]
            return a[7:] if a.startswith("::ffff:") else a
        addr = plain(self.client_address[0])
        if addr == "::1" or addr.startswith("127."):
            return True
        try:
            return addr == plain(self.connection.getsockname()[0])
        except OSError:
            return False

    def _shutdown(self, query: Dict[str, Any]) -> None:
        if not self._is_local():
            raise _HttpError(403, "Exit can only be used from the computer running the bridge")
        self._send_json(200, {"ok": True})
        self.bridge.request_exit("Exit was requested from the web UI")

    def _client_gone(self) -> bool:
        """True once the browser has closed this event stream (checked without writing)."""
        try:
            readable, _, _ = select.select([self.connection], [], [], 0)
            return bool(readable) and not self.connection.recv(1, socket.MSG_PEEK)
        except (OSError, ValueError):
            return True

    def _sse(self, event: str, data: Any) -> None:
        self.wfile.write(f"event: {event}\ndata: {json.dumps(data)}\n\n".encode())
        self.wfile.flush()

    def _events(self, query: Dict[str, Any]) -> None:
        fleet = self.bridge.fleet
        local = self._is_local()
        if not self.bridge.client_connected(local):
            raise _HttpError(429, "too many open event streams")
        q = fleet.subscribe()
        reloaded = False
        try:
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Cache-Control", "no-cache")
            self.send_header("X-Accel-Buffering", "no")
            self._security_headers()
            self._cors()
            self.end_headers()
            self.close_connection = True
            self._sse("snapshot", {"type": "snapshot", "live": fleet.live, "selected": fleet.selection(),
                                   "statuses": {n: s.to_dict() for n, s in fleet.statuses().items()}})
            last_beat = last_check = time.monotonic()
            while not self.bridge.stopping.is_set():
                try:
                    event = q.get(timeout=min(0.25, self.bridge.keepalive))
                except queue.Empty:
                    event = None
                now = time.monotonic()
                if now - last_check >= 0.25:              # is the browser still there? (checked without writing)
                    last_check = now
                    if self._client_gone():
                        break
                if event is None:
                    if now - last_beat >= self.bridge.keepalive:
                        self.wfile.write(b": keepalive\n\n")
                        self.wfile.flush()
                        last_beat = now
                    continue
                self._sse(event["type"], event)
                if event["type"] == "reload":
                    reloaded = True
                    break
        except OSError:
            pass                                      # client went away
        finally:
            fleet.unsubscribe(q)
            # The server itself ended this stream ("reload"): the page reconnects shortly, so give it longer than usual.
            self.bridge.client_disconnected(local, grace=max(self.bridge.exit_grace, 10.0) if reloaded else None)

    def _static(self, path: str) -> None:
        """Serve the web UI. A single file is served only at / and /index.html, so the config
        (with passwords) and this script sitting next to it are never exposed."""
        ui = self.bridge.static_dir
        if ui.is_file():
            if path not in ("/", "/index.html"):
                raise _HttpError(404, "not found")
            target = ui
        else:
            try:
                target = (ui / (unquote(path).lstrip("/") or "index.html")).resolve()
                if os.path.commonpath([str(ui), str(target)]) != str(ui):
                    raise _HttpError(404, "not found")           # path traversal attempt
                if target.is_dir():
                    target = target / "index.html"
                rel = target.relative_to(ui)
            except (ValueError, OSError):                        # e.g. embedded null byte
                raise _HttpError(404, "not found")
            # Only web assets: never devices.json, scripts, or hidden files, even if --ui points at
            # the folder that holds them.
            if (target.suffix.lower() not in STATIC_TYPES or any(x.startswith(".") for x in rel.parts)
                    or target.name.lower().startswith("devices")):
                raise _HttpError(404, "not found")
        if not target.is_file():
            raise _HttpError(404, "web UI not found: put index.html next to KiControl.py or use --ui")
        body = target.read_bytes()
        ctype = mimetypes.guess_type(target.name)[0] or "application/octet-stream"
        self.send_response(200)
        self.send_header("Content-Type", ctype + ("; charset=utf-8" if ctype.startswith("text/") else ""))
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-cache")
        self._security_headers()
        self.end_headers()
        self.wfile.write(body)


# ========================================================================
# command line
# ========================================================================

EXAMPLE_CONFIG = {
    "devices": [{"name": "KP1", "ip": "192.168.1.101"},
                {"name": "KP2", "ip": "192.168.1.102", "password": "only-if-auth-is-enabled"},
                {"name": "KP3", "ip": "192.168.1.103", "port": 80}],
    "groups": {"stage": ["KP1", "KP2"], "backup": ["KP3"]},
    "poll": {"interval": 1.0, "slow_interval": 5.0, "offline_interval": 5.0},
    "network": {"lan_access": False},
}


def _show_timebase(dev: KiPro) -> None:
    """--timebase: report which parameters the bridge uses for frame rate / drop-frame, and their values."""
    print(f"[{dev.name} {dev.ip}]  tc_rate setting: {dev.tc_rate}")
    ids = dev._timebase_ids()
    if not ids["rate"] and not ids["df"]:
        print("  no frame-rate or drop-frame parameter found in the unit's /desc.json (or it could not be read).\n"
              "  Use --params to look for the right one, or set 'TC rate' for this unit in Settings.")
        return
    for pid in ids["rate"]:
        try:
            r = dev.get(pid)
            label = dev._param_label(pid, r)
            print(f"  rate candidate {pid}: value={r.get('value', r.get('raw'))!r} label={label!r} -> {_parse_rate(label)}")
        except KiProError as exc:
            print(f"  rate candidate {pid}: {exc}")
    if ids["df"]:
        try:
            r = dev.get(ids["df"])
            label = dev._param_label(ids["df"], r)
            print(f"  drop-frame  {ids['df']}: value={r.get('value', r.get('raw'))!r} label={label!r} "
                  f"-> {_parse_df(label, r.get('value', r.get('raw')))}")
        except KiProError as exc:
            print(f"  drop-frame  {ids['df']}: {exc}")
    tc = dev.value("DisplayTimecode")
    print(f"  DisplayTimecode: {tc!r}   result: {dev.timebase(None if tc is None else str(tc), True)}")


def _show_cue(dev: KiPro) -> None:
    """--cue-check: which parameter the bridge would write the cue timecode to on this unit."""
    print(f"[{dev.name} {dev.ip}]  $KIPRO_CUE_PARAM = {CUE_PARAM_OVERRIDE!r}")
    try:
        descs = dev.descriptors()
    except KiProError as exc:
        print(f"  cannot read /desc.json: {exc}")
        return
    mpid = dev.pid(PLAYMODE_PARAM_OVERRIDE or PLAYMODE_PARAM)
    mode, label = dev.play_mode()
    values = ", ".join(f"{e.get('value')}={e.get('text')}" for e in descs.get(mpid, {}).get("enum_values", []))
    print(f"  play mode {mpid}: unit reports {label!r} -> {mode or 'NOT RECOGNISED (All-clips calculation is used)'}")
    print(f"  play mode values this unit lists: {values or 'none (parameter not in /desc.json)'}")
    cmd = descs.get(COMMAND_PARAM, {})
    for e in cmd.get("enum_values", []):
        if str(e.get("value")) == str(CUE_COMMAND):
            print(f"  TransportCommand {CUE_COMMAND} = {e.get('text')!r}")
    print("  TransportCommand values this unit lists: " +
          (", ".join(f"{e.get('value')}={e.get('text')}" for e in cmd.get("enum_values", [])) or "none"))
    cands = dev.cue_candidates()
    if not cands and not CUE_PARAM_OVERRIDE:
        print("  no cue/go-to timecode parameter found. List what the unit has with:  --params timecode\n"
              "  and  --params cue  then set KIPRO_CUE_PARAM to the right one.")
        return
    for pid in ([dev.pid(CUE_PARAM_OVERRIDE)] if CUE_PARAM_OVERRIDE else cands):
        d = descs.get(pid, {})
        print(f"  full description of {pid}: {json.dumps(d, sort_keys=True)}")
        print(f"  candidate {pid}: type={d.get('param_type')!r} name={d.get('param_name')!r} "
              f"value={dev.value(pid)!r}" + ("   <- will be used" if pid == dev.cue_param() else ""))


def _show_clips(dev: KiPro) -> None:
    """--clips: what each candidate clip-list address returns, and the names that were read from it."""
    print(f"[{dev.name} {dev.ip}]  $KIPRO_CLIPS_URL = {CLIPS_URL_OVERRIDE!r}")
    paths = [CLIPS_URL_OVERRIDE] if CLIPS_URL_OVERRIDE else list(CLIP_LIST_PATHS)
    if not CLIPS_URL_OVERRIDE:
        disc = [p for p in dev.discover_clip_paths() if p not in paths]
        print(f"  addresses found in the unit's own web pages: {disc or 'none'}")
        paths += disc
    for path in paths:
        try:
            raw = dev._open(path)
        except (KiProError, OSError) as exc:
            print(f"  {path}\n    -> {exc}")
            continue
        names = parse_clip_names(raw)
        print(f"  {path}\n    -> {len(raw)} bytes, {len(names)} clip name(s) read: {names[:5]}")
        print(f"    raw start: {raw.strip()[:300]!r}")
        for cm in list(parse_clip_meta(raw).values())[:5]:
            print(f"    meta: {cm.name}  start {cm.start_tc}  {cm.frames} frames  {cm.rate:g} fps"
                  f"  {'drop-frame' if cm.drop else 'non-drop'}  last frame "
                  f"{_frames_to_tc(_tc_to_frames(*_tc_parts(cm.start_tc)[:4], cm.nominal, cm.drop) + cm.frames - 1, cm.nominal, cm.drop)}")


def _cue_probe(dev: KiPro, tc_in: str, extra: Optional[List[str]] = None, cmd: Optional[str] = None) -> None:
    """--cue-probe: for one unit, reload the loaded clip before each try, write the cue timecode in several
    formats, and show which clip and timecode the unit lands on. Run it with the unit idle or paused, off air."""
    try:
        tc = timecode()(tc_in)
    except ValueError as exc:
        sys.exit(f"{exc}")
    pid = dev.cue_param()
    clip0 = dev.value("CurrentClip")
    if cmd:
        print(f"  (will also send {COMMAND_PARAM} = {cmd} after each write)")
    if not pid or not clip0:
        sys.exit(f"{dev.name}: needs a cue parameter and a loaded clip (cue param {pid!r}, clip {clip0!r})")
    clip0 = str(clip0)
    digits = re.sub(r"\D", "", tc)
    dev.set_checked("GoToClip", clip0, readback="CurrentClip")
    time.sleep(1.0)
    start = str(dev.value("DisplayTimecode"))
    print(f"[{dev.name} {dev.ip}]  clip {clip0!r} starts at {start}   cue parameter: {pid}")
    variants = [("with ';' (drop-frame style)", f"{digits[0:2]}:{digits[2:4]}:{digits[4:6]};{digits[6:8]}"),
                ("with ':' only", f"{digits[0:2]}:{digits[2:4]}:{digits[4:6]}:{digits[6:8]}"),
                ("digits only", digits),
                ("the clip's own first frame", start)]
    variants += [("your --cue-try value", v) for v in (extra or [])]
    for label, value in variants:
        dev.set_checked("GoToClip", clip0, readback="CurrentClip")
        time.sleep(1.0)
        dev.set(pid, value)
        if cmd:
            time.sleep(0.3)
            dev.set(COMMAND_PARAM, cmd)
        time.sleep(1.5)
        print(f"  {label:30} wrote {value!r:16} -> unit shows {dev.value('DisplayTimecode')!r} on {dev.value('CurrentClip')!r}")
    dev.set_checked("GoToClip", clip0, readback="CurrentClip")
    print(f"  (reloaded {clip0!r} at the end)")


def _cue_test(dev: KiPro, tc_in: str) -> None:
    """--cue-test: cue one unit from the command line and print its clip and timecode for a few seconds."""
    try:
        tc = timecode()(tc_in)
    except ValueError as exc:
        sys.exit(f"{exc}")
    print(f"[{dev.name} {dev.ip}]  cue parameter: {dev.cue_param()}")
    print(f"  before : state={dev.state_parts()[1]!r}  clip={dev.value('CurrentClip')!r}  display TC={dev.value('DisplayTimecode')!r}")
    r = dev.cue_trace(tc)
    print(f"  play mode: {r['play_mode'] or 'unknown'}")
    print(f"  sent   : {r['param']} = {r['written']!r} for clip timecode {r['timecode']!r}   (no revert, no extra transport command)")
    for t, shown, clip in r["trace"]:
        print(f"  +{t:4.1f}s  display TC={shown!r:16}  clip={clip!r}")
    print(f"  after  : state={dev.state_parts()[1]!r}")


def _find_app_browser(preferred: Optional[str] = None) -> Optional[str]:
    """Path of a Chromium browser that supports --app=: --browser, then Chrome, then Edge (always on Windows 11)."""
    if preferred:
        found = shutil.which(preferred) or (preferred if os.path.isfile(preferred) else None)
        if found:
            return found
        print(f"WARNING: --browser {preferred!r} not found; looking for Chrome/Edge instead.", file=sys.stderr)
    if sys.platform == "win32":
        paths: List[str] = []
        try:
            import winreg
            for hive in (winreg.HKEY_LOCAL_MACHINE, winreg.HKEY_CURRENT_USER):
                for exe in ("chrome.exe", "msedge.exe"):
                    try:
                        with winreg.OpenKey(hive, "SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\App Paths\\" + exe) as key:
                            paths.append(winreg.QueryValueEx(key, None)[0])
                    except OSError:
                        pass
        except ImportError:
            pass
        roots = [os.environ.get(v) for v in ("ProgramFiles", "ProgramFiles(x86)", "LOCALAPPDATA")]
        for root in filter(None, roots):
            paths.append(os.path.join(root, "Google", "Chrome", "Application", "chrome.exe"))
        for root in filter(None, roots):
            paths.append(os.path.join(root, "Microsoft", "Edge", "Application", "msedge.exe"))
        # Chrome first, Edge second (the registry lookups above may have added either)
        ordered = sorted(dict.fromkeys(paths), key=lambda x: "chrome.exe" not in x.lower())
        return next((x for x in ordered if os.path.isfile(x)), None)
    if sys.platform == "darwin":
        for x in ("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
                  "/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge"):
            if os.path.isfile(x):
                return x
        return None
    for name in ("google-chrome", "google-chrome-stable", "chromium", "chromium-browser", "microsoft-edge"):
        found = shutil.which(name)
        if found:
            return found
    return None


def open_ui(url: str, app_mode: bool = True, browser: Optional[str] = None) -> str:
    """Open the web UI. By default in a Chrome "app" window (no tabs or address bar, its own taskbar entry),
    using a private profile so the window remembers its size/position and is independent of your normal Chrome.
    Falls back to Edge, then to the default browser. Returns a short description of what was launched."""
    if app_mode:
        exe = _find_app_browser(browser)
        if exe:
            base = os.environ.get("LOCALAPPDATA") if sys.platform == "win32" else None
            profile = os.path.join(base or os.path.expanduser("~"), "KiProControl" if base else ".kipro-control", "browser-profile")
            try:
                os.makedirs(profile, exist_ok=True)
                cmd = [exe, f"--app={url}", f"--user-data-dir={profile}", "--no-first-run",
                       "--no-default-browser-check", "--window-size=1500,950"]
                flags = 0
                if sys.platform == "win32":             # keep Ctrl-C in this console from reaching the browser
                    flags = subprocess.CREATE_NEW_PROCESS_GROUP | subprocess.DETACHED_PROCESS
                subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                 stderr=subprocess.DEVNULL, close_fds=True, creationflags=flags)
                return f"app window ({Path(exe).stem})"
            except OSError as exc:
                print(f"WARNING: could not start {exe} in app mode ({exc}); using the default browser.", file=sys.stderr)
        else:
            print("WARNING: Chrome/Edge not found; using the default browser.", file=sys.stderr)
    webbrowser.open(url)
    return "default browser"


def _describe(dev: KiPro, args: argparse.Namespace) -> None:
    """--params / --enum: read one unit's /desc.json."""
    try:
        descs = dev.descriptors()
    except KiProError as exc:
        sys.exit(f"{dev.name}: could not read desc.json: {exc}")
    print(f"[{dev.name} {dev.ip}]")
    if args.enum:
        d = descs.get(dev.pid(args.enum))
        if not d:
            sys.exit(f"No parameter '{args.enum}'. Try:  --params <part of the name>")
        print(f"{d['param_id']}  ({d.get('param_type')})  {d.get('param_name')}")
        for e in d.get("enum_values", []):
            print(f"  {e['value']:>4}  {e.get('text')}")
        return
    needle = (args.params or "").lower()
    rows = sorted((pid, d.get("param_type", ""), d.get("param_name", "")) for pid, d in descs.items()
                  if not needle or needle in str(pid).lower() or needle in str(d.get("param_name", "")).lower())
    for pid, ptype, pname in rows:
        print(f"  {pid:<50} {ptype:<8} {pname}")
    print(f"{len(rows)} parameter(s)")


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(prog="KiControl.py", description="Web bridge for ganged control of AJA Ki Pro Ultra units.")
    ap.add_argument("--config", default=os.environ.get("KIPRO_CONFIG", "devices.json"),
                    help="devices file, editable from the UI (default: ./devices.json or $KIPRO_CONFIG)")
    ap.add_argument("--host", default=None,
                    help="listen address; use 0.0.0.0 to allow other computers. Default: from the config's "
                         "network.lan_access (Settings page), else 127.0.0.1. Giving it here locks it in the UI")
    ap.add_argument("--port", type=int, default=DEFAULT_PORT)
    ap.add_argument("--token", help="require this bearer token (or set $KIPRO_TOKEN)")
    ap.add_argument("--cors-origin", help="allow this browser origin (only if the UI is hosted elsewhere)")
    ap.add_argument("--ui", "--static", dest="ui", metavar="PATH",
                    help="index.html (or a folder) to serve; default: index.html next to this script")
    ap.add_argument("--live", action="store_true", help="start in LIVE mode (default: dry run, nothing sent)")
    ap.add_argument("--allow-raw", action="store_true", help="enable the raw get/set actions")
    ap.add_argument("--no-browser", action="store_true", help="do not open the web UI automatically")
    ap.add_argument("--no-app-mode", action="store_true",
                    help="open the UI as a normal browser tab instead of a Chrome app window")
    ap.add_argument("--browser", metavar="EXE",
                    help="Chrome/Edge executable to use for the app window (default: auto-detect Chrome, then Edge)")
    ap.add_argument("--keep-running", action="store_true", help="do not exit when the web UI is closed")
    ap.add_argument("--exit-grace", type=float, default=2.0, metavar="SEC",
                    help="seconds to wait after the last web UI closes before exiting (default 2)")
    ap.add_argument("--allowed-host", action="append", default=[], metavar="HOST",
                    help="extra Host name accepted when no token is set (e.g. a local DNS name); repeatable")
    ap.add_argument("--allow-insecure", action="store_true",
                    help="allow a non-local --host without --token (anyone on the network can control the units)")
    ap.add_argument("--init", action="store_true", help="write an example devices.json and exit")
    ap.add_argument("--params", nargs="?", const="", metavar="FILTER", help="list a unit's parameters and exit")
    ap.add_argument("--enum", metavar="PARAM", help="show a parameter's enum values and exit")
    ap.add_argument("--timebase", action="store_true",
                    help="show how a unit's frame rate / drop-frame setting is found, and what it reads as, then exit")
    ap.add_argument("--cue-check", action="store_true",
                    help="show which parameter is used for the cue timecode on a unit, then exit")
    ap.add_argument("--clips", action="store_true", help="show the raw clip-list replies from a unit, then exit")
    ap.add_argument("--cue-cmd", metavar="N", help="with --cue-probe: after each write, also send TransportCommand N (for example 14)")
    ap.add_argument("--cue-try", action="append", default=[], metavar="VALUE",
                    help="with --cue-probe: also write this exact text to the cue parameter (repeat for several)")
    ap.add_argument("--cue-probe", metavar="TC", help="try several ways of writing one cue timecode and show where the unit lands for each, then exit")
    ap.add_argument("--cue-test", metavar="TC", help="cue one unit to this timecode (e.g. 10:00:00;04), print what happened, then exit")
    ap.add_argument("--unit", metavar="NAME", help="unit for --params/--enum/--timebase/--cue-check/--cue-test (default: first)")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args(argv)
    logging.basicConfig(level=logging.DEBUG if args.verbose else logging.WARNING)
    if args.init:
        if os.path.exists(args.config):
            sys.exit(f"{args.config} already exists; not overwriting.")
        _write_private(args.config, json.dumps(EXAMPLE_CONFIG, indent=2))
        print(f"Wrote {args.config} - edit it with your Ki Pro IP addresses.")
        return 0
    try:
        fleet = Fleet.from_config(args.config)
        if args.params is not None or args.enum:
            _describe(fleet.select([args.unit] if args.unit else None)[0], args)
            return 0
        if args.timebase:
            _show_timebase(fleet.select([args.unit] if args.unit else None)[0])
            return 0
        if args.clips:
            _show_clips(fleet.select([args.unit] if args.unit else None)[0])
            return 0
        if args.cue_probe:
            _cue_probe(fleet.select([args.unit] if args.unit else None)[0], args.cue_probe, args.cue_try, args.cue_cmd)
            return 0
        if args.cue_test:
            _cue_test(fleet.select([args.unit] if args.unit else None)[0], args.cue_test)
            return 0
        if args.cue_check:
            _show_cue(fleet.select([args.unit] if args.unit else None)[0])
            return 0
    except (ConfigError, FleetError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    if len(fleet.devices) > MAX_UNITS:
        print(f"error: at most {MAX_UNITS} units are supported", file=sys.stderr)
        return 2
    try:
        net = parse_network(json.loads(Path(args.config).read_text(encoding="utf-8")))
    except (ConfigError, ValueError, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    cli_token = args.token or os.environ.get("KIPRO_TOKEN")
    token = cli_token or net["token"] or None
    host = args.host if args.host is not None else ("0.0.0.0" if net["lan_access"] else "127.0.0.1")
    if host not in LOOPBACK and not token:
        if not args.allow_insecure:
            print("error: refusing to listen on a non-local address without a token; anyone who can reach "
                  "this port could control your Ki Pros.\nSet $KIPRO_TOKEN (preferred over --token, which "
                  "shows in the process list), put a token in the config's \"network\" block, or pass --allow-insecure.", file=sys.stderr)
            return 2
        print("WARNING: listening on a non-local address without a token.", file=sys.stderr)
    fleet.live = args.live                      # the bridge starts in DRY RUN unless --live is given
    bridge = Bridge(fleet, host, args.port, token=token, cors_origin=args.cors_origin,
                    static_dir=args.ui, allow_raw=args.allow_raw, config_path=args.config,
                    exit_when_ui_closes=not args.keep_running, exit_grace=args.exit_grace,
                    allowed_hosts=args.allowed_host, insecure=args.allow_insecure,
                    network=net, host_locked=args.host is not None, token_locked=bool(cli_token))
    try:
        bridge.start()
    except OSError as exc:
        print(f"error: cannot listen on {host}:{args.port}-{args.port + PORT_TRIES - 1}: {exc}\n"
              "(use --port to pick a different range)", file=sys.stderr)
        return 2
    shown = "127.0.0.1" if host in ("0.0.0.0", "", "::") else host
    url = f"http://{f'[{shown}]' if ':' in shown else shown}:{bridge.port}/"
    print(f"Bridge listening on {bridge.url}  ({len(fleet.devices)} units, token {'on' if token else 'off'}, "
          f"{'LIVE' if args.live else 'DRY RUN'}, raw access {'on' if args.allow_raw else 'off'})")
    if not bridge.static_dir.exists():
        print(f"WARNING: web UI not found at {bridge.static_dir}", file=sys.stderr)
    elif not args.no_browser:
        print(f"Opening {url}")
        print(f"Launched in {open_ui(url, app_mode=not args.no_app_mode, browser=args.browser)}")
    print("Ctrl-C or the Exit button stops the program" +
          ("; closing the web UI window does too." if bridge.exit_when_ui_closes else "."))
    try:
        while not bridge.exit_event.wait(0.5):      # short waits keep Ctrl-C responsive on Windows
            pass
        print(f"Exiting: {bridge.exit_reason}.")
    except KeyboardInterrupt:
        print("\nStopping...")
    finally:
        def _force_exit() -> None:                   # watchdog: a thread stuck on an unreachable unit can't keep us alive
            try:
                sys.stdout.flush()
                sys.stderr.flush()
            finally:
                os._exit(0)
        wd = threading.Timer(2.0, _force_exit)
        wd.daemon = True
        wd.start()
        try:
            bridge.stop()
        except KeyboardInterrupt:                    # a second Ctrl-C: leave without a traceback
            pass
    print("Ki Pro bridge closed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
