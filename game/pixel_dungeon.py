#!/usr/bin/env python3
"""Піксельне підземелля / Pixel Dungeon — 2D platformer with puzzles and hazards.

Run:      python pixel_dungeon.py      (macOS/Linux: python3 pixel_dungeon.py)
Needs:    Python 3 with tkinter (bundled with Python on Windows and macOS;
          on Linux:  sudo apt install python3-tk)

Controls / Керування:
    A D / ← →      move / рух          Space, W, ↑   jump / стрибок
    Ctrl           crouch / присідання  Shift         sprint / спринт
    E              enter/leave car     F             fire (PvP) / постріл
    R              back to checkpoint  Esc           pause / пауза
    F11            fullscreen
"""
import base64
import binascii
import copy
import json
import math
import os
import queue
import random
import socket
import struct
import subprocess
import sys
import threading
import time
import zlib


#!/usr/bin/env python3
"""Піксельне підземелля — 2D пригодницька гра для комп'ютера.

Запуск:   python pixel_dungeon.py      (на macOS/Linux:  python3 pixel_dungeon.py)
Потрібно: Python 3 з tkinter (у Windows і macOS він уже є).
          На Linux, якщо його немає:  sudo apt install python3-tk

Ти йдеш уперед підземеллям, що прокручується. Назустріч — головоломки й небезпеки:
ящики, натискні плити, ворота, ключі й двері, шипи, лава, слизь, вогняні турелі,
платформи, що кришаться. Дійди до фіолетового порталу.

Керування:
    ← → або A D         рух (працює й в українській розкладці: ф в)
    Пробіл, ↑ або W      стрибок (затисни довше — стрибнеш вище)
    R                    повернутися на останню контрольну точку
    Esc                  меню / вихід
"""
import base64
import binascii
import copy
import json
import math
import os
import random
import struct
import sys
import time
import zlib

# ----------------------------------------------------------------------------
#  Палітра і спрайти 12x12 ('.' — прозорий піксель)
# ----------------------------------------------------------------------------
PALETTE = {
    "o": "#0e0c18", "e": "#14121f",
    "w": "#5f5683", "x": "#2f2a47", "y": "#8077a8",            # камінь
    "m": "#4fae6a", "M": "#2f7a48", "n": "#8be0a0",            # мох
    "b": "#d98e3d", "B": "#9c5a1c", "h": "#f4bd6e",            # дерево / ящик
    "d": "#8a5a2b", "D": "#5a3718",                            # двері, чоботи
    "l": "#6fd36f", "L": "#3b9a4c", "j": "#c8ffc8",            # слиз
    "i": "#c9cfe6", "I": "#7b819f",                            # метал
    "a": "#ff7a2f", "A": "#ffb347", "c": "#d9381e", "z": "#8a1f1a",   # лава
    "g": "#ffd166", "G": "#c9951f", "q": "#fff1b0",            # золото
    "r": "#e5484d", "R": "#a02a30",                            # червоний
    "u": "#4a86c8", "U": "#2b5a91",                            # синій
    "s": "#f2c7a0",                                            # шкіра
    "f": "#ff9f1c", "F": "#ff4d2e",                            # вогонь
    "v": "#b388ff", "V": "#7e57c2", "Q": "#efe6ff",            # портал
    "H": "#e8ecf5", "k": "#aeb5cc", "N": "#8fd3ff", "P": "#4f6f9a", "t": "#26262f",   # авто
}

WALL = ["yyyxyyyyyxyy", "wwwxwwwwwxww", "xxxxxxxxxxxx", "xyyyyyxyyyyy",
        "xwwwwwxwwwww", "xxxxxxxxxxxx", "yyyxyyyyyxyy", "wwwxwwwwwxww",
        "xxxxxxxxxxxx", "xyyyyyxyyyyy", "xwwwwwxwwwww", "xxxxxxxxxxxx"]
WALLTOP = ["nmmnmmmnmmnm", "mmMmmMmmmMmm", "MxMMxMMMxMMx"] + WALL[3:]
CRUMBLE = ["hhhhhhhhhhhh", "bbbbxbbbbbbb", "bbbxbbbbbxbb", "BBBBxBBBBxBB",
           "bbbbbxbbbbxb", "bbbbbbxbbbbb", "BBBBBBBxBBBB", "bbbxbbbbxbbb",
           "bbxbbbbbbbbb", "BBBBBBxBBBBB", "bbbbbbbbbbbb", "BBBBBBBBBBBB"]
SPIKES = ["............", "............", "............", ".i...i...i..",
          ".i...i...i..", "iiI.iiI.iiI.", "iiI.iiI.iiI.", "iiiIiiiIiiiI",
          "wwwwwwwwwwww", "xxxxxxxxxxxx", "xxxxxxxxxxxx", "xxxxxxxxxxxx"]
LAVA0 = ["...A....A...", "AAAaAAAAaAAA", "aaaaaaaaaaaa", "acaaacaaacaa",
         "cccccccccccc", "ccAccccAcccc", "cccccccccccc", "ccccczcccccc",
         "cccccccccccz", "cczccccccccc", "cccccccccccc", "zcccczcccccc"]
LAVA1 = ["A....A....A.", "aAAAAaAAAAaA", "aaaaaaaaaaaa", "aaacaaacaaac",
         "cccccccccccc", "cccAccccAccc", "cccccccccccc", "cccccccczccc",
         "zcccccccccc.", "cccccczccccc", "cccccccccccc", "ccczccccczcc"]
COIN0 = ["............", "....gggg....", "...gqqggG...", "..gqggggGG..",
         "..gqgGGgGG..", "..gqgGGgGG..", "..gqgGGgGG..", "..gggggGGG..",
         "...gggGGG...", "....GGGG....", "............", "............"]
COIN1 = ["............", ".....gG.....", ".....gG.....", ".....gG.....",
         ".....gG.....", ".....gG.....", ".....gG.....", ".....gG.....",
         ".....gG.....", ".....gG.....", "............", "............"]
KEY = ["............", "...ggg......", "..g...g.....", "..g...g.....",
       "...ggg......", "....g.......", "....g.......", "....gggg....",
       "....g.......", "....gg......", "............", "............"]
DOOR = ["DDDDDDDDDDDD", "DdddDdddDddD", "DdddDdddDddD", "DdddDdddDddD",
        "DddddggddddD", "DdddgGGgdddD", "DdddgGGgdddD", "DddddggddddD",
        "DdddDdddDddD", "DdddDdddDddD", "DdddDdddDddD", "DDDDDDDDDDDD"]
PLATE0 = ["............"] * 9 + ["..rrrrrrrr..", ".RRRRRRRRRR.", "xxxxxxxxxxxx"]
PLATE1 = ["............"] * 10 + ["..rrrrrrrr..", "xxxxxxxxxxxx"]
GATE = ["rrrrrrrrrrrr"] + [".iI..iI..iI."] * 4 + ["iiiiiiiiiiii"] + \
       [".iI..iI..iI."] * 5 + ["rrrrrrrrrrrr"]
GATEOPEN = ["rrrrrrrrrrrr", "R..........R"] + ["............"] * 10
BOX = ["oooooooooooo", "ohhhhhhhhhBo", "ohBbbbbbbBBo", "ohbBbbbbBbBo",
       "ohbbBbbBbbBo", "ohbbbBBbbbBo", "ohbbbBBbbbBo", "ohbbBbbBbbBo",
       "ohbBbbbbBbBo", "ohBbbbbbbBBo", "oBBBBBBBBBBo", "oooooooooooo"]
SLIME0 = ["............"] * 5 + ["...llllll...", "..ljjlllll..", ".lllllllllL.",
          ".llelllllelL", ".llelllllelL", ".lLLLLLLLLL.", "..LLLLLLLL.."]
SLIME1 = ["............"] * 6 + ["..llllllll..", ".ljjllllllL.", ".llelllllelL",
          ".llelllllelL", "lLLLLLLLLLLL", "LLLLLLLLLLLL"]
TURRET = ["yyyyyyyyyyyy", "ywwwwwwwwwwy", "ywwwwwwwwwwy", "eeeewwwwwwwy",
          "eFFewwwwwwwy", "eFFewwwwwwwy", "eeeewwwwwwwy", "ywwwwwwwwwwy",
          "ywwwwwwwwwwy", "ywwwwwwwwwwy", "xwwwwwwwwwwx", "xxxxxxxxxxxx"]
FIRE = ["............"] * 3 + ["...fFFf.....", "..qffFFf....", ".qqffFFFf...",
        ".qqffFFFf...", "..qffFFf....", "...fFFf....."] + ["............"] * 3
FLAG0 = ["..D.........", "..DrrrR.....", "..DrrrrrR...", "..DrrrrR....",
         "..DrrR......"] + ["..D........."] * 6 + ["..DDDDDD...."]
FLAG1 = [r.replace("r", "l").replace("R", "L") for r in FLAG0]
EXIT0 = ["...VVVVVV...", "..VvvvvvvV..", ".VvvQQQQvvV.", ".VvQQvvQQvV.",
         ".VvQvvvvQvV.", ".VvQvQQvQvV.", ".VvQvQQvQvV.", ".VvQvvvvQvV.",
         ".VvQQvvQQvV.", ".VvvQQQQvvV.", ".VvvvvvvvvV.", "VVVVVVVVVVVV"]
EXIT1 = ["...VVVVVV...", "..VvvvvvvV..", ".VvQQvvQQvV.", ".VvQvvvvQvV.",
         ".VvvvQQvvvV.", ".VvQQvvQQvV.", ".VvQQvvQQvV.", ".VvvvQQvvvV.",
         ".VvQvvvvQvV.", ".VvQQvvQQvV.", ".VvvvvvvvvV.", "VVVVVVVVVVVV"]
SIGN = ["............"] * 4 + ["..DDDDDDDD..", ".DddddddddD.", ".DdxxxxxxdD.",
        ".DddddddddD.", ".DdxxxxdddD.", "..DDDDDDDD..", "....DDDD....", "....DDDD...."]
TORCH0 = ["............", "............", ".....f......", "....fFf.....",
          "...fFqFf....", "...fFqFf....", "....fFf.....", ".....D......",
          ".....D......", ".....D......", ".....D......", "....DDD....."]
TORCH1 = ["............", ".....f......", "....fFf.....", "....fFqf....",
          "...fFqFf....", "...fFqFf....", "....fFf.....", ".....D......",
          ".....D......", ".....D......", ".....D......", "....DDD....."]
HEAD = ["...RRRRR....", "..RrrrrrR...", "..rrrrrrrr.."]
FACE = ["...sssssss..", "...ssssesss.", "...sssssss.."]
BODY = ["..uuuuuuuu..", "..suuuuuuus.", "..uuuuuuuu.."]
LEGS = {
    "idle": ["...DD..DD...", "...DD..DD...", "..DDD..DDD.."],
    "run1": ["..DD....DD..", ".DD......DD.", ".DD......DD."],
    "run2": ["....DDDD....", "....DDDD....", "...DDDDDD..."],
    "jump": ["...DD..DD...", "..DD....DD..", "..DD....DD.."],
}
PLAYER = {k: HEAD + FACE + BODY + v for k, v in LEGS.items()}

PAD0 = ["............"] * 7 + ["..uuuuuuuu..", ".uUUUUUUUUu.", "....iIIi....", "....IiiI....", "..xxxxxxxx.."]
PAD1 = ["............"] * 3 + ["..uuuuuuuu..", ".uUUUUUUUUu.", "....iIIi....", "....IiiI....",
        "....iIIi....", "....IiiI....", "....iIIi....", "....IiiI....", "..xxxxxxxx.."]
SLAB = ["yyyyyyyyyyyy", "wwwwwwwwwwww", "xxxxxxxxxxxx", "xyyyyyxyyyyy", "xwwwwwxwwwww",
        "xxxxxxxxxxxx"] + ["............"] * 6
CROUCH = ["............"] * 4 + ["...RRRRR....", "..RrrrrrR...", "..rrrrrrrr..", "...ssssesss.",
          "...sssssss..", "..suuuuuuus.", "..uuuuuuuu..", "..DDD..DDD.."]


def car_grid():
    g = [["."] * 36 for _ in range(12)]

    def fill(c0, r0, c1, r1, ch):
        for r in range(r0, r1 + 1):
            for c in range(c0, c1 + 1):
                g[r][c] = ch
    fill(1, 6, 34, 9, "H")                      # кузов
    fill(1, 9, 34, 9, "k")
    fill(0, 7, 0, 9, "I"); fill(35, 7, 35, 9, "I")   # бампери
    for r, (a, b) in zip((2, 3, 4, 5), ((10, 25), (9, 26), (8, 27), (7, 28))):
        fill(a, r, b, r, "H")                   # дах і кабіна
    fill(11, 3, 16, 4, "N"); fill(19, 3, 24, 4, "N")
    fill(10, 5, 16, 5, "N"); fill(19, 5, 26, 5, "N")
    fill(17, 3, 18, 5, "H")                     # стійка
    fill(11, 4, 16, 4, "P"); fill(19, 4, 24, 4, "P")
    fill(33, 6, 34, 7, "g"); fill(1, 6, 2, 7, "r")   # фара і задній ліхтар
    fill(3, 8, 32, 8, "k")
    for cx in (7, 28):                          # колеса
        fill(cx - 3, 8, cx + 3, 11, "o")
        fill(cx - 2, 8, cx + 2, 11, "t")
        fill(cx - 1, 9, cx + 1, 10, "I")
    return ["".join(r) for r in g]


CAR = car_grid()


def recolor(grid, a, b):
    t = str.maketrans(a, b)
    return [r.translate(t) for r in grid]


def flip(grid):
    return [r[::-1] for r in grid]


def hex_rgb(h):
    return tuple(int(h[i:i + 2], 16) for i in (1, 3, 5))


def make_png(grid, pal=None):
    pal = dict(PALETTE, **pal) if pal else PALETTE
    h, w = len(grid), len(grid[0])
    raw = bytearray()
    for row in grid:
        raw.append(0)
        for ch in row:
            if ch == ".":
                raw += b"\x00\x00\x00\x00"
            else:
                raw += bytes(hex_rgb(pal[ch])) + b"\xff"

    def chunk(tag, data):
        body = tag + data
        return struct.pack(">I", len(data)) + body + struct.pack(">I", binascii.crc32(body) & 0xffffffff)

    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 6, 0, 0, 0)) +
            chunk(b"IDAT", zlib.compress(bytes(raw), 9)) + chunk(b"IEND", b""))


def _belt(dirn, s):
    rows = ["iiiiiiiiiiii", "IIIIIIIIIIII"]
    for r in range(5):
        k = 2 - abs(r - 2)                      # форма шеврона
        row = ["x"] * 12
        for c in range(12):
            if (c - s - k * (1 if dirn > 0 else -1)) % 4 == 0:
                row[c] = "A"
        rows.append("".join(row))
    rows += ["IIIIIIIIIIII", "wwwwwwwwwwww", "xxxxxxxxxxxx", "xxxxxxxxxxxx", "xxxxxxxxxxxx"]
    return rows[:12]


ICE = ["QQQQQQQQQQQQ", "NNQNNNNNNNQN", "NQNNNNNQNNNN", "NNNNNQNNNNNN", "NNNQNNNNNQNN",
       "NNNNNNNQNNNN", "NNQNNNNNNNNN", "NNNNNNNNQNNN", "NNNNQNNNNNNN", "PPPPPPPPPPPP",
       "xxxxxxxxxxxx", "xxxxxxxxxxxx"]
PSPIKE_W = ["............"] * 5 + [".r...r...r..", "rrR.rrR.rrR.", "rrrRrrrRrrrR", "wwwwwwwwwwww",
                                  "xxxxxxxxxxxx", "xxxxxxxxxxxx", "xxxxxxxxxxxx"]
PSPIKE_ON = recolor(SPIKES, "iI", "rR")
PSPIKE_OFF = ["............"] * 8 + [".R...R...R..", "wwwwwwwwwwww", "xxxxxxxxxxxx", "xxxxxxxxxxxx"]


def all_grids():
    g = {
        "wall": WALL, "walltop": WALLTOP, "crumble": CRUMBLE, "spikes": SPIKES,
        "lava0": LAVA0, "lava1": LAVA1, "coin0": COIN0, "coin1": COIN1, "key": KEY,
        "door": DOOR, "plateA0": PLATE0, "plateA1": PLATE1,
        "plateB0": recolor(PLATE0, "rR", "uU"), "plateB1": recolor(PLATE1, "rR", "uU"),
        "gateA": GATE, "gateAo": GATEOPEN,
        "gateB": recolor(GATE, "r", "u"), "gateBo": recolor(GATEOPEN, "rR", "uU"),
        "box": BOX, "slime0": SLIME0, "slime1": SLIME1,
        "turretL": TURRET, "turretR": flip(TURRET), "fireL": FIRE, "fireR": flip(FIRE),
        "flag0": FLAG0, "flag1": FLAG1, "exit0": EXIT0, "exit1": EXIT1,
        "sign": SIGN, "torch0": TORCH0, "torch1": TORCH1,
    }
    g.update({"ice": ICE, "convR0": _belt(1, 0), "convR1": _belt(1, 2), "convL0": _belt(-1, 0), "convL1": _belt(-1, 2),
              "pspike0": PSPIKE_OFF, "pspikeW": PSPIKE_W, "pspike1": PSPIKE_ON})
    g.update({"pad0": PAD0, "pad1": PAD1, "slab": SLAB, "car": CAR, "carL": flip(CAR)})
    PLAYER["crouch"] = CROUCH
    for k, v in PLAYER.items():
        g["p_" + k + "_R"] = v
        g["p_" + k + "_L"] = flip(v)
        v2 = recolor(v, "rRuU", "uUlL")          # скін другого гравця: синя шапка, зелена туніка
        g["q_" + k + "_R"] = v2
        g["q_" + k + "_L"] = flip(v2)
    return g


def _img(tk, master, grid, z, pal=None):
    im = tk.PhotoImage(master=master, data=base64.b64encode(make_png(grid, pal)))
    return im.zoom(z, z) if z > 1 else im


def build_sprites(tk, master, z):
    return {name: _img(tk, master, grid, z) for name, grid in all_grids().items()}


def build_theme(tk, master, z, pal):
    """Стіни й хиткі плити в кольорах теми світу."""
    g = all_grids()
    return {n: _img(tk, master, g[n], z, pal) for n in ("wall", "walltop", "crumble")}


class LazySkin(dict):
    """Кадри скіна малюються при першому зверненні (меню скінів не підвисає)."""

    def __init__(self, tk, master, z, spec, pal, flat):
        dict.__init__(self)
        self.tk, self.master, self.z, self.spec, self.pal, self.flat = tk, master, z, spec, pal, flat
        self.px = {}

    def __bool__(self):
        return True

    def __missing__(self, name):
        pose = name.split("_")[1]
        if pose not in self.px:
            self.px[pose] = skin_pixels(self.spec, self.pal, pose)
        png = skin_png(self.px[pose], self.z, name.endswith("L"), (42, 39, 64) if self.flat else None)
        im = self.tk.PhotoImage(master=self.master, data=base64.b64encode(png))
        self[name] = im
        return im


def build_skin(tk, master, z, skin_pal, spec=None, flat=False):
    """Кадри гравця (ключі як p_idle_R); деталізований малюнок 24x24 стискається до 12 клітинок."""
    return LazySkin(tk, master, z, spec or DEFAULT_SPEC, skin_pal, flat)



# ----------------------------------------------------------------------------
#  Деталізовані скіни: персонаж малюється в сітці 24x24 і стискається до 12 "великих" клітинок
#  (розмір на екрані той самий, тож швидкість гри не змінюється — усе готується один раз).
# ----------------------------------------------------------------------------
HW = 24


def _mix(c, t, k):
    return tuple(int(c[i] + (t[i] - c[i]) * k) for i in range(3))


def _light(c):
    return _mix(c, (255, 255, 255), 0.25)


def _dark(c, k=0.28):
    return _mix(c, (0, 0, 0), k)


def _blank():
    return [["."] * HW for _ in range(HW)]


def _p(g, x, y, c):
    if 0 <= x < HW and 0 <= y < HW:
        g[y][x] = c


def _r(g, x0, y0, x1, y1, c):
    for y in range(y0, y1 + 1):
        for x in range(x0, x1 + 1):
            _p(g, x, y, c)


def _pts(g, c, pts):
    for x, y in pts:
        _p(g, x, y, c)


def _span(g, y, x0, x1, c):
    for x in range(x0, x1 + 1):
        _p(g, x, y, c)


FUR_SPECIES = ("cat", "fox", "wolf", "bunny", "tiger", "panda", "husky", "raccoon", "deer", "dragon", "lion", "panther")


def _legs(g, pose, ly, main, foot, furry):
    n = HW - ly
    feet = 2 if furry else 3
    def leg(x0, x1, r, dx=0):
        return x0 + dx, x1 + dx
    for side in (0, 1):
        for r in range(n):
            if pose == "idle":
                x0, x1 = (8, 10) if side == 0 else (13, 15)
            elif pose == "run1":
                s = 1 + r * 2 // n
                x0, x1 = (8 - s, 10 - s + 0) if side == 0 else (13 + s, 15 + s)
            elif pose == "run2":
                if side == 0:
                    x0, x1 = 9, 11
                else:
                    if r >= n - 2:
                        continue
                    x0, x1 = 12 + (1 if r >= n - 4 else 0), 14 + (1 if r >= n - 4 else 0)
            elif pose == "jump":
                if side == 0:
                    if r >= n - 1:
                        continue
                    x0, x1 = (8, 10) if r < n // 2 else (6, 8)
                else:
                    if r >= n - 1:
                        continue
                    x0, x1 = (13, 15) if r < n // 2 else (15, 17)
            else:  # crouch
                x0, x1 = (7, 10) if side == 0 else (13, 16)
            isfoot = r >= n - feet
            c = foot if isfoot else main
            if isfoot and pose != "idle" or isfoot:
                pass
            for x in range(x0, x1 + 1):
                _p(g, x, ly + r, c)
            if isfoot and r >= n - 2 and pose != "jump":
                _p(g, x1 + 1, ly + r, foot)
            if isfoot and pose == "jump" and r >= n - 2:
                _p(g, x1 + 1, ly + r, foot)


def _tail(g, kind, b0, bh, pose):
    y = b0 + bh
    if kind == "cat":
        _pts(g, "h", [(6, y), (5, y), (4, y), (4, y - 1), (3, y - 2), (3, y - 3), (3, y - 4), (4, y - 5), (4, y - 6)])
        _pts(g, "h", [(5, y - 1), (4, y + 1), (4, y - 2), (4, y - 3), (4, y - 4)])
        _pts(g, "H", [(4, y - 5), (4, y - 6), (3, y - 4)])
    elif kind == "fox":
        _r(g, 2, y - 3, 6, y + 1, "h")
        _r(g, 1, y - 2, 4, y, "h")
        _pts(g, "h", [(0, y - 1), (1, y + 1), (2, y + 2), (3, y + 2), (4, y + 2)])
        _pts(g, "s", [(0, y - 1), (1, y - 1), (1, y), (1, y - 2), (0, y), (1, y + 1)])
        _pts(g, "H", [(5, y - 3), (6, y - 3), (6, y - 2)])
    elif kind == "wolf":
        _r(g, 3, y - 2, 6, y + 2, "h")
        _pts(g, "h", [(2, y), (2, y + 1), (2, y + 2), (3, y + 3), (4, y + 3)])
        _pts(g, "H", [(3, y - 2), (4, y - 2), (3, y - 1), (2, y + 1), (2, y + 2), (3, y + 3)])
        _pts(g, "s", [(4, y + 1), (5, y + 1)])
    elif kind == "bunny":
        _r(g, 4, y - 1, 6, y + 1, "s")
        _pts(g, "s", [(3, y), (7, y)])
    elif kind == "tiger":
        _pts(g, "h", [(6, y), (5, y), (4, y), (3, y), (3, y - 1), (2, y - 2), (2, y - 3), (2, y - 4), (3, y - 5)])
        _pts(g, "h", [(4, y - 1), (4, y + 1), (5, y + 1), (3, y - 2), (3, y - 3), (3, y - 4)])
        _pts(g, "H", [(5, y), (3, y), (2, y - 2), (3, y - 3), (2, y - 4), (3, y - 5)])
    elif kind == "panda":
        _r(g, 3, y - 1, 6, y + 1, "s")
        _pts(g, "s", [(2, y), (3, y - 2), (4, y - 2)])
    elif kind == "husky":
        _pts(g, "h", [(6, y - 1), (5, y - 2), (4, y - 3), (4, y - 4), (5, y - 5), (6, y - 5)])
        _pts(g, "h", [(5, y - 1), (5, y - 3), (5, y - 4), (6, y - 4), (6, y), (5, y)])
        _pts(g, "s", [(5, y - 5), (6, y - 5), (6, y - 4)])
    elif kind == "raccoon":
        _r(g, 2, y - 2, 6, y + 1, "h")
        _pts(g, "h", [(1, y - 1), (1, y), (2, y + 2), (3, y + 2), (4, y + 2)])
        _pts(g, "D", [(3, y - 2), (3, y - 1), (3, y), (3, y + 1), (5, y - 2), (5, y - 1), (5, y), (5, y + 1), (1, y - 1), (1, y)])
    elif kind == "deer":
        _r(g, 5, y, 6, y + 1, "s")
        _p(g, 4, y, "s")
    elif kind == "dragon":
        _pts(g, "h", [(6, y), (5, y), (4, y + 1), (3, y + 1), (2, y + 2), (1, y + 2), (0, y + 3), (6, y - 1), (5, y - 1), (4, y)])
        _pts(g, "H", [(0, y + 3), (1, y + 2), (2, y + 2), (4, y - 1), (5, y - 2), (3, y)])
        _pts(g, "g", [(5, y - 2), (3, y - 1), (1, y + 1)])
    elif kind == "lion":
        _pts(g, "h", [(6, y + 1), (5, y + 1), (4, y + 1), (4, y), (3, y - 1), (3, y - 2), (3, y - 3)])
        _r(g, 2, y - 6, 4, y - 4, "H")
    elif kind == "panther":
        _pts(g, "h", [(6, y), (5, y), (4, y), (3, y - 1), (3, y - 2), (3, y - 3), (4, y - 4), (5, y - 4), (5, y - 5)])
        _pts(g, "h", [(4, y + 1), (4, y - 1), (4, y - 2), (4, y - 3)])


def _ears(g, kind, hy):
    if kind == "cat":
        for dx in (0, 6):
            _pts(g, "h", [(7 + dx, hy - 2), (7 + dx, hy - 1), (8 + dx, hy - 1), (6 + dx, hy), (7 + dx, hy), (8 + dx, hy), (9 + dx, hy)])
            _pts(g, "b", [(7 + dx, hy)])
    elif kind in ("fox", "panther"):
        for dx in (0, 6):
            _pts(g, "h", [(7 + dx, hy - 3), (7 + dx, hy - 2), (8 + dx, hy - 2), (7 + dx, hy - 1), (8 + dx, hy - 1), (6 + dx, hy), (7 + dx, hy), (8 + dx, hy), (9 + dx, hy)])
            _pts(g, "D" if kind == "fox" else "b", [(7 + dx, hy - 3), (7 + dx, hy - 2)] if kind == "fox" else [(7 + dx, hy - 1)])
    elif kind in ("wolf", "husky"):
        for dx in (0, 6):
            _pts(g, "h", [(7 + dx, hy - 3), (8 + dx, hy - 2), (7 + dx, hy - 2), (6 + dx, hy - 1), (7 + dx, hy - 1), (8 + dx, hy - 1),
                          (6 + dx, hy), (7 + dx, hy), (8 + dx, hy), (9 + dx, hy)])
            _pts(g, "H", [(7 + dx, hy - 3), (7 + dx, hy - 2)])
            _p(g, 8 + dx, hy - 1, "s")
    elif kind == "bunny":
        for dx in (0, 5):
            _r(g, 7 + dx, hy - 5, 8 + dx, hy, "h")
            _r(g, 8 + dx, hy - 4, 8 + dx, hy - 1, "b")
            _pts(g, "h", [(6 + dx, hy - 4), (7 + dx, hy - 6)])
    elif kind in ("panda", "raccoon"):
        for dx in (0, 7):
            _r(g, 6 + dx, hy - 2, 8 + dx, hy, "D" if kind == "panda" else "h")
            _p(g, 6 + dx, hy - 2, ".")
            _p(g, 7 + dx, hy - 1, "s" if kind == "raccoon" else "D")
    elif kind == "tiger" or kind == "lion":
        for dx in (0, 7):
            _r(g, 6 + dx, hy - 1, 8 + dx, hy, "h")
            _p(g, 7 + dx, hy - 1, "b")
    elif kind == "deer":
        for dx in (0, 7):
            _pts(g, "h", [(5 + dx, hy - 1), (6 + dx, hy - 1), (6 + dx, hy), (7 + dx, hy), (4 + dx, hy - 2)])
        for dx, d in ((7, 1), (12, 1)):
            _r(g, dx, hy - 5, dx, hy - 1, "D")
            _pts(g, "D", [(dx - 1, hy - 4), (dx - 1, hy - 5), (dx + 1, hy - 6), (dx + 1, hy - 4), (dx + 1, hy - 5)])
    elif kind == "dragon":
        for dx in (0, 6):
            _pts(g, "w", [(7 + dx, hy - 3), (7 + dx, hy - 2), (8 + dx, hy - 2), (8 + dx, hy - 1), (7 + dx, hy - 1), (6 + dx, hy)])
            _pts(g, "W", [(7 + dx, hy - 3), (6 + dx, hy - 1)])


def _head_furry(g, spec, hy, pose):
    kind = spec["fur"]
    _ears(g, kind, hy)
    # голова
    for r in range(11):
        if r == 0 or r == 10:
            x0, x1 = 6, 15
        elif r == 1 or r == 9:
            x0, x1 = 5, 16
        else:
            x0, x1 = 4, 16
        _span(g, hy + r, x0, x1, "h")
    if kind == "lion":
        for r in range(-1, 12):
            _span(g, hy + r, 3 if 0 < r < 10 else 5, 6, "H")
        _r(g, 4, hy + 8, 17, hy + 11, "H")
        _r(g, 5, hy - 1, 15, hy, "H")
        _r(g, 5, hy + 1, 7, hy + 9, "H")
        _pts(g, "H", [(3, hy + 4), (3, hy + 5), (3, hy + 6), (2, hy + 5), (17, hy + 8), (17, hy + 9)])
    # додаткові відмітини
    if kind == "tiger":
        _pts(g, "H", [(9, hy + 1), (9, hy + 2), (11, hy + 1), (11, hy + 2), (13, hy + 1), (7, hy + 1), (6, hy + 5), (7, hy + 5), (7, hy + 7), (8, hy + 8), (5, hy + 6)])
        _span(g, hy + 8, 11, 12, "s")
    elif kind == "panda":
        _r(g, 10, hy + 3, 12, hy + 5, "D")
        _r(g, 13, hy + 3, 15, hy + 5, "D")
        _r(g, 4, hy + 6, 9, hy + 10, "s")
    elif kind == "husky":
        _r(g, 4, hy, 16, hy + 2, "H")
        _r(g, 4, hy + 3, 6, hy + 6, "H")
        _r(g, 10, hy + 6, 16, hy + 10, "s")
        _r(g, 8, hy + 3, 9, hy + 5, "s")
        _p(g, 15, hy + 3, "s")
    elif kind == "raccoon":
        _r(g, 10, hy + 3, 16, hy + 5, "D")
        _r(g, 11, hy + 7, 16, hy + 10, "s")
        _pts(g, "D", [(6, hy), (7, hy), (8, hy), (5, hy + 1), (6, hy + 1)])
    elif kind == "deer":
        _pts(g, "s", [(7, hy + 2), (9, hy + 1), (6, hy + 5)])
        _r(g, 11, hy + 8, 16, hy + 10, "s")
    elif kind == "dragon":
        _pts(g, "H", [(10, hy), (12, hy), (14, hy), (7, hy + 1), (9, hy + 1)])
    elif kind == "panther":
        _pts(g, "H", [(8, hy + 2), (10, hy + 1)])
    elif kind == "cat":
        _pts(g, "H", [(8, hy + 1), (10, hy + 1), (12, hy + 1)])
        _r(g, 11, hy + 8, 16, hy + 10, "s")
    elif kind == "fox":
        _r(g, 4, hy + 6, 7, hy + 10, "s")
        _r(g, 11, hy + 8, 16, hy + 10, "s")
        _pts(g, "s", [(8, hy + 9), (9, hy + 9), (10, hy + 9), (7, hy + 7)])
    elif kind == "wolf":
        _r(g, 11, hy + 7, 16, hy + 10, "s")
        _pts(g, "H", [(8, hy + 1), (9, hy + 1), (7, hy + 2)])
        _r(g, 4, hy + 6, 6, hy + 9, "s")
    elif kind == "bunny":
        _r(g, 11, hy + 7, 16, hy + 10, "s")
        _r(g, 4, hy + 6, 7, hy + 10, "s")
    # морда
    if kind not in ("fox", "wolf", "bunny", "husky", "raccoon", "deer", "cat"):
        _r(g, 12, hy + 6, 17, hy + 10, "s")
    else:
        _r(g, 13, hy + 6, 17, hy + 9, "s")
    _p(g, 17, hy + 6, "n")
    _p(g, 16, hy + 6, "n")
    _pts(g, "m", [(14, hy + 9), (15, hy + 9), (16, hy + 9)])
    _p(g, 13, hy + 7, "s")
    # очі
    if kind == "panda":
        _r(g, 10, hy + 2, 12, hy + 6, "D")
        _r(g, 13, hy + 2, 16, hy + 6, "D")
    for ex0 in (11, 14):
        _r(g, ex0, hy + 3, ex0, hy + 5, "e")
        _r(g, ex0 + 1, hy + 3, ex0 + 1, hy + 5, "p")
        _p(g, ex0 + 1, hy + 3, "q")
    _pts(g, "H", [(11, hy + 2), (12, hy + 2), (14, hy + 2), (15, hy + 2)]) if kind in ("wolf", "dragon", "tiger") else None
    if kind == "dragon":
        _pts(g, "g", [(12, hy + 4), (15, hy + 4)])
        _pts(g, "n", [(17, hy + 7)])
    if kind == "bunny":
        _pts(g, "m", [(16, hy + 8)])
    if spec.get("blush", True):
        _p(g, 12, hy + 7, "b")
    # хутряні "бакенбарди"
    _pts(g, "h", [(3, hy + 7), (3, hy + 8)]) if kind in ("cat", "tiger", "lion", "husky", "wolf") else None


def _head_human(g, spec, hy):
    face = spec.get("face", "normal")
    hat = spec.get("hat", "cap")
    # базова голова
    for r in range(11):
        if r == 0 or r == 10:
            x0, x1 = 6, 15
        else:
            x0, x1 = 5, 16
        _span(g, hy + r, x0, x1, "s")
    _span(g, hy + 10, 7, 14, "s")
    if face == "robot":
        _r(g, 5, hy + 1, 16, hy + 10, "w")
        _r(g, 5, hy, 16, hy, "W")
        _r(g, 8, hy + 3, 16, hy + 8, "z")
        _r(g, 11, hy + 4, 12, hy + 5, "a")
        _r(g, 14, hy + 4, 15, hy + 5, "a")
        _span(g, hy + 7, 11, 15, "A")
        _pts(g, "W", [(9, hy + 7), (10, hy + 7)])
        _pts(g, "w", [(10, hy - 1), (10, hy - 2)])
        _p(g, 10, hy - 3, "a")
        _p(g, 11, hy - 3, "a")
        _pts(g, "W", [(5, hy + 4), (4, hy + 4), (4, hy + 5), (5, hy + 5)])
        return
    if face == "skull":
        _r(g, 5, hy + 1, 16, hy + 8, "s")
        _span(g, hy, 6, 15, "s")
        _span(g, hy + 9, 7, 15, "s")
        _r(g, 11, hy + 4, 12, hy + 6, "z")
        _r(g, 14, hy + 4, 15, hy + 6, "z")
        _pts(g, "a", [(12, hy + 5), (15, hy + 5)])
        _p(g, 13, hy + 7, "z")
        _p(g, 14, hy + 7, "z")
        for x in range(8, 16):
            _p(g, x, hy + 9, "z" if x % 2 else "s")
        _pts(g, "S", [(7, hy + 3), (6, hy + 5), (8, hy + 8)])
        return
    if face == "pumpkin":
        for r in range(11):
            _span(g, hy + r, 4 if 0 < r < 10 else 6, 17 if 0 < r < 10 else 15, "h")
        _r(g, 10, hy - 1, 11, hy, "D")
        _p(g, 12, hy - 2, "D")
        _pts(g, "H", [(8, hy + 1), (8, hy + 3), (8, hy + 5), (8, hy + 7), (13, hy + 1), (13, hy + 3)])
        _pts(g, "g", [(10, hy + 4), (11, hy + 3), (11, hy + 4), (14, hy + 4), (15, hy + 3), (15, hy + 4)])
        for i, x in enumerate(range(9, 16)):
            _p(g, x, hy + 8 + (i % 2), "g")
        return
    if face == "astro":
        _r(g, 4, hy, 17, hy + 10, "w")
        _r(g, 6, hy - 1, 15, hy - 1, "w")
        _r(g, 7, hy + 10, 14, hy + 11, "w")
        _r(g, 8, hy + 2, 16, hy + 9, "z")
        _r(g, 9, hy + 3, 15, hy + 8, "s")
        _pts(g, "A", [(8, hy + 2), (16, hy + 2), (8, hy + 9), (16, hy + 9)])
        _r(g, 13, hy + 5, 13, hy + 6, "e")
        _r(g, 14, hy + 5, 14, hy + 6, "p")
        _pts(g, "e", [(10, hy + 3), (11, hy + 3), (10, hy + 4)])
        _pts(g, "m", [(14, hy + 8), (15, hy + 8)])
        _pts(g, "W", [(4, hy + 3), (4, hy + 4), (4, hy + 5)])
        _pts(g, "a", [(5, hy + 4), (5, hy + 5), (5, hy + 6)])
        return
    # звичайне обличчя
    _r(g, 13, hy + 5, 13, hy + 6, "e")
    _r(g, 14, hy + 5, 14, hy + 6, "p")
    _p(g, 14, hy + 5, "p")
    _pts(g, "H", [(13, hy + 4), (14, hy + 4), (15, hy + 4)])
    _p(g, 17, hy + 7, "s")
    _pts(g, "m", [(14, hy + 9), (15, hy + 9)])
    _p(g, 15, hy + 8, "b")
    _p(g, 12, hy + 8, "b")
    _pts(g, "S", [(9, hy + 6), (9, hy + 7)])
    # головні убори
    if hat == "cap":
        _r(g, 5, hy + 1, 16, hy + 3, "h")
        _span(g, hy, 6, 15, "h")
        _span(g, hy + 3, 5, 16, "H")
        _span(g, hy + 4, 12, 18, "H")
        _r(g, 5, hy + 4, 7, hy + 6, "H")
        _p(g, 10, hy - 1, "H")
        _pts(g, "a", [(9, hy + 1), (10, hy + 1), (9, hy + 2)])
    elif hat == "hood":
        _r(g, 4, hy - 1, 16, hy + 2, "h")
        _r(g, 4, hy + 3, 9, hy + 10, "h")
        _span(g, hy - 1, 4, 5, ".")
        _r(g, 10, hy + 3, 16, hy + 4, "H")
        _r(g, 10, hy + 3, 10, hy + 10, "H")
        _r(g, 10, hy + 9, 16, hy + 10, "h")
        _pts(g, "H", [(9, hy + 5), (9, hy + 7), (8, hy + 9)])
        _span(g, hy + 3, 11, 16, "H")
        _span(g, hy + 4, 11, 16, "s")
        _span(g, hy + 3, 11, 16, "H")
    elif hat in ("helmet", "kabuto", "viking"):
        _r(g, 5, hy, 16, hy + 3, "h")
        _span(g, hy - 1, 7, 14, "h")
        _span(g, hy + 3, 5, 16, "H")
        _r(g, 5, hy + 4, 7, hy + 8, "h")
        _r(g, 12, hy + 4, 12, hy + 6, "H")
        _r(g, 5, hy + 4, 5, hy + 8, "H")
        _pts(g, "a", [(9, hy - 2), (10, hy - 2), (11, hy - 2), (9, hy - 1), (10, hy - 1), (11, hy - 1)] if hat == "helmet" else [])
        if hat == "viking":
            _pts(g, "l", [(5, hy), (4, hy - 1), (4, hy - 2), (5, hy - 3), (16, hy), (17, hy - 1), (17, hy - 2), (16, hy - 3), (5, hy - 1), (16, hy - 1)])
        if hat == "kabuto":
            _pts(g, "g", [(8, hy - 3), (7, hy - 2), (6, hy - 2), (13, hy - 3), (14, hy - 2), (15, hy - 2), (10, hy - 2), (11, hy - 2), (9, hy - 1), (12, hy - 1)])
            _span(g, hy + 4, 4, 17, "H")
    elif hat == "crown":
        _r(g, 5, hy + 1, 16, hy + 3, "H")
        _span(g, hy, 6, 15, "H")
        _r(g, 5, hy + 4, 7, hy + 7, "H")
        _span(g, hy + 1, 6, 15, "g")
        _span(g, hy + 2, 5, 16, "g")
        _span(g, hy + 3, 5, 16, "G")
        for x in (6, 9, 12, 15):
            _pts(g, "g", [(x, hy - 1), (x, hy - 2)])
        _pts(g, "a", [(8, hy + 2), (11, hy + 2), (14, hy + 2)])
    elif hat == "hair":
        _r(g, 5, hy + 1, 16, hy + 3, "h")
        _span(g, hy, 6, 15, "h")
        _r(g, 5, hy + 4, 7, hy + 8, "h")
        _pts(g, "h", [(7, hy - 1), (10, hy - 1), (13, hy - 1), (7, hy - 2), (13, hy - 2), (16, hy), (10, hy - 2), (16, hy + 3), (15, hy + 3)])
        _pts(g, "H", [(8, hy + 1), (11, hy + 2), (14, hy + 1)])
    elif hat == "wizard":
        _r(g, 4, hy + 1, 17, hy + 2, "h")
        _r(g, 7, hy - 1, 14, hy, "h")
        _r(g, 8, hy - 2, 13, hy - 2, "h")
        _r(g, 10, hy - 3, 12, hy - 3, "h")
        _pts(g, "h", [(13, hy - 4), (14, hy - 4)])
        _span(g, hy, 7, 14, "H")
        _pts(g, "g", [(10, hy - 1), (11, hy - 2), (9, hy)])
        _span(g, hy + 2, 4, 17, "H")
        _r(g, 5, hy + 3, 7, hy + 8, "e")
        _r(g, 4, hy + 4, 6, hy + 10, "e")
        _r(g, 9, hy + 9, 14, hy + 10, "e")
    elif hat == "beanie":
        _r(g, 5, hy + 1, 16, hy + 2, "h")
        _span(g, hy, 6, 15, "h")
        _span(g, hy + 3, 5, 16, "H")
        _r(g, 5, hy + 4, 7, hy + 6, "H")
        for x in range(6, 16, 2):
            _p(g, x, hy + 1, "H")
        _r(g, 9, hy - 2, 11, hy - 1, "l")
    elif hat == "headband":
        _r(g, 5, hy + 1, 16, hy + 2, "H")
        _span(g, hy, 6, 15, "H")
        _r(g, 5, hy + 3, 7, hy + 8, "H")
        _pts(g, "H", [(8, hy - 1), (11, hy - 1), (14, hy - 1), (16, hy + 3)])
        _span(g, hy + 3, 5, 16, "h")
        _pts(g, "h", [(4, hy + 3), (3, hy + 4), (2, hy + 4), (3, hy + 5), (2, hy + 6), (4, hy + 4)])
    elif hat == "horns":
        _r(g, 5, hy + 1, 16, hy + 3, "H")
        _span(g, hy, 6, 15, "H")
        _span(g, hy + 3, 5, 16, "h")
        _r(g, 5, hy + 4, 7, hy + 6, "H")
        _pts(g, "l", [(6, hy - 1), (5, hy - 2), (5, hy - 3), (6, hy - 4), (15, hy - 1), (16, hy - 2), (16, hy - 3), (15, hy - 4)])
    elif hat == "bandana":
        _r(g, 5, hy + 1, 16, hy + 3, "h")
        _span(g, hy, 6, 15, "h")
        _r(g, 5, hy + 4, 6, hy + 5, "h")
        _pts(g, "h", [(4, hy + 5), (3, hy + 5), (3, hy + 6), (2, hy + 6), (3, hy + 7), (2, hy + 7)])
        for x in range(7, 16, 3):
            _p(g, x, hy + 1, "e")
    elif hat == "tricorn":
        _r(g, 4, hy + 1, 17, hy + 3, "h")
        _r(g, 6, hy - 1, 15, hy, "h")
        _span(g, hy + 3, 3, 18, "H")
        _pts(g, "H", [(3, hy + 2), (18, hy + 2), (4, hy + 1), (17, hy + 1)])
        _pts(g, "e", [(10, hy), (11, hy), (10, hy + 1), (11, hy + 1)])
        _pts(g, "h", [(10, hy - 2), (11, hy - 2)])
        _pts(g, "p", [(9, hy), (12, hy), (10, hy + 2), (11, hy + 2)])
    elif hat == "ghost":
        _r(g, 4, hy, 17, hy + 10, "h")
        _span(g, hy - 1, 6, 15, "h")
        _r(g, 11, hy + 3, 12, hy + 6, "z")
        _r(g, 14, hy + 3, 15, hy + 6, "z")
        _pts(g, "e", [(11, hy + 3), (14, hy + 3)])
        _r(g, 13, hy + 8, 14, hy + 9, "z")
        _pts(g, "H", [(5, hy + 2), (5, hy + 5), (6, hy + 8)])
    if hat in ("cap", "hood", "hair", "crown", "helmet", "headband", "bandana", "horns", "beanie", "tricorn", "kabuto", "viking"):
        pass
    ex = spec.get("extra", ())
    if "beard" in ex:
        _r(g, 8, hy + 8, 16, hy + 10, "H")
        _r(g, 9, hy + 11, 14, hy + 12, "H")
        _pts(g, "H", [(16, hy + 7), (7, hy + 8)])
        _pts(g, "m", [(14, hy + 9), (15, hy + 9)])
    if "mask" in ex:
        _r(g, 9, hy + 7, 16, hy + 10, "H")
        _r(g, 5, hy + 4, 16, hy + 4, "a")
    if "glasses" in ex:
        _r(g, 11, hy + 4, 16, hy + 6, "z")
        _pts(g, "e", [(12, hy + 4), (15, hy + 4)])
        _span(g, hy + 5, 5, 10, "z")
    if "visor" in ex:
        _r(g, 11, hy + 4, 17, hy + 6, "a")
        _pts(g, "e", [(12, hy + 4), (13, hy + 4)])
        _span(g, hy + 7, 11, 17, "A")
    if "patch" in ex:
        _r(g, 13, hy + 5, 15, hy + 7, "z")
        _span(g, hy + 4, 5, 13, "z")
        _pts(g, "z", [(12, hy + 5), (11, hy + 5)])


def _torso(g, spec, pose, b0, bh):
    ex = spec.get("extra", ())
    furry = bool(spec.get("fur"))
    for r in range(bh):
        x0, x1 = (8, 15) if r == 0 else (7, 16)
        _span(g, b0 + r, x0, x1, "u")
    _span(g, b0 + bh - 1, 7, 16, "U")
    _span(g, b0 + bh - 2, 7, 16, "D") if bh >= 4 else None
    _pts(g, "g", [(13, b0 + bh - 2), (14, b0 + bh - 2)]) if bh >= 4 else None
    _pts(g, "U", [(7, b0 + 1), (7, b0 + 2), (16, b0 + 2)])
    _span(g, b0, 9, 14, "U")
    if "emblem" in ex and bh >= 4:
        _pts(g, "g", [(11, b0 + 1), (12, b0 + 1), (11, b0 + 2), (12, b0 + 2), (10, b0 + 1), (13, b0 + 1)])
    if "armor" in ex:
        _r(g, 7, b0, 16, b0 + bh - 3, "w")
        _span(g, b0 + 1, 7, 16, "W")
        _pts(g, "W", [(11, b0 + 2), (12, b0 + 2)])
        _pts(g, "a", [(11, b0 + 3)]) if bh >= 5 else None
        _r(g, 5, b0, 7, b0 + 1, "w")
        _r(g, 16, b0, 18, b0 + 1, "w")
    if "ribs" in ex:
        for y in range(b0 + 1, b0 + bh - 2, 2):
            _span(g, y, 9, 15, "s")
        _r(g, 11, b0, 12, b0 + bh - 2, "S")
    if "stars" in ex:
        _pts(g, "g", [(9, b0 + 1), (13, b0 + 3), (15, b0 + 1), (10, b0 + 3)])
    if "pack" in ex:
        _r(g, 4, b0, 6, b0 + bh - 2, "w")
        _pts(g, "W", [(4, b0 + 1), (4, b0 + 3)])
    if furry:
        _span(g, b0, 9, 14, "s")
        _r(g, 10, b0 + 1, 13, b0 + 1, "s")


def _arms(g, spec, pose, b0, bh, front):
    furry = bool(spec.get("fur"))
    sleeve, hand = "U", "h" if furry else "s"
    if spec.get("hat") == "ghost":
        sleeve = hand = "h"
    if "armor" in spec.get("extra", ()):
        sleeve = "W"
    if spec.get("face") == "skull":
        hand = "s"
    if front:
        if pose == "run1":
            pts = [(17, b0 + 1), (18, b0 + 2), (19, b0 + 3), (19, b0 + 4)]
            hnd = [(19, b0 + 4), (20, b0 + 4)]
        elif pose == "run2":
            pts = [(17, b0 + 1), (17, b0 + 2), (16, b0 + 3), (16, b0 + 4)]
            hnd = [(16, b0 + 4), (17, b0 + 4)]
        elif pose == "jump":
            pts = [(17, b0), (18, b0 - 1), (19, b0 - 2), (19, b0 - 3)]
            hnd = [(19, b0 - 3), (20, b0 - 3), (19, b0 - 4), (20, b0 - 4)]
        elif pose == "crouch":
            pts = [(17, b0), (17, b0 + 1), (18, b0 + 1)]
            hnd = [(17, b0 + 2), (18, b0 + 2)]
        else:
            pts = [(17, b0 + 1), (17, b0 + 2), (17, b0 + 3)]
            hnd = [(17, b0 + 4), (17, b0 + 3), (18, b0 + 4)]
    else:
        if pose == "run1":
            pts = [(6, b0 + 1), (5, b0 + 2), (4, b0 + 3), (4, b0 + 4)]
            hnd = [(3, b0 + 4), (4, b0 + 5)]
        elif pose == "run2":
            pts = [(6, b0 + 1), (6, b0 + 2), (7, b0 + 3), (7, b0 + 4)]
            hnd = [(6, b0 + 4), (7, b0 + 5)]
        elif pose == "jump":
            pts = [(6, b0), (5, b0 - 1), (4, b0 - 2), (4, b0 - 3)]
            hnd = [(3, b0 - 3), (4, b0 - 4), (3, b0 - 4)]
        elif pose == "crouch":
            pts = [(6, b0), (6, b0 + 1)]
            hnd = [(6, b0 + 2), (5, b0 + 2)]
        else:
            pts = [(6, b0 + 1), (6, b0 + 2), (6, b0 + 3)]
            hnd = [(6, b0 + 4), (5, b0 + 4), (6, b0 + 3)]
    for x, y in pts:
        _p(g, x, y, sleeve)
        _p(g, x + (1 if front else -1) * 0, y + 1, sleeve) if False else None
    _pts(g, hand, hnd)
    if spec.get("hat") == "ghost":
        pass


def _extras_back(g, spec, pose, b0, bh):
    ex = spec.get("extra", ())
    if "cape" in ex:
        for r in range(bh + 4):
            sw = 1 if pose in ("run1", "run2") else 0
            _span(g, b0 + r, 3 - sw - (r // 3), 8, "a" if r < bh + 3 else "A")
        _span(g, b0 + bh + 3, 2, 8, "A")
    if "wings" in ex:
        _pts(g, "w", [(5, b0 - 2), (4, b0 - 3), (3, b0 - 4), (2, b0 - 4), (5, b0 - 1), (4, b0 - 2), (3, b0 - 3), (2, b0 - 3), (1, b0 - 3)])
        _r(g, 2, b0 - 1, 6, b0 + 2, "w")
        _pts(g, "W", [(2, b0 + 2), (3, b0 + 3), (4, b0 + 3), (1, b0 - 1), (3, b0 - 1), (5, b0 - 1), (2, b0), (4, b0), (6, b0 + 1)])
    if spec.get("fur") == "dragon":
        _r(g, 2, b0 - 1, 6, b0 + 2, "u")
        _pts(g, "U", [(1, b0 - 2), (2, b0 - 2), (3, b0 - 3), (4, b0 - 2), (1, b0 - 1), (3, b0), (5, b0 + 1), (2, b0 + 2)])
        _pts(g, "u", [(1, b0 - 1), (3, b0 - 2), (2, b0 - 3)])
    if "wings2" in ex:
        _r(g, 1, b0 - 4, 6, b0 + 1, "w")
        _pts(g, "W", [(1, b0 - 4), (3, b0 - 3), (5, b0 - 2), (2, b0 - 1), (4, b0), (6, b0 - 1)])


def _extras_front(g, spec, pose, b0, bh, hy):
    ex = spec.get("extra", ())
    if "scarf" in ex:
        _span(g, b0, 8, 16, "a")
        _span(g, b0 + 1, 8, 10, "A")
        sw = (2 if pose in ("run1", "run2", "jump") else 0)
        _pts(g, "a", [(7 - sw, b0), (6 - sw, b0 + 1), (5 - sw, b0 + 1), (6 - sw, b0 + 2), (5 - sw, b0 + 2), (4 - sw, b0 + 2)])
        _pts(g, "A", [(4 - sw, b0 + 2), (5 - sw, b0 + 3)])


POSES = ("idle", "run1", "run2", "jump", "crouch")
_LET = {"h": "r", "H": "R", "u": "u", "U": "U", "s": "s", "D": "D"}


def _colors(spec, pal):
    c = {k: hex_rgb(v) for k, v in pal.items() if k in ("r", "R", "u", "U", "s", "D")}
    furry = bool(spec.get("fur"))
    acc = hex_rgb(spec["acc"]) if spec.get("acc") else _light(c["u"])
    cols = {
        "h": c["r"], "H": c["R"], "u": c["u"], "U": c["U"], "s": c["s"], "D": c["D"],
        "a": acc, "A": _dark(acc), "e": (250, 250, 255), "p": hex_rgb(spec.get("eye", "#1a1a24")),
        "q": (255, 255, 255), "n": (40, 24, 32), "m": (110, 44, 52), "b": _mix(c["s"], (255, 120, 140), 0.55),
        "g": (255, 209, 102), "G": (201, 149, 31), "w": (208, 214, 230), "W": (122, 128, 150),
        "l": (245, 245, 250), "z": (22, 20, 34), "S": _dark(c["s"], 0.2),
    }
    if spec.get("fur") == "dragon":
        cols["w"], cols["W"] = (240, 234, 210), (160, 150, 120)
    return cols


def _compose(spec, pose):
    g = _blank()
    furry = bool(spec.get("fur"))
    ghost = spec.get("hat") == "ghost"
    hy = (8 if pose == "crouch" else 4) if furry else (7 if pose == "crouch" else 3)
    if furry and spec["fur"] in ("bunny", "deer"):
        hy = hy + 1 if pose != "crouch" else hy
    b0 = hy + 11
    if pose == "crouch":
        bh = 3
    else:
        bh = 5 if not furry else 4
    ly = b0 + bh
    _extras_back(g, spec, pose, b0, bh)
    if furry:
        _tail(g, spec["fur"], b0, bh, pose)
    if not ghost:
        _arms(g, spec, pose, b0, bh, False)
        main, foot = ("h", "D") if furry else ("U", "D")
        _legs(g, pose, ly, main, foot, furry)
    _torso(g, spec, pose, b0, bh)
    if ghost:
        _r(g, 4, b0, 17, 22, "h")
        for x in range(4, 18):
            _p(g, x, 23 if (x // 2 + (1 if pose in ("run1", "jump") else 0)) % 2 == 0 else 22, "h" if (x // 2) % 2 == 0 else ".")
        _span(g, 22, 4, 17, "h")
        _r(g, 4, b0 + 5, 17, 21, "h")
        _pts(g, "H", [(6, b0 + 6), (9, b0 + 8), (13, b0 + 7), (15, b0 + 10)])
    else:
        _arms(g, spec, pose, b0, bh, True)
    if furry:
        _head_furry(g, spec, hy, pose)
        if spec.get("hat") in ("hood", "crown", "helmet", "cap", "headband", "tricorn", "beanie"):
            pass
    else:
        _head_human(g, spec, hy)
    _extras_front(g, spec, pose, b0, bh, hy)
    ex = spec.get("extra", ())
    if "tailcoat" in ex:
        pass
    return g


def _pixels(g, cols):
    """літери -> колір + тіні зверху/знизу + контур"""
    px = [[None] * HW for _ in range(HW)]
    for y in range(HW):
        for x in range(HW):
            c = g[y][x]
            if c != "." and c in cols:
                px[y][x] = cols[c]
    shaded = [row[:] for row in px]
    for y in range(HW):
        for x in range(HW):
            c = g[y][x]
            if c in ("e", "p", "q", "n", "m", "z", ".", "b", "g", "G"):
                continue
            up = g[y - 1][x] if y > 0 else "."
            dn = g[y + 1][x] if y < HW - 1 else "."
            if up == "." and dn == c:
                shaded[y][x] = _light(px[y][x])
            elif dn == "." and y < HW - 1 and up == c:
                shaded[y][x] = _dark(px[y][x], 0.22)
            elif x < HW - 1 and g[y][x + 1] == "." and up == c and dn == c and x > 0 and g[y][x - 1] == c:
                shaded[y][x] = _dark(px[y][x], 0.12)
    out = [row[:] for row in shaded]
    for y in range(HW):
        for x in range(HW):
            if shaded[y][x] is None:
                for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                    nx, ny = x + dx, y + dy
                    if 0 <= nx < HW and 0 <= ny < HW and shaded[ny][nx] is not None:
                        out[y][x] = _dark(shaded[ny][nx], 0.62)
                        break
    return out


def _png_px(px, size, flipx=False, flat=None):
    raw = bytearray()
    for Y in range(size):
        raw.append(0)
        sy = Y * HW // size
        for X in range(size):
            sx = X * HW // size
            if flipx:
                sx = HW - 1 - sx
            c = px[sy][sx]
            if c is None:
                raw += b"\x00\x00\x00\x00"
            else:
                raw += bytes(flat if flat else c) + b"\xff"

    def chunk(tag, data):
        body = tag + data
        return struct.pack(">I", len(data)) + body + struct.pack(">I", binascii.crc32(body) & 0xffffffff)

    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", size, size, 8, 6, 0, 0, 0)) +
            chunk(b"IDAT", zlib.compress(bytes(raw), 6)) + chunk(b"IEND", b""))


DEFAULT_SPEC = {"hat": "cap", "extra": ()}


def skin_pixels(spec, pal, pose):
    spec = spec or DEFAULT_SPEC
    return _pixels(_compose(spec, pose), _colors(spec, pal))


def skin_png(px, z, flipx=False, flat=None):
    return _png_px(px, 12 * max(1, z), flipx, flat)


def skin_frames(spec, pal, z, flat=None):
    """{'p_idle_R': png bytes, ...} для даного скіна"""
    spec = spec or DEFAULT_SPEC
    cols = _colors(spec, pal)
    size = 12 * max(1, z)
    out = {}
    for pose in POSES:
        px = _pixels(_compose(spec, pose), cols)
        out["p_%s_R" % pose] = _png_px(px, size, False, flat)
        out["p_%s_L" % pose] = _png_px(px, size, True, flat)
    return out


def build_skin(tk, master, z, skin_pal, spec=None, sil=False):
    """Усі кадри гравця у кольорах скіна (ключі як p_idle_R)."""
    fr = skin_frames(spec, skin_pal, z, (42, 39, 64) if sil else None)
    return {k: tk.PhotoImage(master=master, data=base64.b64encode(v)) for k, v in fr.items()}



# Логотип гри (ава)
LOGO_B64 = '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'
ICON_B64 = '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'

ICO_B64 = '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'



# ======================================================================================
#  8-бітний звук і музика. Усе синтезується кодом (квадратні/трикутні хвилі, шум),
#  записується у тимчасові WAV і грається через Windows MCI (без сторонніх бібліотек).
#  На інших системах звук просто вимкнений.
# ======================================================================================
A_SR = 22050
A_VER = "3"


def _freq(m):
    return 440.0 * 2 ** ((m - 69) / 12.0)


def _sq(f, n, vol, duty=0.5, dec=0.5, f2=None):
    out, ph = [], 0.0
    inc0 = f / A_SR
    inc1 = (f2 if f2 else f) / A_SR
    for i in range(n):
        ph += inc0 + (inc1 - inc0) * i / n
        ph -= int(ph)
        a = vol * (1.0 - dec * i / n)
        if n - i < 80:
            a *= (n - i) / 80.0
        out.append(a if ph < duty else -a)
    return out


def _tri(f, n, vol, dec=0.3, f2=None):
    out, ph = [], 0.0
    inc0 = f / A_SR
    inc1 = (f2 if f2 else f) / A_SR
    for i in range(n):
        ph += inc0 + (inc1 - inc0) * i / n
        ph -= int(ph)
        a = vol * (1.0 - dec * i / n)
        if n - i < 80:
            a *= (n - i) / 80.0
        out.append(a * (4.0 * abs(ph - 0.5) - 1.0))
    return out


def _noise(n, vol, dec=1.0, hold=1):
    out, rnd, v = [], random.Random(n).random, 0.0
    for i in range(n):
        if i % hold == 0:
            v = rnd() * 2 - 1
        out.append(v * vol * (1.0 - dec * i / n))
    return out


def _add(buf, o, s):
    e = min(len(buf), o + len(s))
    if e > o:
        buf[o:e] = [a + b for a, b in zip(buf[o:e], s)]


def _seq(parts):
    r = []
    for p in parts:
        r += p
    return r


def _ms(t):
    return int(A_SR * t)


def _sfx_defs():
    S = _ms
    arp = lambda notes, d, v=0.4, duty=0.5: _seq([_sq(_freq(m), S(d), v, duty, 0.3) for m in notes])
    return {
        "jump": _sq(300, S(0.13), 0.35, 0.5, 0.4, 720),
        "land": _noise(S(0.05), 0.22, 1.0, 3),
        "coin": _sq(988, S(0.06), 0.3, 0.5, 0.0) + _sq(1319, S(0.2), 0.3, 0.5, 0.8),
        "key": arp([76, 79, 83, 88], 0.07, 0.3),
        "die": [a + b for a, b in zip(_noise(S(0.5), 0.3, 1.0, 4) + [0] * 10, _sq(420, S(0.5), 0.35, 0.25, 0.8, 50) + [0] * 10)],
        "stomp": [a + b for a, b in zip(_sq(240, S(0.1), 0.4, 0.5, 0.6, 90), _noise(S(0.1), 0.25, 1.0, 2))],
        "door": [a + b for a, b in zip(_sq(120, S(0.3), 0.35, 0.5, 0.5, 55), _noise(S(0.3), 0.25, 0.8, 6))],
        "crumble": _noise(S(0.28), 0.3, 1.0, 5),
        "checkpoint": arp([72, 76, 79, 84], 0.09, 0.3, 0.25),
        "win": arp([72, 72, 72, 76, 79, 84, 79, 84, 88], 0.11, 0.33, 0.25),
        "bounce": _tri(200, S(0.22), 0.55, 0.2, 950),
        "shoot": [a + b for a, b in zip(_noise(S(0.1), 0.25, 1.0, 2), _sq(900, S(0.1), 0.25, 0.25, 0.6, 220))],
        "burn": _noise(S(0.22), 0.3, 1.0, 3),
        "gate": _sq(150, S(0.22), 0.3, 0.5, 0.3, 320),
        "shield": _tri(600, S(0.2), 0.5, 0.2, 1250),
        "mount": arp([64, 69], 0.08, 0.3),
        "dismount": arp([69, 64], 0.08, 0.3),
        "spawn": _tri(220, S(0.18), 0.5, 0.2, 660),
        "ui_move": _sq(880, S(0.035), 0.22, 0.5, 0.2),
        "ui_ok": _sq(660, S(0.05), 0.25, 0.5, 0.2) + _sq(990, S(0.09), 0.25, 0.5, 0.6),
        "ui_back": _sq(520, S(0.05), 0.25, 0.5, 0.2) + _sq(390, S(0.08), 0.25, 0.5, 0.6),
    }


# назва -> (bpm, тоніка MIDI, 8-тактова прогресія [(корінь, 'm'/'M')], густина, сід)
_TRACKS = {
    "menu": (92, 57, [(0, "m"), (8, "M"), (3, "M"), (10, "M"), (0, "m"), (5, "m"), (8, "M"), (7, "M")], 0, 11),
    "play_a": (132, 50, [(0, "m"), (10, "M"), (8, "M"), (10, "M"), (0, "m"), (3, "M"), (5, "m"), (7, "M")], 1, 22),
    "play_b": (144, 52, [(0, "m"), (8, "M"), (3, "M"), (7, "M"), (0, "m"), (8, "M"), (5, "m"), (7, "M")], 1, 33),
    "boss": (164, 48, [(0, "m"), (1, "M"), (0, "m"), (7, "M"), (0, "m"), (8, "M"), (5, "m"), (7, "M")], 2, 44),
}
_MINOR = [0, 2, 3, 5, 7, 8, 10]
_RHY = [[4, 2, 2, 4, 4], [2, 2, 2, 2, 4, 4], [6, 2, 4, 4], [3, 3, 2, 4, 4], [2, 2, 4, 2, 2, 4],
        [8, 4, 4], [4, 4, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2]]


def _render_track(name):
    bpm, key, prog, dens, seed = _TRACKS[name]
    rng = random.Random(seed)
    st = int(A_SR * 15.0 / bpm)                  # одна шістнадцята
    bars = 16
    total = st * 16 * bars
    buf = [0.0] * (total + st * 8)
    pitch = lambda d: key + 12 + _MINOR[d % 7] + 12 * (d // 7)

    def chord_pcs(ch):
        return {(key + ch[0] + t) % 12 for t in ((0, 4, 7) if ch[1] == "M" else (0, 3, 7))}

    def snap(d, ch):
        pcs = chord_pcs(ch)
        for k in (0, 1, -1, 2, -2, 3, -3):
            if pitch(d + k) % 12 in pcs:
                return d + k
        return d

    def bar_notes(ch, d, last=False):
        notes, t = [], 0
        for dur in rng.choice(_RHY):
            if t == 0 or (dur >= 4 and rng.random() < 0.6):
                d = snap(d, ch)
            else:
                r = rng.random()
                d += rng.choice((-1, 1)) * (1 if r < 0.6 else 2 if r < 0.85 else rng.choice((3, 4)))
            d = max(2, min(12, d))
            if rng.random() < 0.12 and t:
                notes.append((t, dur, None))
            else:
                notes.append((t, dur, pitch(d)))
            t += dur
        if last:
            notes[-1] = (notes[-1][0], notes[-1][1], pitch(0 if rng.random() < 0.7 else 4))
        return notes, d

    # мелодія: 4-тактова фраза A (з варіацією), фраза B; кожні 8 тактів — нова тема
    melody = {}
    for sect in range(2):
        d = 7 if sect == 0 else 9
        motif, d1 = bar_notes(prog[0], d)
        ph = [motif]
        for b in range(1, 8):
            if b in (1, 5):
                # відповідь: той самий ритм, інша висота
                n2 = []
                for (t, dur, m) in motif:
                    n2.append((t, dur, None if m is None else m + rng.choice((-2, -1, 2))))
                ph.append(n2)
            else:
                nb, d1 = bar_notes(prog[b], d1, last=(b == 7))
                ph.append(nb)
        for b in range(8):
            melody[sect * 8 + b] = ph[b]
    bass_pat = {0: [0, 0, 12, 0, 7, 0, 12, 0], 1: [0, 0, 12, 0, 0, 7, 12, 7], 2: [0, 12, 0, 12, 7, 12, 0, 12]}[dens]
    for bar in range(bars):
        ch = prog[bar % 8]
        root = ch[0]
        tones = (0, 4, 7) if ch[1] == "M" else (0, 3, 7)
        o0 = bar * 16 * st
        # бас (восьмі)
        for s in range(8):
            bm = key - 12 + root + bass_pat[s]
            _add(buf, o0 + s * 2 * st, _tri(_freq(bm), int(st * 1.8), 0.4, 0.3))
        # арпеджіо
        step = 2 if dens == 0 else 1
        for s in range(0, 16, step):
            seq = (0, 1, 2, 1) if (s // step) % 4 != 3 else (0, 2, 1, 2)
            am = key + 12 + root + tones[seq[(s // step) % 4] % 3] + (12 if (s // step) % 8 >= 4 else 0)
            _add(buf, o0 + s * st, _sq(_freq(am), int(st * step * 0.85), 0.05 if dens else 0.08, 0.125, 0.7))
        # ударні
        if dens:
            for s in range(16):
                o = o0 + s * st
                if s in (0, 8) or (s in (6, 10) and dens == 2) or (s == 14 and bar % 2):
                    _add(buf, o, _tri(160, int(st * 2.2), 0.5, 0.9, 45))
                if s in (4, 12):
                    _add(buf, o, _noise(int(st * 2.2), 0.2, 1.0, 2) + [])
                if s % 2 == 0:
                    _add(buf, o, _noise(int(st * 0.7), 0.07 if s % 4 else 0.1, 1.0, 1))
                if bar % 4 == 3 and s >= 12:
                    _add(buf, o, _noise(int(st * 0.9), 0.14, 1.0, 2))
        # мелодія + ехо
        for (t, dur, m) in melody[bar]:
            if m is None:
                continue
            n = int(st * dur * 0.93)
            note = _sq(_freq(m), n, 0.16 if dens else 0.13, 0.25 if dens < 2 else 0.5, 0.45)
            _add(buf, o0 + t * st, note)
            _add(buf, o0 + (t + 3) * st, [x * 0.3 for x in note])
        time.sleep(0.001)
    peak = max(1e-6, max(abs(v) for v in buf))
    k = 26000.0 / max(peak, 0.8)
    return _pack16([int(v * k) for v in buf[:total]])


def _pack16(ints):
    out = []
    for i in range(0, len(ints), 16384):
        c = ints[i:i + 16384]
        out.append(struct.pack("<%dh" % len(c), *c))
    return b"".join(out)


def _sfx_arr(sig):
    return _pack16([max(-32000, min(32000, int(v * 40000))) for v in sig])


class Audio:
    """Власний міксер: музика + звуки змішуються в потоці й грають через winmm waveOut (без файлів, без MCI).
    Усі помилки ковтаються: звук ніколи не повинен ламати гру."""
    SFX_GAP = 0.04

    def __init__(self, sv):
        self.sv = sv
        self.ok = False
        self.err = None
        self.stop = False
        self.want = None
        self.cur = None
        self.mus = None
        self.mpos = 0
        self.tracks = {}
        self.sfxd = {}
        self.voices = []
        self.last = {}
        self.running = False
        try:
            if sys.platform != "win32" or os.environ.get("PD_NOSOUND"):
                return
            import ctypes
            self.ctypes = ctypes
            self.ok = True
            threading.Thread(target=self._gen, daemon=True).start()
            threading.Thread(target=self._mix, daemon=True).start()
        except Exception as e:
            self.err = e
            self.ok = False

    def _gen(self):
        try:
            for name, sig in _sfx_defs().items():
                self.sfxd[name] = _sfx_arr(sig)
            for name in _TRACKS:
                self.tracks[name] = _render_track(name)
        except Exception as e:
            import traceback
            self.err = "gen: %s %s" % (e, traceback.format_exc().splitlines()[-2:])

    def _mix(self):
        ct = self.ctypes
        try:
            class FMT(ct.Structure):
                _fields_ = [("tag", ct.c_ushort), ("ch", ct.c_ushort), ("rate", ct.c_uint32), ("avg", ct.c_uint32),
                            ("align", ct.c_ushort), ("bits", ct.c_ushort), ("cb", ct.c_ushort)]

            class HDR(ct.Structure):
                _fields_ = [("data", ct.c_void_p), ("len", ct.c_uint32), ("rec", ct.c_uint32), ("user", ct.c_size_t),
                            ("flags", ct.c_uint32), ("loops", ct.c_uint32), ("next", ct.c_void_p), ("res", ct.c_size_t)]
            w = ct.WinDLL("winmm")
            w.waveOutOpen.argtypes = [ct.POINTER(ct.c_void_p), ct.c_uint, ct.POINTER(FMT), ct.c_size_t, ct.c_size_t, ct.c_uint]
            for fn in (w.waveOutPrepareHeader, w.waveOutWrite, w.waveOutUnprepareHeader):
                fn.argtypes = [ct.c_void_p, ct.POINTER(HDR), ct.c_uint]
            w.waveOutReset.argtypes = [ct.c_void_p]
            w.waveOutClose.argtypes = [ct.c_void_p]
            fmt = FMT(1, 1, A_SR, A_SR * 2, 2, 16, 0)
            hwo = ct.c_void_p()
            r = w.waveOutOpen(ct.byref(hwo), 0xFFFFFFFF, ct.byref(fmt), 0, 0, 0)
            if r:
                self.err = "waveOutOpen error %d" % r
                return
            N, bufs = 1764, []
            for _ in range(4):
                data = (ct.c_char * (N * 2))()
                hdr = HDR()
                hdr.data, hdr.len = ct.addressof(data), N * 2
                w.waveOutPrepareHeader(hwo, ct.byref(hdr), ct.sizeof(hdr))
                bufs.append([data, hdr, False])
            self.running = True
            while not self.stop:
                for b in bufs:
                    if not b[2] or (b[1].flags & 1):
                        ct.memmove(b[0], self._fill(N), N * 2)
                        w.waveOutWrite(hwo, ct.byref(b[1]), ct.sizeof(b[1]))
                        b[2] = True
                time.sleep(0.015)
            w.waveOutReset(hwo)
            for b in bufs:
                w.waveOutUnprepareHeader(hwo, ct.byref(b[1]), ct.sizeof(b[1]))
            w.waveOutClose(hwo)
        except Exception as e:
            import traceback
            self.err = "mix: %s %s" % (e, traceback.format_exc().splitlines()[-2:])
        self.running = False

    def _fill(self, N):
        out = [0] * N
        try:
            mus = self.mus
            mv = int(self.sv.d.get("mvol", 5) * 0.055 * 256)
            if mus is not None and mv > 0:
                L, p = len(mus) // 2, self.mpos
                if p + N <= L:
                    raw = mus[p * 2:(p + N) * 2]
                    p += N
                else:
                    raw = mus[p * 2:] + mus[:(N - (L - p)) * 2]
                    p = N - (L - p)
                self.mpos = p % L
                out = [(x * mv) >> 8 for x in struct.unpack("<%dh" % N, raw)]
            sv = int(self.sv.d.get("svol", 8) * 0.1 * 256)
            keep = []
            for v in self.voices:
                arr, pos = v
                raw = arr[pos * 2:(pos + N) * 2]
                seg = struct.unpack("<%dh" % (len(raw) // 2), raw)
                for i, x in enumerate(seg):
                    out[i] += (x * sv) >> 8
                v[1] = pos + N
                if v[1] * 2 < len(arr):
                    keep.append(v)
            self.voices = keep
            out = [32767 if x > 32767 else -32768 if x < -32768 else x for x in out]
        except Exception:
            out = [0] * N
        return struct.pack("<%dh" % N, *out)

    # --- API ---------------------------------------------------------------------------------
    def sfx(self, name):
        if not self.ok:
            return
        try:
            if self.sv.d.get("svol", 8) <= 0 or name not in self.sfxd or len(self.voices) > 8:
                return
            t = time.perf_counter()
            if t - self.last.get(name, 0) < self.SFX_GAP:
                return
            self.last[name] = t
            self.voices.append([self.sfxd[name], 0])
        except Exception:
            pass

    def music(self, name):
        self.want = name

    def update(self, dt):
        if not self.ok:
            return
        try:
            wanted = self.want if self.sv.d.get("mvol", 5) > 0 else None
            if wanted != self.cur:
                if wanted is None:
                    self.mus, self.cur = None, None
                elif wanted in self.tracks:
                    self.mpos = 0
                    self.mus, self.cur = self.tracks[wanted], wanted
        except Exception:
            pass

    def status(self):
        if self.err:
            return "ERR " + str(self.err)
        if not self.ok:
            return "off"
        return "ok %s, %d/%d tracks, music %s" % ("mixer" if self.running else "starting", len(self.tracks), len(_TRACKS), self.cur or "-")

    def close(self):
        self.stop = True



# ----------------------------------------------------------------------------
#  Рушій: фізика та правила (без графіки, тому його можна тестувати окремо)
# ----------------------------------------------------------------------------
DT = 1.0 / 60.0
GRAV, JUMP_V, RUN_V, MAX_FALL = 36.0, 14.0, 6.5, 18.0
STAND_H, CROUCH_H = 0.85, 0.5
CROUCH_MULT, SPRINT_MULT = 1.0, 1.3   # у присіді біжиш з тією ж швидкістю; Shift — спринт
BOUNCE_V = 20.0
CAR_SPEED, CAR_ACC, CAR_HOP = 11.0, 22.0, 11.5
EPS = 1e-4
CRUMBLE_TIME, TURRET_PERIOD, FIRE_SPEED, SLIME_SPEED = 0.45, 2.6, 5.5, 1.6
SHOT_SPEED, SHOT_COOLDOWN, RESPAWN_MP, PVP_TARGET = 10.0, 0.55, 1.6, 5
GATE_CH = {"g": "p", "h": "q"}          # ворота -> їхня плита
PLATE_CH = ("p", "q")
PARTIAL = {"-": 0.3}                    # низька балка: займає верхні 0.3 клітинки
SOLID_CH = "#=DTYXZ-I<>"
BELT_V = 3.0                             # швидкість конвеєра
ICE_ACC = 7.0                            # на льоду важко розганятись і гальмувати
PULSE_T, PULSE_ON = 2.4, 1.2             # шипи ! і ? висуваються по черзі
TURRET_CH = {"T": (-1, 0.32), "Y": (1, 0.32), "X": (-1, 0.12), "Z": (1, 0.12)}


def ov(a, b):
    return (a.x < b.x + b.w - EPS and a.x + a.w > b.x + EPS and
            a.y < b.y + b.h - EPS and a.y + a.h > b.y + EPS)


def ov_rect(a, x, y, w, h):
    return a.x < x + w and a.x + a.w > x and a.y < y + h and a.y + a.h > y


class Body:
    def __init__(self, x, y, w, h):
        self.x, self.y, self.w, self.h = x, y, w, h
        self.vx = self.vy = 0.0
        self.on_ground = False


class Box(Body):
    def __init__(self, cx, cy):
        Body.__init__(self, cx + 0.04, cy + 0.08, 0.92, 0.92)


class Slime(Body):
    def __init__(self, cx, cy):
        Body.__init__(self, cx + 0.1, cy + 0.4, 0.8, 0.6)
        self.dir = -1
        self.alive = True


class Fireball(Body):
    def __init__(self, x, y, vx, owner=None, small=False):
        Body.__init__(self, x, y, 0.3 if small else 0.5, 0.25 if small else 0.36)
        self.vx = vx
        self.life = 1.4 if small else 6.0
        self.owner = owner          # None — турель, інакше номер гравця (PvP-постріл)


class Car(Body):
    def __init__(self, cx, cy):
        Body.__init__(self, cx + 0.1, cy + 0.05, 2.8, 0.95)
        self.rider = None
        self.facing = 1


class Player(Body):
    def __init__(self, cx, cy, pid=0):
        Body.__init__(self, cx + 0.2, cy + 1 - STAND_H, 0.6, STAND_H)
        self.pid, self.name, self.skin = pid, "P%d" % (pid + 1), 0
        self.facing = 1
        self.coyote = self.buf = 0.0
        self.keys = 0
        self.dead = False
        self.dead_t = 0.0
        self.reason = ""
        self.pushing = False
        self.crouch = self.walk = False
        self.done = False
        self.score = 0
        self.shield = 0
        self.invuln = 0.0
        self.fire_cd = 0.0
        self.car = None
        self.speed_mult, self.coyote_bonus, self.magnet = 1.0, 0.0, 0.0
        self.jump_mult, self.sprint_mult, self.air_mult, self.bounce_mult, self.buf_bonus = 1.0, 1.0, 1.0, 1.0, 0.0
        self.stomps = 0


class Input:
    left = right = jump_held = jump_edge = crouch = walk = fire = interact = False


class World:
    """Один рівень. mode: 'solo' | 'coop' | 'pvp'. Для solo увесь стан копіюється (clone)
    у контрольній точці."""

    def __init__(self, rows, hints=(), nplayers=1, mode="solo", stats=None):
        w = max(len(r) for r in rows)
        rows = [r.ljust(w) for r in rows]
        self.W, self.H = w, len(rows)
        self.grid = [list(r) for r in rows]
        self.mode = mode
        self.boxes, self.slimes, self.fireballs, self.cars = [], [], [], []
        self.turrets = {}                   # (cx, cy) -> [таймер, напрям, висота]
        self.gates, self.plate_down = {}, {}
        self.crumble, self.flags, self.pad_hit = {}, set(), {}
        self.sign_pos, self.plates, self.spawns = [], [], []
        self.change_log = []
        self.events = []
        self.coins = self.total_coins = 0
        self.t = 0.0
        self.won = False
        self.winner = None
        self.checkpoint_req = False
        self.target = PVP_TARGET
        mount = None
        for cy, row in enumerate(rows):
            for cx, ch in enumerate(row):
                if ch == "@":
                    self.spawns.append((cx, cy))
                    self.grid[cy][cx] = " "
                elif ch == "$":
                    self.boxes.append(Box(cx, cy))
                    self.grid[cy][cx] = " "
                elif ch == "S":
                    self.slimes.append(Slime(cx, cy))
                    self.grid[cy][cx] = " "
                elif ch == "V":
                    self.cars.append(Car(cx, cy))
                    self.grid[cy][cx] = " "
                elif ch in TURRET_CH:
                    d, off = TURRET_CH[ch]
                    self.turrets[(cx, cy)] = [1.2 + 0.7 * len(self.turrets), d, off]
                elif ch in GATE_CH:
                    self.gates[(cx, cy)] = True
                elif ch in PLATE_CH:
                    self.plates.append((cx, cy, ch))
                elif ch == "o":
                    self.total_coins += 1
                elif ch == "i":
                    self.sign_pos.append((cx, cy))
        if not self.spawns:
            self.spawns = [(1, 1)]
        self.spawn = self.spawns[0]
        self.players = []
        stats = stats or []
        for i in range(max(1, nplayers)):
            sx, sy = self.spawns[i % len(self.spawns)]
            p = Player(sx, sy, i)
            p.x += 0.05 * (i // len(self.spawns))
            if i < len(stats):
                st = stats[i]
                p.name, p.skin = st.get("name", p.name), st.get("skin", 0)
                p.speed_mult = st.get("speed", 1.0)
                p.coyote_bonus = st.get("coyote", 0.0)
                p.magnet = st.get("magnet", 0.0)
                p.shield = st.get("shield", 0)
                p.jump_mult, p.sprint_mult = st.get("jump", 1.0), st.get("sprint", 1.0)
                p.air_mult, p.bounce_mult, p.buf_bonus = st.get("air", 1.0), st.get("spring", 1.0), st.get("buffer", 0.0)
            self.players.append(p)
        if self.cars and mode == "solo":
            car = self.cars[0]
            p = self.players[0]
            p.car, car.rider = car, p
        self.hint = None

    # --- допоміжне ----------------------------------------------------------
    @property
    def player(self):
        return self.players[0]

    def clone(self):
        n = World.__new__(World)
        n.__dict__.update(self.__dict__)
        n.grid = [r[:] for r in self.grid]
        n.boxes = [copy.copy(b) for b in self.boxes]
        n.slimes = [copy.copy(b) for b in self.slimes]
        n.fireballs = [copy.copy(b) for b in self.fireballs]
        n.turrets = {k: list(v) for k, v in self.turrets.items()}
        n.gates, n.plate_down = dict(self.gates), dict(self.plate_down)
        n.crumble, n.flags, n.pad_hit = dict(self.crumble), set(self.flags), dict(self.pad_hit)
        n.change_log = list(self.change_log)
        n.players = [copy.copy(p) for p in self.players]
        n.cars = [copy.copy(c) for c in self.cars]
        for c in n.cars:
            c.rider = None
        for p in n.players:
            p.car = None
        for i, c in enumerate(self.cars):
            if c.rider is not None:
                n.cars[i].rider = n.players[c.rider.pid]
                n.players[c.rider.pid].car = n.cars[i]
        n.events = []
        return n

    def set_tile(self, cx, cy, ch):
        self.grid[cy][cx] = ch
        self.change_log.append((cx, cy, ch))

    def tile(self, cx, cy):
        if cx < 0 or cx >= self.W:
            return "#"
        if cy < 0 or cy >= self.H:
            return " "
        return self.grid[cy][cx]

    def solid(self, cx, cy):
        ch = self.tile(cx, cy)
        if ch in SOLID_CH:
            return True
        if ch in GATE_CH:
            return self.gates.get((cx, cy), True)
        return False

    def pulse_on(self, ch):
        ph = self.t % PULSE_T
        return (ph < PULSE_ON) if ch == "!" else (ph >= PULSE_ON)

    def ground_ch(self, p):
        return self.tile(int(math.floor(p.x + p.w / 2)), int(math.floor(p.y + p.h + 0.02)))

    def th(self, cx, cy):
        return PARTIAL.get(self.tile(cx, cy), 1.0)

    def cells(self, x, y, w, h):
        for cy in range(int(math.floor(y)), int(math.floor(y + h - 1e-9)) + 1):
            for cx in range(int(math.floor(x)), int(math.floor(x + w - 1e-9)) + 1):
                yield cx, cy

    def emit(self, kind, x, y, extra=""):
        self.events.append((kind, x, y, extra))

    def alive_players(self):
        return [p for p in self.players if not p.dead]

    def blocked(self, x, y, w, h):
        for cx, cy in self.cells(x, y, w, h):
            if self.solid(cx, cy) and y < cy + self.th(cx, cy) - EPS:
                return True
        return False

    # --- рух із колізіями ---------------------------------------------------
    def move_x(self, b, dx, depth=0):
        """Повертає True, якщо довелося штовхати ящик."""
        if dx == 0:
            return False
        b.x += dx
        pushed = False
        for cx, cy in self.cells(b.x, b.y, b.w, b.h):
            if self.solid(cx, cy) and b.y < cy + self.th(cx, cy) - EPS:
                if isinstance(b, Car) and abs(b.vx) > 6.0 and self.tile(cx, cy) == "D":
                    self.set_tile(cx, cy, " ")           # машина виносить двері швидкістю
                    self.emit("door", cx + 0.5, cy + 0.5)
                    b.vx *= 0.8
                    continue
                b.x = min(b.x, cx - b.w) if dx > 0 else max(b.x, cx + 1)
                b.vx = 0.0 if isinstance(b, Car) else b.vx
        smash = isinstance(b, Car) and abs(b.vx) > 4.0
        for o in list(self.boxes):
            if o is b or not ov(b, o):
                continue
            if smash:
                self.boxes.remove(o)
                self.emit("burn", o.x + o.w / 2, o.y + o.h / 2)
                continue
            pen = (b.x + b.w - o.x) if dx > 0 else (o.x + o.w - b.x)
            moved = 0.0
            if depth < 3:
                before = o.x
                self.move_x(o, math.copysign(pen, dx), depth + 1)
                moved = abs(o.x - before)
                pushed = pushed or moved > 1e-6
            rest = pen - moved
            if rest > 1e-6:
                b.x -= math.copysign(rest, dx)
        return pushed

    def move_y(self, b, dy, with_player=False):
        b.y += dy
        b.on_ground = False
        for cx, cy in self.cells(b.x, b.y, b.w, b.h):
            if self.solid(cx, cy) and b.y < cy + self.th(cx, cy) - EPS:
                if dy > 0:
                    b.y = min(b.y, cy - b.h)
                    b.on_ground = True
                else:
                    b.y = max(b.y, cy + self.th(cx, cy))
                b.vy = 0.0
        others = list(self.boxes) + ([p for p in self.players if not p.dead and p.car is None]
                                     if with_player else [])
        for o in others:
            if o is b or not ov(b, o):
                continue
            if dy > 0:
                b.y = o.y - b.h
                b.on_ground = True
            else:
                b.y = o.y + o.h
            b.vy = 0.0

    # --- гравці: смерть, присідання, відродження --------------------------------
    def kill(self, p, reason):
        if p.dead:
            return
        if p.invuln > 0 and reason not in ("fall", "lava"):
            return
        if p.shield > 0 and reason in ("spikes", "fire", "slime", "crash"):
            p.shield -= 1
            p.invuln, p.vy = 1.2, -9.0
            self.emit("shield", p.x + p.w / 2, p.y + p.h / 2)
            return
        p.dead, p.dead_t, p.reason = True, 0.0, reason
        p.vx, p.vy = 0.0, -9.0
        if p.car is not None:
            p.car.rider = None
            p.car = None
        self.emit("die", p.x + p.w / 2, p.y + p.h / 2, reason)

    def respawn(self, p):
        if self.mode == "pvp":
            others = [q for q in self.players if q is not p and not q.dead]
            spots = sorted(self.spawns, key=lambda s: -min([abs(s[0] - q.x) for q in others] or [0]))
            sx, sy = random.choice(spots[:max(1, len(spots) // 2)])
        else:
            sx, sy = self.spawn
        p.dead, p.dead_t, p.reason = False, 0.0, ""
        p.crouch, p.h = False, STAND_H
        p.x, p.y, p.vx, p.vy = sx + 0.2, sy + 1 - STAND_H, 0.0, 0.0
        p.invuln = 1.5
        self.emit("spawn", p.x + p.w / 2, p.y + p.h / 2)

    def set_crouch(self, p, want):
        if want and not p.crouch:
            p.y += p.h - CROUCH_H
            p.h, p.crouch = CROUCH_H, True
        elif not want and p.crouch:
            ny = p.y + p.h - STAND_H
            if not self.blocked(p.x, ny, p.w, STAND_H):
                p.y, p.h, p.crouch = ny, STAND_H, False

    # --- один крок симуляції ------------------------------------------------
    def step(self, inputs, dt=DT):
        if not isinstance(inputs, (list, tuple)):
            inputs = [inputs]
        self.t += dt
        if self.winner is not None:
            return
        for p in self.players:
            if p.dead:
                p.dead_t += dt
                p.vy = min(p.vy + GRAV * dt, MAX_FALL)
                p.y += p.vy * dt
                if self.mode != "solo" and p.dead_t > RESPAWN_MP:
                    self.respawn(p)
        if self.mode == "solo" and self.players[0].dead:
            return
        self.update_plates_gates()
        for i, p in enumerate(self.players):
            if p.dead:
                continue
            inp = inputs[i] if i < len(inputs) else Input()
            p.invuln = max(0.0, p.invuln - dt)
            p.fire_cd = max(0.0, p.fire_cd - dt)
            self.handle_interact(p, inp)
            if p.car is not None:
                self.control_car(p, p.car, inp, dt)
            else:
                self.control_player(p, inp, dt)
        for c in self.cars:
            if c.rider is None:
                c.vx *= 0.9
                c.vy = min(c.vy + GRAV * dt, MAX_FALL)
                self.move_x(c, c.vx * dt)
                self.move_y(c, c.vy * dt)
        self.update_boxes(dt)
        self.update_slimes(dt)
        self.update_turrets(dt)
        self.update_crumble(dt)
        for p in self.players:
            if not p.dead:
                self.check_player(p)
        if self.mode == "pvp":
            self.pvp_interactions()
        self.update_win()
        self.hint = self.hint_for(self.players[0])

    def handle_interact(self, p, inp):
        pressed = bool(inp.interact) and not getattr(p, "_ipress", False)
        p._ipress = bool(inp.interact)
        if not pressed or not self.cars:
            return
        if p.car is not None:
            c = p.car
            c.rider, p.car = None, None
            p.y = c.y - p.h
            self.emit("dismount", c.x + c.w / 2, c.y)
            return
        for c in self.cars:
            if c.rider is None and ov_rect(p, c.x - 0.6, c.y - 0.6, c.w + 1.2, c.h + 1.2):
                c.rider, p.car = p, c
                self.emit("mount", c.x + c.w / 2, c.y)
                return

    def control_player(self, p, inp, dt):
        d = int(bool(inp.right)) - int(bool(inp.left))
        self.set_crouch(p, bool(inp.crouch))
        p.walk = bool(inp.walk)                      # walk = спринт (ім'я збережено для мережі)
        speed = RUN_V * p.speed_mult * (CROUCH_MULT if p.crouch else 1.0) * (SPRINT_MULT * p.sprint_mult if p.walk else 1.0)
        target = d * speed
        acc = 60.0 if (d == 0 and p.on_ground) else (50.0 if p.on_ground else 30.0 * p.air_mult)
        gch = self.ground_ch(p) if p.on_ground else " "
        if gch == "I":
            acc = ICE_ACC
        if abs(target - p.vx) <= acc * dt:
            p.vx = target
        else:
            p.vx += math.copysign(acc * dt, target - p.vx)
        if d:
            p.facing = d
        p.coyote = (0.1 + p.coyote_bonus) if p.on_ground else p.coyote - dt
        p.buf = (0.12 + p.buf_bonus) if inp.jump_edge else p.buf - dt
        if p.buf > 0 and p.coyote > 0:
            p.vy, p.coyote, p.buf = -JUMP_V * p.jump_mult, 0.0, 0.0
            p.on_ground = False
            self.emit("jump", p.x + p.w / 2, p.y + p.h)
        if p.vy < 0 and not inp.jump_held:
            p.vy += GRAV * 1.2 * dt
        p.vy = min(p.vy + GRAV * dt, MAX_FALL)
        dx, x0 = p.vx * dt, p.x
        p.pushing = self.move_x(p, dx)
        xm = p.x
        if gch in "<>" and gch.strip():                   # конвеєр зсуває гравця
            self.move_x(p, (BELT_V if gch == ">" else -BELT_V) * dt)
        if dx and abs(xm - x0) < abs(dx) * 0.5:
            p.vx = 0.0
        elif p.pushing and abs(p.vx) > 3.2:
            p.vx = math.copysign(3.2, p.vx)
        fall = p.vy
        self.move_y(p, p.vy * dt)
        if p.on_ground and fall > 9:
            self.emit("land", p.x + p.w / 2, p.y + p.h)
        if self.mode == "pvp" and inp.fire and p.fire_cd <= 0:
            p.fire_cd = SHOT_COOLDOWN
            sx = p.x + p.w / 2 + p.facing * 0.45 - 0.15
            self.fireballs.append(Fireball(sx, p.y + p.h * 0.35, p.facing * SHOT_SPEED, p.pid, True))
            self.emit("shoot", sx, p.y + p.h * 0.4)

    def control_car(self, p, c, inp, dt):
        d = int(bool(inp.right)) - int(bool(inp.left))
        target = d * CAR_SPEED
        acc = CAR_ACC if d else 14.0
        if abs(target - c.vx) <= acc * dt:
            c.vx = target
        else:
            c.vx += math.copysign(acc * dt, target - c.vx)
        if d:
            c.facing = d
        if inp.jump_edge and c.on_ground:
            c.vy = -CAR_HOP
            c.on_ground = False
            self.emit("jump", c.x + c.w / 2, c.y + c.h)
        c.vy = min(c.vy + GRAV * dt, MAX_FALL)
        self.move_x(c, c.vx * dt)
        fall = c.vy
        self.move_y(c, c.vy * dt)
        if c.on_ground and fall > 9:
            self.emit("land", c.x + c.w / 2, c.y + c.h)
        p.x, p.y = c.x + c.w / 2 - p.w / 2, c.y + c.h - p.h
        p.vx, p.vy, p.facing, p.on_ground = c.vx, c.vy, c.facing, c.on_ground

    def update_boxes(self, dt):
        for b in sorted(self.boxes, key=lambda o: -o.y):
            b.vy = min(b.vy + GRAV * dt, MAX_FALL)
            fall = b.vy
            self.move_y(b, b.vy * dt, with_player=True)
            if fall > 2.5:
                for s in self.slimes:
                    if s.alive and ov(b, s):
                        s.alive = False
                        self.emit("stomp", s.x + s.w / 2, s.y + s.h / 2)

    def update_plates_gates(self):
        bodies = [(p.car if p.car else p) for p in self.players if not p.dead]
        bodies += self.boxes + self.cars + [s for s in self.slimes if s.alive]
        active = set()
        for cx, cy, ch in self.plates:
            down = any(ov_rect(o, cx + 0.1, cy + 0.55, 0.8, 0.45) for o in bodies)
            self.plate_down[(cx, cy)] = down
            if down:
                active.add(ch)
        for (cx, cy), closed in list(self.gates.items()):
            want_closed = GATE_CH[self.grid[cy][cx]] not in active
            if want_closed and not closed:
                if not any(ov_rect(o, cx, cy, 1, 1) for o in bodies):
                    self.gates[(cx, cy)] = True
            elif not want_closed and closed:
                self.gates[(cx, cy)] = False
                self.emit("gate", cx + 0.5, cy + 0.5)

    def update_slimes(self, dt):
        for s in self.slimes:
            if not s.alive:
                continue
            s.vy = min(s.vy + GRAV * dt, MAX_FALL)
            self.move_y(s, s.vy * dt)
            nx = s.x + s.dir * SLIME_SPEED * dt
            front = nx + (s.w if s.dir > 0 else 0)
            mid = int(math.floor(s.y + s.h * 0.5))
            below = int(math.floor(s.y + s.h + 0.1))
            fx = int(math.floor(front))
            blocked = self.solid(fx, mid) or any(ov_rect(o, nx, s.y, s.w, s.h) for o in self.boxes)
            if s.on_ground and not self.solid(fx, below):
                blocked = True
            if blocked:
                s.dir = -s.dir
            else:
                s.x = nx
        self.slimes = [s for s in self.slimes if s.alive]

    def update_turrets(self, dt):
        live = [p for p in self.players if not p.dead]
        for (cx, cy), st in self.turrets.items():
            if not live or min(abs(p.x - cx) for p in live) > 17:
                continue
            st[0] -= dt
            if st[0] <= 0:
                st[0] = TURRET_PERIOD
                x = cx - 0.45 if st[1] < 0 else cx + 0.95
                self.fireballs.append(Fireball(x, cy + st[2], st[1] * FIRE_SPEED))
                self.emit("shoot", x, cy + 0.5)
        alive = []
        for f in self.fireballs:
            f.x += f.vx * dt
            f.life -= dt
            cxm, cym = int(math.floor(f.x + f.w / 2)), int(math.floor(f.y + f.h / 2))
            hit = f.life <= 0 or (self.solid(cxm, cym) and f.y < cym + self.th(cxm, cym)) \
                or any(ov(f, b) for b in self.boxes) \
                or any(ov(f, c) and c.rider is None for c in self.cars)
            if not hit:
                for p in self.players:
                    if p.dead or (f.owner is not None and p.pid == f.owner):
                        continue
                    if ov(f, p.car if p.car else p):
                        if p.invuln <= 0:
                            self.kill(p, "shot" if f.owner is not None else "fire")
                            if f.owner is not None and 0 <= f.owner < len(self.players) and p.dead:
                                self.players[f.owner].score += 1
                        hit = True
                        break
            if not hit and f.owner is not None:
                for s in self.slimes:
                    if s.alive and ov(f, s):
                        s.alive = False
                        self.emit("stomp", s.x + s.w / 2, s.y + s.h / 2)
                        hit = True
                        break
            if hit:
                self.emit("spark", f.x + f.w / 2, f.y + f.h / 2)
            else:
                alive.append(f)
        self.fireballs = alive

    def update_crumble(self, dt):
        bodies = [(p.car if p.car else p) for p in self.players if not p.dead] + self.boxes + self.cars
        for b in bodies:
            if getattr(b, "crouch", False):
                continue                                   # тихий крок не руйнує плити
            if b.on_ground:
                cy = int(math.floor(b.y + b.h + 0.05))
                for cx in range(int(math.floor(b.x)), int(math.floor(b.x + b.w - 1e-9)) + 1):
                    if self.tile(cx, cy) == "=" and (cx, cy) not in self.crumble:
                        self.crumble[(cx, cy)] = CRUMBLE_TIME
        for (cx, cy) in list(self.crumble):
            self.crumble[(cx, cy)] -= dt
            if self.crumble[(cx, cy)] <= 0:
                del self.crumble[(cx, cy)]
                self.set_tile(cx, cy, " ")
                self.emit("crumble", cx + 0.5, cy + 0.5)

    def collect(self, p, cx, cy, ch):
        self.set_tile(cx, cy, " ")
        if ch == "o":
            self.coins += 1
            self.emit("coin", cx + 0.5, cy + 0.5)
        else:
            p.keys += 1
            self.emit("key", cx + 0.5, cy + 0.5)

    def check_player(self, p):
        car = p.car
        b = car if car is not None else p
        if b.y > self.H + 1:
            self.kill(p, "fall")
            return
        for cx, cy in self.cells(b.x, b.y, b.w, b.h):
            ch = self.tile(cx, cy)
            if ch == "^" and ov_rect(b, cx + 0.12, cy + 0.5, 0.76, 0.5):
                self.kill(p, "crash" if car else "spikes")
            elif ch in "!?" and self.pulse_on(ch) and ov_rect(b, cx + 0.12, cy + 0.5, 0.76, 0.5):
                self.kill(p, "crash" if car else "spikes")
            elif ch == "~" and ov_rect(b, cx + 0.05, cy + 0.25, 0.9, 0.75):
                self.kill(p, "lava")
            elif ch in "oK":
                self.collect(p, cx, cy, ch)
            elif ch == "C" and (cx, cy) not in self.flags:
                self.flags.add((cx, cy))
                self.spawn = (cx, cy)
                self.checkpoint_req = True
                self.emit("checkpoint", cx + 0.5, cy + 0.5)
            elif ch == "E":
                if not p.done:
                    self.emit("win", cx + 0.5, cy + 0.5)
                p.done = True
            elif ch == "J" and car is None and p.vy >= 0 and ov_rect(p, cx + 0.1, cy + 0.5, 0.8, 0.5):
                p.vy, p.on_ground, p.coyote = -BOUNCE_V * p.bounce_mult, False, 0.0
                self.pad_hit[(cx, cy)] = self.t
                self.emit("bounce", cx + 0.5, cy + 0.9)
        if p.magnet > 0:
            for cx, cy in self.cells(b.x - p.magnet, b.y - p.magnet, b.w + 2 * p.magnet, b.h + 2 * p.magnet):
                if self.tile(cx, cy) == "o":
                    self.collect(p, cx, cy, "o")
        for cx, cy in self.cells(b.x - 0.1, b.y, b.w + 0.2, b.h):
            if self.tile(cx, cy) == "D":
                if car is not None and abs(car.vx) > 6:
                    self.set_tile(cx, cy, " ")
                    self.emit("door", cx + 0.5, cy + 0.5)
                elif car is None and p.keys > 0:
                    self.set_tile(cx, cy, " ")
                    p.keys -= 1
                    self.emit("door", cx + 0.5, cy + 0.5)
        for s in self.slimes:
            if s.alive and ov(b, s):
                if car is not None:
                    s.alive = False
                    self.emit("stomp", s.x + s.w / 2, s.y + s.h / 2)
                elif p.vy > 0 and p.y + p.h < s.y + 0.45:
                    s.alive = False
                    p.vy = -10.0
                    p.stomps += 1
                    self.emit("stomp", s.x + s.w / 2, s.y + s.h / 2)
                else:
                    self.kill(p, "slime")
                    if p.dead:
                        break
        for bx in self.boxes[:]:
            burned = bx.y > self.H + 3
            for cx, cy in self.cells(bx.x, bx.y, bx.w, bx.h):
                if self.tile(cx, cy) == "~" and ov_rect(bx, cx, cy + 0.3, 1, 0.7):
                    burned = True
            if burned:
                self.boxes.remove(bx)
                self.emit("burn", bx.x + bx.w / 2, bx.y + bx.h / 2)

    def pvp_interactions(self):
        for a in self.players:
            if a.dead or a.invuln > 0:
                continue
            for b in self.players:
                if b is a or b.dead or b.invuln > 0:
                    continue
                if ov(a, b) and a.vy > 1 and a.y + a.h < b.y + 0.5:
                    a.vy = -10.0
                    a.score += 1
                    a.stomps += 1
                    self.emit("stomp", b.x + b.w / 2, b.y)
                    self.kill(b, "stomp")
        for p in self.players:
            if p.score >= self.target and self.winner is None:
                self.winner = p.pid
                self.emit("win", p.x, p.y)

    def update_win(self):
        if self.mode == "solo":
            if self.players[0].done:
                self.won = True
        elif self.mode == "coop":
            if all(p.done for p in self.players):
                self.won = True

    def hint_for(self, p):
        for i, (cx, cy) in enumerate(self.sign_pos):
            if abs(p.x + p.w / 2 - cx - 0.5) < 1.4 and abs(p.y + p.h - cy - 1) < 1.6:
                return i
        return None

    # --- знімок стану для мережі ------------------------------------------------
    def to_state(self):
        r2 = lambda v: round(v, 3)
        return {
            "t": r2(self.t), "won": self.won, "winner": self.winner, "coins": self.coins,
            "pl": [[p.pid, r2(p.x), r2(p.y), r2(p.vx), r2(p.vy), p.facing, int(p.crouch), int(p.walk),
                    int(p.dead), p.reason, p.score, p.keys, int(p.on_ground), p.shield,
                    r2(p.invuln), int(p.done), self.cars.index(p.car) if p.car else -1,
                    r2(p.dead_t)] for p in self.players],
            "bx": [[r2(b.x), r2(b.y)] for b in self.boxes],
            "sl": [[r2(s.x), r2(s.y), s.dir] for s in self.slimes],
            "fb": [[r2(f.x), r2(f.y), f.vx, -1 if f.owner is None else f.owner] for f in self.fireballs],
            "cr": [[r2(c.x), r2(c.y), r2(c.vx), c.rider.pid if c.rider else -1, c.facing] for c in self.cars],
            "gt": [[cx, cy, int(v)] for (cx, cy), v in self.gates.items()],
            "pd": [[cx, cy] for (cx, cy), v in self.plate_down.items() if v],
            "cm": [[cx, cy] for (cx, cy) in self.crumble],
            "fl": [[cx, cy] for (cx, cy) in self.flags],
            "cl": [list(c) for c in self.change_log],
        }

    def apply_state(self, s):
        self.t, self.won, self.winner, self.coins = s["t"], s["won"], s["winner"], s["coins"]
        for row in s["pl"]:
            if row[0] >= len(self.players):
                continue
            p = self.players[row[0]]
            (p.x, p.y, p.vx, p.vy, p.facing, cr, wk, dd, p.reason, p.score, p.keys, og, p.shield,
             p.invuln, dn, car_i, p.dead_t) = row[1:]
            p.crouch, p.walk, p.dead, p.on_ground, p.done = bool(cr), bool(wk), bool(dd), bool(og), bool(dn)
            p.h = CROUCH_H if p.crouch else STAND_H
            p.car = self.cars[car_i] if 0 <= car_i < len(self.cars) else None
        self.boxes = []
        for x, y in s["bx"]:
            b = Box(0, 0)
            b.x, b.y = x, y
            self.boxes.append(b)
        self.slimes = []
        for x, y, d in s["sl"]:
            m = Slime(0, 0)
            m.x, m.y, m.dir = x, y, d
            self.slimes.append(m)
        self.fireballs = []
        for x, y, vx, ow in s["fb"]:
            f = Fireball(x, y, vx, None if ow < 0 else ow, ow >= 0)
            self.fireballs.append(f)
        for i, (x, y, vx, rid, fc) in enumerate(s["cr"]):
            if i < len(self.cars):
                c = self.cars[i]
                c.x, c.y, c.vx, c.facing = x, y, vx, fc
                c.rider = self.players[rid] if 0 <= rid < len(self.players) else None
        self.gates = {(cx, cy): bool(v) for cx, cy, v in s["gt"]}
        self.plate_down = {(cx, cy): True for cx, cy in s["pd"]}
        self.crumble = {(cx, cy): 0.1 for cx, cy in s["cm"]}
        self.flags = {(cx, cy) for cx, cy in s["fl"]}
        for cx, cy, ch in s.get("cl", ()):
            self.grid[cy][cx] = ch



# ----------------------------------------------------------------------------
#  Рівні. Креслимо їх у коді: Cv(ширина) дає печеру з підлогою (рядки 12-13),
#  стелею й стінами; далі ставимо об'єкти за координатами (стовпець, рядок).
#  @ старт  # стіна  = хитка плита  ^ шипи  ~ лава  o монета  K ключ  D двері
#  p/q плити  g/h ворота  $ ящик  S слиз  T/Y турель вліво/вправо
#  C контрольна точка  E портал  i табличка  f смолоскип
# ----------------------------------------------------------------------------
class Cv:
    def __init__(self, w, h=14):
        self.w, self.h = w, h
        self.g = [["."] * w for _ in range(h)]
        self.row(0, 0, w - 1, "#")
        self.col(0, 0, h - 1, "#")
        self.col(w - 1, 0, h - 1, "#")
        self.row(12, 0, w - 1, "#")
        self.row(13, 0, w - 1, "#")

    def put(self, c, r, ch):
        self.g[r][c] = ch

    def row(self, r, c0, c1, ch):
        for c in range(c0, c1 + 1):
            self.g[r][c] = ch

    def col(self, c, r0, r1, ch):
        for r in range(r0, r1 + 1):
            self.g[r][c] = ch

    def rect(self, c0, r0, c1, r1, ch):
        for r in range(r0, r1 + 1):
            self.row(r, c0, c1, ch)

    def pit(self, c0, c1):
        self.rect(c0, 12, c1, 13, ".")

    def lava(self, c0, c1):
        self.row(12, c0, c1, "~")

    def coins(self, *pts):
        for c, r in pts:
            self.put(c, r, "o")

    def rows(self):
        return ["".join(r).replace(".", " ") for r in self.g]

    def crop(self, w):
        """Лишає перші w стовпців і ставить праву стіну."""
        self.g = [r[:w] for r in self.g]
        self.w = w
        self.col(w - 1, 0, self.h - 1, "#")


def level1():
    v = Cv(80)
    # A. перші кроки
    v.put(2, 11, "@"); v.put(4, 11, "i")
    v.coins((7, 10), (8, 9), (9, 10))
    v.row(11, 12, 13, "^")
    v.rect(16, 10, 17, 11, "#"); v.coins((16, 9), (17, 9))
    v.put(19, 11, "C")
    # B. лава й хиткі плити
    v.put(21, 11, "i")
    v.lava(23, 25); v.coins((24, 9))
    v.put(27, 11, "i")
    v.row(12, 29, 36, "="); v.row(13, 29, 36, ".")
    v.coins((31, 10), (33, 10), (35, 10))
    v.put(38, 11, "C")
    # C. ящик біля стіни та слиз
    v.put(41, 11, "i"); v.put(44, 11, "$")
    v.rect(48, 9, 49, 11, "#"); v.coins((48, 8), (49, 8))
    v.put(54, 11, "S"); v.coins((51, 10), (56, 10))
    v.put(58, 11, "#"); v.put(59, 11, "C")
    # D. плита, ворота, вогонь
    v.put(61, 11, "$"); v.put(62, 11, "i")
    v.rect(64, 1, 78, 8, "#")
    v.put(65, 11, "p"); v.put(66, 11, "#"); v.col(71, 9, 11, "g")
    v.coins((67, 9), (69, 9))
    v.put(73, 11, "i"); v.put(76, 11, "E"); v.put(78, 11, "T")
    v.put(66, 8, "f"); v.put(74, 9, "f")
    return v.rows()



def level2():
    v = Cv(80)
    # A. камінці над лавою
    v.put(2, 11, "@"); v.put(3, 11, "i")
    v.lava(5, 17)
    v.rect(6, 11, 7, 11, "#"); v.rect(10, 10, 11, 10, "#"); v.rect(14, 11, 15, 11, "#")
    v.coins((8, 9), (12, 9), (16, 10))
    v.put(19, 11, "C"); v.put(3, 4, "f"); v.put(15, 4, "f")
    # B. ключ на виступі над шипами, двері
    v.put(21, 11, "i")
    v.rect(24, 11, 25, 11, "#")
    v.row(11, 27, 32, "^")
    v.rect(28, 9, 31, 9, "#")
    v.put(29, 8, "K"); v.coins((26, 9), (30, 7))
    v.put(35, 11, "C")
    v.col(38, 1, 10, "#"); v.put(38, 11, "D")
    # C. вогняний коридор: ящик-щит і шахта вгору
    v.put(40, 11, "i"); v.put(42, 11, "$")
    v.row(9, 39, 62, "#"); v.row(9, 54, 56, ".")
    v.rect(57, 10, 62, 11, "#"); v.put(57, 11, "T")
    v.put(46, 10, "f")
    v.coins((50, 8), (52, 8), (55, 7))
    v.put(62, 8, "C")
    # D. хиткі плити над лавою та портал
    v.lava(63, 75)
    v.rect(64, 10, 65, 10, "="); v.rect(68, 10, 69, 10, "="); v.rect(72, 10, 73, 10, "=")
    v.coins((66, 8), (70, 8), (74, 9))
    v.rect(76, 10, 78, 11, "#"); v.put(77, 9, "E")
    return v.rows()



def level3():
    v = Cv(100)
    # A. два ящики, дві плити, двоє воріт
    v.put(2, 11, "@"); v.put(3, 11, "i"); v.put(6, 11, "$")
    v.put(12, 11, "p"); v.put(13, 11, "#")
    v.rect(14, 1, 39, 8, "#"); v.col(16, 9, 11, "g")
    v.put(19, 11, "$"); v.put(26, 11, "q"); v.put(27, 11, "#"); v.col(30, 9, 11, "h")
    v.row(11, 33, 34, "^"); v.put(37, 11, "C")
    v.put(21, 9, "f"); v.put(35, 9, "f"); v.coins((24, 9), (32, 9))
    # B. підйом хиткими плитами, кулі впоперек стрибків
    v.put(41, 11, "i")
    v.lava(44, 56)
    v.rect(46, 10, 47, 10, "="); v.rect(50, 8, 51, 8, "="); v.rect(54, 6, 55, 6, "=")
    v.rect(57, 5, 76, 11, "#"); v.put(57, 7, "T")
    v.coins((48, 8), (52, 6), (56, 3)); v.put(58, 4, "C")
    # C. верхній хід: шипи, слиз, ключ
    v.row(4, 62, 63, "^"); v.put(70, 4, "S"); v.put(73, 4, "K")
    v.coins((62, 2), (63, 2), (70, 2))
    v.put(60, 1, "f")
    # D. двері, міст над лавою, турель
    v.put(80, 11, "C"); v.put(82, 11, "i")
    v.col(88, 1, 10, "#"); v.put(88, 11, "D")
    v.put(89, 11, "i")
    v.lava(91, 95); v.row(11, 91, 95, "=")
    v.put(97, 11, "E"); v.put(99, 10, "T")
    v.coins((93, 9), (97, 9)); v.put(84, 9, "f")
    return v.rows()





# ----------------------------------------------------------------------------
#  Нові ручні рівні 4-7 і арени для PvP
# ----------------------------------------------------------------------------
def level4():
    """Пружини: стрибки через стіну, лаву й вертикальний підйом по ключ."""
    v = Cv(90)
    v.put(2, 11, "@"); v.put(3, 11, "i")
    v.put(8, 11, "J"); v.rect(12, 7, 13, 11, "#"); v.coins((9, 8), (10, 6), (12, 6), (13, 6))
    v.row(11, 18, 19, "^"); v.put(22, 11, "C")
    v.put(25, 11, "i"); v.lava(26, 47)
    for x0 in (28, 35, 42):
        v.rect(x0, 11, x0 + 2, 12, "#")
        v.row(10, x0, x0 + 2, "J")
    v.coins((32, 6), (39, 6), (46, 8))
    v.put(52, 11, "C"); v.put(54, 11, "i")
    v.put(56, 11, "J"); v.rect(58, 7, 62, 7, "#"); v.row(6, 60, 62, "J")
    v.rect(63, 4, 69, 4, "#"); v.put(65, 3, "K"); v.coins((67, 2), (59, 5))
    v.row(11, 57, 71, "^"); v.put(75, 11, "C")
    v.col(77, 1, 10, "#"); v.put(77, 11, "D")
    v.put(82, 11, "S"); v.row(11, 85, 86, "^"); v.put(88, 11, "E")
    v.put(5, 4, "f"); v.put(20, 4, "f"); v.put(80, 4, "f")
    return v.rows()


def level5():
    """Тунелі: Ctrl — присісти. Низькі кулі пролітають над тим, хто присів."""
    v = Cv(92)
    v.put(2, 11, "@"); v.put(3, 11, "i")
    v.rect(8, 1, 19, 10, "#"); v.row(11, 8, 19, "-")
    v.coins((10, 11), (14, 11), (18, 11)); v.put(22, 11, "C")
    v.put(24, 11, "i")
    v.rect(27, 1, 62, 9, "#"); v.put(49, 11, "X")
    v.coins((35, 10), (42, 10), (55, 10)); v.put(53, 11, "C")
    v.put(59, 11, "^")
    v.rect(66, 1, 74, 10, "#"); v.row(11, 66, 74, "-"); v.coins((68, 11), (72, 11))
    v.put(84, 11, "S"); v.put(88, 11, "E")
    v.put(30, 10, "f"); v.put(57, 10, "f")
    return v.rows()


def level6():
    """Вогняна галерея: стовпи-укриття, хиткі плити під вогнем, плита й ворота."""
    v = Cv(100)
    v.put(2, 11, "@"); v.put(3, 11, "i")
    v.rect(6, 1, 35, 8, "#"); v.put(34, 11, "T")
    for x in (10, 16, 22, 28):
        v.put(x, 11, "#")
    v.coins((13, 10), (19, 10), (25, 10)); v.put(38, 11, "C")
    v.put(39, 11, "i"); v.lava(40, 57)
    for x0 in (42, 46, 50, 54):
        v.rect(x0, 10, x0 + 1, 10, "=")
    v.rect(58, 8, 61, 11, "#"); v.put(58, 8, "T")
    v.coins((44, 8), (48, 8), (52, 8)); v.put(64, 11, "C")
    v.put(66, 11, "i"); v.put(68, 11, "$")
    v.rect(72, 1, 92, 8, "#"); v.put(74, 11, "p"); v.put(75, 11, "#"); v.col(80, 9, 11, "g")
    v.put(86, 11, "S"); v.row(11, 88, 89, "^"); v.put(94, 11, "E"); v.put(98, 11, "T")
    v.put(30, 9, "f"); v.put(78, 9, "f"); v.coins((83, 9), (90, 9))
    return v.rows()


def level7():
    """Нічний седан: сідай у машину, розганяйся й стрибай (пробіл). Ящики й двері розбиваєш швидкістю."""
    v = Cv(150)
    v.put(2, 11, "@"); v.put(3, 11, "V"); v.put(7, 11, "i")
    v.put(16, 11, "$"); v.put(17, 11, "$")
    v.pit(26, 28); v.coins((27, 9), (28, 9))
    v.put(33, 11, "C")
    v.row(11, 40, 41, "^"); v.coins((40, 9), (41, 9))
    v.col(52, 1, 10, "#"); v.put(52, 11, "D")
    v.lava(62, 64); v.coins((62, 9), (63, 9)); v.put(68, 11, "C")
    for x in (76, 82, 88):
        v.put(x, 11, "S")
    v.put(96, 11, "C")
    v.row(12, 104, 116, "="); v.row(13, 104, 116, "."); v.coins((108, 10), (112, 10))
    v.put(122, 11, "$"); v.put(123, 11, "$"); v.put(124, 11, "$")
    v.row(11, 130, 131, "^"); v.coins((130, 9), (131, 9)); v.put(136, 11, "C"); v.put(146, 11, "E")
    v.put(12, 4, "f"); v.put(60, 4, "f"); v.put(100, 4, "f")
    return v.rows()


def arena1():
    v = Cv(44)
    for x, y in ((3, 11), (8, 7), (21, 5), (35, 7), (40, 11), (21, 11)):
        v.put(x, y, "@")
    v.rect(6, 8, 11, 8, "#"); v.rect(32, 8, 37, 8, "#"); v.rect(17, 6, 26, 6, "#")
    v.pit(19, 24); v.lava(19, 24)
    v.rect(19, 12, 24, 12, "~"); v.rect(19, 13, 24, 13, "#")
    v.put(1, 11, "J"); v.put(42, 11, "J"); v.put(9, 7, "J") if False else None
    v.row(7, 14, 15, "#"); v.row(7, 28, 29, "#")
    v.put(8, 4, "f"); v.put(35, 4, "f")
    return v.rows()


def arena2():
    v = Cv(52)
    for x, y in ((3, 11), (48, 11), (10, 7), (41, 7), (26, 4), (26, 11)):
        v.put(x, y, "@")
    v.rect(8, 8, 13, 8, "#"); v.rect(38, 8, 43, 8, "#"); v.rect(21, 5, 30, 5, "#")
    v.rect(16, 10, 18, 11, "#"); v.rect(33, 10, 35, 11, "#")
    v.put(1, 11, "J"); v.put(50, 11, "J"); v.put(26, 11, "J")
    v.put(11, 4, "f"); v.put(40, 4, "f")
    return v.rows()



# ----------------------------------------------------------------------------
#  Генератор рівнів: перевірені шматки складаються за числом seed
# ----------------------------------------------------------------------------
class Rng:
    """Власний генератор: дає однакові рівні на будь-якій версії Python."""

    def __init__(self, seed):
        self.s = (seed * 2654435761 + 12345) & 0xFFFFFFFF or 1
        for _ in range(5):
            self.next()

    def next(self):
        s = self.s
        s ^= (s << 13) & 0xFFFFFFFF
        s ^= s >> 17
        s ^= (s << 5) & 0xFFFFFFFF
        self.s = s
        return s

    def randint(self, a, b):
        return a + self.next() % (b - a + 1)

    def choice(self, seq):
        return seq[self.next() % len(seq)]


class Gen:
    def __init__(self, seed, d):
        self.v = Cv(420)
        self.rng, self.d = Rng(seed), d
        self.x = 4
        self.ms, self.hints, self.seen_hint = [], [], set()
        self.channel = 0
        self.crouch = False
        self.v.put(2, 11, "@")

    def hint(self, key, col):
        if key not in self.seen_hint:
            self.seen_hint.add(key)
            self.v.put(col, 11, "i")
            self.hints.append(key)

    def torch(self, x0, x1):
        for c in range(x0 + 5, x1, 13):
            self.v.put(c, 4, "f")


def t_spikes(g, x):
    n = 1 + (1 if g.rng.randint(0, 9) < 3 + 5 * g.d else 0)
    g.v.row(11, x + 3, x + 2 + n, "^")
    g.v.coins((x + 3, 9), (x + 2 + n, 9))
    return x + 3 + n + 3


def t_lavagap(g, x):
    w = 2 + g.rng.randint(0, 1 + int(g.d * 2))
    g.hint("lava", x + 1)
    g.v.lava(x + 3, x + 2 + w)
    g.v.coins((x + 3 + w // 2, 9))
    return x + 3 + w + 3


def t_bridge(g, x):
    L = 5 + g.rng.randint(0, 1 + int(g.d * 3))
    g.hint("crumble", x + 1)
    g.v.row(12, x + 3, x + 2 + L, "="); g.v.row(13, x + 3, x + 2 + L, ".")
    g.v.coins((x + 4, 10), (x + 3 + L // 2, 10))
    return x + 3 + L + 3


def t_step(g, x):
    g.v.rect(x + 4, 10, x + 5, 11, "#")
    g.v.coins((x + 4, 9), (x + 5, 9))
    return x + 4 + 2 + 3


def t_boxwall(g, x):
    g.hint("box", x + 1)
    g.v.put(x + 3, 11, "$")
    g.v.rect(x + 7, 9, x + 8, 11, "#")
    g.v.coins((x + 7, 8), (x + 8, 8))
    return x + 9 + 4


def t_slime(g, x):
    g.hint("slime", x + 2)
    g.v.put(x + 1, 11, "#"); g.v.put(x + 10, 11, "#")
    g.v.put(x + 6, 11, "S")
    g.v.coins((x + 4, 10), (x + 8, 10))
    return x + 11 + 3


def t_plate(g, x):
    ch_p, ch_g = ("p", "g") if g.channel == 0 else ("q", "h")
    g.channel += 1
    g.hint("plate", x + 1)
    g.v.put(x + 2, 11, "$")
    g.v.rect(x + 4, 1, x + 15, 8, "#")
    g.v.put(x + 5, 11, ch_p); g.v.put(x + 6, 11, "#"); g.v.col(x + 11, 9, 11, ch_g)
    g.v.coins((x + 8, 9), (x + 13, 9))
    g.v.put(x + 9, 9, "f")
    return x + 16 + 2


def t_padwall(g, x):
    g.hint("pad", x + 1)
    g.v.put(x + 3, 11, "J")
    g.v.rect(x + 7, 7, x + 8, 11, "#")
    g.v.coins((x + 5, 8), (x + 7, 6), (x + 8, 6))
    return x + 14


def t_stones(g, x):
    n = 2 + (1 if g.d > 0.45 else 0)
    g.hint("springs", x + 1)
    g0 = x + 1
    g.v.lava(g0 + 1, g0 + 1 + 7 * n)
    for i in range(n):
        s0 = g0 + 3 + 7 * i
        g.v.rect(s0, 11, s0 + 2, 12, "#")
        g.v.row(10, s0, s0 + 2, "J")
        g.v.coins((s0 + 3 + 0, 6))
    return g0 + 1 + 7 * n + 4


def t_keydoor(g, x):
    g.hint("keydoor", x + 1)
    g.v.rect(x + 4, 11, x + 5, 11, "#")
    g.v.row(11, x + 7, x + 12, "^")
    g.v.row(9, x + 8, x + 11, "#")
    g.v.put(x + 9, 8, "K"); g.v.coins((x + 6, 9), (x + 10, 7))
    g.v.col(x + 18, 1, 10, "#"); g.v.put(x + 18, 11, "D")
    g.ms.append(("key", x + 9, 8)); g.ms.append(("door", x + 18, 11))
    return x + 18 + 4


def t_crouch(g, x):
    L = 6 + g.rng.randint(0, 2 + int(g.d * 4))
    g.hint("crouch", x + 1)
    g.v.rect(x + 3, 1, x + 2 + L, 10, "#"); g.v.row(11, x + 3, x + 2 + L, "-")
    g.v.coins((x + 5, 11), (x + 2 + L - 2, 11))
    g.crouch = True
    return x + 3 + L + 3


def t_cover(g, x):
    n = 2 + g.rng.randint(0, 1 + int(g.d * 2))
    g.hint("cover", x + 1)
    end = x + 1 + 6 * n + 5
    g.v.rect(x + 1, 1, end, 8, "#")
    for i in range(n):
        g.v.put(x + 1 + 4 + 6 * i, 11, "#")
    g.v.put(end - 1, 11, "T")
    g.v.coins((x + 8, 10))
    g.torch(x + 1, end)
    return end + 4


def t_lowfire(g, x):
    L = 14 + g.rng.randint(0, 4)
    g.hint("lowfire", x + 1)
    g.v.rect(x + 2, 1, x + 1 + L, 9, "#")
    g.v.put(x + 2 + L // 2, 11, "X")
    g.v.coins((x + 5, 10), (x + L - 3, 10))
    g.crouch = True
    return x + 2 + L + 3


def t_crumblefire(g, x):
    n = 3 + (1 if g.d > 0.5 else 0)
    g.hint("platfire", x + 1)
    x0 = x
    g.v.lava(x0 + 1, x0 + 2 + 4 * n)
    for i in range(n):
        g.v.rect(x0 + 3 + 4 * i, 10, x0 + 4 + 4 * i, 10, "=")
        g.v.coins((x0 + 3 + 4 * i, 8))
    p0 = x0 + 3 + 4 * n
    g.v.rect(p0, 8, p0 + 3, 11, "#"); g.v.put(p0, 8, "T")
    return p0 + 4 + 3



def t_stairs(g, x):
    g.hint("spikes", x + 1) if False else None
    g.v.rect(x + 3, 11, x + 4, 11, "#")
    g.v.rect(x + 6, 10, x + 7, 11, "#")
    g.v.rect(x + 9, 11, x + 10, 11, "#")
    g.v.put(x + 5, 11, "^"); g.v.put(x + 8, 11, "^")
    g.v.coins((x + 3, 9), (x + 6, 8), (x + 10, 9))
    return x + 10 + 4


def t_islands(g, x):
    n = 3 + (1 if g.d > 0.5 else 0)
    g.hint("lava", x + 1)
    g0 = x + 1
    g.v.lava(g0 + 1, g0 + 5 * n + 2)
    for i in range(n):
        s0 = g0 + 3 + 5 * i
        g.v.rect(s0, 11, s0 + 2, 12, "#")
        g.v.coins((s0 + 1, 9))
    return g0 + 5 * n + 3 + 3


def t_twoslimes(g, x):
    g.hint("slime", x + 2)
    g.v.put(x + 1, 11, "#"); g.v.put(x + 14, 11, "#")
    g.v.put(x + 6, 11, "S"); g.v.put(x + 10, 11, "S")
    g.v.coins((x + 4, 10), (x + 8, 9), (x + 12, 10))
    return x + 15 + 3


def t_padspikes(g, x):
    g.hint("pad", x + 1)
    g.v.put(x + 3, 11, "J")
    g.v.rect(x + 7, 7, x + 8, 11, "#")
    g.v.row(11, x + 9, x + 10, "^")
    g.v.coins((x + 5, 8), (x + 7, 6), (x + 10, 9))
    return x + 15

def t_icespikes(g, x):
    g.hint("ice", x + 1)
    L = 14 + g.rng.randint(0, 3)
    g.v.row(12, x + 2, x + 1 + L, "I")
    m = x + 2 + L // 2
    g.v.row(11, m, m + g.rng.randint(0, 1), "^")
    g.v.coins((m - 2, 9), (m + 1, 8), (m + 3, 9))
    return x + 2 + L + 3


def t_iceislands(g, x):
    g.hint("ice", x + 1)
    n = 3 + (1 if g.d > 0.9 else 0)
    g0 = x + 1
    g.v.lava(g0 + 1, g0 + 7 * n + 2)
    for i in range(n):
        s0 = g0 + 3 + 7 * i
        g.v.row(12, s0, s0 + 4, "I")
        g.v.coins((s0 + 2, 9))
    return g0 + 7 * n + 3 + 3


def t_iceslime(g, x):
    g.hint("ice", x + 1)
    g.v.row(12, x + 2, x + 12, "I")
    g.v.put(x + 2, 11, "#"); g.v.put(x + 12, 11, "#")
    g.v.put(x + 7, 11, "S")
    g.v.coins((x + 5, 10), (x + 9, 10))
    return x + 13 + 3


def t_beltspikes(g, x):
    g.hint("belt", x + 1)
    g.v.row(12, x + 2, x + 10, ">")
    g.v.row(11, x + 11, x + 12, "^")
    g.v.coins((x + 6, 10), (x + 11, 9), (x + 12, 9))
    return x + 13 + 3


def t_beltback(g, x):
    g.hint("belt", x + 1)
    g.v.row(12, x + 2, x + 9, "<")
    g.v.lava(x + 10, x + 12 + g.rng.randint(0, 1))
    g.v.coins((x + 5, 10), (x + 11, 9))
    return x + 16 + 3


def t_beltlava(g, x):
    g.hint("belt", x + 1)
    g.v.row(12, x + 2, x + 9, ">")
    g.v.lava(x + 10, x + 13)
    g.v.coins((x + 6, 10), (x + 11, 8))
    return x + 14 + 4


def t_beltice(g, x):
    g.hint("belt", x + 1)
    g.v.row(12, x + 2, x + 7, ">")
    g.v.row(12, x + 8, x + 15, "I")
    g.v.row(11, x + 16, x + 17, "^")
    g.v.coins((x + 5, 10), (x + 11, 10), (x + 16, 9), (x + 17, 9))
    return x + 18 + 3


def t_pulserow(g, x):
    g.hint("pulse", x + 1)
    g.v.row(11, x + 3, x + 5, "!")
    g.v.row(11, x + 7, x + 9, "?")
    g.v.row(11, x + 11, x + 13, "!")
    g.v.coins((x + 4, 9), (x + 8, 9), (x + 12, 9))
    return x + 14 + 3


def t_pulsepair(g, x):
    g.hint("pulse", x + 1)
    L = 5 + g.rng.randint(0, 1)
    g.v.row(11, x + 4, x + 3 + L, "!")
    g.v.rect(x + 4, 1, x + 3 + L, 9, "#")
    g.v.coins((x + 5, 10), (x + L + 1, 10))
    return x + 4 + L + 3


def t_lavapulse(g, x):
    g.hint("pulse", x + 1)
    L = 8
    g.v.lava(x + 2, x + 1 + L)
    g.v.row(12, x + 2, x + 1 + L, "=")
    g.v.row(13, x + 2, x + 1 + L, ".")
    g.v.row(12, x + 2, x + 1 + L, "=")
    g.v.row(11, x + 5, x + 6, "!")
    g.v.coins((x + 3, 10), (x + 8, 10))
    return x + 2 + L + 3


NEW_TEMPLATES = {
    "icespikes": t_icespikes, "iceislands": t_iceislands, "iceslime": t_iceslime, "beltspikes": t_beltspikes,
    "beltback": t_beltback, "beltlava": t_beltlava, "beltice": t_beltice, "pulserow": t_pulserow,
    "pulsepair": t_pulsepair, "lavapulse": t_lavapulse,
}
NEWT = list(NEW_TEMPLATES)

TEMPLATES = {
    "stairs": t_stairs, "islands": t_islands, "twoslimes": t_twoslimes, "padspikes": t_padspikes,
    "spikes": t_spikes, "lavagap": t_lavagap, "bridge": t_bridge, "step": t_step,
    "boxwall": t_boxwall, "slime": t_slime, "plate": t_plate, "padwall": t_padwall,
    "stones": t_stones, "keydoor": t_keydoor, "crouch": t_crouch, "cover": t_cover,
    "lowfire": t_lowfire, "crumblefire": t_crumblefire,
}
TEMPLATES.update(NEW_TEMPLATES)
TIERS = [
    ["spikes", "lavagap", "bridge", "step", "boxwall", "slime", "stairs", "islands"],
    ["plate", "padwall", "crouch", "stones", "twoslimes", "padspikes"],
    ["keydoor", "cover", "crumblefire", "lowfire"],
]


OLD_SLOTS = 72                       # ці рівні вже перевірені, їхній вигляд не міняється
NSLOTS = 192


def gen_level(slot, seed, sections=None, d=None):
    """slot 0..41 — номер серед згенерованих (задає складність), seed — варіант."""
    new = slot >= OLD_SLOTS
    if d is None:
        d = 0.5 + 0.9 * (slot - OLD_SLOTS) / (NSLOTS - OLD_SLOTS - 1.0) if new else slot / (OLD_SLOTS - 1.0)
    g = Gen(seed, d)
    n = sections or (5 + int(d * 4) if new else 4 + int(d * 4))
    pool = list(TIERS[0])
    if d > 0.12: pool += TIERS[1]
    if d > 0.45: pool += TIERS[2]
    if new:
        pool = list(TIERS[1] + TIERS[2] + TIERS[0][4:]) + NEWT * 3
    used, last, count = {}, None, 0
    for i in range(n):
        name = g.rng.choice(pool)
        for _ in range(12):
            if name != last and used.get(name, 0) < 1:
                break
            name = g.rng.choice(pool)
        # у кожному рівні — хоч один «особливий» шматок
        if i == 1 and not any(used.get(k) for k in TIERS[1] + TIERS[2]) and d > 0.12:
            name = g.rng.choice(TIERS[1] + (TIERS[2] if d > 0.45 else []))
        x0 = g.x
        g.x = TEMPLATES[name](g, g.x)
        used[name] = used.get(name, 0) + 1
        last = name
        count += 1
        g.torch(x0, g.x)
        if count % 2 == 0 and i < n - 1:
            g.v.put(g.x + 1, 11, "C"); g.ms.append(("flag", g.x + 1, 11))
            g.x += 3
        else:
            g.x += 2
    g.v.put(g.x + 2, 11, "E"); g.ms.append(("won", g.x + 2, 11))
    g.v.crop(g.x + 6)
    # підписи мають іти в порядку стовпців
    return g.v.rows(), g.hints, g.ms, g.crouch



# ----------------------------------------------------------------------------
#  Дані: теми світів, тексти (укр/англ), скіни
# ----------------------------------------------------------------------------
THEMES = [
    {"name": ("Печери", "Caves"), "pal": {}, "bg": ("#14121f", "#1b1830", "#221e3b")},
    {"name": ("Ліс", "Forest"),
     "pal": {"w": "#4f6f5a", "x": "#26392f", "y": "#7fa58a", "m": "#9be04f", "M": "#5aa02f", "n": "#d4f58a"},
     "bg": ("#0f1a14", "#15251c", "#1b3025")},
    {"name": ("Жар", "Embers"),
     "pal": {"w": "#7a4a47", "x": "#3a2022", "y": "#a8706a", "m": "#d98e3d", "M": "#9c5a1c", "n": "#f4bd6e"},
     "bg": ("#1d1012", "#2a1618", "#361c1f")},
    {"name": ("Крига", "Ice"),
     "pal": {"w": "#5a7a96", "x": "#2b3f55", "y": "#9fc3dd", "m": "#cfe9f7", "M": "#8fb6d0", "n": "#ffffff"},
     "bg": ("#0e1822", "#14222f", "#1a2c3c")},
    {"name": ("Пустеля", "Desert"),
     "pal": {"w": "#8c7a54", "x": "#4a3f27", "y": "#bda677", "m": "#a89a4f", "M": "#7a6e35", "n": "#d8cc84"},
     "bg": ("#1c1710", "#272015", "#31291b")},
    {"name": ("Безодня", "Void"),
     "pal": {"w": "#4a4560", "x": "#1c1a2b", "y": "#6e6890", "m": "#8a5cf0", "M": "#5b36b0", "n": "#c4a8ff"},
     "bg": ("#0b0a14", "#110f1f", "#17142b")},
]

# (поле, колір шапки r, R, туніки u, U, шкіри s, чобіт D)
def _sk(r, R, u, U, s="#f2c7a0", D="#5a3718"):
    return {"r": r, "R": R, "u": u, "U": U, "s": s, "D": D}


SKINS = [
    # id, назва (укр, англ), рідкість 0-3, палітра, умова (тип, число)
    {"n": ("Класичний", "Classic"), "rar": 0, "pal": _sk("#e5484d", "#a02a30", "#4a86c8", "#2b5a91"), "cond": ("default", 0)},
    {"n": ("Жар", "Ember"), "rar": 0, "pal": _sk("#ff9f1c", "#c9700a", "#e5484d", "#a02a30"), "cond": ("levels", 3)},
    {"n": ("Лісовик", "Woodsman"), "rar": 0, "pal": _sk("#5fcf84", "#2f8f55", "#8a5a2b", "#5a3718"), "cond": ("levels", 8)},
    {"n": ("Океан", "Ocean"), "rar": 1, "pal": _sk("#4a86c8", "#2b5a91", "#2fb9b3", "#1d7f7a"), "cond": ("coins", 100)},
    {"n": ("Тінь", "Shadow"), "rar": 1, "pal": _sk("#3a3350", "#221e3b", "#2a2540", "#16132a", "#8a84a3", "#0e0c18"), "cond": ("flawless", 5)},
    {"n": ("Слизький", "Slimey"), "rar": 1, "pal": _sk("#6fd36f", "#3b9a4c", "#3b9a4c", "#256b31", "#c8ffc8"), "cond": ("stomps", 25)},
    {"n": ("Золотий", "Golden"), "rar": 2, "pal": _sk("#ffd166", "#c9951f", "#ffd166", "#c9951f", "#fff1b0", "#8a5a2b"), "cond": ("grades_s", 3)},
    {"n": ("Крижаний", "Frosty"), "rar": 1, "pal": _sk("#cfe9f7", "#8fb6d0", "#5a7a96", "#2b4a66", "#e6f5ff"), "cond": ("levels", 20)},
    {"n": ("Неон", "Neon"), "rar": 2, "pal": _sk("#ff4fd8", "#b0239a", "#2ff3e0", "#12a597", "#ffe6fb"), "cond": ("plevel", 8)},
    {"n": ("Королівський", "Royal"), "rar": 2, "pal": _sk("#b388ff", "#7e57c2", "#ffd166", "#c9951f", "#f2c7a0", "#3b1e6b"), "cond": ("world1", 8)},
    {"n": ("Привид", "Ghost"), "rar": 1, "pal": _sk("#e6e1f5", "#b8b2cc", "#f4f1ff", "#c8c2dc", "#ffffff", "#9a94b0"), "cond": ("deaths", 50)},
    {"n": ("Гонщик", "Racer"), "rar": 2, "pal": _sk("#ffffff", "#c7c9d6", "#e5484d", "#a02a30", "#f2c7a0", "#1a1a24"), "cond": ("race_wins", 3)},
    {"n": ("Дуелянт", "Duelist"), "rar": 2, "pal": _sk("#e5484d", "#7a1d22", "#1a1a24", "#0e0c18", "#f2c7a0", "#e5484d"), "cond": ("pvp_wins", 3)},
    {"n": ("Водій", "Driver"), "rar": 1, "pal": _sk("#1a1a24", "#0e0c18", "#8fd3ff", "#5aa0c9", "#f2c7a0", "#1a1a24"), "cond": ("car", 1)},
    {"n": ("Веселка", "Rainbow"), "rar": 3, "pal": None, "cond": ("grades_s", 10)},
    {"n": ("Легенда", "Legend"), "rar": 3, "pal": _sk("#ffd166", "#ff7a2f", "#7e57c2", "#3b1e6b", "#fff1b0", "#c9951f"), "cond": ("levels", 80)},
]
RAINBOW = [_sk(a, b, c, d) for a, b, c, d in (
    ("#ff4d4d", "#b02a2a", "#ffb347", "#c9700a"), ("#ffd166", "#c9951f", "#6fd36f", "#3b9a4c"),
    ("#6fd36f", "#3b9a4c", "#4a86c8", "#2b5a91"), ("#4a86c8", "#2b5a91", "#b388ff", "#7e57c2"),
    ("#b388ff", "#7e57c2", "#ff4fd8", "#b0239a"), ("#ff4fd8", "#b0239a", "#ff4d4d", "#b02a2a"))]
RARITY = [("Звичайний", "Common"), ("Рідкісний", "Rare"), ("Епічний", "Epic"), ("Легендарний", "Legendary")]
RARITY_XP = [40, 90, 160, 320]
RARITY_COL = ["#c9cfe6", "#4a86c8", "#b388ff", "#ffd166"]
SKIN_COND = {
    "levels": ("Пройди рівнів: %d", "Complete %d levels"),
    "coins": ("Збери монет за весь час: %d", "Collect %d coins in total"),
    "flawless": ("Пройди %d рівнів без жодної смерті", "Finish %d levels without dying"),
    "stomps": ("Розчави слизів: %d", "Stomp %d slimes"),
    "grades_s": ("Отримай оцінку S на %d рівнях", "Get an S grade on %d levels"),
    "plevel": ("Досягни рівня гравця %d", "Reach player level %d"),
    "world1": ("Пройди перші %d рівнів", "Complete the first %d levels"),
    "deaths": ("Помри %d разів (втішний приз)", "Die %d times (consolation prize)"),
    "race_wins": ("Виграй перегони онлайн: %d", "Win %d online races"),
    "pvp_wins": ("Виграй PvP-матчі: %d", "Win %d PvP matches"),
    "car": ("Пройди рівень із седаном", "Finish the sedan level"),
    "default": ("Є від початку", "Available from the start"),
}

UPGRADES = [  # id, макс. рівень, назва, опис
    ("speed", 5, ("Швидкість", "Speed"), ("+3% до швидкості бігу за рівень", "+3% run speed per level")),
    ("coyote", 5, ("Запас стрибка", "Coyote time"), ("Можна стрибнути трохи пізніше після краю", "Jump a bit later after leaving a ledge")),
    ("magnet", 3, ("Магніт", "Magnet"), ("Монети притягуються здалеку", "Coins are picked up from afar")),
    ("shield", 3, ("Щит", "Shield"), ("Витримує шипи, кулі й слиз: зарядів на рівень", "Survives spikes, fireballs and slimes: charges per level")),
    ("luck", 5, ("Досвід", "Wisdom"), ("+10% досвіду за рівень", "+10% XP per level")),
    ("jump", 5, ("Сила стрибка", "Jump power"), ("+2% висоти стрибка за рівень", "+2% jump height per level")),
    ("sprint", 5, ("Спринт", "Sprint"), ("+3% до швидкості спринту за рівень", "+3% sprint speed per level")),
    ("air", 3, ("Керування в повітрі", "Air control"), ("Легше міняти напрям у стрибку", "Easier to steer in mid-air")),
    ("buffer", 5, ("Буфер стрибка", "Jump buffer"), ("Натиснутий завчасно стрибок спрацює пізніше", "A jump pressed early still counts")),
    ("spring", 5, ("Пружини", "Springs"), ("+4% сили відскоку від пружин за рівень", "+4% spring pad bounce per level")),
]

HINT_TEXT = {
    "ice": ("Лід! Тут слизько: розганяєшся й гальмуєш довго. Стрибай завчасно.", "Ice! Slippery: you speed up and stop slowly. Jump early."),
    "belt": ("Конвеєр везе тебе вбік. Біжи проти стрічки або стрибай вчасно.", "Conveyor belts carry you along. Run against them or jump in time."),
    "pulse": ("Червоні шипи висуваються по черзі. Чекай, поки сховаються (і ! і ? чергуються).", "Red spikes pop out in turns. Wait until they retract (the two kinds alternate)."),
    "move": ("← → або A D — іти. Пробіл — стрибок. Ctrl — присісти (можна бігти), Shift — спринт.", "← → or A D to move. Space to jump. Ctrl crouches (you can still run), Shift sprints."),
    "lava": ("Лава вбиває. Розбіжись і стрибни!", "Lava kills. Take a run-up and jump!"),
    "crumble": ("Хиткі плити падають. Не зупиняйся! У присіді ступаєш тихо, і вони не падають.", "Crumbling tiles fall. Keep moving! Crouch = quiet steps, they won't fall."),
    "box": ("Ящик можна штовхати. Підштовхни до стіни, залізь і стрибни.", "Boxes can be pushed. Shove it to the wall, climb on and jump."),
    "plate": ("Став ящик на плиту — ворота відчиняться.", "Put a box on the plate to open the gate."),
    "fire": ("Кулі летять низько. Стрибни над ними!", "Fireballs fly low. Jump over them!"),
    "stones": ("Стрибай по камінцях. Лава — смерть.", "Hop across the stones. Lava is death."),
    "key": ("Двері замкнені. Ключ угорі, а внизу шипи!", "The door is locked. The key is up there, spikes below!"),
    "shield": ("Турель стріляє вздовж коридору. Ящик — твій щит: підштовхни його до кінця й залізь.", "The turret fires down the corridor. The box is your shield: push it to the end and climb."),
    "twoplates": ("Ящик на плиту — ворота відчиняться. Ворот і плит тут двоє.", "Box on plate opens the gate. There are two of each."),
    "timing": ("Кулі летять упоперек стрибків. Вибери момент.", "Fireballs cross your jumps. Pick your moment."),
    "keydoor3": ("Двері відчиняє ключ. Не забув його нагорі?", "A key opens the door. Did you grab the one upstairs?"),
    "bridgefire": ("Міст кришиться, а турель стріляє. Не барись і стрибай над кулею!", "The bridge crumbles and the turret fires. Hurry and jump the fireball!"),
    "spring1": ("Пружина підкидає високо. Біжи на неї!", "Springs launch you high. Run onto it!"),
    "springs": ("Пружини перекидають через лаву. Тримай → і не зупиняйся.", "Springs carry you over lava. Hold → and keep going."),
    "spring2": ("Ключ нагорі: пружина, ще пружина. Внизу шипи.", "The key is up high: spring, then another spring. Spikes below."),
    "pad": ("Пружина підкидає високо. Біжи на неї!", "Springs launch you high. Run onto it!"),
    "crouch": ("Ctrl — присісти. Присівши, пролізеш під низькою стелею.", "Hold Ctrl to crouch and crawl under low ceilings."),
    "lowfire": ("Ця куля летить на рівні голови. Присядь (Ctrl), і вона пролетить над тобою.", "This fireball flies at head height. Crouch (Ctrl) and it passes over you."),
    "cover": ("Ховайся за стовпами: куля б'ється об камінь.", "Hide behind pillars: fireballs shatter on stone."),
    "platfire": ("Хиткі плити під вогнем. Стрибай між кулями.", "Crumbling tiles under fire. Jump between the fireballs."),
    "slime": ("Стрибни на слиз зверху — і він розчавлений.", "Jump on top of a slime to squash it."),
    "keydoor": ("Ключ на виступі, двері далі. Не впади на шипи.", "Key on the ledge, door further on. Don't fall on the spikes."),
    "car": ("Ти в седані! ← → — газ, Пробіл — стрибок, E — вийти. Ящики й двері розбиває швидкість, слизи — під колесами.", "You're in the sedan! ← → drive, Space hops, E exits. Speed smashes boxes and doors, slimes go under the wheels."),
}


SKINS += [
    {"n": ("Кіт", "Cat"), "rar": 0, "fur": "cat", "pal": _sk("#e8943a", "#b86a1c", "#4a86c8", "#2b5a91", "#fff0d6", "#5a3718"), "cond": ("coins", 50)},
    {"n": ("Лис", "Fox"), "rar": 1, "fur": "fox", "pal": _sk("#ee6a2a", "#a8400f", "#f4ecd8", "#c9bfa6", "#ffe9d0", "#2a1a10"), "cond": ("levels", 12)},
    {"n": ("Вовк", "Wolf"), "rar": 2, "fur": "wolf", "pal": _sk("#8a93a6", "#555d70", "#3a3f52", "#242836", "#d6dbe6", "#16181f"), "cond": ("grades_s", 6)},
    {"n": ("Зайчик", "Bunny"), "rar": 1, "fur": "bunny", "pal": _sk("#f4f1ff", "#c8c2dc", "#ff8fc7", "#c9578f", "#ffd6ea", "#9a94b0"), "cond": ("stomps", 60)},
]


# --- деталізація скінів: головний убір, обличчя, додатки (див. p1c_skins.py) -------------
_SPEC_BY_NAME = {
    "Класичний": {"hat": "cap", "extra": ("emblem",)},
    "Жар": {"hat": "hair", "extra": ("emblem",), "acc": "#ffd166"},
    "Лісовик": {"hat": "hood", "extra": ("scarf",), "acc": "#c9951f"},
    "Океан": {"hat": "bandana", "extra": ("emblem",), "acc": "#e5484d"},
    "Тінь": {"hat": "hood", "extra": ("mask", "scarf"), "acc": "#b02a55", "eye": "#ff3b5c"},
    "Слизький": {"hat": "hair", "extra": ("visor",), "acc": "#2ff3e0"},
    "Золотий": {"hat": "crown", "extra": ("emblem",), "acc": "#e5484d"},
    "Крижаний": {"hat": "beanie", "extra": ("scarf",), "acc": "#4a86c8"},
    "Неон": {"hat": "hair", "extra": ("visor", "emblem"), "acc": "#2ff3e0"},
    "Королівський": {"hat": "crown", "extra": ("cape", "emblem"), "acc": "#b02a2a"},
    "Привид": {"hat": "ghost"},
    "Гонщик": {"hat": "helmet", "extra": ("visor", "emblem"), "acc": "#e5484d"},
    "Дуелянт": {"hat": "tricorn", "extra": ("patch", "cape"), "acc": "#7a1d22"},
    "Водій": {"hat": "cap", "extra": ("glasses",)},
    "Веселка": {"hat": "headband", "extra": ("scarf", "emblem"), "acc": "#ff4fd8"},
    "Легенда": {"hat": "horns", "extra": ("wings", "cape", "emblem"), "acc": "#ff7a2f"},
    "Кіт": {"fur": "cat"}, "Лис": {"fur": "fox"}, "Вовк": {"fur": "wolf"}, "Зайчик": {"fur": "bunny"},
}
for _s in SKINS:
    _s["spec"] = dict(_SPEC_BY_NAME.get(_s["n"][0], {"hat": "cap"}))

SKINS += [
    {"n": ("Тигр", "Tiger"), "rar": 1, "spec": {"fur": "tiger"}, "pal": _sk("#f0a030", "#3a2410", "#2fb9b3", "#1d7f7a", "#fff4dc", "#3a2410"), "cond": ("levels", 25)},
    {"n": ("Панда", "Panda"), "rar": 1, "spec": {"fur": "panda"}, "pal": _sk("#f4f4f4", "#c8c8d0", "#6fd36f", "#3b9a4c", "#ffffff", "#1a1a20"), "cond": ("coins", 400)},
    {"n": ("Хаскі", "Husky"), "rar": 1, "spec": {"fur": "husky", "eye": "#2a6fb8"}, "pal": _sk("#eef2f8", "#59647a", "#e5484d", "#a02a30", "#ffffff", "#3a3f52"), "cond": ("stomps", 120)},
    {"n": ("Єнот", "Raccoon"), "rar": 2, "spec": {"fur": "raccoon"}, "pal": _sk("#9aa0ad", "#585e6e", "#e8943a", "#b86a1c", "#e8ebf2", "#22242e"), "cond": ("flawless", 10)},
    {"n": ("Олень", "Deer"), "rar": 1, "spec": {"fur": "deer"}, "pal": _sk("#b87a44", "#7a4a24", "#6f9f4a", "#4a6f2f", "#f4e4c8", "#4a2e18"), "cond": ("plevel", 12)},
    {"n": ("Дракончик", "Dragon"), "rar": 3, "spec": {"fur": "dragon", "eye": "#c9300a"}, "pal": _sk("#4fae6a", "#2f7a48", "#7e57c2", "#4b2f8a", "#e8e0a8", "#2f3a2a"), "cond": ("grades_s", 20)},
    {"n": ("Лев", "Lion"), "rar": 2, "spec": {"fur": "lion"}, "pal": _sk("#e0b050", "#8a5a1c", "#c0392b", "#8a2418", "#f6dca0", "#5a3718"), "cond": ("levels", 60)},
    {"n": ("Пантера", "Panther"), "rar": 2, "spec": {"fur": "panther", "eye": "#3a2a00"}, "pal": _sk("#2a2838", "#14121f", "#b388ff", "#7e57c2", "#4a4660", "#0e0c18"), "cond": ("pvp_wins", 8)},
    {"n": ("Лицар", "Knight"), "rar": 2, "spec": {"hat": "helmet", "extra": ("armor", "cape"), "acc": "#c0392b"}, "pal": _sk("#aab3c8", "#6c7590", "#7d86a0", "#4f5873", "#f2c7a0", "#3a3f52"), "cond": ("levels", 35)},
    {"n": ("Маг", "Wizard"), "rar": 2, "spec": {"hat": "wizard", "extra": ("stars", "beard"), "acc": "#ffd166"}, "pal": _sk("#5b3fa8", "#3b2678", "#5b3fa8", "#3b2678", "#f2c7a0", "#3a2a18"), "cond": ("plevel", 15)},
    {"n": ("Ніндзя", "Ninja"), "rar": 2, "spec": {"hat": "hood", "extra": ("mask", "scarf"), "acc": "#e5484d"}, "pal": _sk("#262338", "#15131f", "#262338", "#15131f", "#e0b890", "#0e0c18"), "cond": ("race_wins", 8)},
    {"n": ("Пірат", "Pirate"), "rar": 2, "spec": {"hat": "tricorn", "extra": ("patch", "beard"), "acc": "#e5484d"}, "pal": _sk("#25222f", "#14121f", "#a02a30", "#6a1c20", "#f2c7a0", "#3a2418"), "cond": ("coins", 800)},
    {"n": ("Космонавт", "Astronaut"), "rar": 2, "spec": {"face": "astro", "hat": "none", "extra": ("pack", "emblem"), "acc": "#8fd3ff"}, "pal": _sk("#ffffff", "#c8cbd8", "#f4f4f8", "#b4b8c8", "#f2c7a0", "#7a8094"), "cond": ("levels", 40)},
    {"n": ("Робот", "Robot"), "rar": 2, "spec": {"face": "robot", "hat": "none", "extra": ("emblem",), "acc": "#2ff3e0"}, "pal": _sk("#8a93a6", "#555d70", "#e5484d", "#a02a30", "#c7cbd6", "#2a2d3a"), "cond": ("stomps", 250)},
    {"n": ("Вікінг", "Viking"), "rar": 1, "spec": {"hat": "viking", "extra": ("beard", "emblem"), "acc": "#c9951f"}, "pal": _sk("#9aa0b0", "#5f6578", "#8a5a2b", "#5a3718", "#f2c7a0", "#3a2418"), "cond": ("deaths", 150)},
    {"n": ("Самурай", "Samurai"), "rar": 2, "spec": {"hat": "kabuto", "extra": ("mask", "armor"), "acc": "#e5484d"}, "pal": _sk("#a02a30", "#601418", "#b02a2a", "#6a1c20", "#f2c7a0", "#26202a"), "cond": ("grades_s", 12)},
    {"n": ("Гарбуз", "Pumpkin"), "rar": 1, "spec": {"face": "pumpkin", "hat": "none", "extra": ("emblem",)}, "pal": _sk("#f08a1c", "#a8540a", "#3a2a4a", "#241a30", "#f08a1c", "#26202a"), "cond": ("deaths", 300)},
    {"n": ("Скелет", "Skeleton"), "rar": 1, "spec": {"face": "skull", "hat": "none", "extra": ("ribs",), "acc": "#ff4040"}, "pal": _sk("#e6e1d0", "#b8b2a0", "#2a2540", "#16132a", "#e6e1d0", "#2a2540"), "cond": ("world1", 20)},
]

SKINS += [
    {"n": ("Сніжний лис", "Snow fox"), "rar": 2, "spec": {"fur": "fox", "eye": "#2a6fb8"}, "pal": _sk("#f4f8ff", "#9fb4d0", "#4a86c8", "#2b5a91", "#ffffff", "#4a5a78"), "cond": ("levels", 45)},
    {"n": ("Сіамець", "Siamese"), "rar": 1, "spec": {"fur": "cat", "eye": "#2a6fb8"}, "pal": _sk("#f2e2c4", "#5a3c28", "#c0392b", "#8a2418", "#f8eedc", "#5a3c28"), "cond": ("coins", 1200)},
    {"n": ("Червона панда", "Red panda"), "rar": 2, "spec": {"fur": "raccoon"}, "pal": _sk("#d4602a", "#7a2e12", "#2fb9b3", "#1d7f7a", "#fff1dc", "#2a1a10"), "cond": ("stomps", 400)},
]


# --- ще багато скінів (людські, фурі, дивні) --------------------------------------------------
_NEW = [  # (укр, англ, spec, (r, R, u, U, s, D))
    ("Мисливець", "Hunter", {"hat": "cap", "extra": ("pack",)}, ("#3f8f4f", "#276a35", "#8a5a2b", "#5a3718", "#f2c7a0", "#3a2210")),
    ("Шахтар", "Miner", {"hat": "helmet", "extra": ("emblem",), "acc": "#ffd166"}, ("#f2c14e", "#b8871e", "#4a5a78", "#2e3a52", "#e0b08a", "#2a2018")),
    ("Кухар", "Chef", {"hat": "beanie", "extra": ("emblem",), "acc": "#e5484d"}, ("#f4f4f8", "#c8ccd8", "#f4f4f8", "#c8ccd8", "#f2c7a0", "#3a2a22")),
    ("Лікар", "Doctor", {"hat": "cap", "extra": ("glasses", "emblem"), "acc": "#e5484d"}, ("#e8f0ff", "#aebbd6", "#f4f8ff", "#c0cce0", "#f2c7a0", "#2a3a5a")),
    ("Детектив", "Detective", {"hat": "cap", "extra": ("glasses",), "acc": "#c9951f"}, ("#7a6a52", "#4a3e2e", "#8a7a62", "#5a4e3a", "#f2c7a0", "#2a2018")),
    ("Пожежник", "Firefighter", {"hat": "helmet", "extra": ("emblem",), "acc": "#ffd166"}, ("#e5484d", "#a02a30", "#3a3f52", "#242836", "#f2c7a0", "#16181f")),
    ("Друїд", "Druid", {"hat": "hood", "extra": ("stars",), "acc": "#8be0a0"}, ("#3f8f4f", "#276a35", "#4a9a5a", "#2b6a3a", "#e0b08a", "#3a2a1a")),
    ("Чаклунка", "Sorceress", {"hat": "wizard", "extra": ("cape", "stars"), "acc": "#ff8fc7"}, ("#d45aa8", "#8a2e70", "#d45aa8", "#8a2e70", "#f6d0b8", "#4a1e40")),
    ("Кіборг", "Cyborg", {"face": "robot", "extra": ("cape",), "acc": "#e5484d"}, ("#9aa3b8", "#5a6278", "#2a2f40", "#161926", "#9aa3b8", "#10121a")),
    ("Дрон", "Drone", {"face": "robot", "extra": ("emblem",), "acc": "#ffd166"}, ("#c8ccd8", "#8a90a6", "#e8e8f0", "#b0b4c8", "#c8ccd8", "#555a70")),
    ("Нічний привид", "Night ghost", {"hat": "ghost"}, ("#6a5aa8", "#3e3470", "#6a5aa8", "#3e3470", "#6a5aa8", "#3e3470")),
    ("Золотий лицар", "Gold knight", {"hat": "helmet", "extra": ("armor", "cape"), "acc": "#c02040"}, ("#ffd166", "#c9951f", "#e8b84a", "#a8801c", "#f2c7a0", "#5a3718")),
    ("Темний лицар", "Dark knight", {"hat": "helmet", "extra": ("armor", "cape"), "acc": "#8a1f1a"}, ("#3a3f52", "#242836", "#2a2d3c", "#181a26", "#e0b08a", "#10121a")),
    ("Паладин", "Paladin", {"hat": "helmet", "extra": ("armor", "emblem"), "acc": "#8fd3ff"}, ("#f4f4f8", "#c8ccd8", "#e8ecf5", "#aeb5cc", "#f2c7a0", "#4a5a78")),
    ("Лучник", "Archer", {"hat": "hood", "extra": ("pack", "scarf"), "acc": "#c9951f"}, ("#4a7a3a", "#2e5424", "#5a8a46", "#3a6430", "#f2c7a0", "#3a2210")),
    ("Бард", "Bard", {"hat": "cap", "extra": ("scarf",), "acc": "#ffd166"}, ("#8a3a7a", "#5a2250", "#c05a9a", "#8a3a70", "#f2c7a0", "#3a1e32")),
    ("Берсерк", "Berserker", {"hat": "viking", "extra": ("beard",), "acc": "#e5484d"}, ("#9aa3b8", "#5a6278", "#a02a30", "#6a1a20", "#e0b08a", "#3a2210")),
    ("Хан", "Khan", {"hat": "kabuto", "extra": ("armor", "beard"), "acc": "#e5484d"}, ("#7a3a2a", "#4a2018", "#c9951f", "#8a6a1c", "#e0b08a", "#2a1a10")),
    ("Космічний рейнджер", "Space ranger", {"face": "astro", "extra": ("pack", "emblem"), "acc": "#ff7a2f"}, ("#f4f4f8", "#c8ccd8", "#ff7a2f", "#b8501c", "#f4f4f8", "#555a70")),
    ("Аквалангіст", "Diver", {"face": "astro", "extra": ("scarf",), "acc": "#2ff3e0"}, ("#4a86c8", "#2b5a91", "#2a4a78", "#16304f", "#4a86c8", "#10121a")),
    ("Зомбі", "Zombie", {"hat": "hair", "extra": ("patch",)}, ("#4a4a3a", "#2a2a20", "#5a7a5a", "#3a523a", "#8fb078", "#2a2a20")),
    ("Вампір", "Vampire", {"hat": "hair", "extra": ("cape",), "acc": "#a02a30", "eye": "#c02030"}, ("#1a1a24", "#0a0a12", "#2a2438", "#14101e", "#e8e0e8", "#0a0a12")),
    ("Мумія", "Mummy", {"hat": "bandana", "extra": ("scarf",), "acc": "#d8cba8"}, ("#d8cba8", "#a89a78", "#d8cba8", "#a89a78", "#d8cba8", "#8a7a58")),
    ("Король гарбузів", "Pumpkin king", {"face": "pumpkin", "extra": ("cape", "emblem"), "acc": "#7e57c2"}, ("#ff8a24", "#b8501c", "#3a2a5a", "#241838", "#ffa040", "#2a1a10")),
    ("Сніговик", "Snowman", {"hat": "beanie", "extra": ("scarf",), "acc": "#e5484d"}, ("#2a2f40", "#161926", "#f4f8ff", "#c0cce0", "#f4f8ff", "#3a3f52")),
    ("Ельф", "Elf", {"hat": "cap", "extra": ("scarf",), "acc": "#e5484d"}, ("#2a9a5a", "#1a6a3a", "#3fb870", "#2a8050", "#f6d8b8", "#5a3718")),
    ("Санта", "Santa", {"hat": "beanie", "extra": ("beard",), "acc": "#f4f4f8"}, ("#e5484d", "#a02a30", "#e5484d", "#a02a30", "#f2c7a0", "#2a1a10")),
    ("Кібер-самурай", "Cyber samurai", {"hat": "kabuto", "extra": ("visor", "armor"), "acc": "#2ff3e0"}, ("#2a2f40", "#161926", "#1a1c2c", "#0c0e18", "#aaaabb", "#0c0e18")),
    ("Діджей", "DJ", {"hat": "headband", "extra": ("glasses", "scarf"), "acc": "#b388ff"}, ("#2ff3e0", "#1a9a90", "#2a2f40", "#161926", "#f2c7a0", "#e5484d")),
    ("Фокусник", "Magician", {"hat": "wizard", "extra": ("cape", "glasses"), "acc": "#e5484d"}, ("#1a1a24", "#0a0a12", "#1a1a24", "#0a0a12", "#f2c7a0", "#0a0a12")),
    ("Корсар", "Corsair", {"hat": "tricorn", "extra": ("patch", "beard"), "acc": "#e5484d"}, ("#2a2432", "#16121e", "#8a2a30", "#5a181e", "#e0b08a", "#2a1a10")),
    ("Поштар", "Postman", {"hat": "cap", "extra": ("pack", "emblem"), "acc": "#ffd166"}, ("#4a86c8", "#2b5a91", "#4a86c8", "#2b5a91", "#f2c7a0", "#2a2018")),
    ("Чемпіон", "Champion", {"hat": "crown", "extra": ("emblem", "cape"), "acc": "#4a86c8"}, ("#5a3718", "#3a2210", "#ffd166", "#c9951f", "#f2c7a0", "#5a3718")),
    # --- фурі ---
    ("Чорний кіт", "Black cat", {"fur": "cat", "eye": "#c9e600"}, ("#2a2a34", "#14141c", "#c02040", "#801428", "#4a4a58", "#0c0c12")),
    ("Сірий кіт", "Grey cat", {"fur": "cat", "extra": ("scarf",), "acc": "#e5484d"}, ("#9aa3b8", "#5a6278", "#4a86c8", "#2b5a91", "#e8ecf5", "#3a3f52")),
    ("Лис-ніндзя", "Ninja fox", {"fur": "fox", "extra": ("scarf",), "acc": "#e5484d"}, ("#ee6a2a", "#a8400f", "#2a2f40", "#161926", "#ffe9d0", "#161926")),
    ("Фіолетовий лис", "Violet fox", {"fur": "fox", "eye": "#7e57c2", "extra": ("cape",), "acc": "#ffd166"}, ("#9a6ae0", "#5a3aa0", "#3a2a5a", "#241838", "#f0e6ff", "#2a1e44")),
    ("Білий вовк", "White wolf", {"fur": "wolf", "eye": "#2a6fb8"}, ("#f0f4fa", "#aab4c8", "#4a86c8", "#2b5a91", "#ffffff", "#5a6278")),
    ("Чорний вовк", "Black wolf", {"fur": "wolf", "eye": "#ffb030"}, ("#3a3a46", "#1c1c26", "#8a1f1a", "#5a1410", "#8a8a9a", "#0c0c12")),
    ("Вовк-воїн", "Wolf warrior", {"fur": "wolf", "extra": ("armor", "cape"), "acc": "#e5484d"}, ("#8a93a6", "#555d70", "#5a6278", "#3a4052", "#d6dbe6", "#16181f")),
    ("Сірий зайчик", "Grey bunny", {"fur": "bunny"}, ("#aab0c0", "#7a8094", "#8fd3ff", "#4a86c8", "#e8ecf5", "#5a6278")),
    ("Рожевий зайчик", "Pink bunny", {"fur": "bunny", "extra": ("scarf",), "acc": "#ffd166"}, ("#ffb8d8", "#d878a8", "#ffffff", "#c8c2dc", "#fff0f6", "#a85888")),
    ("Зайчик-космонавт", "Space bunny", {"fur": "bunny", "extra": ("pack", "emblem"), "acc": "#2ff3e0"}, ("#f4f1ff", "#c8c2dc", "#ff7a2f", "#b8501c", "#ffffff", "#555a70")),
    ("Білий тигр", "White tiger", {"fur": "tiger", "eye": "#2a6fb8"}, ("#f4f8ff", "#3a4a68", "#4a86c8", "#2b5a91", "#ffffff", "#2a3a5a")),
    ("Сніжний барс", "Snow leopard", {"fur": "tiger"}, ("#c8d0e0", "#5a6278", "#8fd3ff", "#4a86c8", "#f0f4fa", "#3a4052")),
    ("Панда-воїн", "Panda warrior", {"fur": "panda", "extra": ("armor", "emblem"), "acc": "#e5484d"}, ("#f4f4f4", "#2a2a2a", "#c02040", "#801428", "#ffffff", "#2a2a2a")),
    ("Бамбукова панда", "Bamboo panda", {"fur": "panda", "extra": ("scarf",), "acc": "#8be0a0"}, ("#f4f4f4", "#2a2a2a", "#4a9a5a", "#2b6a3a", "#ffffff", "#2a2a2a")),
    ("Хаскі-полярник", "Polar husky", {"fur": "husky", "extra": ("scarf",), "acc": "#e5484d"}, ("#8a93a6", "#2a2f40", "#ff7a2f", "#b8501c", "#f4f8ff", "#2a2f40")),
    ("Рудий хаскі", "Red husky", {"fur": "husky", "eye": "#2a6fb8"}, ("#c0703a", "#6a3a1c", "#4a86c8", "#2b5a91", "#fff1dc", "#3a2210")),
    ("Єнот-злодій", "Thief raccoon", {"fur": "raccoon", "extra": ("cape",), "acc": "#e5484d"}, ("#8a93a6", "#2a2f40", "#2a2438", "#16121e", "#f0f4fa", "#16121e")),
    ("Золотий олень", "Golden deer", {"fur": "deer"}, ("#e0b050", "#8a5a20", "#c9951f", "#8a6a1c", "#fff1c8", "#5a3718")),
    ("Північний олень", "Reindeer", {"fur": "deer", "extra": ("scarf",), "acc": "#e5484d"}, ("#a87a50", "#5a3a20", "#4a86c8", "#2b5a91", "#f0e0c8", "#3a2210")),
    ("Червоний дракон", "Red dragon", {"fur": "dragon", "eye": "#ffd166"}, ("#d4382e", "#8a1f1a", "#ff7a2f", "#b8501c", "#ffe0a0", "#4a1410")),
    ("Крижаний дракон", "Ice dragon", {"fur": "dragon", "eye": "#ffffff"}, ("#8fd3ff", "#4a86c8", "#e8f4ff", "#aebbd6", "#f0fbff", "#2b5a91")),
    ("Золотий дракон", "Gold dragon", {"fur": "dragon", "extra": ("emblem",), "acc": "#c02040"}, ("#ffd166", "#c9951f", "#c02040", "#801428", "#fff1b0", "#5a3718")),
    ("Чорний дракон", "Black dragon", {"fur": "dragon", "eye": "#ff3b5c"}, ("#2a2a34", "#14141c", "#8a1f1a", "#5a1410", "#6a6a7a", "#0c0c12")),
    ("Білий лев", "White lion", {"fur": "lion", "extra": ("cape",), "acc": "#ffd166"}, ("#f4ecd8", "#c9b88a", "#4a86c8", "#2b5a91", "#fff8e8", "#8a7a58")),
    ("Лев-король", "Lion king", {"fur": "lion", "extra": ("cape", "emblem"), "acc": "#c02040"}, ("#e8a030", "#8a4a10", "#c02040", "#801428", "#ffe0a0", "#5a3718")),
    ("Рожева пантера", "Pink panther", {"fur": "panther", "eye": "#ffd166"}, ("#ff8fc7", "#c05a98", "#2a2f40", "#161926", "#ffd6ea", "#a03a78")),
    ("Біла пантера", "White panther", {"fur": "panther", "extra": ("scarf",), "acc": "#2a6fb8"}, ("#f4f8ff", "#aab4c8", "#2a2f40", "#161926", "#ffffff", "#5a6278")),
]
_KINDS = ["levels", "coins", "stomps", "flawless", "grades_s", "plevel", "deaths", "race_wins", "pvp_wins"]
_BASE = {"levels": 6, "coins": 160, "stomps": 25, "flawless": 4, "grades_s": 3, "plevel": 4, "deaths": 30, "race_wins": 3, "pvp_wins": 3}
_GROW = {"levels": 9.0, "coins": 190, "stomps": 22, "flawless": 2.6, "grades_s": 2.8, "plevel": 1.7, "deaths": 22, "race_wins": 2, "pvp_wins": 2}
for _k, (_un, _en, _spec, _pal) in enumerate(_NEW):
    _kind = _KINDS[_k % len(_KINDS)]
    _step = _k // len(_KINDS) + 1
    _need = int(_BASE[_kind] + _GROW[_kind] * _step * 1.6)
    SKINS.append({"n": (_un, _en), "rar": min(3, _k // 17), "spec": _spec, "pal": _sk(*_pal), "cond": (_kind, _need)})




# ----------------------------------------------------------------------------
#  Переклади
# ----------------------------------------------------------------------------
LANG = "en"
STR = {
    "title1": ("ПІКСЕЛЬНЕ", "PIXEL"), "title2": ("ПІДЗЕМЕЛЛЯ", "DUNGEON"),
    "play": ("Грати", "Play"), "levels": ("Рівні", "Levels"), "multi": ("Мультиплеєр", "Multiplayer"),
    "skins": ("Скіни", "Skins"), "upgrades": ("Прокачка", "Upgrades"), "stats": ("Статистика", "Stats"),
    "settings": ("Налаштування", "Settings"), "quit": ("Вихід", "Quit"), "back": ("Назад", "Back"),
    "menu_hint": ("↑ ↓ — вибір · Enter — підтвердити", "↑ ↓ select · Enter confirm"),
    "level_n": ("РІВЕНЬ %d", "LEVEL %d"), "coins_hud": ("Монети %d/%d", "Coins %d/%d"),
    "deaths_hud": ("Смерті %d", "Deaths %d"), "checkpoint": ("Контрольну точку збережено", "Checkpoint saved"),
    "respawning": ("Повертаємось на контрольну точку…", "Back to the checkpoint…"),
    "controls_hint": ("R — на контрольну точку · Esc — пауза", "R — checkpoint · Esc — pause"),
    "d_spikes": ("Шипи!", "Spikes!"), "d_lava": ("Лава!", "Lava!"), "d_fire": ("Вогняна куля!", "Fireball!"),
    "d_slime": ("Слиз!", "Slime!"), "d_fall": ("Провалився!", "You fell!"), "d_crash": ("Аварія!", "Crash!"),
    "d_shot": ("Влучили!", "Shot!"), "d_stomp": ("Розчавили!", "Squashed!"),
    "paused": ("ПАУЗА", "PAUSED"), "resume": ("Продовжити", "Resume"),
    "restart": ("Почати рівень заново", "Restart level"), "to_menu": ("До меню", "To menu"),
    "cleared": ("РІВЕНЬ ПРОЙДЕНО!", "LEVEL COMPLETE!"), "grade": ("Оцінка", "Grade"), "time": ("Час", "Time"),
    "coins": ("Монети", "Coins"), "deaths": ("Смерті", "Deaths"), "xp_gain": ("Досвід +%d", "XP +%d"),
    "level_up": ("Рівень гравця %d! +1 очко прокачки", "Player level %d! +1 upgrade point"),
    "new_skin": ("НОВИЙ СКІН!", "NEW SKIN!"), "skin_xp": ("Нагорода: +%d досвіду", "Reward: +%d XP"),
    "next_level": ("Enter — далі · R — ще раз", "Enter — next · R — retry"),
    "all_done": ("ТИ ПРОЙШОВ УСІ РІВНІ!", "YOU BEAT EVERY LEVEL!"),
    "all_done2": ("Усі портали позаду.\nПовертайся за оцінками S і новими скінами.", "Every portal is behind you.\nCome back for S grades and new skins."),
    "locked": ("закрито", "locked"), "best": ("Найкраще", "Best"),
    "levels_hint": ("← → ↑ ↓ — вибір · Enter — грати · Esc — назад", "Arrows select · Enter play · Esc back"),
    "language": ("Мова", "Language"), "lang_name": ("Українська", "English"),
    "fullscreen": ("Повний екран (F11)", "Fullscreen (F11)"), "window_size": ("Розмір вікна", "Window size"),
    "auto": ("Авто", "Auto"), "shake": ("Тряска екрана", "Screen shake"), "particles": ("Ефекти", "Effects"),
    "timer": ("Показувати таймер", "Show timer"), "pname": ("Ім'я гравця", "Player name"),
    "reset": ("Скинути прогрес", "Reset progress"),
    "reset_confirm": ("Enter ще раз — прогрес буде видалено", "Press Enter again to erase progress"),
    "on": ("Увімк.", "On"), "off": ("Вимк.", "Off"),
    "settings_hint": ("↑ ↓ — вибір · ← → / Enter — змінити · Esc — назад", "↑ ↓ select · ← → / Enter change · Esc back"),
    "equipped": ("Вдягнено", "Equipped"), "equip": ("Enter — вдягнути", "Enter — equip"),
    "skin_locked": ("Закрито", "Locked"), "progress": ("Прогрес: %d / %d", "Progress: %d / %d"),
    "rarity": ("Рідкість", "Rarity"), "skins_hint": ("← → — вибір · Enter — вдягнути · Esc — назад", "← → select · Enter equip · Esc back"),
    "points": ("Очок прокачки: %d", "Upgrade points: %d"), "plvl": ("Рівень гравця %d", "Player level %d"),
    "xp_to": ("До наступного рівня: %d", "To next level: %d XP"), "maxed": ("Максимум", "Max"),
    "upg_hint": ("↑ ↓ — вибір · Enter — покращити · Esc — назад", "↑ ↓ select · Enter upgrade · Esc back"),
    "mp_note": ("У мультиплеєрі прокачка вимкнена: усі рівні.", "Upgrades are off in multiplayer: everyone is equal."),
    "s_levels": ("Пройдено рівнів", "Levels completed"), "s_stars": ("Зірок", "Stars"),
    "s_grades_s": ("Оцінок S", "S grades"), "s_coins": ("Монет зібрано", "Coins collected"),
    "s_deaths": ("Смертей", "Deaths"), "s_stomps": ("Слизів розчавлено", "Slimes squashed"),
    "s_time": ("Годин у грі", "Hours played"), "s_races": ("Перегонів", "Races"), "s_race_wins": ("Перемог у перегонах", "Race wins"),
    "s_pvp": ("PvP-матчів", "PvP matches"), "s_pvp_wins": ("Перемог у PvP", "PvP wins"),
    "mp_title": ("МУЛЬТИПЛЕЄР", "MULTIPLAYER"), "mp_server": ("Сервер (адреса:порт)", "Server (host:port)"),
    "mp_connect": ("Підключитись", "Connect"), "mp_connecting": ("Підключення…", "Connecting…"),
    "mp_failed": ("Не вдалося підключитись: %s", "Could not connect: %s"), "mp_lost": ("З'єднання втрачено", "Connection lost"),
    "mp_rooms": ("Кімнати", "Rooms"), "mp_create": ("Створити кімнату", "Create room"),
    "mp_join": ("Увійти за кодом", "Join by code"), "mp_code": ("Код кімнати", "Room code"),
    "mp_mode": ("Режим", "Mode"), "mode_race": ("Перегони", "Race"), "mode_pvp": ("PvP-арена", "PvP arena"),
    "mode_coop": ("Кооператив", "Co-op"), "mp_level": ("Рівень", "Level"), "mp_players": ("Гравці", "Players"),
    "mp_ready": ("Готовий", "Ready"), "mp_notready": ("Не готовий", "Not ready"),
    "mp_start": ("Старт (господар)", "Start (host)"), "mp_waiting": ("Чекаємо гравців…", "Waiting for players…"),
    "mp_countdown": ("Старт через %d", "Starting in %d"), "mp_go": ("ПОГНАЛИ!", "GO!"),
    "mp_finished": ("Фініш! Місце: %d", "Finished! Place: %d"), "mp_results": ("РЕЗУЛЬТАТИ", "RESULTS"),
    "mp_leave": ("Вийти", "Leave"), "mp_score": ("Рахунок", "Score"), "mp_winner": ("Переможець: %s", "Winner: %s"),
    "mp_empty": ("Кімнат ще нема. Створи першу!", "No rooms yet. Create one!"),
    "mp_err": ("Помилка: %s", "Error: %s"), "mp_host": ("господар", "host"), "mp_you": ("ти", "you"),
    "mp_dnf": ("не фінішував", "DNF"), "mp_pos": ("Місце", "Place"),
    "mp_race_note": ("Перегони: хто перший добіжить до порталу.", "Race: first to the portal wins."),
    "mp_pvp_note": ("Стрибни на голову або стріляй (F). До %d перемог.", "Stomp heads or shoot (F). First to %d wins."),
    "mp_coop_note": ("Усі мають дійти до порталу.", "Everyone must reach the portal."),
    "mp_lobby_hint": ("↑ ↓ — вибір · ← → / Enter — змінити · Esc — назад", "↑ ↓ select · ← → / Enter change · Esc back"),
    "mp_text_hint": ("Пиши текст · Enter — готово · Esc — скасувати", "Type · Enter done · Esc cancel"),
    "mp_rematch": ("Enter — до кімнати", "Enter — back to the room"),
    "arena": ("Арена", "Arena"), "depth": ("%s %d", "%s %d"),
    "mp_race_win": ("Ти виграв перегони!", "You won the race!"), "mp_connect_first": ("Спершу підключись до сервера", "Connect to a server first"),
}
LEVEL_NAMES = [("Вхід", "Entrance"), ("Лавові печери", "Lava Caves"), ("Серце гори", "Heart of the Mountain"),
               ("Пружини", "Springs"), ("Тунелі", "Tunnels"), ("Вогняна галерея", "Fire Gallery"),
               ("Нічний седан", "Night Sedan"), ("Хранитель глибин", "Keeper of the Deep")]


def tr(key, *args):
    t = STR.get(key)
    s = (t[0] if LANG == "uk" else t[1]) if t else key
    return s % args if args else s


def pick(pair):
    return pair[0] if LANG == "uk" else pair[1]


def detect_lang():
    import locale
    cand = []
    for k in ("LC_ALL", "LC_MESSAGES", "LANG", "LANGUAGE"):
        if os.environ.get(k):
            cand.append(os.environ[k])
    try:
        loc = locale.getlocale()[0]
        if loc:
            cand.append(loc)
    except Exception:
        pass
    if sys.platform.startswith("win"):
        try:
            import ctypes
            lid = ctypes.windll.kernel32.GetUserDefaultUILanguage()
            if (lid & 0x3ff) == 0x22:        # 0x22 — українська
                return "uk"
        except Exception:
            pass
    return "uk" if any(c.lower().startswith(("uk", "ukrainian")) for c in cand) else "en"



# ----------------------------------------------------------------------------
#  Реєстр рівнів: 7 ручних + 192 згенеровані (перевірені ботом) + фінальний бос-рівень
# ----------------------------------------------------------------------------
GEN_SEEDS = [7, 20, 33, 46, 59, 72, 85, 98, 111, 124, 137, 150, 163, 176, 189, 202, 215, 228, 241, 254, 288, 280, 293, 306, 326, 339, 345, 365, 378, 384, 404, 410, 423, 443, 449, 462, 475, 488, 501, 521, 555, 540, 553, 573, 579, 592, 605, 625, 631, 651, 671, 677, 683, 696, 723, 750, 742, 755, 768, 774, 787, 807, 841, 833, 839, 859, 879, 892, 891, 904, 924, 930]
GEN_SEEDS += [943, 956, 969, 982, 995, 1008, 1021, 1034, 1047, 1060, 1073, 1086, 1099, 1112, 1139, 1138, 1151, 1164, 1177, 1190, 1203, 1216, 1229, 1242, 1255, 1282, 1281, 1294, 1307, 1320, 1333, 1353, 1359, 1372, 1385, 1398, 1411, 1424, 1437, 1450, 1477, 1476, 1489, 1502, 1529, 1535, 1541, 1554, 1567, 1580, 1593, 1606, 1619, 1632, 1645, 1658, 1671, 1691, 1697, 1710, 1723, 1736, 1756, 1762, 1789, 1795, 1801, 1814, 1827, 1840, 1860, 1866, 1879, 1899, 1905, 1925, 1931, 1944, 1957, 1970, 1983, 1996, 2016, 2022, 2035, 2048, 2061, 2074, 2094, 2107, 2113, 2140, 2139, 2152, 2165, 2178, 2191, 2204, 2217, 2237, 2243, 2263, 2269, 2282, 2295, 2315, 2328, 2334, 2347, 2367, 2408, 2386, 2406, 2419, 2425, 2452, 2458, 2471, 2484, 2490]
FINAL_SEED = 522
HAND = [  # (функція, підписи, назва)
    (level1, ["move", "lava", "crumble", "box", "plate", "fire"]),
    (level2, ["stones", "key", "shield"]),
    (level3, ["twoplates", "timing", "keydoor3", "bridgefire"]),
    (level4, ["spring1", "springs", "spring2"]),
    (level5, ["crouch", "lowfire"]),
    (level6, ["cover", "platfire", "plate"]),
    (level7, ["car"]),
]
ARENAS = [(arena1, ("Підземний двір", "Dungeon Yard")), (arena2, ("Мости й пружини", "Bridges & Springs"))]


def theme_of(i):
    return (i // 9) % len(THEMES)


def par_of(rows):
    return 20 + len(rows[0]) * 0.45


def _hand_builder(fn, hints):
    return lambda: (fn(), hints)


def _gen_builder(slot):
    return lambda: gen_level(slot, GEN_SEEDS[slot])[:2]


def _final_builder():
    return lambda: gen_level(OLD_SLOTS - 1, FINAL_SEED, sections=9, d=1.0)[:2]


def build_registry():
    reg = []
    for i, (fn, hints) in enumerate(HAND):
        reg.append({"name": LEVEL_NAMES[i], "build": _hand_builder(fn, hints), "car": i == 6})
    for s in range(NSLOTS):
        reg.append({"name": None, "build": _gen_builder(s), "car": False})
    reg.append({"name": LEVEL_NAMES[7], "build": _final_builder(), "car": False})
    counters = {}
    for i, r in enumerate(reg):
        r["theme"] = theme_of(i)
        if r["name"] is None:
            th = r["theme"]
            counters[th] = counters.get(th, 0) + 1
            tn = THEMES[th]["name"]
            r["name"] = ("%s %d" % (tn[0], counters[th]), "%s %d" % (tn[1], counters[th]))
    return reg


LEVELS = build_registry()
_PAR_CACHE = {}


def level_rows(i):
    rows, hints = LEVELS[i]["build"]()
    return rows, hints


def level_par(i):
    if i not in _PAR_CACHE:
        _PAR_CACHE[i] = par_of(level_rows(i)[0])
    return _PAR_CACHE[i]



# ----------------------------------------------------------------------------
#  Збереження, досвід, оцінки, прокачка, скіни
# ----------------------------------------------------------------------------
SAVE_PATH = os.path.join(os.path.expanduser("~"), ".pixel_dungeon.json")
GRADE_XP = {"S": 100, "A": 60, "B": 30, "C": 10}
GRADE_RANK = {"": 0, "C": 1, "B": 2, "A": 3, "S": 4}


def xp_need(level):
    """Скільки досвіду треба, щоб піднятись з рівня гравця level на level+1."""
    return 80 + 40 * level


def player_level(xp):
    lvl = 1
    while xp >= xp_need(lvl):
        xp -= xp_need(lvl)
        lvl += 1
    return lvl, xp, xp_need(lvl)


def grade_of(deaths, t, par, coins, total):
    score = 100 - 12 * min(deaths, 5) - min(30.0, max(0.0, t / par - 1.0) * 30.0)
    if total:
        score -= (1.0 - coins / float(total)) * 20.0
    return "S" if score >= 90 else "A" if score >= 75 else "B" if score >= 55 else "C"


def stars_of(deaths, t, par, coins, total):
    return 1 + (1 if coins >= total else 0) + (1 if deaths == 0 and t <= par else 0)


DEFAULTS = {"v": 1, "lang": None, "fullscreen": False, "win": 0, "shake": True, "fx": True, "timer": True,
            "fps": False, "cap": 60, "zcap": 0, "perf": 0, "name": "Player", "server": "127.0.0.1:7777", "xp": 0, "spent": 0, "up": {}, "skin": 0,
            "svol": 8, "mvol": 5, "skins": [0], "lv": {}, "st": {}, "keys": {}}
STAT_KEYS = ("coins", "deaths", "stomps", "flawless", "time", "races", "race_wins", "pvp", "pvp_wins")


class Save:
    def __init__(self, path=SAVE_PATH):
        self.path = path
        self.d = copy.deepcopy(DEFAULTS)
        try:
            with open(path, "r", encoding="utf-8") as f:
                self.d.update(json.load(f))
        except Exception:
            pass
        if not self.d["lang"]:
            self.d["lang"] = detect_lang()
        for k in STAT_KEYS:
            self.d["st"].setdefault(k, 0)
        if 0 not in self.d["skins"]:
            self.d["skins"].append(0)

    def save(self):
        try:
            with open(self.path, "w", encoding="utf-8") as f:
                json.dump(self.d, f, ensure_ascii=False)
        except Exception:
            pass

    def __getitem__(self, k):
        return self.d[k]

    def __setitem__(self, k, v):
        self.d[k] = v
        self.save()

    def reset(self):
        keep = {k: self.d[k] for k in ("lang", "fullscreen", "win", "shake", "fx", "timer", "name", "server", "fps", "cap", "zcap", "perf")}
        self.d = copy.deepcopy(DEFAULTS)
        self.d.update(keep)
        self.save()

    # --- рівні ---------------------------------------------------------------
    def info(self, i):
        return self.d["lv"].get(str(i))

    def done_count(self):
        return len(self.d["lv"])

    def unlocked(self):
        n = 0
        while str(n) in self.d["lv"]:
            n += 1
        return min(n, len(LEVELS) - 1)

    def stars_total(self):
        return sum(v.get("stars", 0) for v in self.d["lv"].values())

    def s_count(self):
        return sum(1 for v in self.d["lv"].values() if v.get("grade") == "S")

    # --- прокачка --------------------------------------------------------------
    def plevel(self):
        return player_level(self.d["xp"])

    def points(self):
        return self.plevel()[0] - 1 - self.d["spent"]

    def up(self, key):
        return int(self.d["up"].get(key, 0))

    def buy(self, key, cap):
        if self.points() > 0 and self.up(key) < cap:
            self.d["up"][key] = self.up(key) + 1
            self.d["spent"] += 1
            self.save()
            return True
        return False

    def player_stats(self, multiplayer=False):
        """Параметри для World(stats=[...]). У мультиплеєрі прокачка вимкнена."""
        st = {"name": self.d["name"], "skin": self.d["skin"]}
        if not multiplayer:
            st.update(speed=1.0 + 0.03 * self.up("speed"), coyote=0.02 * self.up("coyote"),
                      magnet=0.8 * self.up("magnet"), shield=self.up("shield"),
                      jump=1.0 + 0.02 * self.up("jump"), sprint=1.0 + 0.03 * self.up("sprint"),
                      air=1.0 + 0.2 * self.up("air"), spring=1.0 + 0.04 * self.up("spring"),
                      buffer=0.02 * self.up("buffer"))
        return st

    def xp_mult(self):
        return 1.0 + 0.1 * self.up("luck")

    # --- скіни -----------------------------------------------------------------
    def stat_value(self, kind):
        s, lv = self.d["st"], self.d["lv"]
        if kind == "levels":
            return len(lv)
        if kind == "coins":
            return s["coins"]
        if kind == "flawless":
            return s["flawless"]
        if kind == "stomps":
            return s["stomps"]
        if kind == "grades_s":
            return self.s_count()
        if kind == "plevel":
            return self.plevel()[0]
        if kind == "world1":
            return sum(1 for i in range(8) if str(i) in lv)
        if kind == "deaths":
            return s["deaths"]
        if kind == "race_wins":
            return s["race_wins"]
        if kind == "pvp_wins":
            return s["pvp_wins"]
        if kind == "car":
            return 1 if "6" in lv else 0
        return 0

    def skin_progress(self, i):
        kind, need = SKINS[i]["cond"]
        return min(self.stat_value(kind), need), need

    def check_skins(self):
        """Відкриває скіни, умови яких виконано. Повертає список нових id (з бонусним досвідом)."""
        new = []
        changed = True
        while changed:                               # нагорода досвідом може відкрити наступне
            changed = False
            for i, sk in enumerate(SKINS):
                if i in self.d["skins"]:
                    continue
                have, need = self.skin_progress(i)
                if have >= need:
                    self.d["skins"].append(i)
                    self.d["xp"] += RARITY_XP[sk["rar"]]
                    new.append(i)
                    changed = True
        if new:
            self.save()
        return new

    def add_stat(self, k, n=1):
        self.d["st"][k] = self.d["st"].get(k, 0) + n

    def mp_result(self, mode, won, n_players):
        """Нагорода за онлайн-матч. Повертає (досвід, нові скіни)."""
        if n_players < 2:
            return 0, []
        xp = 50 + (100 if won else 0)
        key = {"race": "races", "pvp": "pvp", "coop": "races"}[mode]
        self.add_stat(key)
        if won and mode != "coop":
            self.add_stat({"race": "race_wins", "pvp": "pvp_wins"}[mode])
        self.d["xp"] += xp
        return xp, self.check_skins() or []

    # --- завершення рівня ----------------------------------------------------------
    def complete_level(self, i, t, deaths, coins, total, par, stomps=0):
        old = self.d["lv"].get(str(i))
        first = old is None
        grade = grade_of(deaths, t, par, coins, total)
        stars = stars_of(deaths, t, par, coins, total)
        lvl0 = self.plevel()[0]
        base = 60 + 4 * i + GRADE_XP[grade] + 3 * coins
        better = first or GRADE_RANK[grade] > GRADE_RANK[old.get("grade", "")]
        xp = int(base * self.xp_mult() * (1.0 if (first or better) else 0.25))
        self.d["xp"] += xp
        rec = old or {}
        rec.update(best=min(t, rec.get("best", t)), deaths=min(deaths, rec.get("deaths", deaths)),
                   coins=max(coins, rec.get("coins", 0)), stars=max(stars, rec.get("stars", 0)),
                   grade=grade if better else old["grade"])
        self.d["lv"][str(i)] = rec
        self.add_stat("coins", coins)
        self.add_stat("stomps", stomps)
        self.add_stat("time", t)
        if deaths == 0 and first:
            self.add_stat("flawless")
        new = self.check_skins()
        self.save()
        return {"grade": grade, "stars": stars, "xp": xp, "first": first, "new_skins": new,
                "levels_up": self.plevel()[0] - lvl0, "plevel": self.plevel()[0],
                "best_time": rec["best"]}



# ----------------------------------------------------------------------------
#  Мережевий клієнт: JSON-рядки по TCP, читання в окремому потоці
# ----------------------------------------------------------------------------
PROTO = 1
DEFAULT_PORT = 7777


class NetClient:
    def __init__(self):
        self.sock = None
        self.inbox = queue.Queue()
        self.status = "idle"           # idle | connecting | ok | failed | lost
        self.err = ""
        self.my_id = None
        self.lock = threading.Lock()

    def connect(self, addr, name, skin):
        addr = addr.strip()
        host, _, port = addr.rpartition(":")
        if not host or not port.isdigit():
            host, port = addr, str(DEFAULT_PORT)
        self.status, self.err = "connecting", ""
        threading.Thread(target=self._run, args=(host, int(port), name, skin), daemon=True).start()

    def _run(self, host, port, name, skin):
        try:
            s = socket.create_connection((host, port), timeout=6)
            s.settimeout(None)
            s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except Exception as e:
            self.status, self.err = "failed", str(e)
            return
        self.sock, self.status = s, "ok"
        self.send({"t": "hello", "name": name, "skin": skin, "ver": PROTO})
        buf = b""
        try:
            while True:
                data = s.recv(65536)
                if not data:
                    break
                buf += data
                while b"\n" in buf:
                    line, buf = buf.split(b"\n", 1)
                    try:
                        self.inbox.put(json.loads(line.decode("utf-8")))
                    except Exception:
                        pass
        except Exception as e:
            self.err = str(e)
        if self.status == "ok":
            self.status = "lost"
        self.inbox.put({"t": "_lost"})

    def send(self, obj):
        if self.sock is None:
            return
        data = (json.dumps(obj, separators=(",", ":"), ensure_ascii=False) + "\n").encode("utf-8")
        with self.lock:
            try:
                self.sock.sendall(data)
            except Exception:
                pass

    def poll(self):
        out = []
        while True:
            try:
                out.append(self.inbox.get_nowait())
            except queue.Empty:
                return out

    def close(self):
        s, self.sock = self.sock, None
        self.status = "idle"
        if s is not None:
            try:
                s.shutdown(socket.SHUT_RDWR)
            except Exception:
                pass
            try:
                s.close()
            except Exception:
                pass


LAN_PORT = 7778


class LanScan:
    """Слухає UDP-оголошення серверів у локальній мережі (адресу вводити не треба)."""

    def __init__(self):
        self.found = {}                    # ip -> (порт, ім'я, коли бачили)
        self.sock = None
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            if hasattr(socket, "SO_REUSEPORT"):
                try:
                    s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEPORT, 1)
                except Exception:
                    pass
            s.bind(("", LAN_PORT))
            s.setblocking(False)
            self.sock = s
        except Exception:
            self.sock = None

    def poll(self):
        now = time.time()
        if self.sock:
            for _ in range(20):
                try:
                    data, addr = self.sock.recvfrom(256)
                except Exception:
                    break
                try:
                    tag, port, name = data.decode("utf-8", "replace").split("|", 2)
                    if tag == "PIXDUN1":
                        self.found[addr[0]] = (int(port), name[:16], now)
                except Exception:
                    pass
        for ip in [k for k, v in self.found.items() if now - v[2] > 5.0]:
            del self.found[ip]
        res = sorted((ip, v[0], v[1]) for ip, v in self.found.items())
        if len(res) > 1:                    # свій сервер видно і як 127.0.0.1, і за адресою в мережі
            res = [r for r in res if not r[0].startswith("127.")] or res
        return res

    def close(self):
        try:
            if self.sock:
                self.sock.close()
        except Exception:
            pass
        self.sock = None



# ----------------------------------------------------------------------------
#  Вікно гри (tkinter): ядро — вікно, ввід, малювання
# ----------------------------------------------------------------------------
VIEW_W, VIEW_H = 20, 14                       # скільки клітинок видно на екрані
BG, BG2, BG3 = "#14121f", "#1b1830", "#221e3b"
GOLD, TEXT, DIM, RED, GREEN = "#ffd166", "#e6e1f5", "#8a84a3", "#ff6b6b", "#7be08f"
PANEL, EDGE = "#1b1830", "#3a3350"
GRADE_COL = {"S": "#ffd166", "A": "#7be08f", "B": "#4a86c8", "C": "#c9cfe6", "": "#3a3350"}
SILHOUETTE = {"r": "#2a2740", "R": "#1d1a30", "u": "#2a2740", "U": "#1d1a30", "s": "#2a2740", "D": "#1d1a30"}
RESPAWN_DELAY = 0.9

STR.update({
    "shield_hud": ("Щит ×%d", "Shield ×%d"), "page": ("Сторінка %d/%d", "Page %d/%d"),
    "new_best": ("Новий рекорд!", "New best!"), "par": ("Норма", "Par"), "stars": ("Зірки", "Stars"),
    "first_clear": ("Перше проходження", "First clear"), "replay_xp": ("Повтор: менше досвіду", "Replay: reduced XP"),
    "lvl_n_name": ("%d. %s", "%d. %s"), "unknown": ("???", "???"),
    "press_enter": ("Натисни Enter", "Press Enter"), "world": ("Світ", "World"),
    "pause_hint": ("Esc — продовжити", "Esc — resume"), "you": ("ти", "you"),
    "mp_wait_go": ("Чекаємо старту…", "Waiting for the start…"), "mp_dead": ("Відродження…", "Respawning…"),
    "mp_first": ("Перше місце!", "First place!"), "ghost_hint": ("Інші гравці — тіні: проходять крізь тебе", "Other racers are ghosts: you pass through them"),
    "mp_xp": ("Нагорода за матч: +%d досвіду", "Match reward: +%d XP"),
    "vsync": ("Англійська / Українська", "English / Ukrainian"),
    "cont": ("Продовжити гру", "Continue"),
    "graphics": ("Графіка", "Graphics"),
    "gfx_names": ("Висока|Середня|Низька|Мінімум", "High|Medium|Low|Minimum"),
    "e_no_room": ("Кімнату з кодом %s не знайдено. Перевір код і те, що ви на одному сервері", "Room %s not found. Check the code and that you are on the same server"),
    "e_full": ("Кімната повна або гра вже почалась", "Room is full or already started"),
    "e_not_ready": ("Не всі гравці готові", "Not everyone is ready"),
    "e_need2": ("Для PvP потрібно мінімум 2 гравці", "PvP needs at least 2 players"),
    "e_many": ("Забагато гравців для цього режиму", "Too many players for this mode"),
    "e_version": ("Версія гри не збігається з сервером", "Game version does not match the server"),
    "show_fps": ("Показувати FPS", "Show FPS"), "fps_limit": ("Ліміт кадрів", "Frame limit"),
    "auto_q": ("Знижено якість для плавності", "Quality lowered for smoothness"),
    "upd_checking": ("Перевірка оновлень…", "Checking for updates…"),
    "upd_down": ("Завантаження оновлення %s…", "Downloading update %s…"),
    "upd_ready": ("Оновлення %s готове — натисни U, щоб перезапустити", "Update %s ready — press U to restart"),
    "upd_err": ("Не вдалося оновитись", "Update failed"),
    "mp_host": ("Створити сервер на цьому ПК", "Host a server on this PC"),
    "mp_hosting": ("Сервер працює. Друзі підключаються до %s:%d", "Server running. Friends connect to %s:%d"),
    "sfx_vol": ("Гучність звуків", "Sound volume"), "music_vol": ("Гучність музики", "Music volume"),
    "controls": ("Керування", "Controls"), "a_left": ("Вліво", "Left"), "a_right": ("Вправо", "Right"),
    "a_jump": ("Стрибок", "Jump"), "a_crouch": ("Присісти", "Crouch"), "a_walk": ("Спринт", "Sprint"),
    "a_fire": ("Вогонь", "Fire"), "a_interact": ("Взаємодія", "Interact"),
    "press_key": ("Натисни…", "Press…"), "ctl_reset": ("Стандартні клавіші", "Default keys"),
    "ctl_hint": ("↑ ↓ дія · ← → слот · Enter — змінити · Backspace — прибрати · Esc — назад",
                 "↑ ↓ action · ← → slot · Enter change · Backspace clear · Esc back"),
    "press_key_full": ("Натисни нову клавішу (Esc — скасувати)", "Press the new key (Esc to cancel)"),
    "mp_help": ("Одна мережа (Wi-Fi/LAN): один тисне «Створити кімнату», решта — «Приєднатися»: гра знайдеться сама. Через інтернет усі заходять в одну мережу Radmin VPN.",
                "Same Wi-Fi/LAN: one player presses Create room, the others press Join and the game is found automatically. Over the internet everyone joins the same Radmin VPN network."),
    "mp_create_room": ("Створити кімнату", "Create room"), "mp_join_search": ("Приєднатися (автопошук)", "Join (auto search)"),
    "mp_manual": ("Ввести IP вручну", "Enter IP manually"), "mp_searching": ("Шукаю кімнати", "Searching for rooms"),
    "mp_vpn_help": ("Усі гравці мають бути в одній мережі: Wi-Fi/LAN або Radmin VPN (одна мережа, однакові пароль). Хост має спочатку створити кімнату.",
                    "Everyone must be on the same network: Wi-Fi/LAN or Radmin VPN (same network). The host creates a room first."),
    "mp_lan_game": ("Гра в мережі: %s", "LAN game: %s"),
    "mp_lan_none": ("Шукаю ігри в локальній мережі… (Windows може спитати про брандмауер — дозволь)",
                    "Looking for LAN games… (Windows may ask about the firewall: allow it)"),
})

DEFAULT_KEYS = {"left": ["a", "left"], "right": ["d", "right"], "jump": ["space", "w"], "crouch": ["control_l", "s"],
                "walk": ["shift_l", ""], "fire": ["f", ""], "interact": ["e", ""]}
ACTIONS = ["left", "right", "jump", "crouch", "walk", "fire", "interact"]
ALIASES = {"left": ("cyrillic_ef",), "right": ("cyrillic_ve",), "jump": ("up", "cyrillic_tse"),
           "crouch": ("control_r", "down", "ukrainian_i", "cyrillic_yeru"), "walk": ("shift_r",),
           "fire": ("cyrillic_a",), "interact": ("cyrillic_u",)}
ACT = {}


def rebuild_act(custom):
    """Таблиця «клавіша -> дія». custom — збережені користувачем клавіші (може бути порожнім)."""
    ACT.clear()
    for act in ACTIONS:
        ks = custom.get(act) if custom and act in custom else None
        if ks is None:
            ks = list(DEFAULT_KEYS[act]) + list(ALIASES[act])
        for k in ks:
            if k:
                ACT[k] = act


rebuild_act({})
KEY_LABELS = {"control_l": "Ctrl", "control_r": "Ctrl R", "shift_l": "Shift", "shift_r": "Shift R", "space": "Space",
              "left": "<-", "right": "->", "up": "^", "down": "v", "return": "Enter", "tab": "Tab", "alt_l": "Alt",
              "caps_lock": "Caps", "backspace": "Bksp", "delete": "Del", "insert": "Ins", "home": "Home", "end": "End",
              "prior": "PgUp", "next": "PgDn"}


def key_label(k):
    return "-" if not k else KEY_LABELS.get(k, k.upper())


NAV = {"up": "up", "w": "up", "cyrillic_tse": "up", "down": "down", "s": "down", "ukrainian_i": "down",
       "cyrillic_yeru": "down", "left": "left", "a": "left", "cyrillic_ef": "left", "right": "right",
       "d": "right", "cyrillic_ve": "right", "return": "enter", "kp_enter": "enter", "escape": "esc",
       "space": "space", "backspace": "back", "r": "r", "u": "u", "cyrillic_ka": "r", "tab": "tab"}


# Windows: клавіші за фізичним кодом, щоб WASD працювали в будь-якій розкладці (укр/рос/англ)
VK = {37: "left", 38: "up", 39: "right", 40: "down", 16: "shift_l", 17: "control_l", 18: "alt_l", 32: "space", 9: "tab",
      13: "return", 27: "escape", 8: "backspace", 20: "caps_lock", 46: "delete", 45: "insert", 36: "home", 35: "end",
      33: "prior", 34: "next"}
VK.update({k: chr(k).lower() for k in range(65, 91)})
VK.update({k: chr(k) for k in range(48, 58)})
VK.update({112 + i: "f%d" % (i + 1) for i in range(12)})


CYR2LAT = dict(zip("йцукенгшщзфівафпролджячсмитьыэ", "qwertyuiopasdfgasdfghjklzxcvbnmsd"))
CYR2LAT.update({"й": "q", "ц": "w", "у": "e", "к": "r", "е": "t", "н": "y", "г": "u", "ш": "i", "щ": "o", "з": "p",
                "ф": "a", "і": "s", "ы": "s", "в": "d", "а": "f", "п": "g", "р": "h", "о": "j", "л": "k", "д": "l",
                "я": "z", "ч": "x", "с": "c", "м": "v", "и": "b", "т": "n", "ь": "m"})


def key_name(e):
    lk = (e.keysym or "").lower()
    if sys.platform.startswith("win"):
        return VK.get(getattr(e, "keycode", -1), lk)
    return lk


def fmt_time(s):
    return "%d:%02d" % (int(s) // 60, int(s) % 60)


def set_lang(code):
    global LANG
    LANG = "uk" if code == "uk" else "en"


def sign_order(world):
    """Підписи йдуть зліва направо: повертає індекс у списку підказок для кожного знака."""
    idx = sorted(range(len(world.sign_pos)), key=lambda k: (world.sign_pos[k][0], world.sign_pos[k][1]))
    return {k: r for r, k in enumerate(idx)}


class CanvasProxy:
    """Обгортка над Canvas: усе, крім світу, малюється в центрованій рамці 20x14 клітинок."""
    def __init__(self, cv):
        self.cv, self.ox, self.shift = cv, 0, True

    def _d(self):
        return self.ox if self.shift else 0

    def create_image(self, x, y, **k):
        return self.cv.create_image(x + self._d(), y, **k)

    def create_text(self, x, y, **k):
        return self.cv.create_text(x + self._d(), y, **k)

    def create_rectangle(self, x0, y0, x1, y1, **k):
        d = self._d()
        return self.cv.create_rectangle(x0 + d, y0, x1 + d, y1, **k)

    def __getattr__(self, name):
        return getattr(self.cv, name)


SFX_EVENTS = {"jump", "land", "coin", "key", "door", "crumble", "die", "stomp", "burn", "checkpoint", "gate",
              "bounce", "mount", "dismount", "shield", "win", "shoot", "spawn"}


class Core:
    def init_core(self):
        import tkinter as tk
        self.tk = tk
        self.sv = Save()
        self.audio = Audio(self.sv)
        rebuild_act(self.sv.d.get("keys"))
        self.binding = None
        set_lang(self.sv["lang"])
        self.root = tk.Tk()
        self.root.configure(bg="#000000")
        self.root.resizable(False, False)
        self.z = 0
        self.canvas = None
        self.held, self.pending, self.jump_edge = set(), {}, False
        self.editing = None
        self.theme_i = 0
        self.skin_cache, self.tiles, self.runs = {}, {}, {}
        self.bench_txt, self.bench_t = "", 0.0
        self.particles, self.shake, self.toast = [], 0.0, ("", 0.0)
        self.cam, self.clock, self.last = 0.0, 0.0, time.perf_counter()
        self.apply_window(first=True)
        self.root.bind("<KeyPress>", self.on_press)
        self.root.bind("<KeyRelease>", self.on_release)
        self.root.bind("<FocusOut>", lambda e: self.held.clear())
        self.root.protocol("WM_DELETE_WINDOW", self.quit)
        self.ema, self.slow, self.fps_n, self.fps_t, self.fps_v = 8.0, 0, 0, time.perf_counter(), 0
        try:                                            # Windows: точний таймер (1 мс замість 15 мс)
            import ctypes
            ctypes.windll.winmm.timeBeginPeriod(1)
            self.hires = True
        except Exception:
            self.hires = False

    # --- вікно ---------------------------------------------------------------------
    def calc_z(self):
        sw, sh = self.root.winfo_screenwidth(), self.root.winfo_screenheight()
        fs = self.sv["fullscreen"]
        aw, ah = (sw, sh) if fs else (sw - 40, sh - 120)
        zmax = max(2, min(8, ah // (12 * VIEW_H), 99 if fs else aw // (12 * VIEW_W)))
        win = self.sv["win"]
        cap = min(self.sv["zcap"] or 99, {0: 99, 1: 99, 2: 4, 3: 3}.get(self.sv["perf"], 99))
        if fs or win == 0:
            return max(2, min(zmax, 6 if fs else 4, cap))   # менший масштаб = менше пікселів = плавніше
        return max(2, min(win, zmax))

    def apply_window(self, first=False):
        tk, root = self.tk, self.root
        title = "Піксельне підземелля" if LANG == "uk" else "Pixel Dungeon"
        root.title(title)
        fs = bool(self.sv["fullscreen"])
        try:
            root.attributes("-fullscreen", fs)
        except Exception:
            pass
        z = self.calc_z()
        if z != self.z or self.canvas is None:
            self.z, self.T = z, 12 * z
            self.cw, self.ch = self.T * VIEW_W, self.T * VIEW_H
        fw = root.winfo_screenwidth() if (fs and self.sv["perf"] < 3) else self.cw
        if self.canvas is None or fw != getattr(self, "fw", 0) or z != getattr(self, "z_built", 0):
            if self.canvas is not None:
                self.canvas.destroy()
            self.fw, self.z_built = fw, z
            cv = tk.Canvas(root, width=self.fw, height=self.ch, bg=BG, highlightthickness=0)
            cv.place(relx=0.5, rely=0.5, anchor="center")
            self.canvas = CanvasProxy(cv)
            self.canvas.ox = (self.fw - self.cw) // 2
            root.configure(bg=BG)
            self.S = build_sprites(tk, root, z)
            self.skin_cache.clear()
            self.tiles, self.runs = {}, {}
            self.glows = {}
            for kind, rgb in (("orange", (255, 159, 28)), ("purple", (179, 136, 255))):
                try:
                    self.glows[kind] = tk.PhotoImage(master=root, data=base64.b64encode(glow_png(rgb))).zoom(z * 2, z * 2)
                except Exception:
                    pass
            self.fonts = {k: ("Courier", max(7, int(z * v)), "bold")
                          for k, v in (("xs", 2.1), ("s", 2.6), ("m", 3.6), ("l", 5.5), ("xl", 8.0), ("xxl", 14.0))}
            self.set_theme(self.theme_i)
            try:
                self.logo = tk.PhotoImage(master=root, data=LOGO_B64)
                zz = max(1, z // 2) if z >= 4 else 1
                self.logo = self.logo.zoom(zz, zz) if zz > 1 else self.logo
            except Exception:
                self.logo = None
        if first:
            try:
                self.icon = tk.PhotoImage(master=root, data=ICON_B64)
                root.iconphoto(True, self.icon)
            except Exception:
                pass
            if sys.platform.startswith("win"):               # значок вікна й панелі завдань (замість «пера» tkinter)
                try:
                    import tempfile
                    p = os.path.join(tempfile.gettempdir(), "pixel_dungeon_icon.ico")
                    with open(p, "wb") as f:
                        f.write(base64.b64decode(ICO_B64))
                    root.iconbitmap(default=p)
                except Exception:
                    pass
        if not fs:
            sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
            root.geometry("%dx%d+%d+%d" % (self.cw, self.ch, max(0, (sw - self.cw) // 2),
                                           max(0, (sh - self.ch) // 2 - 20)))

    def set_theme(self, i):
        self.theme_i = i
        if i not in self.tiles:
            pal = THEMES[i]["pal"]
            self.tiles[i] = build_theme(self.tk, self.root, self.z, pal) if pal else {}

    def skin_sprites(self, skin_id):
        skin_id = skin_id if 0 <= skin_id < len(SKINS) else 0
        pal = SKINS[skin_id]["pal"]
        key = (skin_id, 0)
        if pal is None:
            k = int(self.clock * 3) % len(RAINBOW)
            key, pal = (skin_id, k), RAINBOW[k]
        if key not in self.skin_cache:
            self.skin_cache[key] = build_skin(self.tk, self.root, self.z, pal, dict(SKINS[skin_id].get("spec") or {}, **({"fur": SKINS[skin_id]["fur"]} if SKINS[skin_id].get("fur") else {})))
        return self.skin_cache[key]

    def silhouette(self):
        if "sil" not in self.skin_cache:
            self.skin_cache["sil"] = build_skin(self.tk, self.root, self.z, SILHOUETTE, None, True)
        return self.skin_cache["sil"]

    def run_image(self, names):
        """Склеює ряд суцільних клітинок у ОДНУ картинку: менше об'єктів на канві = швидше малювання."""
        key = (self.theme_i, self.z, names)
        if key in self.runs:
            return self.runs[key]
        im = None
        try:
            T = self.T
            im = self.tk.PhotoImage(master=self.root, width=T * len(names), height=T)
            th = self.tiles.get(self.theme_i, {})
            for k, n in enumerate(names):
                src = th.get(n) or self.S[n]
                im.tk.call(im.name, "copy", src.name, "-to", k * T, 0)
        except Exception:
            im = None
        self.runs[key] = im
        return im

    def run_bench(self):
        """F4: міряє, скільки мс Tk малює 200 прямокутників / суцільних / прозорих картинок."""
        c, T, res = self.canvas, self.T, []
        c.shift = False

        def t(label, fn):
            tt = []
            for _ in range(4):
                c.delete("all")
                fn()
                t0 = time.perf_counter()
                self.root.update_idletasks()
                tt.append((time.perf_counter() - t0) * 1000.0)
            res.append("%s %.0f" % (label, sum(tt[1:]) / 3.0))
        pos = lambda i: ((i % 20) * T, (i // 20) * T)
        try:
            t("rect", lambda: [c.create_rectangle(pos(i)[0], pos(i)[1], pos(i)[0] + T - 2, pos(i)[1] + T - 2, fill="#335", outline="") for i in range(200)])
            t("opaque", lambda: [c.create_image(pos(i)[0], pos(i)[1], image=self.S["wall"], anchor="nw") for i in range(200)])
            t("alpha", lambda: [c.create_image(pos(i)[0], pos(i)[1], image=self.S["coin0"], anchor="nw") for i in range(200)])
        except Exception as ex:
            res.append("err %s" % ex)
        c.shift = True
        self.bench_txt = "bench ms/200: %s | Tk %s | %dx%d" % (", ".join(res), self.tk.TkVersion, self.fw, self.ch)
        self.bench_t = self.clock + 25

    def toggle_fullscreen(self):
        self.sv["fullscreen"] = not self.sv["fullscreen"]
        self.apply_window()

    def quit(self):
        net = getattr(self, "net", None)
        if net:
            net.close()
        self.sv.save()
        self.audio.close()
        if getattr(self, "hires", False):
            try:
                import ctypes
                ctypes.windll.winmm.timeEndPeriod(1)
            except Exception:
                pass
        self.root.destroy()

    # --- ввід -------------------------------------------------------------------
    def on_press(self, e):
        lk = key_name(e)
        ch = e.char or ""
        if self.editing is not None:
            return self.edit_key(e, lk, ch)
        if lk == "f11" or (lk == "return" and (getattr(e, "state", 0) & 0x8)):
            self.toggle_fullscreen()
            return
        if lk == "f4":
            self.run_bench()
            return
        if self.binding is not None:
            self.bind_key(lk)
            return
        a = ACT.get(lk)
        if not a and ch and ch.lower() in CYR2LAT:
            a = ACT.get(CYR2LAT[ch.lower()])
        if a:
            if a in self.pending:                 # автоповтор клавіші: це не нове натискання
                self.root.after_cancel(self.pending.pop(a))
            elif a not in self.held:
                self.held.add(a)
                if a == "jump":
                    self.jump_edge = True
        n = NAV.get(lk)
        if not n and ch:
            n = {"ф": "left", "в": "right", "ц": "up", "і": "down", "к": "r"}.get(ch.lower())
        if n:
            if self.state != "play" and self.state != "mp_play" and self.editing is None:
                self.audio.sfx("ui_back" if n == "esc" else "ui_ok" if n in ("enter", "space") else "ui_move")
            getattr(self, "key_" + self.state, lambda n: None)(n)

    def on_release(self, e):
        lk = key_name(e)
        a = ACT.get(lk)
        if not a and e.char and e.char.lower() in CYR2LAT:
            a = ACT.get(CYR2LAT[e.char.lower()])
        if a and a not in self.pending:
            self.pending[a] = self.root.after(35, lambda a=a: self.real_release(a))

    def real_release(self, a):
        self.pending.pop(a, None)
        self.held.discard(a)

    # --- зміна клавіш ------------------------------------------------------------------
    def keys_of(self, act):
        ks = self.sv.d.get("keys") or {}
        return list(ks[act]) if act in ks else list(DEFAULT_KEYS[act])

    def bind_key(self, lk):
        act, slot = self.binding
        self.binding = None
        if lk == "escape":
            return
        keys = {a: self.keys_of(a) for a in ACTIONS}
        for a in ACTIONS:                                  # одна клавіша — одна дія
            keys[a] = ["" if k == lk else k for k in keys[a]]
        keys[act][slot] = lk
        self.sv.d["keys"] = keys
        rebuild_act(keys)
        self.held.clear()
        self.sv.save()

    def clear_key(self, act, slot):
        keys = {a: self.keys_of(a) for a in ACTIONS}
        keys[act][slot] = ""
        self.sv.d["keys"] = keys
        rebuild_act(keys)
        self.held.clear()
        self.sv.save()

    def reset_keys(self):
        self.sv.d["keys"] = {}
        rebuild_act({})
        self.held.clear()
        self.sv.save()

    # --- текстове поле ---------------------------------------------------------------
    def start_edit(self, label, value, maxlen, cb, latin=False):
        self.editing = {"label": label, "buf": value, "max": maxlen, "cb": cb, "latin": latin}
        self.held.clear()

    def edit_key(self, e, lk, ch):
        ed = self.editing
        if lk == "escape":
            self.editing = None
        elif lk in ("return", "kp_enter"):
            self.editing = None
            ed["cb"](ed["buf"].strip())
        elif lk == "backspace":
            ed["buf"] = ed["buf"][:-1]
        elif lk == "v" and (getattr(e, "state", 0) & 0x4):
            try:
                ed["buf"] = (ed["buf"] + self.root.clipboard_get().strip().replace("\n", ""))[:ed["max"]]
            except Exception:
                pass
        elif ch and ch.isprintable() and len(ed["buf"]) < ed["max"]:
            if ed.get("latin"):                            # код кімнати: українські/російські літери -> латинські за розкладкою
                ch = CYR2LAT.get(ch.lower(), ch).upper()
            ed["buf"] += ch

    # --- малювання ---------------------------------------------------------------
    def text(self, x, y, s, font="m", fill=TEXT, anchor="center", width=0):
        d = max(1, self.z // 2)
        f = self.fonts[font]
        just = "center" if anchor == "center" else ("right" if anchor in ("e", "ne") else "left")
        if self.sv["perf"] == 0:                          # тінь тексту лише на «високій» графіці
            self.canvas.create_text(x + d, y + d, text=s, font=f, fill="#0a0814", anchor=anchor, width=width, justify=just)
        self.canvas.create_text(x, y, text=s, font=f, fill=fill, anchor=anchor, width=width, justify=just)

    def panel(self, x0, y0, x1, y1, outline=GOLD, fill=PANEL):
        z = self.z
        self.canvas.create_rectangle(x0 + z, y0 + z, x1 + z, y1 + z, fill="#0a0814", outline="")
        self.canvas.create_rectangle(x0, y0, x1, y1, fill=fill, outline=outline, width=max(2, z // 2))

    def bar(self, x0, y0, x1, y1, frac, col=GOLD):
        c = self.canvas
        c.create_rectangle(x0, y0, x1, y1, fill="#0a0814", outline=EDGE, width=max(1, self.z // 3))
        frac = max(0.0, min(1.0, frac))
        if frac > 0:
            c.create_rectangle(x0 + 2, y0 + 2, x0 + 2 + (x1 - x0 - 4) * frac, y1 - 2, fill=col, outline="")

    def raw_img(self, name, x, y, anchor="nw", sprites=None):
        self.canvas.create_image(int(x), int(y), image=(sprites or self.S)[name], anchor=anchor)

    def img(self, name, x, y, ox=0, oy=0, sprites=None):
        spr = sprites or self.tiles.get(self.theme_i, {}).get(name) and self.tiles[self.theme_i] or self.S
        self.canvas.create_image(int(round((x - self.cam) * self.T + ox)), int(round(y * self.T + oy)),
                                 image=spr[name], anchor="nw")

    def glow(self, kind, x, y):
        if kind in self.glows and self.sv["fx"] and self.sv["perf"] == 0:
            self.canvas.create_image(int((x - self.cam) * self.T), int(y * self.T), image=self.glows[kind], anchor="center")

    def draw_bg(self, theme=None):
        self.canvas.shift = False
        self._draw_bg(theme)
        self.canvas.shift = True

    def _draw_bg(self, theme):
        c, T = self.canvas, self.T
        b0, b1, b2 = THEMES[self.theme_i if theme is None else theme]["bg"]
        c.create_rectangle(0, 0, self.fw, self.ch, fill=b0, outline="")
        for factor, col, wd, gap, top in (((0.18, b1, 3, 8, 0.05), (0.4, b2, 2, 5, 0.28)) if self.sv["perf"] == 0 else ()):
            period = gap * T
            off = (self.cam * T * factor) % period
            for k in range(self.fw // period + 3):
                x = k * period - off
                c.create_rectangle(x, self.ch * top, x + wd * T, self.ch, fill=col, outline="")
                c.create_rectangle(x - T // 2, self.ch * top - T, x + wd * T + T // 2, self.ch * top, fill=col, outline="")

    def draw_list(self, items, sel, y0, step, w=0.5, values=None, dis=()):
        T = self.T
        n = len(items)
        vis = max(3, int((self.ch - T * 1.7 - y0) / step) + 1)      # скільки рядків влазить на екран
        first = 0 if n <= vis else min(max(0, sel - vis // 2), n - vis)
        for i in range(first, min(n, first + vis)):
            label = items[i]
            y = y0 + (i - first) * step
            on = i == sel
            col = GOLD if on else (DIM if i in dis else TEXT)
            self.panel(self.cw * (0.5 - w / 2), y - T * 0.5, self.cw * (0.5 + w / 2), y + T * 0.5,
                       GOLD if on else EDGE)
            if values and values[i] is not None:
                self.text(self.cw * (0.5 - w / 2) + T * 0.4, y, ("▶ " if on else "") + label, "m", col, "w")
                self.text(self.cw * (0.5 + w / 2) - T * 0.4, y, values[i], "m", col, "e")
            else:
                self.text(self.cw // 2, y, ("▶ " if on else "") + label, "m", col)
        if n > vis:                                                   # смужка прокручування
            x = self.cw * (0.5 + w / 2) + T * 0.5
            top, hgt = y0 - T * 0.5, vis * step
            self.panel(x - T * 0.12, top, x + T * 0.12, top + hgt - (step - T), EDGE)
            hh = max(T * 0.6, (vis / n) * (hgt - (step - T)))
            yy = top + (first / max(1, n - vis)) * (hgt - (step - T) - hh)
            self.panel(x - T * 0.12, yy, x + T * 0.12, yy + hh, GOLD)

    def footer(self, s):
        self.text(self.cw // 2, self.ch - self.T * 0.4, s, "s", DIM)

    def draw_player_sprite(self, p, t, x=None, y=None, sprites=None):
        """Кадр гравця за його станом."""
        if p.crouch:
            spr = "crouch"
        elif not p.on_ground:
            spr = "jump"
        elif abs(p.vx) > 0.8:
            spr = "run%d" % (1 + int(t * (7 if p.walk else 12)) % 2)
        else:
            spr = "idle"
        sprites = sprites or self.skin_sprites(p.skin)
        px = p.x + p.w / 2 - 0.5 if x is None else x
        py = p.y + p.h - 1.0 if y is None else y
        self.img("p_%s_%s" % (spr, "R" if p.facing > 0 else "L"), px, py, 0, 0, sprites)
        return spr

    # --- частинки ------------------------------------------------------------------
    def burst(self, x, y, colors, n, speed=4.0, up=2.0, life=0.6, size=1):
        if not self.sv["fx"] or self.sv["perf"] >= 2:
            n = max(1, n // 4)
        for _ in range(n):
            a = random.uniform(0, 2 * math.pi)
            s = random.uniform(0.3, 1.0) * speed
            self.particles.append([x, y, math.cos(a) * s, math.sin(a) * s - up,
                                   life * random.uniform(0.6, 1.2), random.choice(colors), size])

    def add_shake(self, v):
        if self.sv["shake"]:
            self.shake = max(self.shake, v)

    def play_sfx(self, kind, x):
        try:
            p = self.world.player
            if abs(x - p.x) > 22:
                return
        except Exception:
            pass
        self.audio.sfx(kind)

    def handle_events(self, events):
        for kind, x, y, extra in events:
            if kind in SFX_EVENTS:
                self.play_sfx(kind, x)
            if kind in ("jump", "land"):
                self.burst(x, y, ["#8a84a3", "#5f5683"], 5 if kind == "jump" else 8, 2.0, 0.5, 0.35)
            elif kind == "coin":
                self.burst(x, y, [GOLD, "#fff1b0"], 10, 3.0, 1.0, 0.5)
            elif kind == "key":
                self.burst(x, y, [GOLD, "#fff1b0"], 16, 4.0, 1.0, 0.7)
            elif kind == "door":
                self.burst(x, y, ["#8a5a2b", "#5a3718", "#d98e3d"], 22, 5.0, 2.0, 0.8, 2)
                self.add_shake(4.0)
            elif kind == "crumble":
                self.burst(x, y, ["#d98e3d", "#9c5a1c", "#f4bd6e"], 12, 3.0, 0.5, 0.7, 2)
            elif kind == "die":
                self.burst(x, y, [RED, "#ff9f1c", "#fff1b0"], 34, 7.0, 3.0, 0.9, 2)
                self.add_shake(10.0)
            elif kind == "stomp":
                self.burst(x, y, ["#6fd36f", "#3b9a4c", "#c8ffc8"], 18, 5.0, 2.0, 0.6, 2)
                self.add_shake(3.0)
            elif kind in ("spark", "shoot"):
                self.burst(x, y, ["#ff9f1c", "#ff4d2e", "#fff1b0"], 6, 3.0, 0.3, 0.35)
            elif kind == "burn":
                self.burst(x, y, ["#ff7a2f", "#ffb347", "#9c5a1c"], 24, 5.0, 3.0, 0.8, 2)
            elif kind == "checkpoint":
                self.burst(x, y - 0.5, [GREEN, "#c8ffc8", "#ffffff"], 18, 3.5, 3.5, 0.9)
            elif kind == "gate":
                self.burst(x, y, ["#8a84a3", "#c9cfe6"], 10, 3.0, 1.0, 0.5)
            elif kind in ("bounce", "mount", "dismount"):
                self.burst(x, y, ["#4a86c8", "#8fd3ff", "#ffffff"], 8, 3.0, 1.5, 0.4)
            elif kind == "shield":
                self.burst(x, y, ["#8fd3ff", "#ffffff"], 16, 4.0, 1.0, 0.5)
            elif kind == "win":
                self.burst(x, y, ["#b388ff", "#efe6ff", "#7e57c2"], 40, 6.0, 2.0, 1.2, 2)

    def update_particles(self, dt, world):
        self.shake *= 0.88 if self.shake > 0.3 else 0.0
        if self.sv["fx"]:
            for f in world.fireballs:
                if random.random() < 0.5:
                    self.particles.append([f.x + f.w / 2, f.y + f.h / 2, -f.vx * 0.1, -1.0, 0.3,
                                           random.choice(["#ff9f1c", "#ff4d2e"]), 1])
        alive = []
        for q in self.particles:
            q[4] -= dt
            if q[4] > 0:
                q[2] *= 0.98
                q[3] += 14.0 * dt
                q[0] += q[2] * dt
                q[1] += q[3] * dt
                alive.append(q)
        self.particles = alive[-200:]

    # --- світ ----------------------------------------------------------------------
    def draw_world(self, w, focus, names=False, smooth=False):
        """Малює рівень. focus — гравець, за яким стежить камера (для мітки «ти»)."""
        self.canvas.shift = False
        try:
            self._draw_world(w, focus, names, smooth)
        finally:
            self.canvas.shift = True

    def _draw_world(self, w, focus, names, smooth):
        c, T, z, t = self.canvas, self.T, self.z, self.clock
        sx = sy = 0
        if self.shake > 0.3:
            sx, sy = random.uniform(-self.shake, self.shake), random.uniform(-self.shake, self.shake)
        cam = self.cam
        c0, c1 = max(0, int(cam)), min(w.W, int(cam) + int(self.fw / T) + 2)
        img = lambda n, x, y, ox=0, oy=0, sp=None: self.img(n, x, y, sx + ox, sy + oy, sp)
        done = set()
        for cy in range(w.H):                               # суцільні стіни: ряди клітинок = одна картинка
            row = w.grid[cy]
            cx = c0
            while cx < c1:
                if row[cx] != "#":
                    cx += 1
                    continue
                names, k = [], cx
                while k < c1 and row[k] == "#" and len(names) < 8:
                    names.append("walltop" if (cy > 0 and w.tile(k, cy - 1) not in "#=D") else "wall")
                    k += 1
                im = self.run_image(tuple(names))
                if im is not None:
                    c.create_image(int(round((cx - cam) * T + sx)), int(round(cy * T + sy)), image=im, anchor="nw")
                    for q in range(cx, k):
                        done.add((q, cy))
                cx = k
        for cy in range(w.H):
            row = w.grid[cy]
            for cx in range(c0, c1):
                ch = row[cx]
                if ch == " " or (cx, cy) in done:
                    continue
                if ch == "#":
                    above = w.tile(cx, cy - 1)
                    img("walltop" if (cy > 0 and above not in "#=D") else "wall", cx, cy)
                elif ch == "-":
                    img("slab", cx, cy)
                elif ch == "=":
                    jit = random.choice((-1, 1)) * (z // 2 + 1) if (cx, cy) in w.crumble else 0
                    img("crumble", cx, cy, jit)
                elif ch == "^":
                    img("spikes", cx, cy)
                elif ch == "I":
                    img("ice", cx, cy)
                elif ch in "<>":
                    img("conv%s%d" % ("R" if ch == ">" else "L", int(t * 8) % 2), cx, cy)
                elif ch in "!?":
                    ph = w.t % PULSE_T
                    if w.pulse_on(ch):
                        nm = "pspike1"
                    else:
                        nxt = PULSE_T - ph if ch == "!" else PULSE_ON - ph
                        nm = "pspikeW" if nxt < 0.3 else "pspike0"
                    img(nm, cx, cy)
                elif ch == "~":
                    img("lava%d" % (int(t * 3 + cx * 0.5) % 2), cx, cy)
                elif ch in "oK":
                    bob = math.sin(t * 4 + cx) * z * 0.7
                    img("key" if ch == "K" else "coin%d" % (int(t * 5 + cx) % 2), cx, cy, 0, bob)
                elif ch == "D":
                    img("door", cx, cy)
                elif ch in "pq":
                    down = w.plate_down.get((cx, cy), False)
                    img("plate%s%d" % ("A" if ch == "p" else "B", 1 if down else 0), cx, cy)
                elif ch in "gh":
                    closed = w.gates.get((cx, cy), True)
                    img("gate%s%s" % ("A" if ch == "g" else "B", "" if closed else "o"), cx, cy)
                elif ch in TURRET_CH:
                    img("turretL" if TURRET_CH[ch][0] < 0 else "turretR", cx, cy)
                elif ch == "J":
                    img("pad1" if t - w.pad_hit.get((cx, cy), -9) < 0.25 else "pad0", cx, cy)
                elif ch == "C":
                    img("flag1" if (cx, cy) in w.flags else "flag0", cx, cy)
                elif ch == "E":
                    self.glow("purple", cx + 0.5, cy + 0.5)
                    img("exit%d" % (int(t * 4) % 2), cx, cy)
                elif ch == "i":
                    img("sign", cx, cy)
                elif ch == "f":
                    self.glow("orange", cx + 0.5, cy + 0.5)
                    img("torch%d" % (int(t * 8 + cx) % 2), cx, cy)
        for b in w.boxes:
            img("box", b.x - 0.04, b.y - 0.08)
        for s in w.slimes:
            img("slime%d" % (int(t * 4 + s.x) % 2), s.x - 0.1, s.y - 0.4)
        for car in w.cars:
            x, y = (car.rx, car.ry) if smooth and hasattr(car, "rx") else (car.x, car.y)
            img("car" if car.facing > 0 else "carL", x - 0.1, y + car.h - 1.0)
        for f in w.fireballs:
            self.glow("orange", f.x + f.w / 2 - cam + cam, f.y + f.h / 2)
            img("fireL" if f.vx < 0 else "fireR", f.x + f.w / 2 - 0.5, f.y + f.h / 2 - 0.5)
        for p in w.players:
            if p.dead and p.dead_t > 0.5:
                continue
            if w.mode == "solo" and w.won and getattr(self, "clear_t", 0) > 0.3:
                continue
            if p.car is not None:
                continue
            x, y = (p.rx, p.ry) if smooth and hasattr(p, "rx") else (p.x, p.y)
            q = copy.copy(p)
            q.x, q.y = x, y
            blink = p.invuln > 0 and int(t * 14) % 2 == 0 and not p.dead
            if not blink:
                if p.dead:
                    q.on_ground = False
                self.draw_player_sprite(q, t, None, None, None)
            if names and len(w.players) > 1:
                col = GOLD if p is focus else TEXT
                self.text((x + p.w / 2 - cam) * T + sx, (y - 0.35) * T + sy, p.name, "xs", col)
        size = max(2, z)
        for q in self.particles:
            x, y = (q[0] - cam) * T + sx, q[1] * T + sy
            r = size * q[6]
            c.create_rectangle(x, y, x + r, y + r, fill=q[5], outline="")

    def draw_sign_hint(self, w, p, keys):
        """Підказка з таблички — угорі екрана, дрібним шрифтом."""
        if w.hint is None or p.dead or not keys:
            return
        k = sign_order(w).get(w.hint)
        if k is None or k >= len(keys):
            return
        s = pick(HINT_TEXT[keys[k]])
        T = self.T
        h = T * (0.95 if len(s) < 70 else 1.45)
        self.panel(self.cw * 0.14, T * 1.45, self.cw * 0.86, T * 1.45 + h, "#8a84a3")
        self.text(self.cw // 2, T * 1.45 + h / 2, s, "xs", TEXT, width=int(self.cw * 0.7))


def glow_png(rgb, n=16, max_alpha=90):
    raw = bytearray()
    mid = (n - 1) / 2.0
    for y in range(n):
        raw.append(0)
        for x in range(n):
            d = math.hypot(x - mid, y - mid) / mid
            a = int(max_alpha * max(0.0, 1.0 - d) ** 2)
            raw += bytes(rgb) + bytes([a])

    def chunk(tag, data):
        body = tag + data
        return struct.pack(">I", len(data)) + body + struct.pack(">I", binascii.crc32(body) & 0xffffffff)

    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", n, n, 8, 6, 0, 0, 0)) +
            chunk(b"IDAT", zlib.compress(bytes(raw), 9)) + chunk(b"IEND", b""))



# ----------------------------------------------------------------------------
#  Екрани меню: головне, рівні, налаштування, скіни, прокачка, статистика
# ----------------------------------------------------------------------------
WIN_SIZES = [0, 2, 3, 4, 5]


class Menus:
    def init_menus(self):
        self.sel = 0
        self.back_state = "menu"
        self.reset_armed = False

    def go(self, state, sel=0):
        self.state, self.sel = state, sel
        self.reset_armed = False
        self.cam = 0.0
        self.set_theme(0)

    # --- головне меню ----------------------------------------------------------------
    def menu_items(self):
        n = self.sv.unlocked()
        first = self.sv.done_count() == 0
        return [(tr("play") if first else tr("cont"), "play"), (tr("levels"), "levels"),
                (tr("multi"), "multi"), (tr("skins"), "skins"), (tr("upgrades"), "upgrades"),
                (tr("stats"), "stats"), (tr("settings"), "settings"), (tr("quit"), "quit")]

    def key_menu(self, n):
        items = self.menu_items()
        if n == "up":
            self.sel = (self.sel - 1) % len(items)
        elif n == "down":
            self.sel = (self.sel + 1) % len(items)
        elif n in ("enter", "space"):
            act = items[self.sel][1]
            if act == "play":
                self.start_level(self.sv.unlocked())
            elif act == "levels":
                self.go("levels", self.sv.unlocked())
            elif act == "multi":
                self.mp_open()
            elif act == "settings":
                self.back_state = "menu"
                self.go("settings")
            elif act == "quit":
                self.quit()
            else:
                self.go(act)
        elif n == "u" and self.upd.get("state") == "ready":
            if relaunch():
                self.quit()
        elif n == "esc":
            self.quit()

    def draw_menu(self):
        T, c, t = self.T, self.canvas, self.clock
        self.draw_bg(0)
        c.shift = False
        for i in range(self.fw // T + 1):
            c.create_image(i * T, self.ch - T, image=self.tiles.get(0, {}).get("walltop", self.S["walltop"]), anchor="nw")
        c.shift = True
        for x in (2, VIEW_W - 3):
            self.glow("orange", x + 0.5, 3.5)
            c.create_image(x * T, 3 * T, image=self.S["torch%d" % (int(t * 8 + x) % 2)], anchor="nw")
        sk = self.skin_sprites(self.sv["skin"])
        c.create_image(int(5 * T + (t * 3 * T) % (9 * T)), self.ch - 2 * T, image=sk["p_run%d_R" % (1 + int(t * 12) % 2)], anchor="nw")
        c.create_image(self.cw - 3 * T, self.ch - 2 * T, image=self.S["slime%d" % (int(t * 4) % 2)], anchor="nw")
        if getattr(self, "logo", None) is not None and self.z >= 3:
            c.create_image(int(self.cw * 0.86), int(self.ch * 0.46), image=self.logo, anchor="center")
        self.text(self.cw // 2, T * 1.3, tr("title1"), "xl", GOLD)
        self.text(self.cw // 2, T * 2.6, tr("title2"), "xl", GOLD)
        items = self.menu_items()
        pts = self.sv.points()
        vals = [None] * len(items)
        if pts > 0:
            vals[4] = "+%d" % pts
        self.draw_list([i[0] for i in items], self.sel, T * 4.3, T * 1.08, 0.42, vals)
        lvl, xp, need = self.sv.plevel()
        self.text(T * 0.4, self.ch - T * 1.0, tr("plvl", lvl), "s", GOLD, "w")
        self.bar(T * 0.4, self.ch - T * 0.7, T * 4.4, self.ch - T * 0.35, xp / float(need))
        self.footer(tr("menu_hint"))
        us = self.upd.get("state")
        msg = {"checking": tr("upd_checking"), "downloading": tr("upd_down", self.upd.get("version", "")),
               "ready": tr("upd_ready", self.upd.get("version", "")), "error": tr("upd_err")}.get(us)
        if msg:
            self.text(self.cw - T * 0.4, T * 0.35, msg, "xs", GREEN if us == "ready" else DIM, "e")
        self.text(self.cw - T * 0.4, self.ch - T * 0.9, "v" + APP_VERSION, "xs", DIM, "e")

    # --- вибір рівня ----------------------------------------------------------------
    def key_levels(self, n):
        un = self.sv.unlocked()
        if n == "left":
            self.sel = max(0, self.sel - 1)
        elif n == "right":
            self.sel = min(un, self.sel + 1)
        elif n == "up":
            self.sel = max(0, self.sel - 16)
        elif n == "down":
            self.sel = min(un, self.sel + 16)
        elif n in ("enter", "space"):
            self.start_level(self.sel)
        elif n == "esc":
            self.go("menu")

    def draw_levels(self):
        T, un = self.T, self.sv.unlocked()
        self.draw_bg(0)
        self.text(self.cw // 2, T * 0.8, tr("levels").upper(), "l", GOLD)
        cell = self.cw * 0.9 / 16
        x0, y0 = self.cw * 0.05, T * 1.6
        rh = cell * 0.95
        vis = max(1, int((self.ch - T * 4.1 - y0) / rh))
        tot = (len(LEVELS) + 15) // 16
        top = getattr(self, "lscroll", 0)
        r = self.sel // 16
        if r < top:
            top = r
        if r >= top + vis:
            top = r - vis + 1
        top = max(0, min(top, max(0, tot - vis)))
        self.lscroll = top
        if tot > vis:
            bx = self.cw * 0.965
            by0, by1 = y0, y0 + vis * rh
            self.canvas.create_rectangle(bx, by0, bx + 5, by1, fill="#1c1833", outline="")
            hh = (by1 - by0) * vis / tot
            hy = by0 + (by1 - by0) * top / tot
            self.canvas.create_rectangle(bx, hy, bx + 5, hy + hh, fill=GOLD, outline="")
        for i in range(top * 16, min(len(LEVELS), (top + vis) * 16)):
            cx, cy = x0 + (i % 16) * cell, y0 + (i // 16 - top) * rh
            inf = self.sv.info(i)
            locked = i > un
            g = inf["grade"] if inf else ""
            on = i == self.sel
            self.panel(cx + 2, cy + 2, cx + cell - 4, cy + cell * 0.9, GOLD if on else GRADE_COL[g] if inf else EDGE,
                       "#2a2548" if on else PANEL)
            self.text(cx + cell / 2, cy + cell * 0.32, str(i + 1), "m", DIM if locked else (GOLD if on else TEXT))
            if inf:
                self.text(cx + cell / 2, cy + cell * 0.68, g + " " + "*" * inf["stars"], "xs", GRADE_COL[g])
            elif locked:
                self.text(cx + cell / 2, cy + cell * 0.68, "—", "xs", DIM)
        i = self.sel
        inf = self.sv.info(i)
        name = pick(LEVELS[i]["name"])
        self.panel(self.cw * 0.05, self.ch - T * 3.9, self.cw * 0.95, self.ch - T * 1.0, "#8a84a3")
        self.text(self.cw * 0.07, self.ch - T * 3.4, tr("lvl_n_name", i + 1, name), "m", GOLD, "w")
        th = pick(THEMES[LEVELS[i]["theme"]]["name"])
        self.text(self.cw * 0.07, self.ch - T * 2.7, "%s: %s   %s: %s" % (tr("world"), th, tr("par"), fmt_time(level_par(i))), "s", DIM, "w")
        if inf:
            self.text(self.cw * 0.07, self.ch - T * 2.0, "%s: %s   %s %s   %s %d   %s %d" % (
                tr("best"), fmt_time(inf["best"]), tr("grade"), inf["grade"], tr("coins"), inf["coins"],
                tr("deaths"), inf["deaths"]), "s", TEXT, "w")
        self.footer(tr("levels_hint"))

    # --- налаштування ------------------------------------------------------------------
    def settings_rows(self):
        sv = self.sv
        onoff = lambda v: tr("on") if v else tr("off")
        return [
            (tr("language"), tr("lang_name")),
            (tr("fullscreen"), onoff(sv["fullscreen"])),
            (tr("window_size"), tr("auto") if sv["win"] == 0 else "x%d" % sv["win"]),
            (tr("shake"), onoff(sv["shake"])), (tr("particles"), onoff(sv["fx"])),
            (tr("timer"), onoff(sv["timer"])), (tr("pname"), sv["name"]),
            (tr("show_fps"), onoff(sv["fps"])), (tr("fps_limit"), str(sv["cap"])),
            (tr("graphics"), pick(STR["gfx_names"]).split("|")[sv["perf"]]),
            (tr("sfx_vol"), "%d/10" % sv["svol"]), (tr("music_vol"), "%d/10" % sv["mvol"]),
            (tr("controls"), "›"),
            (tr("reset_confirm") if self.reset_armed else tr("reset"), None), (tr("back"), None)]

    def key_settings(self, n):
        sv, i = self.sv, self.sel
        rows = self.settings_rows()
        if n == "up":
            self.sel = (i - 1) % len(rows)
            self.reset_armed = False
        elif n == "down":
            self.sel = (i + 1) % len(rows)
            self.reset_armed = False
        elif n == "esc":
            self.leave_settings()
        elif n in ("left", "right", "enter", "space"):
            d = -1 if n == "left" else 1
            if i == 0:
                sv["lang"] = "en" if sv["lang"] == "uk" else "uk"
                set_lang(sv["lang"])
                self.apply_window()
            elif i == 1:
                self.toggle_fullscreen()
            elif i == 2:
                k = WIN_SIZES.index(sv["win"]) if sv["win"] in WIN_SIZES else 0
                sv["win"] = WIN_SIZES[(k + d) % len(WIN_SIZES)]
                self.apply_window()
            elif i == 3:
                sv["shake"] = not sv["shake"]
            elif i == 4:
                sv["fx"] = not sv["fx"]
            elif i == 5:
                sv["timer"] = not sv["timer"]
            elif i == 6 and n in ("enter", "space"):
                self.start_edit(tr("pname"), sv["name"], 12, lambda s: sv.__setitem__("name", s or "Player"))
            elif i == 7:
                sv["fps"] = not sv["fps"]
            elif i == 8:
                caps = [30, 60, 120, 240]
                k = caps.index(sv["cap"]) if sv["cap"] in caps else 1
                sv["cap"] = caps[(k + d) % len(caps)]
            elif i == 9:
                sv["perf"] = (sv["perf"] + d) % 4
                sv["zcap"] = 0
                self.apply_window()
            elif i == 10:
                sv["svol"] = max(0, min(10, sv["svol"] + d)) if n in ("left", "right") else (sv["svol"] + 1) % 11
                self.audio.sfx("coin")
            elif i == 11:
                sv["mvol"] = max(0, min(10, sv["mvol"] + d)) if n in ("left", "right") else (sv["mvol"] + 1) % 11
            elif i == 12 and n in ("enter", "space", "right"):
                self.go("controls", 0)
                self.sel2 = 0
            elif i == 13 and n in ("enter", "space"):
                if self.reset_armed:
                    sv.reset()
                    self.reset_armed = False
                    self.toast = (tr("on"), 1.0)
                else:
                    self.reset_armed = True
            elif i == 14 and n in ("enter", "space"):
                self.leave_settings()

    def leave_settings(self):
        if self.back_state == "pause":
            self.state, self.sel = "pause", 0
        else:
            self.go("menu", 6)

    def draw_settings(self):
        T = self.T
        self.draw_bg(0)
        self.text(self.cw // 2, T * 1.2, tr("settings").upper(), "l", GOLD)
        rows = self.settings_rows()
        self.draw_list([r[0] for r in rows], self.sel, T * 3.0, T * 1.15, 0.7, [r[1] for r in rows])
        self.text(self.cw - T * 0.4, self.ch - T * 0.9, "audio: " + self.audio.status()[:70], "xs", DIM, "e")
        self.footer(tr("settings_hint"))
        if self.editing:
            self.draw_edit()

    # --- керування (зміна клавіш) ---------------------------------------------------------
    def key_controls(self, n):
        rows = len(ACTIONS) + 2
        if self.binding is not None:
            return
        if n == "up":
            self.sel = (self.sel - 1) % rows
        elif n == "down":
            self.sel = (self.sel + 1) % rows
        elif n in ("left", "right") and self.sel < len(ACTIONS):
            self.sel2 = 1 - getattr(self, "sel2", 0)
        elif n == "esc":
            self.go("settings", 10)
        elif n == "back" and self.sel < len(ACTIONS):
            self.clear_key(ACTIONS[self.sel], getattr(self, "sel2", 0))
        elif n in ("enter", "space"):
            if self.sel < len(ACTIONS):
                self.binding = (ACTIONS[self.sel], getattr(self, "sel2", 0))
            elif self.sel == len(ACTIONS):
                self.reset_keys()
                self.toast = (tr("on"), 1.0)
            else:
                self.go("settings", 10)

    def draw_controls(self):
        T = self.T
        self.draw_bg(0)
        self.text(self.cw // 2, T * 1.2, tr("controls").upper(), "l", GOLD)
        sel2 = getattr(self, "sel2", 0)
        y0, step = T * 2.6, T * 1.15
        for i, act in enumerate(ACTIONS):
            y = y0 + i * step
            on = i == self.sel
            if on:
                self.panel(self.cw * 0.12, y - step * 0.45, self.cw * 0.88, y + step * 0.45, GOLD, "#2a2548")
            self.text(self.cw * 0.16, y, tr("a_" + act), "m", GOLD if on else TEXT, "w")
            ks = self.keys_of(act)
            for slot in (0, 1):
                bx = self.cw * (0.55 if slot == 0 else 0.74)
                hot = on and slot == sel2
                lab = tr("press_key") if (self.binding == (act, slot)) else key_label(ks[slot])
                self.panel(bx - T * 1.5, y - step * 0.38, bx + T * 1.5, y + step * 0.38, GREEN if hot else EDGE, "#100d1c")
                self.text(bx, y, lab, "s" if len(lab) < 9 else "xs", GREEN if hot else TEXT)
        for j, name in enumerate((tr("ctl_reset"), tr("back"))):
            i = len(ACTIONS) + j
            self.text(self.cw // 2, y0 + (len(ACTIONS) + 0.4 + j * 1.0) * step, name, "m", GOLD if i == self.sel else TEXT)
        self.footer(tr("press_key_full") if self.binding is not None else tr("ctl_hint"))

    def draw_edit(self):
        T, ed = self.T, self.editing
        self.panel(self.cw * 0.15, self.ch * 0.36, self.cw * 0.85, self.ch * 0.64, GOLD, "#100d1c")
        self.text(self.cw // 2, self.ch * 0.42, ed["label"], "s", DIM)
        cur = "_" if int(self.clock * 2) % 2 == 0 else " "
        self.text(self.cw // 2, self.ch * 0.5, ed["buf"] + cur, "m", GOLD)
        self.text(self.cw // 2, self.ch * 0.58, tr("mp_text_hint"), "xs", DIM)

    # --- скіни ---------------------------------------------------------------------------
    def key_skins(self, n):
        k = len(SKINS)
        if n == "left":
            self.sel = (self.sel - 1) % k
        elif n == "right":
            self.sel = (self.sel + 1) % k
        elif n == "up":
            self.sel = self.sel - 11 if self.sel >= 11 else (self.sel + ((k - 1 - self.sel) // 11) * 11)
        elif n == "down":
            self.sel = self.sel + 11 if self.sel + 11 < k else self.sel % 11
        elif n in ("enter", "space"):
            if self.sel in self.sv["skins"]:
                self.sv["skin"] = self.sel
        elif n == "esc":
            self.go("menu", 3)

    def draw_skins(self):
        T, sv = self.T, self.sv
        self.draw_bg(0)
        self.text(self.cw // 2, T * 0.8, tr("skins").upper(), "l", GOLD)
        cell = T * 1.5
        gx = (self.cw - cell * 11) / 2
        rows_all = (len(SKINS) + 10) // 11
        first = min(max(0, self.sel // 11 - 1), max(0, rows_all - 4))
        for i, sk in enumerate(SKINS):
            if not first <= i // 11 < first + 4:
                continue
            x, y = gx + (i % 11) * cell, T * 1.4 + (i // 11 - first) * cell * 1.1
            own = i in sv["skins"]
            on = i == self.sel
            self.panel(x + 3, y + 3, x + cell - 3, y + cell * 1.05, GOLD if on else RARITY_COL[sk["rar"]] if own else EDGE,
                       "#2a2548" if on else PANEL)
            spr = self.skin_sprites(i) if own else self.silhouette()
            self.canvas.create_image(int(x + cell / 2), int(y + cell * 0.55), image=spr["p_idle_R"], anchor="center")
            if sv["skin"] == i:
                self.text(x + cell / 2, y + cell * 0.93, "✔", "xs", GREEN)
        if rows_all > 4:                         # смужка прокручування збоку
            x = gx + cell * 11 + T * 0.3
            hgt = cell * 1.1 * 4
            self.panel(x, T * 1.4, x + T * 0.25, T * 1.4 + hgt, EDGE)
            hh = hgt * 4 / rows_all
            yy = T * 1.4 + (hgt - hh) * first / max(1, rows_all - 4)
            self.panel(x, yy, x + T * 0.25, yy + hh, GOLD)
        i = self.sel
        sk = SKINS[i]
        own = i in sv["skins"]
        self.text(self.cw * 0.9, self.ch - T * 5.4, "%d/%d" % (len(sv["skins"]), len(SKINS)), "xs", DIM, "e")
        self.panel(self.cw * 0.08, self.ch - T * 5.85, self.cw * 0.92, self.ch - T * 1.0, RARITY_COL[sk["rar"]])
        spr = self.skin_sprites(i) if own else self.silhouette()
        self.canvas.create_image(int(self.cw * 0.17), int(self.ch - T * 3.5), image=spr["p_idle_R"], anchor="center")
        self.text(self.cw * 0.25, self.ch - T * 5.1, pick(sk["n"]) if own else "???", "m", GOLD, "w")
        self.text(self.cw * 0.25, self.ch - T * 4.4, "%s: %s   (+%d XP)" % (tr("rarity"), pick(RARITY[sk["rar"]]), RARITY_XP[sk["rar"]]),
                  "s", RARITY_COL[sk["rar"]], "w")
        kind, need = sk["cond"]
        self.text(self.cw * 0.25, self.ch - T * 3.6, (lambda t: t % need if "%" in t else t)(pick(SKIN_COND[kind])), "s", TEXT, "w")
        if own:
            self.text(self.cw * 0.25, self.ch - T * 2.6, tr("equipped") if sv["skin"] == i else tr("equip"), "s", GREEN, "w")
        else:
            have, need = sv.skin_progress(i)
            self.text(self.cw * 0.25, self.ch - T * 2.8, tr("progress", have, need), "s", DIM, "w")
            self.bar(self.cw * 0.25, self.ch - T * 2.3, self.cw * 0.8, self.ch - T * 1.9, have / float(need), RARITY_COL[sk["rar"]])
        self.footer(tr("skins_hint"))

    # --- прокачка ------------------------------------------------------------------------
    def key_upgrades(self, n):
        if n == "up":
            self.sel = (self.sel - 1) % len(UPGRADES)
        elif n == "down":
            self.sel = (self.sel + 1) % len(UPGRADES)
        elif n in ("enter", "space", "right"):
            key, cap = UPGRADES[self.sel][0], UPGRADES[self.sel][1]
            if self.sv.buy(key, cap):
                self.burst(self.cw / self.T / 2, 6, [GOLD, "#fff1b0"], 12)
        elif n == "esc":
            self.go("menu", 4)

    def draw_upgrades(self):
        T, sv = self.T, self.sv
        self.draw_bg(0)
        self.text(self.cw // 2, T * 0.8, tr("upgrades").upper(), "l", GOLD)
        lvl, xp, need = sv.plevel()
        self.text(self.cw // 2, T * 1.8, "%s    %s" % (tr("plvl", lvl), tr("points", sv.points())), "m", TEXT)
        self.bar(self.cw * 0.3, T * 2.4, self.cw * 0.7, T * 2.8, xp / float(need))
        self.text(self.cw // 2, T * 3.2, tr("xp_to", need - xp), "xs", DIM)
        vis = 6
        first = min(max(0, self.sel - 2), len(UPGRADES) - vis)
        for i, (key, cap, name, desc) in enumerate(UPGRADES):
            if not first <= i < first + vis:
                continue
            y = T * (4.4 + (i - first) * 1.4)
            on = i == self.sel
            lv = sv.up(key)
            self.panel(self.cw * 0.1, y - T * 0.62, self.cw * 0.9, y + T * 0.62, GOLD if on else EDGE)
            self.text(self.cw * 0.13, y - T * 0.22, ("▶ " if on else "") + pick(name), "m", GOLD if on else TEXT, "w")
            self.text(self.cw * 0.13, y + T * 0.33, pick(desc), "xs", DIM, "w")
            for k in range(cap):
                px = self.cw * 0.88 - (cap - k) * T * 0.55
                self.canvas.create_rectangle(px, y - T * 0.25, px + T * 0.4, y + T * 0.25,
                                             fill=GOLD if k < lv else "#0a0814", outline=EDGE)
            if lv >= cap:
                self.text(self.cw * 0.88 - cap * T * 0.55 - T * 0.2, y, tr("maxed"), "xs", GREEN, "e")
        if first > 0:
            self.text(self.cw * 0.5, T * 3.65, "▲", "s", DIM)
        if first + vis < len(UPGRADES):
            self.text(self.cw * 0.5, T * (4.4 + vis * 1.4 - 0.2), "▼", "s", DIM)
        self.text(self.cw // 2, self.ch - T * 1.0, tr("mp_note"), "xs", DIM)
        self.footer(tr("upg_hint"))

    # --- статистика ------------------------------------------------------------------------
    def key_stats(self, n):
        if n in ("esc", "enter", "space"):
            self.go("menu", 5)

    def draw_stats(self):
        T, sv = self.T, self.sv
        st = sv["st"]
        self.draw_bg(0)
        self.text(self.cw // 2, T * 0.9, tr("stats").upper(), "l", GOLD)
        rows = [("s_levels", "%d / %d" % (sv.done_count(), len(LEVELS))), ("s_stars", "%d / %d" % (sv.stars_total(), 3 * len(LEVELS))),
                ("s_grades_s", sv.s_count()), ("s_coins", st["coins"]), ("s_deaths", st["deaths"]), ("s_stomps", st["stomps"]),
                ("s_time", "%.1f" % (st["time"] / 3600.0)), ("s_races", st["races"]), ("s_race_wins", st["race_wins"]),
                ("s_pvp", st["pvp"]), ("s_pvp_wins", st["pvp_wins"]), ("skins", "%d / %d" % (len(sv["skins"]), len(SKINS)))]
        for i, (k, v) in enumerate(rows):
            y = T * (2.1 + i * 0.85)
            self.text(self.cw * 0.2, y, tr(k) if k in STR else k, "m", TEXT, "w")
            self.text(self.cw * 0.8, y, str(v), "m", GOLD, "e")
        self.footer(tr("back") + ": Esc")



# ----------------------------------------------------------------------------
#  Одиночна гра: рівні, камера, HUD, пауза, екран проходження
# ----------------------------------------------------------------------------
class Play:
    def init_play(self):
        self.world = self.cp = None
        self.level_i = 0
        self.deaths, self.level_t, self.intro_t, self.clear_t = 0, 0.0, 0.0, 0.0
        self.hint_keys, self.result, self.clear_stage = [], None, 0
        self.acc = 0.0
        self.mp_menu = False
        self.state = "menu"
        self.tick()

    # --- запуск ---------------------------------------------------------------------------
    def start_level(self, i):
        i = max(0, min(i, len(LEVELS) - 1))
        rows, hints = level_rows(i)
        self.level_i, self.hint_keys = i, hints
        self.world = World(rows, hints, stats=[self.sv.player_stats()])
        self.cp = self.world.clone()
        self.state, self.sel = "play", 0
        self.deaths, self.level_t, self.intro_t, self.clear_t = 0, 0.0, 2.2, 0.0
        self.particles, self.shake, self.toast = [], 0.0, ("", 0.0)
        self.jump_edge, self.result, self.clear_stage = False, None, 0
        self.set_theme(LEVELS[i]["theme"])
        self.cam = self.cam_target(self.world, self.world.player)

    def respawn(self):
        self.world = self.cp.clone()
        self.cam = self.cam_target(self.world, self.world.player)
        self.jump_edge = False

    def cam_target(self, w, p):
        vw = self.fw / float(self.T)
        t = p.x + p.w / 2 - vw / 2 + p.facing * 1.8
        return max(0.0, min(max(0.0, w.W - vw), t))

    def make_input(self):
        h, i = self.held, Input()
        i.left, i.right, i.jump_held = "left" in h, "right" in h, "jump" in h
        i.crouch, i.walk, i.fire, i.interact = "crouch" in h, "walk" in h, "fire" in h, "interact" in h
        return i

    # --- кадр -------------------------------------------------------------------------------
    def tick(self):
        t0 = time.perf_counter()
        dt = min(0.1, t0 - self.last)
        self.last = t0
        self.clock += dt
        try:
            self.update(dt)
            self.draw()
        except Exception:
            import traceback
            traceback.print_exc()
            if getattr(self, "debug", False):
                raise
            self.state = "menu"
        t_draw = time.perf_counter()
        try:
            self.root.update_idletasks()               # змушуємо Tk намалювати кадр зараз, щоб виміряти справжню вартість
        except Exception:
            pass
        t1 = time.perf_counter()
        used = (t1 - t0) * 1000.0
        self.prof = ((t_draw - t0) * 1000.0, (t1 - t_draw) * 1000.0)
        self.ema += (used - self.ema) * 0.05
        self.fps_n += 1
        if t1 - self.fps_t >= 1.0:
            self.fps_v, self.fps_n, self.fps_t = self.fps_n, 0, t1
        # автоякість: якщо кадр стабільно дорожчий за ~22 мс — спрощуємо графіку на один рівень
        if self.ema > 22.0 and self.sv["perf"] < 3:
            self.slow += 1
            if self.slow > 60:
                self.slow, self.ema = 0, 8.0
                self.sv["perf"] = self.sv["perf"] + 1
                self.apply_window()
                self.toast = (tr("auto_q") + ": " + pick(STR["gfx_names"]).split("|")[self.sv["perf"]], 3.0)
        else:
            self.slow = 0
        cap = max(30, int(self.sv["cap"]))
        self.root.after(max(1, int(1000.0 / cap - used)) if self.hires else max(1, int(8 - used)), self.tick)

    def music_for_state(self):
        st = self.state
        if st == "play":
            if self.level_i >= len(LEVELS) - 1:
                return "boss"
            return "play_a" if LEVELS[self.level_i]["theme"] % 2 == 0 else "play_b"
        if st == "mp_play":
            return "play_b"
        if st == "clear":
            return None
        if st == "pause":
            return self.audio.want
        return "menu"

    def update(self, dt):
        self.toast = (self.toast[0], max(0.0, self.toast[1] - dt))
        self.audio.music(self.music_for_state())
        self.audio.update(dt)
        if self.state == "play":
            self.update_play(dt)
        elif self.state == "mp_play" or self.state in ("mp_start", "mp_search", "mp_connect", "mp_rooms", "mp_room", "mp_results"):
            self.update_mp(dt)
        elif self.state == "clear":
            self.update_particles(dt, self.world)
        elif self.state == "pause":
            pass
        else:
            self.shake = 0.0
            for q in self.particles:
                q[4] -= dt
            self.particles = [q for q in self.particles if q[4] > 0]

    def update_play(self, dt):
        w = self.world
        self.intro_t = max(0.0, self.intro_t - dt)
        self.level_t += dt
        self.acc += dt
        inp = self.make_input()
        while self.acc >= DT:
            self.acc -= DT
            inp.jump_edge = self.jump_edge
            self.jump_edge = False
            w.step(inp)
            if w.checkpoint_req:
                w.checkpoint_req = False
                self.cp = w.clone()
                self.toast = (tr("checkpoint"), 1.8)
        self.handle_events(w.events)
        w.events = []
        p = w.player
        if p.dead and p.dead_t > RESPAWN_DELAY:
            self.deaths += 1
            self.sv.add_stat("deaths")
            self.sv.save()
            self.respawn()
            return
        if w.won:
            self.clear_t += dt
            if self.clear_t > 1.0:
                self.finish_level()
        goal = self.cam_target(w, p)
        self.cam += (goal - self.cam) * min(1.0, dt * 5.0)
        self.update_particles(dt, w)

    def finish_level(self):
        w = self.world
        self.result = self.sv.complete_level(self.level_i, self.level_t, self.deaths, w.coins,
                                             w.total_coins, level_par(self.level_i), w.player.stomps)
        self.result.update(t=self.level_t, coins=w.coins, total=w.total_coins, deaths=self.deaths)
        self.state, self.clear_stage = "clear", 0

    # --- ввід станів ------------------------------------------------------------------------
    def key_play(self, n):
        if n == "esc":
            self.state, self.sel = "pause", 0
            self.held.clear()
        elif n == "r" and not self.world.player.dead:
            self.respawn()

    def pause_items(self):
        return [tr("resume"), tr("restart"), tr("settings"), tr("to_menu")]

    def key_pause(self, n):
        if n == "esc":
            self.state = "play"
        elif n == "up":
            self.sel = (self.sel - 1) % 4
        elif n == "down":
            self.sel = (self.sel + 1) % 4
        elif n in ("enter", "space"):
            if self.sel == 0:
                self.state = "play"
            elif self.sel == 1:
                self.start_level(self.level_i)
            elif self.sel == 2:
                self.back_state = "pause"
                self.state, self.sel = "settings", 0
            else:
                self.go("levels", self.level_i)

    def key_clear(self, n):
        res = self.result
        if n in ("enter", "space"):
            self.clear_stage += 1
            if self.clear_stage > len(res["new_skins"]):
                if self.level_i + 1 < len(LEVELS):
                    self.start_level(self.level_i + 1)
                else:
                    self.state = "end"
            else:
                self.burst(self.cw / self.T / 2, 5, [GOLD, "#fff1b0", "#ffffff"], 40, 6.0, 2.0, 1.2, 2)
        elif n == "r" and self.clear_stage == 0:
            self.start_level(self.level_i)
        elif n == "esc":
            self.go("levels", self.level_i)

    def key_end(self, n):
        if n in ("enter", "space", "esc"):
            self.go("menu")

    # --- малювання -----------------------------------------------------------------------------
    def draw(self):
        self.canvas.delete("all")
        st = self.state
        if st == "menu":
            self.draw_menu()
        elif st in ("levels", "settings", "controls", "skins", "upgrades", "stats"):
            getattr(self, "draw_" + st)()
            if self.toast[1] > 0 and st in ("settings", "controls"):
                self.text(self.cw // 2, self.ch * 0.92, self.toast[0], "s", GREEN)
        elif st in ("play", "pause", "clear", "end"):
            self.draw_game()
            if st == "pause":
                self.draw_pause()
            elif st == "clear":
                self.draw_clear()
            elif st == "end":
                self.draw_end()
        else:
            self.draw_mp()
        self.draw_particles_overlay()
        if self.bench_t > self.clock:
            self.text(self.cw // 2, self.ch - self.T * 1.2, self.bench_txt, "xs", GOLD, width=int(self.cw * 0.95))
        if self.sv["fps"]:
            pr = getattr(self, "prof", (0, 0))
            try:
                items = len(self.canvas.find_all())
            except Exception:
                items = 0
            self.text(self.cw - self.T * 0.4, self.ch - self.T * 0.4,
                      "%d FPS | code %.0f ms | render %.0f ms | items %d | x%d %dx%d | F4=bench" % (
                          self.fps_v, pr[0], pr[1], items, self.z, self.fw, self.ch), "xs", GREEN, "e")

    def draw_particles_overlay(self):
        if self.state in ("menu", "upgrades", "skins", "levels", "settings", "controls", "stats", "end") and self.particles:
            T = self.T
            for q in self.particles:
                x, y = q[0] * T, q[1] * T
                r = max(2, self.z) * q[6]
                self.canvas.create_rectangle(x, y, x + r, y + r, fill=q[5], outline="")

    def draw_game(self):
        w = self.world
        self.draw_bg()
        self.draw_world(w, w.player, names=False)
        self.draw_hud(w, w.player, LEVELS[self.level_i]["name"], self.level_i + 1)

    def draw_hud(self, w, p, name, num, deaths=None, timer=None):
        T = self.T
        deaths = self.deaths if deaths is None else deaths
        timer = self.level_t if timer is None else timer
        self.text(T * 0.4, T * 0.35, "%s · %s" % (tr("level_n", num), pick(name).upper()), "s", GOLD, "w")
        line = tr("coins_hud", w.coins, w.total_coins) + "   " + tr("deaths_hud", deaths)
        if p.shield > 0:
            line += "   " + tr("shield_hud", p.shield)
        self.text(T * 0.4, T * 0.8, line, "xs", TEXT, "w")
        if self.sv["timer"]:
            self.text(self.cw - T * 0.4, T * 0.35, fmt_time(timer), "s", TEXT, "e")
        for i in range(p.keys):
            self.canvas.create_image(self.cw - T * (0.4 + i * 0.7), T * 0.7, image=self.S["key"], anchor="ne")
        self.draw_sign_hint(w, p, self.hint_keys)
        if self.toast[1] > 0:
            self.text(self.cw // 2, self.ch - T * 1.4, self.toast[0], "m", GREEN)
        if self.intro_t > 0.3 and self.state in ("play", "mp_play"):
            y = self.ch * 0.36
            self.panel(self.cw * 0.2, y - T, self.cw * 0.8, y + T * 1.3)
            self.text(self.cw // 2, y - T * 0.15, tr("level_n", num), "l", GOLD)
            self.text(self.cw // 2, y + T * 0.75, pick(name), "m", TEXT)
        if p.dead and w.mode != "pvp":
            self.text(self.cw // 2, self.ch * 0.4, tr("d_" + p.reason) if ("d_" + p.reason) in STR else "!", "xl", RED)
            self.text(self.cw // 2, self.ch * 0.4 + T * 1.5, tr("respawning"), "s", DIM)
        if self.state == "play" and not p.dead and self.level_t < 14:
            self.text(self.cw // 2, self.ch - T * 0.3, tr("controls_hint"), "xs", DIM)

    def draw_pause(self):
        T = self.T
        self.panel(self.cw * 0.28, self.ch * 0.2, self.cw * 0.72, self.ch * 0.8)
        self.text(self.cw // 2, self.ch * 0.29, tr("paused"), "l", GOLD)
        self.draw_list(self.pause_items(), self.sel, self.ch * 0.42, T * 1.2, 0.34)
        self.text(self.cw // 2, self.ch * 0.75, tr("pause_hint"), "xs", DIM)

    def draw_clear(self):
        T, res = self.T, self.result
        st = self.clear_stage
        if st == 0:
            self.panel(self.cw * 0.2, self.ch * 0.1, self.cw * 0.8, self.ch * 0.9)
            self.text(self.cw // 2, self.ch * 0.18, tr("cleared"), "l", GOLD)
            self.text(self.cw * 0.3, self.ch * 0.4, res["grade"], "xxl", GRADE_COL[res["grade"]])
            self.text(self.cw * 0.3, self.ch * 0.56, "*" * res["stars"] + "." * (3 - res["stars"]), "l", GOLD)
            lines = ["%s: %s  (%s %s)" % (tr("time"), fmt_time(res["t"]), tr("par"), fmt_time(level_par(self.level_i))),
                     "%s: %d / %d" % (tr("coins"), res["coins"], res["total"]),
                     "%s: %d" % (tr("deaths"), res["deaths"]),
                     tr("xp_gain", res["xp"])]
            for i, s in enumerate(lines):
                self.text(self.cw * 0.45, self.ch * (0.33 + i * 0.09), s, "m", GREEN if i == 3 else TEXT, "w")
            y = 0.7
            if res["levels_up"] > 0:
                self.text(self.cw // 2, self.ch * y, tr("level_up", res["plevel"]), "s", GOLD)
                y += 0.06
            if not res["first"]:
                self.text(self.cw // 2, self.ch * y, tr("replay_xp"), "xs", DIM)
            if res["new_skins"]:
                self.text(self.cw // 2, self.ch * 0.82, tr("new_skin") + " →", "s", RARITY_COL[3])
            self.text(self.cw // 2, self.ch * 0.88, tr("next_level") if self.level_i + 1 < len(LEVELS) else tr("press_enter"), "s", GREEN)
        else:
            i = res["new_skins"][st - 1]
            sk = SKINS[i]
            col = RARITY_COL[sk["rar"]]
            self.panel(self.cw * 0.25, self.ch * 0.15, self.cw * 0.75, self.ch * 0.85, col)
            self.text(self.cw // 2, self.ch * 0.25, tr("new_skin"), "l", col)
            self.canvas.create_image(self.cw // 2, int(self.ch * 0.46), image=self.skin_sprites(i)["p_idle_R"], anchor="center")
            self.text(self.cw // 2, self.ch * 0.6, pick(sk["n"]), "m", GOLD)
            self.text(self.cw // 2, self.ch * 0.67, pick(RARITY[sk["rar"]]), "s", col)
            self.text(self.cw // 2, self.ch * 0.74, tr("skin_xp", RARITY_XP[sk["rar"]]), "s", GREEN)
            self.text(self.cw // 2, self.ch * 0.8, tr("press_enter"), "xs", DIM)

    def draw_end(self):
        T = self.T
        self.panel(self.cw * 0.15, self.ch * 0.22, self.cw * 0.85, self.ch * 0.78)
        self.text(self.cw // 2, self.ch * 0.34, tr("all_done"), "l", GOLD)
        self.text(self.cw // 2, self.ch * 0.52, tr("all_done2"), "m", TEXT)
        self.text(self.cw // 2, self.ch * 0.7, tr("press_enter"), "m", GREEN)



# ----------------------------------------------------------------------------
#  Мультиплеєр (клієнт): підключення, кімнати, перегони, PvP, кооператив
# ----------------------------------------------------------------------------
MODES = ["race", "pvp", "coop"]
MAX_PLAYERS = {"race": 8, "pvp": 4, "coop": 4}


def mp_level_name(mode, level):
    if mode == "pvp":
        return pick(ARENAS[max(0, min(level, len(ARENAS) - 1))][1])
    return pick(LEVELS[max(0, min(level, len(LEVELS) - 1))]["name"])


def mp_level_count(mode):
    return len(ARENAS) if mode == "pvp" else len(LEVELS)


class Multi:
    def init_multi(self):
        self.net = None
        self.rooms, self.room, self.mp, self.mp_res = [], None, None, None
        self.mp_msg, self.rooms_t, self.in_t, self.last_key = "", 0.0, 0.0, None
        self.mp_extra = []

    # --- підключення --------------------------------------------------------------------
    def mp_open(self):
        self.auto_create = False
        if self.net is not None and self.net.status == "ok" and self.net.my_id is not None:
            self.go("mp_rooms")
            self.net.send({"t": "rooms"})
        else:
            self.go("mp_start", 0)

    # --- простий вхід: «Створити кімнату» / «Приєднатися» (авто-пошук) --------------------------
    def key_mp_start(self, n):
        if n == "up":
            self.sel = (self.sel - 1) % 5
        elif n == "down":
            self.sel = (self.sel + 1) % 5
        elif n in ("enter", "space"):
            if self.sel == 0:
                self.auto_create = True
                self.host_here()
            elif self.sel == 1:
                self.mp_msg = ""
                self.search_t = 0.0
                self.go("mp_search", 0)
            elif self.sel == 2:
                self.start_edit(tr("pname"), self.sv["name"], 12, lambda s: self.sv.__setitem__("name", s or "Player"))
            elif self.sel == 3:
                self.go("mp_connect", 2)
            else:
                self.go("menu", 2)
        elif n == "esc":
            self.go("menu", 2)

    def draw_mp_start(self):
        T = self.T
        self.draw_bg(0)
        self.text(self.cw // 2, T * 1.3, tr("mp_title"), "l", GOLD)
        rows = [(tr("mp_create_room"), None), (tr("mp_join_search"), None), (tr("pname"), self.sv["name"]),
                (tr("mp_manual"), None), (tr("back"), None)]
        self.draw_list([r[0] for r in rows], self.sel, T * 3.6, T * 1.3, 0.8, [r[1] for r in rows])
        if self.mp_msg:
            self.text(self.cw // 2, T * 10.0, self.mp_msg, "s", GOLD, width=int(self.cw * 0.8))
        self.text(self.cw // 2, T * 11.4, tr("mp_help"), "xs", DIM, width=int(self.cw * 0.9))
        self.footer(tr("settings_hint"))
        if self.editing:
            self.draw_edit()

    def key_mp_search(self, n):
        lan = self.lan_list()
        if n == "up" and lan:
            self.sel = (self.sel - 1) % (len(lan) + 1)
        elif n == "down" and lan:
            self.sel = (self.sel + 1) % (len(lan) + 1)
        elif n in ("enter", "space") and self.sel < len(lan):
            self.connect_lan(lan[self.sel])
        elif n in ("enter", "space") or n == "esc":
            self.mp_disconnect()
            self.go("mp_start", 1)

    def connect_lan(self, item):
        ip, port, name = item
        self.sv["server"] = "%s:%d" % (ip, port)
        self.net = NetClient()
        self.net.connect(self.sv["server"], self.sv["name"], self.sv["skin"])
        self.mp_msg = tr("mp_connecting")

    def draw_mp_search(self):
        T = self.T
        self.draw_bg(0)
        lan = self.lan_list()
        self.text(self.cw // 2, T * 1.3, tr("mp_join_search").upper(), "l", GOLD)
        dots = "." * (1 + int(self.clock * 2) % 3)
        if not lan:
            self.text(self.cw // 2, T * 5.0, tr("mp_searching") + dots, "m", TEXT)
            self.text(self.cw // 2, T * 7.0, tr("mp_vpn_help"), "xs", DIM, width=int(self.cw * 0.85))
        rows = [(tr("mp_lan_game") % name, ip) for ip, port, name in lan] + [(tr("back"), None)]
        self.draw_list([r[0] for r in rows], min(self.sel, len(rows) - 1) if lan else len(rows) - 1, T * 3.6, T * 1.2, 0.8, [r[1] for r in rows])
        if self.mp_msg:
            self.text(self.cw // 2, T * 10.4, self.mp_msg, "s", GOLD, width=int(self.cw * 0.8))
        self.footer(tr("mp_lobby_hint"))

    def mp_disconnect(self):
        if self.net:
            self.net.close()
        self.net, self.room, self.mp = None, None, None

    def lan_list(self):
        if getattr(self, "lan", None) is None:
            self.lan = LanScan()
        return self.lan.poll()

    def key_mp_connect(self, n):
        lan = self.lan_list()
        last = 4 + len(lan)
        if n == "up":
            self.sel = (self.sel - 1) % (last + 1)
        elif n == "down":
            self.sel = (self.sel + 1) % (last + 1)
        elif n in ("enter", "space") and 4 <= self.sel < last:
            ip, port, name = lan[self.sel - 4]
            self.sv["server"] = "%s:%d" % (ip, port)
            if self.net is None or self.net.status in ("failed", "lost", "idle"):
                self.net = NetClient()
                self.net.connect(self.sv["server"], self.sv["name"], self.sv["skin"])
                self.mp_msg = tr("mp_connecting")
        elif n in ("enter", "space"):
            if self.sel == 0:
                self.start_edit(tr("mp_server"), self.sv["server"], 40, lambda s: self.sv.__setitem__("server", s or "127.0.0.1:7777"))
            elif self.sel == 1:
                self.start_edit(tr("pname"), self.sv["name"], 12, lambda s: self.sv.__setitem__("name", s or "Player"))
            elif self.sel == 2:
                if self.net is None or self.net.status in ("failed", "lost", "idle"):
                    self.net = NetClient()
                    self.net.connect(self.sv["server"], self.sv["name"], self.sv["skin"])
                    self.mp_msg = tr("mp_connecting")
            elif self.sel == 3:
                self.host_here()
            else:
                self.mp_disconnect()
                self.go("menu", 2)
        elif n == "esc":
            self.mp_disconnect()
            self.go("menu", 2)

    def host_here(self):
        """Запускає сервер на цьому комп'ютері й підключається до нього."""
        port = DEFAULT_PORT
        if getattr(self, "hosting", None) is None:
            try:
                self.hosting = server_start(port)
            except OSError as ex:
                if getattr(ex, "errno", 0) not in (98, 10048, 48):      # «порт зайнятий» — ймовірно, сервер уже є
                    self.mp_msg = tr("mp_failed", ex)
                    return
                self.hosting = False
        self.host_ip = local_ip()
        self.sv["server"] = "127.0.0.1:%d" % port
        self.mp_msg = tr("mp_hosting", self.host_ip, port)
        self.net = NetClient()
        self.net.connect(self.sv["server"], self.sv["name"], self.sv["skin"])

    def draw_mp_connect(self):
        T = self.T
        self.draw_bg(0)
        self.text(self.cw // 2, T * 1.3, tr("mp_title"), "l", GOLD)
        lan = self.lan_list()
        rows = [(tr("mp_server"), self.sv["server"]), (tr("pname"), self.sv["name"]), (tr("mp_connect"), None),
                (tr("mp_host"), None)]
        rows += [(tr("mp_lan_game") % name, ip) for ip, port, name in lan]
        rows.append((tr("back"), None))
        self.draw_list([r[0] for r in rows], self.sel, T * 3.2, T * 1.0, 0.75, [r[1] for r in rows])
        if not lan:
            self.text(self.cw // 2, T * 9.0, tr("mp_lan_none"), "xs", DIM, width=int(self.cw * 0.9))
        if self.mp_msg:
            self.text(self.cw // 2, T * 10.0, self.mp_msg, "s", GOLD, width=int(self.cw * 0.8))
        self.text(self.cw // 2, T * 11.4, tr("mp_help"), "xs", DIM, width=int(self.cw * 0.9))
        self.footer(tr("settings_hint"))
        if self.editing:
            self.draw_edit()

    # --- список кімнат ----------------------------------------------------------------------
    def rooms_rows(self):
        rows = [(tr("mp_create"), "create"), (tr("mp_join"), "join")]
        for r in self.rooms:
            label = "%s  %s · %s  %d/%d  %s" % (r["code"], tr("mode_" + r["mode"]), mp_level_name(r["mode"], r["level"]),
                                                 r["n"], MAX_PLAYERS[r["mode"]], r["host"])
            rows.append((label, r["code"]))
        rows.append((tr("back"), "back"))
        return rows

    def key_mp_rooms(self, n):
        rows = self.rooms_rows()
        if n == "up":
            self.sel = (self.sel - 1) % len(rows)
        elif n == "down":
            self.sel = (self.sel + 1) % len(rows)
        elif n in ("enter", "space"):
            act = rows[self.sel][1]
            if act == "create":
                self.net.send({"t": "create", "mode": "race", "level": min(self.sv.unlocked(), len(LEVELS) - 1)})
            elif act == "join":
                self.start_edit(tr("mp_code"), "", 4, lambda s: self.net.send({"t": "join", "code": s.upper().replace(" ", "")}), latin=True)
            elif act == "back":
                self.mp_disconnect()
                self.go("menu", 2)
            else:
                self.net.send({"t": "join", "code": act})
        elif n == "esc":
            self.mp_disconnect()
            self.go("menu", 2)

    def draw_mp_rooms(self):
        T = self.T
        self.draw_bg(0)
        self.text(self.cw // 2, T * 1.0, tr("mp_rooms").upper(), "l", GOLD)
        rows = self.rooms_rows()
        first = max(0, min(self.sel - 3, len(rows) - 7))
        vis = rows[first:first + 7]
        self.draw_list([r[0] for r in vis], self.sel - first, T * 3.0, T * 1.2, 0.92)
        if not self.rooms:
            self.text(self.cw // 2, self.ch * 0.8, tr("mp_empty"), "s", DIM)
        if self.mp_msg:
            self.text(self.cw // 2, self.ch * 0.88, self.mp_msg, "s", RED)
        self.footer(tr("mp_lobby_hint"))
        if self.editing:
            self.draw_edit()

    # --- кімната ----------------------------------------------------------------------------------
    def is_host(self):
        return self.room is not None and self.room["host"] == self.net.my_id

    def me_ready(self):
        for p in self.room["players"]:
            if p["id"] == self.net.my_id:
                return p["ready"]
        return False

    def room_rows(self):
        r = self.room
        host = self.is_host()
        rows = [(tr("mp_mode"), tr("mode_" + r["mode"])), (tr("mp_level"), mp_level_name(r["mode"], r["level"])),
                (tr("mp_ready"), tr("on") if self.me_ready() else tr("off")),
                (tr("mp_start") if host else tr("mp_waiting"), None), (tr("mp_leave"), None)]
        return rows

    def key_mp_room(self, n):
        if self.room is None:
            return
        r, host = self.room, self.is_host()
        i = self.sel
        if n == "up":
            self.sel = (i - 1) % 5
        elif n == "down":
            self.sel = (i + 1) % 5
        elif n == "esc":
            self.net.send({"t": "leave"})
        elif n in ("left", "right", "enter", "space"):
            d = -1 if n == "left" else 1
            if i == 0 and host:
                mode = MODES[(MODES.index(r["mode"]) + d) % 3]
                self.net.send({"t": "set", "mode": mode, "level": 0})
            elif i == 1 and host:
                cnt = mp_level_count(r["mode"])
                self.net.send({"t": "set", "mode": r["mode"], "level": (r["level"] + d) % cnt})
            elif i == 2 and n in ("enter", "space"):
                self.net.send({"t": "ready", "v": not self.me_ready()})
            elif i == 3 and host and n in ("enter", "space"):
                self.net.send({"t": "start"})
            elif i == 4 and n in ("enter", "space"):
                self.net.send({"t": "leave"})

    def draw_mp_room(self):
        T, r = self.T, self.room
        self.draw_bg(0)
        if r is None:
            return
        self.text(self.cw // 2, T * 0.9, "%s %s" % (tr("mp_code"), r["code"]), "l", GOLD)
        rows = self.room_rows()
        host = self.is_host()
        vals = [x[1] for x in rows]
        self.panel(self.cw * 0.03, T * 1.7, self.cw * 0.6, T * 8.8, EDGE)
        for i, (label, val) in enumerate(rows):
            y = T * (2.5 + i * 1.3)
            on = i == self.sel
            dim = (i in (0, 1) and not host)
            col = GOLD if on else (DIM if dim else TEXT)
            self.text(self.cw * 0.06, y, ("▶ " if on else "") + label, "s", col, "w")
            if val is not None:
                self.text(self.cw * 0.58, y, val, "s", col, "e", )
        note = {"race": tr("mp_race_note"), "pvp": tr("mp_pvp_note", PVP_TARGET), "coop": tr("mp_coop_note")}[r["mode"]]
        self.text(self.cw * 0.31, T * 8.0, note, "xs", DIM, width=int(self.cw * 0.52))
        self.panel(self.cw * 0.63, T * 1.7, self.cw * 0.97, T * 8.8, EDGE)
        self.text(self.cw * 0.65, T * 2.2, "%s %d/%d" % (tr("mp_players"), len(r["players"]), MAX_PLAYERS[r["mode"]]), "s", GOLD, "w")
        for k, p in enumerate(r["players"]):
            y = T * (3.3 + k * 0.7)
            self.canvas.create_image(int(self.cw * 0.67), int(y), image=self.skin_sprites(p["skin"])["p_idle_R"], anchor="center")
            tag = (" *" if p["id"] == r["host"] else "") + (" (%s)" % tr("you") if p["id"] == self.net.my_id else "")
            self.text(self.cw * 0.7, y, p["name"] + tag, "xs", TEXT, "w")
            self.text(self.cw * 0.95, y, "OK" if (p["ready"] or p["id"] == r["host"]) else "..",
                      "xs", GREEN if (p["ready"] or p["id"] == r["host"]) else DIM, "e")
        if self.mp_msg:
            self.text(self.cw // 2, self.ch * 0.88, self.mp_msg, "s", RED)
        self.footer(tr("mp_lobby_hint"))

    # --- повідомлення від сервера ---------------------------------------------------------------
    def update_mp(self, dt):
        net = self.net
        if self.state == "mp_search" and net is None:
            lan = self.lan_list()
            self.search_t = getattr(self, "search_t", 0.0) + dt
            if lan and self.search_t > 0.6:                  # знайшли — підключаємось самі
                self.connect_lan(lan[0])
        if net is None:
            if self.state in ("mp_rooms", "mp_room", "mp_play"):
                self.mp = self.room = None
                self.go("mp_start", 0)
            return
        if self.state in ("mp_connect", "mp_start", "mp_search"):
            if net.status == "failed":
                self.mp_msg, self.net = tr("mp_failed", net.err), None
                return
        for m in net.poll():
            self.on_net(m)
        if self.net is None:
            return
        if self.state == "mp_rooms":
            self.rooms_t += dt
            if self.rooms_t > 2.0:
                self.rooms_t = 0.0
                net.send({"t": "rooms"})
        elif self.state == "mp_play":
            self.update_mp_play(dt)

    def on_net(self, m):
        t = m.get("t")
        net = self.net
        if t == "welcome":
            net.my_id = m["id"]
            self.mp_msg = ""
            self.go("mp_rooms")
            net.send({"t": "rooms"})
            if getattr(self, "auto_create", False):          # «Створити кімнату»: одразу створюємо
                self.auto_create = False
                net.send({"t": "create", "mode": "race", "level": min(self.sv.unlocked(), len(LEVELS) - 1)})
        elif t == "rooms":
            self.rooms = m["rooms"]
            self.sel = min(self.sel, len(self.rooms_rows()) - 1) if self.state == "mp_rooms" else self.sel
        elif t == "room":
            self.room = m
            self.mp_msg = ""
            if self.state == "mp_rooms":
                self.go("mp_room", 2)
            elif self.state == "mp_play" and m["state"] == "lobby":
                self.mp = None
                self.go("mp_room", 2)
        elif t == "left":
            self.room, self.mp = None, None
            self.go("mp_rooms")
            net.send({"t": "rooms"})
        elif t == "err":
            key = "e_" + str(m.get("code", ""))
            if key in STR:
                txt = pick(STR[key])
                self.mp_msg = txt % m.get("arg", "") if "%s" in txt else txt
            else:
                self.mp_msg = tr("mp_err", m.get("msg", "?"))
        elif t == "start":
            self.mp_begin(m)
        elif t == "cd" and self.mp:
            self.mp["cd"] = m["n"]
        elif t == "go" and self.mp:
            self.mp["phase"], self.mp["go_t"] = "play", 1.0
            self.level_t, self.acc, self.intro_t = 0.0, 0.0, 0.0
        elif t == "gh" and self.mp:
            self.mp["ghosts"] = {g[0]: g for g in m["p"] if g[0] != net.my_id}
        elif t == "fin" and self.mp:
            self.mp["fin"].append(m)
            if m["id"] == net.my_id:
                self.mp["place"] = m["place"]
        elif t == "st" and self.mp and self.mp["auth"]:
            self.mp_apply(m)
        elif t == "res":
            self.mp_finish(m)
        elif t == "_lost":
            self.mp_disconnect()
            self.mp_msg = tr("mp_lost")
            self.go("mp_start", 0)

    # --- початок матчу -----------------------------------------------------------------------------
    def mp_begin(self, m):
        mode, level, plist = m["mode"], m["level"], m["players"]
        auth = mode in ("pvp", "coop")
        if mode == "pvp":
            rows, hints = ARENAS[level][0](), []
            th = 5 if level == 1 else 0
        else:
            rows, hints = level_rows(level)
            th = LEVELS[level]["theme"]
        if auth:
            self.world = World(rows, hints, nplayers=len(plist), mode=mode)
            for p, info in zip(self.world.players, plist):
                p.name, p.skin = info["name"], info["skin"]
            slot = [p["id"] for p in plist].index(self.net.my_id)
        else:
            self.world = World(rows, hints, stats=[self.sv.player_stats(multiplayer=True)])
            self.cp = self.world.clone()
            slot = 0
        self.hint_keys = hints
        self.mp = {"mode": mode, "level": level, "auth": auth, "players": plist, "slot": slot, "phase": "cd", "cd": 3,
                   "go_t": 0.0, "ghosts": {}, "fin": [], "place": 0, "n": len(plist), "pos_t": 0.0, "done": False,
                   "target": m.get("target", PVP_TARGET), "stomps0": 0}
        self.level_i = level if mode != "pvp" else 0
        self.deaths, self.level_t, self.intro_t, self.clear_t, self.acc = 0, 0.0, 0.0, 0.0, 0.0
        self.particles, self.shake, self.toast = [], 0.0, ("", 0.0)
        self.mp_menu, self.jump_edge, self.mp_res = False, False, None
        self.state, self.sel = "mp_play", 0
        self.set_theme(th)
        self.cam = self.cam_target(self.world, self.world.players[slot])
        self.held.clear()

    def me(self):
        return self.world.players[self.mp["slot"]]

    # --- матч ------------------------------------------------------------------------------------------
    def update_mp_play(self, dt):
        mp, w = self.mp, self.world
        mp["go_t"] = max(0.0, mp["go_t"] - dt)
        if mp["phase"] == "cd":
            self.update_particles(dt, w)
            return
        self.level_t += dt
        if mp["auth"]:
            self.send_inputs(dt)
            for p in list(w.players) + list(w.cars):
                if not hasattr(p, "rx") or abs(p.x - p.rx) > 3 or abs(p.y - p.ry) > 3:
                    p.rx, p.ry = p.x, p.y
                k = min(1.0, dt * 18.0)
                p.rx += (p.x - p.rx) * k
                p.ry += (p.y - p.ry) * k
            me = self.me()
            if me.car is not None:
                focus_x = me.car.x
            focus = me
            self.cam += (self.cam_target(w, me) - self.cam) * min(1.0, dt * 6.0)
            self.update_particles(dt, w)
            return
        # перегони: кожен проходить свою копію рівня, сервер лише збирає результати
        me = w.player
        self.acc += dt
        inp = self.make_input()
        while self.acc >= DT and not mp["done"]:
            self.acc -= DT
            inp.jump_edge = self.jump_edge
            self.jump_edge = False
            w.step(inp)
            if w.checkpoint_req:
                w.checkpoint_req = False
                self.cp = w.clone()
                self.toast = (tr("checkpoint"), 1.5)
        self.handle_events(w.events)
        w.events = []
        if me.dead and me.dead_t > RESPAWN_DELAY:
            self.deaths += 1
            self.respawn()
            me = self.world.player
        if self.world.won and not mp["done"]:
            mp["done"] = True
            self.net.send({"t": "fin", "time": round(self.level_t, 2)})
        mp["pos_t"] += dt
        if mp["pos_t"] > 0.066:
            mp["pos_t"] = 0.0
            q = me.car if me.car is not None else me
            anim = "crouch" if me.crouch else "jump" if not me.on_ground else "run%d" % (1 + int(self.clock * 12) % 2) if abs(me.vx) > 0.8 else "idle"
            self.net.send({"t": "pos", "x": round(q.x, 2), "y": round(q.y, 2), "f": me.facing,
                           "a": anim, "k": 1 if me.car is not None else 0})
        if not mp["done"]:
            self.cam += (self.cam_target(self.world, self.world.player) - self.cam) * min(1.0, dt * 5.0)
        self.update_particles(dt, self.world)

    def send_inputs(self, dt):
        i = self.make_input()
        key = (i.left, i.right, i.jump_held, i.crouch, i.walk, i.fire, i.interact)
        je, self.jump_edge = self.jump_edge, False
        self.in_t += dt
        if key != self.last_key or je or self.in_t > 0.1:
            self.in_t, self.last_key = 0.0, key
            self.net.send({"t": "in", "k": [int(v) for v in key], "je": int(je)})

    def mp_apply(self, m):
        w = self.world
        w.apply_state(m["s"])
        self.handle_events([tuple(e) for e in m.get("ev", ())])
        self.mp["score"] = {p.pid: p.score for p in w.players}

    def mp_finish(self, m):
        mp = self.mp
        mode = m["mode"]
        won = m.get("winner") == self.net.my_id
        xp, new = self.sv.mp_result(mode, won, len(m["rows"]))
        self.sv.save()
        m["xp"], m["new_skins"] = xp, new
        self.mp_res = m
        self.mp = None
        self.state, self.sel = "mp_results", 0
        if new:
            self.burst(self.cw / self.T / 2, 5, [GOLD, "#fff1b0"], 40, 6.0, 2.0, 1.2, 2)

    # --- ввід в матчі -------------------------------------------------------------------------------------
    def key_mp_play(self, n):
        if self.mp_menu:
            if n == "esc":
                self.mp_menu = False
            elif n in ("enter", "space"):
                if self.sel == 0:
                    self.mp_menu = False
                else:
                    self.mp_menu = False
                    self.net.send({"t": "leave"})
            elif n in ("up", "down"):
                self.sel = 1 - self.sel
        elif n == "esc":
            self.mp_menu, self.sel = True, 0
        elif n == "r" and self.mp and not self.mp["auth"] and not self.world.player.dead:
            self.respawn()

    def key_mp_results(self, n):
        if n in ("enter", "space", "esc"):
            self.state, self.sel = ("mp_room", 2) if self.room else ("mp_rooms", 0)

    # --- малювання ------------------------------------------------------------------------------------------
    def draw_mp(self):
        st = self.state
        if st == "mp_play":
            self.draw_mp_play()
        elif st == "mp_results":
            self.draw_bg(0)
            self.draw_mp_results()
        else:
            getattr(self, "draw_" + st)()

    def draw_mp_play(self):
        mp, w, T = self.mp, self.world, self.T
        if mp is None:
            return
        me = self.me() if mp["auth"] else w.player
        self.draw_bg()
        self.draw_world(w, me, names=True, smooth=mp["auth"])
        if not mp["auth"]:
            self.draw_ghosts(mp)
        # шапка
        if mp["mode"] == "pvp":
            self.text(T * 0.4, T * 0.35, "%s · %s" % (tr("mode_pvp"), mp_level_name("pvp", mp["level"]).upper()), "s", GOLD, "w")
            order = sorted(w.players, key=lambda p: -p.score)
            for k, p in enumerate(order[:4]):
                self.text(self.cw - T * 0.4, T * (0.35 + k * 0.5), "%s  %d/%d" % (p.name, p.score, mp["target"]), "xs",
                          GOLD if p is me else TEXT, "e")
            if me.dead:
                self.text(self.cw // 2, self.ch * 0.4, tr("mp_dead"), "l", RED)
            self.text(self.cw // 2, self.ch - T * 0.35, tr("mp_pvp_note", mp["target"]), "xs", DIM)
        else:
            self.draw_hud(w, me, LEVELS[mp["level"]]["name"], mp["level"] + 1, deaths=self.deaths, timer=self.level_t)
            fin = mp["fin"]
            for k, f in enumerate(fin[:6]):
                self.text(self.cw - T * 0.4, T * (1.4 + k * 0.5), "%d. %s %s" % (f["place"], f["name"], fmt_time(f["time"])), "xs", GOLD, "e")
            if mp["done"]:
                self.text(self.cw // 2, self.ch * 0.3, tr("mp_finished", mp["place"]) if mp["place"] else tr("mp_waiting"), "l", GOLD)
        if mp["phase"] == "cd":
            self.text(self.cw // 2, self.ch * 0.4, str(mp["cd"]) if mp["cd"] > 0 else tr("mp_wait_go"), "xxl", GOLD)
            self.text(self.cw // 2, self.ch * 0.62, tr("mp_countdown", mp["cd"]) if mp["cd"] > 0 else "", "m", TEXT)
            if mp["mode"] == "race":
                self.text(self.cw // 2, self.ch * 0.7, tr("ghost_hint"), "xs", DIM)
        elif mp["go_t"] > 0:
            self.text(self.cw // 2, self.ch * 0.4, tr("mp_go"), "xxl", GREEN)
        if self.mp_menu:
            self.panel(self.cw * 0.3, self.ch * 0.3, self.cw * 0.7, self.ch * 0.68)
            self.text(self.cw // 2, self.ch * 0.38, tr("paused"), "l", GOLD)
            self.draw_list([tr("resume"), tr("mp_leave")], self.sel, self.ch * 0.52, T * 1.2, 0.34)

    def draw_ghosts(self, mp):
        self.canvas.shift = False
        try:
            self._draw_ghosts(mp)
        finally:
            self.canvas.shift = True

    def _draw_ghosts(self, mp):
        T, cam = self.T, self.cam
        info = {p["id"]: p for p in mp["players"]}
        for gid, g in mp["ghosts"].items():
            _, x, y, f, anim, car = g[:6]
            pi = info.get(gid)
            if pi is None:
                continue
            if car:
                self.img("car" if f > 0 else "carL", x - 0.1, y)
            else:
                spr = self.skin_sprites(pi["skin"])
                self.img("p_%s_%s" % (anim, "R" if f > 0 else "L"), x + 0.3 - 0.5, y + (0.5 if anim == "crouch" else 0.85) - 1.0, 0, 0, spr)
            self.text((x + 0.8 - cam) * T, (y - 0.35) * T, pi["name"], "xs", DIM)

    def draw_mp_results(self):
        T, m = self.T, self.mp_res
        self.panel(self.cw * 0.12, self.ch * 0.08, self.cw * 0.88, self.ch * 0.92)
        self.text(self.cw // 2, self.ch * 0.16, tr("mp_results"), "l", GOLD)
        for k, r in enumerate(m["rows"][:8]):
            y = self.ch * (0.28 + k * 0.065)
            me = r["id"] == self.net.my_id if self.net else False
            col = GOLD if me else TEXT
            self.text(self.cw * 0.17, y, "%d." % (k + 1), "s", col, "w")
            self.text(self.cw * 0.24, y, r["name"], "s", col, "w")
            if m["mode"] == "pvp":
                right = "%d" % r["score"]
            else:
                right = fmt_time(r["time"]) if r.get("time") is not None else tr("mp_dnf")
            self.text(self.cw * 0.83, y, right, "s", col, "e")
        if m.get("winner") is not None:
            for r in m["rows"]:
                if r["id"] == m["winner"]:
                    self.text(self.cw // 2, self.ch * 0.8, tr("mp_winner", r["name"]), "m", GREEN)
        if m["xp"]:
            self.text(self.cw // 2, self.ch * 0.86, tr("mp_xp", m["xp"]), "s", GREEN)
        if m["new_skins"]:
            self.text(self.cw // 2, self.ch * 0.9, tr("new_skin") + " " + ", ".join(pick(SKINS[i]["n"]) for i in m["new_skins"]), "s", RARITY_COL[3])
        else:
            self.text(self.cw // 2, self.ch * 0.9, tr("mp_rematch"), "xs", DIM)



# ----------------------------------------------------------------------------
#  Сервер мультиплеєра (вбудований: --server або кнопка «Створити сервер тут»)
# ----------------------------------------------------------------------------


class _Self:
    def __getattr__(self, k):
        return globals()[k]


pd = _Self()

LOCK = threading.RLock()
ROOMS, CONNS = {}, {}
MAXP = {"race": 8, "pvp": 4, "coop": 4}
NEXT_ID = [1]


class Conn:
    def __init__(self, sock):
        self.sock, self.id = sock, NEXT_ID[0]
        NEXT_ID[0] += 1
        self.name, self.skin, self.room, self.ready = "Player", 0, None, False
        self.pos = None
        self.inp = pd.Input()
        self.wl = threading.Lock()

    def send(self, obj):
        data = (json.dumps(obj, separators=(",", ":"), ensure_ascii=False) + "\n").encode("utf-8")
        with self.wl:
            try:
                self.sock.sendall(data)
            except Exception:
                pass


class Room:
    def __init__(self, code, host, mode, level):
        self.code, self.host, self.mode, self.level = code, host, mode, level
        self.members, self.state = [host], "lobby"
        self.world, self.fin, self.cd_end, self.last_cd = None, [], 0.0, 99
        self.t_go, self.acc, self.tick_n, self.first_fin, self.gh_t = 0.0, 0.0, 0, None, 0.0
        self.ev = []

    def info(self):
        return {"t": "room", "code": self.code, "mode": self.mode, "level": self.level, "host": self.host.id,
                "state": self.state, "players": [{"id": c.id, "name": c.name, "skin": c.skin,
                                                   "ready": c.ready} for c in self.members]}

    def bcast(self, obj):
        for c in list(self.members):
            c.send(obj)


def clean(s, n=12):
    s = "".join(ch for ch in str(s) if ch.isprintable())[:n].strip()
    return s or "Player"


def level_count(mode):
    return len(pd.ARENAS) if mode == "pvp" else len(pd.LEVELS)


def leave(c):
    r = c.room
    if r is None:
        return
    c.room, c.ready = None, False
    if c in r.members:
        r.members.remove(c)
    if not r.members:
        ROOMS.pop(r.code, None)
        return
    if r.host is c:
        r.host = r.members[0]
    if r.state != "lobby" and (len(r.members) < 1 or (r.mode == "pvp" and len(r.members) < 2)):
        end_room(r, abort=True)
    r.bcast(r.info())


def handle(c, m):
    t = m.get("t")
    if t == "hello":
        if m.get("ver") != 1:
            c.send({"t": "err", "code": "version", "msg": "version"})
        c.name, c.skin = clean(m.get("name")), int(m.get("skin", 0)) % len(pd.SKINS)
        c.send({"t": "welcome", "id": c.id})
    elif t == "rooms":
        c.send({"t": "rooms", "rooms": [{"code": r.code, "mode": r.mode, "level": r.level, "n": len(r.members),
                                         "host": r.host.name} for r in ROOMS.values()
                                        if r.state == "lobby" and len(r.members) < MAXP[r.mode]]})
    elif t == "create" and c.room is None:
        mode = m.get("mode") if m.get("mode") in MAXP else "race"
        code = "".join(random.choice("ABCDEFGHJKLMNPQRSTUVWXYZ") for _ in range(4))
        while code in ROOMS:
            code = "".join(random.choice("ABCDEFGHJKLMNPQRSTUVWXYZ") for _ in range(4))
        lvl = max(0, min(int(m.get("level", 0)), level_count(mode) - 1))
        r = ROOMS[code] = Room(code, c, mode, lvl)
        c.room, c.ready = r, False
        c.send(r.info())
    elif t == "join" and c.room is None:
        r = ROOMS.get(str(m.get("code", "")).upper())
        if r is None:
            c.send({"t": "err", "code": "no_room", "arg": str(m.get("code", "")).upper(), "msg": "no such room"})
        elif r.state != "lobby" or len(r.members) >= MAXP[r.mode]:
            c.send({"t": "err", "code": "full", "msg": "room is full or started"})
        else:
            r.members.append(c)
            c.room, c.ready = r, False
            r.bcast(r.info())
    elif t == "leave":
        leave(c)
        c.send({"t": "left"})
    elif c.room is None:
        return
    elif t == "set" and c.room.host is c and c.room.state == "lobby":
        r = c.room
        mode = m.get("mode") if m.get("mode") in MAXP else r.mode
        if len(r.members) > MAXP[mode]:
            c.send({"t": "err", "code": "many", "msg": "too many players for this mode"})
            return
        r.mode, r.level = mode, max(0, min(int(m.get("level", 0)), level_count(mode) - 1))
        for x in r.members:
            x.ready = False
        r.bcast(r.info())
    elif t == "ready" and c.room.state == "lobby":
        c.ready = bool(m.get("v"))
        c.room.bcast(c.room.info())
    elif t == "start" and c.room.host is c and c.room.state == "lobby":
        r = c.room
        if any(not x.ready for x in r.members if x is not r.host):
            c.send({"t": "err", "code": "not_ready", "msg": "not everyone is ready"})
        elif r.mode == "pvp" and len(r.members) < 2:
            c.send({"t": "err", "code": "need2", "msg": "PvP needs 2+ players"})
        else:
            start_room(r)
    elif t == "pos":
        c.pos = [c.id, m.get("x", 0), m.get("y", 0), m.get("f", 1), str(m.get("a", "idle"))[:8], int(m.get("k", 0))]
    elif t == "in":
        k = (list(m.get("k", [])) + [0] * 7)[:7]
        i = c.inp
        i.left, i.right, i.jump_held, i.crouch, i.walk, i.fire, i.interact = [bool(v) for v in k]
        if m.get("je"):
            i.jump_edge = True
    elif t == "fin":
        r = c.room
        if r.state == "play" and r.mode == "race" and all(f["id"] != c.id for f in r.fin):
            tm = max(1.0, min(float(m.get("time", 0)), 36000.0))
            f = {"t": "fin", "id": c.id, "name": c.name, "time": tm, "place": len(r.fin) + 1}
            r.fin.append(f)
            r.bcast(f)
            if r.first_fin is None:
                r.first_fin = time.time()


def start_room(r):
    r.state = "countdown"
    r.fin, r.first_fin, r.last_cd, r.cd_end, r.ev = [], None, 99, time.time() + 3.0, []
    plist = [{"id": c.id, "name": c.name, "skin": c.skin} for c in r.members]
    r.order = list(r.members)
    for c in r.members:
        c.pos, c.inp = None, pd.Input()
    if r.mode != "race":
        if r.mode == "pvp":
            rows, hints = pd.ARENAS[r.level][0](), []
        else:
            rows, hints = pd.level_rows(r.level)
        r.world = pd.World(rows, hints, nplayers=len(plist), mode=r.mode)
        for p, info in zip(r.world.players, plist):
            p.name, p.skin = info["name"], info["skin"]
    r.bcast({"t": "start", "mode": r.mode, "level": r.level, "players": plist, "target": pd.PVP_TARGET})
    r.bcast(r.info())


def end_room(r, abort=False):
    if r.state != "lobby" and not abort:
        rows, winner = [], None
        if r.mode == "race":
            for f in r.fin:
                rows.append({"id": f["id"], "name": f["name"], "time": f["time"]})
            done = {f["id"] for f in r.fin}
            rows += [{"id": c.id, "name": c.name, "time": None} for c in r.order if c.id not in done]
            winner = r.fin[0]["id"] if r.fin else None
        elif r.mode == "pvp":
            ps = sorted(r.world.players, key=lambda p: -p.score)
            rows = [{"id": r.order[p.pid].id, "name": p.name, "score": p.score} for p in ps]
            if r.world.winner is not None:
                winner = r.order[r.world.winner].id
        else:
            rows = [{"id": c.id, "name": c.name, "time": round(r.world.t, 2)} for c in r.order]
            winner = r.order[0].id if r.world.won else None
        r.bcast({"t": "res", "mode": r.mode, "rows": rows, "winner": winner})
    r.state, r.world = "lobby", None
    for c in r.members:
        c.ready = False
    r.bcast(r.info())


def tick_room(r, now, dt):
    if r.state == "countdown":
        n = int(r.cd_end - now) + 1
        if n < r.last_cd and n > 0:
            r.last_cd = n
            r.bcast({"t": "cd", "n": n})
        if now >= r.cd_end:
            r.state = "play"
            r.t_go = now
            r.bcast({"t": "go"})
            r.bcast(r.info())
        return
    if r.state != "play":
        return
    if r.mode == "race":
        r.gh_t += dt
        if r.gh_t > 0.066:
            r.gh_t = 0.0
            ps = [c.pos for c in r.members if c.pos]
            if ps:
                r.bcast({"t": "gh", "p": ps})
        done = len(r.fin) >= len(r.members)
        late = r.first_fin is not None and now - r.first_fin > 30
        if done or late or now - r.t_go > 900:
            end_room(r)
        return
    w = r.world
    r.acc += dt
    while r.acc >= pd.DT:
        r.acc -= pd.DT
        inputs = []
        for c in r.order:
            i = c.inp
            snap = pd.Input()
            snap.left, snap.right, snap.jump_held, snap.crouch = i.left, i.right, i.jump_held, i.crouch
            snap.walk, snap.fire, snap.interact, snap.jump_edge = i.walk, i.fire, i.interact, i.jump_edge
            i.jump_edge = False
            inputs.append(snap if c in r.members else pd.Input())
        w.step(inputs)
        r.ev += w.events
        w.events = []
        r.tick_n += 1
        if r.tick_n % 2 == 0:
            r.bcast({"t": "st", "s": w.to_state(), "ev": r.ev})
            r.ev = []
        if w.winner is not None or w.won:
            r.bcast({"t": "st", "s": w.to_state(), "ev": r.ev})
            r.ev = []
            end_room(r)
            return


def game_loop():
    last = time.time()
    while True:
        time.sleep(1 / 120.0)
        now = time.time()
        dt, last = min(0.1, now - last), now
        with LOCK:
            for r in list(ROOMS.values()):
                try:
                    tick_room(r, now, dt)
                except Exception:
                    import traceback
                    traceback.print_exc()
                    end_room(r, abort=True)


def serve_client(sock, addr):
    c = Conn(sock)
    sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    buf = b""
    try:
        while True:
            data = sock.recv(65536)
            if not data:
                break
            buf += data
            if len(buf) > 1 << 20:
                break
            while b"\n" in buf:
                line, buf = buf.split(b"\n", 1)
                try:
                    m = json.loads(line.decode("utf-8"))
                    if not isinstance(m, dict):
                        continue
                except Exception:
                    continue
                with LOCK:
                    try:
                        handle(c, m)
                    except Exception:
                        import traceback
                        traceback.print_exc()
    except Exception:
        pass
    with LOCK:
        leave(c)
    try:
        sock.close()
    except Exception:
        pass


LAN_BEACON_PORT = 7778


def lan_beacon(port):
    """Раз на кілька секунд оголошує сервер у локальній мережі (UDP broadcast)."""
    try:
        name = socket.gethostname()[:16] or "PC"
    except Exception:
        name = "PC"
    msg = ("PIXDUN1|%d|%s" % (port, name.replace("|", " "))).encode("utf-8")
    try:
        u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        u.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
    except Exception:
        return
    while True:
        targets = ["255.255.255.255", "127.0.0.1"]
        for ip in local_ips():                 # усі адаптери, зокрема Radmin VPN (26.x) і Hamachi (25.x)
            if ip.startswith("127."):
                continue
            first = ip.split(".")[0]
            targets.append("%s.255.255.255" % first if first in ("25", "26") else ip.rsplit(".", 1)[0] + ".255")
        for t in targets:
            try:
                u.sendto(msg, (t, LAN_BEACON_PORT))
            except Exception:
                pass
        time.sleep(1.5)


def server_start(port):
    """Запускає сервер у фонових потоках. Повертає сокет або кидає OSError (порт зайнятий)."""
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("0.0.0.0", port))
    srv.listen(64)

    def accept_loop():
        while True:
            try:
                s, a = srv.accept()
            except Exception:
                return
            threading.Thread(target=serve_client, args=(s, a), daemon=True).start()
    threading.Thread(target=game_loop, daemon=True).start()
    threading.Thread(target=accept_loop, daemon=True).start()
    threading.Thread(target=lan_beacon, args=(port,), daemon=True).start()
    return srv


def server_main(port=7777):
    server_start(port)
    print("Pixel Dungeon server on port %d (Ctrl+C to stop)" % port)
    while True:
        time.sleep(3600)


def local_ips():
    ips = set()
    try:
        ips.update(socket.gethostbyname_ex(socket.gethostname())[2])
    except Exception:
        pass
    try:
        ips.add(local_ip())
    except Exception:
        pass
    return sorted(i for i in ips if i.count(".") == 3)


def local_ip():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        return "127.0.0.1"



# ----------------------------------------------------------------------------
#  Автооновлення (як у Discord): при запуску перевіряє, чи є нова версія, і завантажує її
# ----------------------------------------------------------------------------
APP_VERSION = "1.2.2"
# Адреса файлу version.json (https). Порожньо = оновлення вимкнено.
# Приклад: "https://raw.githubusercontent.com/ТВІЙ_НІК/pixel-dungeon/main/version.json"
UPDATE_URL = ""
RUNNING_UPDATED = False


def data_dir():
    base = os.environ.get("APPDATA") or os.path.expanduser("~")
    d = os.path.join(base, "PixelDungeon" if os.environ.get("APPDATA") else ".pixel_dungeon_data")
    try:
        os.makedirs(d, exist_ok=True)
    except Exception:
        pass
    return d


def ver_tuple(s):
    try:
        return tuple(int(x) for x in str(s).strip().split("."))
    except Exception:
        return (0,)


def _sha256(data):
    import hashlib
    return hashlib.sha256(data).hexdigest()


def installed_update():
    """Повертає (версія, шлях, код), якщо вже завантажена новіша версія й файл цілий."""
    try:
        d = data_dir()
        with open(os.path.join(d, "current.json"), "r", encoding="utf-8") as f:
            cur = json.load(f)
        path = os.path.join(d, cur["file"])
        with open(path, "rb") as f:
            raw = f.read()
        if _sha256(raw) != cur["sha256"] or ver_tuple(cur["version"]) <= ver_tuple(APP_VERSION):
            return None
        return cur["version"], path, raw
    except Exception:
        return None


def run_installed_update():
    """Якщо є завантажене оновлення — запускає його замість вбудованої версії."""
    if RUNNING_UPDATED:
        return False
    inst = installed_update()
    if not inst:
        return False
    ver, path, raw = inst
    try:
        code = compile(raw, path, "exec")
        ns = {"__name__": "pixel_dungeon_updated", "__file__": path, "RUNNING_UPDATED": True}
        exec(code, ns)
        if "APP_VERSION" not in ns or ns["APP_VERSION"] != ver:
            raise ValueError("version mismatch")
    except Exception:
        try:                                         # зіпсоване оновлення — відкочуємось на вбудовану версію
            os.remove(os.path.join(data_dir(), "current.json"))
        except Exception:
            pass
        return False
    ns["RUNNING_UPDATED"] = True
    ns["main"]()
    return True


def check_for_update(status):
    """Фоновий потік. status — словник, який читає меню: state = off|checking|none|downloading|ready|error."""
    if not UPDATE_URL.startswith("https://"):
        status["state"] = "off"
        return
    import urllib.request
    try:
        status["state"] = "checking"
        req = urllib.request.Request(UPDATE_URL, headers={"User-Agent": "PixelDungeon/" + APP_VERSION})
        man = json.loads(urllib.request.urlopen(req, timeout=8).read().decode("utf-8"))
        ver = str(man["version"])
        if ver_tuple(ver) <= ver_tuple(APP_VERSION):
            status["state"] = "none"
            return
        inst = installed_update()
        if inst and ver_tuple(inst[0]) >= ver_tuple(ver):
            status.update(state="ready", version=inst[0])
            return
        if not str(man["url"]).startswith("https://"):
            raise ValueError("insecure url")
        status.update(state="downloading", version=ver)
        raw = urllib.request.urlopen(urllib.request.Request(man["url"], headers={"User-Agent": "PixelDungeon"}), timeout=60).read()
        if _sha256(raw) != str(man["sha256"]).lower():
            raise ValueError("checksum mismatch")
        text = raw.decode("utf-8")
        compile(text, "update", "exec")
        if 'APP_VERSION = "%s"' % ver not in text:
            raise ValueError("version tag mismatch")
        d = data_dir()
        fn = "pixel_dungeon_%s.py" % ver
        with open(os.path.join(d, fn), "wb") as f:
            f.write(raw)
        with open(os.path.join(d, "current.json"), "w", encoding="utf-8") as f:
            json.dump({"version": ver, "file": fn, "sha256": _sha256(raw)}, f)
        status.update(state="ready", version=ver, notes=man.get("notes", ""))
    except Exception as e:
        status.update(state="error", err=str(e))


def relaunch():
    try:
        if getattr(sys, "frozen", False) or "__compiled__" in globals():
            subprocess.Popen([sys.executable] + sys.argv[1:])
        else:
            subprocess.Popen([sys.executable, os.path.abspath(sys.argv[0])] + sys.argv[1:])
        return True
    except Exception:
        return False



class App(Core, Menus, Play, Multi):
    def __init__(self):
        self.init_core()
        self.init_menus()
        self.init_multi()
        self.init_play()
        self.upd = {"state": "off"}
        if UPDATE_URL:
            threading.Thread(target=check_for_update, args=(self.upd,), daemon=True).start()


def report_crash(text):
    """У вікні без консолі помилку не видно — пишемо в файл і показуємо повідомлення."""
    try:
        base = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv and sys.argv[0] else os.getcwd()
        for d in (base, os.path.expanduser("~")):
            try:
                with open(os.path.join(d, "pixel_dungeon_crash.log"), "w", encoding="utf-8") as f:
                    f.write(text)
                break
            except Exception:
                continue
    except Exception:
        pass
    try:
        if sys.platform.startswith("win"):
            import ctypes
            ctypes.windll.user32.MessageBoxW(0, text[-1500:] + "\n\n(pixel_dungeon_crash.log)", "Pixel Dungeon", 0x10)
        else:
            print(text)
    except Exception:
        print(text)


def main():
    import traceback
    if "--server" in sys.argv:
        i = sys.argv.index("--server")
        server_main(int(sys.argv[i + 1]) if len(sys.argv) > i + 1 and sys.argv[i + 1].isdigit() else 7777)
        return
    if sys.platform.startswith("win"):
        try:                                             # свій значок у панелі завдань, а не значок Python
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("PixelDungeon.Game")
        except Exception:
            pass
    try:
        if run_installed_update():
            return
        app = App()
        app.root.mainloop()
    except ImportError as e:
        report_crash("tkinter / import error: %s\nНа Linux: sudo apt install python3-tk\n%s" % (e, traceback.format_exc()))
        sys.exit(1)
    except Exception:
        report_crash(traceback.format_exc())
        sys.exit(1)


if __name__ == "__main__":
    main()
