"""A moving normal-matrix determinant in the complex plane.

Install Pillow and run python make_motion.py to rebuild motion.gif beside this file.
"""

from cmath import exp
from itertools import product
from math import prod, tau
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, S = 840, 420, 2
NAVY, TEXT, MUTED, GRID = "#0B192B", "#FFF4DD", "#A9BDCF", "#274157"
TEAL, AMBER, CORAL = "#49DBCF", "#FFC85A", "#FF8776"


@lru_cache(None)
def face(size, style):
    choices = {
        "regular": ("segoeui.ttf", "DejaVuSans.ttf"),
        "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
        "mono": ("consola.ttf", "DejaVuSansMono.ttf"),
    }
    for name in choices[style]:
        try:
            return ImageFont.truetype(name, size * S)
        except OSError:
            pass
    raise OSError("Please install Segoe UI and Consolas, or DejaVu Sans and Mono.")


def label(d, x, y, text, size, color=TEXT, style="regular", anchor="mm"):
    d.text((round(x*S), round(y*S)), text, font=face(size, style),
           fill=color, anchor=anchor)


def line(d, points, color, width=1):
    d.line([(round(x*S), round(y*S)) for x, y in points],
           fill=color, width=round(width*S), joint="curve")


def dot(d, x, y, r, color):
    d.ellipse(tuple(round(p*S) for p in (x-r, y-r, x+r, y+r)), fill=color)


# A is diagonal with each cube root of unity appearing twice.
# B is a direct sum of three 45-degree rotations of diag(u, 0), diag(v, 0)
# and diag(w, 0). Pairing the nonzero entries with A selects three labels.
ROOTS = [exp(-1j*tau*j/3) for j in range(3)]
PAIRS = ((0, 1), (1, 2), (2, 0))
ACTIVE = list(product(*PAIRS))
# A label can only occur twice, so exclude the three constant triples.
ALL = [p for p in product(range(3), repeat=3) if len(set(p)) > 1]
assert len(ACTIVE) == 8 and len(ALL) == 24 and set(ACTIVE) <= set(ALL)


def model(phase):
    u = 1.2*exp(1j*tau*(phase + 2/3))
    beta = (u, -0.45-0.45j, -0.25+0.25j)

    def paired(indices):
        remaining = [2 - indices.count(j) for j in range(3)]
        assigned = prod(ROOTS[i] + b for i, b in zip(indices, beta))
        return assigned * prod(z**n for z, n in zip(ROOTS, remaining))

    # Compute det(A+B) directly by the three 2-by-2 diagonal blocks.
    det = 1
    for (i, j), b in zip(PAIRS, beta):
        det *= (ROOTS[i] + b/2)*(ROOTS[j] + b/2) - (b/2)**2
    points = {p: paired(p) for p in ALL}
    assert abs(det - sum(points[p] for p in ACTIVE)/8) < 1e-10
    return u, points, det


def hull(points):
    def chain(pts):
        result = []
        for p in pts:
            while len(result) > 1:
                a, b = result[-2:]
                if ((b-a).conjugate()*(p-a)).imag > 0:
                    break
                result.pop()
            result.append(p)
        return result[:-1]

    order = sorted(points, key=lambda z: (z.real, z.imag))
    return chain(order) + chain(reversed(order))


def screen(z):
    x, y = 116 + 62*z.real, 209 - 62*z.imag
    assert 20 < x < 446 and 20 < y < 400
    return x, y


def chart(d, points, det):
    vertices = [screen(z) for z in hull(points.values())]
    d.polygon([(round(x*S), round(y*S)) for x, y in vertices], fill="#123548")
    for i in range(-1, 6):
        x = 116 + 62*i
        line(d, [(x, 30), (x, 390)], "#4C697C" if i == 0 else "#1F4056")
    for j in range(-2, 3):
        y = 209 - 62*j
        line(d, [(30, y), (449, y)], "#4C697C" if j == 0 else "#1F4056")
    label(d, 90, 26, "Im", 15, MUTED, "bold")
    label(d, 444, 226, "Re", 15, MUTED, "bold")
    line(d, vertices+[vertices[0]], "#8BACBE", 1.5)
    for p in ACTIVE:
        line(d, [screen(det), screen(points[p])], "#358789", 1)
    for z in points.values():
        dot(d, *screen(z), 3.6, MUTED)
    for p in ACTIVE:
        xy = screen(points[p])
        dot(d, *xy, 7.5, NAVY)
        dot(d, *xy, 5.5, TEAL)
    dot(d, *screen(det), 12, NAVY)
    dot(d, *screen(det), 8, AMBER)


def fmt(z):
    return f"{z.real:+.2f} {z.imag:+.2f}i".replace("-0.00", "+0.00")


def draw_frame(d, phase):
    u, points, det = model(phase)
    chart(d, points, det)
    line(d, [(471, 26), (471, 394)], GRID)
    label(d, 655, 38, "One moving eigenvalue", 23, TEXT, "bold")
    dot(d, 565, 130, 56, GRID)
    dot(d, 565, 130, 54, NAVY)
    line(d, [(500, 130), (630, 130)], GRID)
    line(d, [(565, 65), (565, 195)], GRID)
    endpoint = (565+55*u.real/1.2, 130-55*u.imag/1.2)
    line(d, [(565, 130), endpoint], CORAL, 2)
    dot(d, *endpoint, 6, CORAL)
    dot(d, 565, 130, 3, TEXT)
    label(d, 726, 110, "Eigenvalue of B", 17, MUTED)
    label(d, 726, 144, fmt(u), 20, CORAL, "mono")
    line(d, [(502, 215), (811, 215)], GRID)
    for y, desc, color, size in (
        (251, "Other pairing products", MUTED, 4),
        (292, "8 products with weight 1/8", TEAL, 6),
        (334, "Their mean is det(A + B)", AMBER, 8),
    ):
        dot(d, 519, y, size, color)
        label(d, 543, y, desc, 19, color, "regular", "lm")
    label(d, 655, 376, fmt(det), 24, AMBER, "mono")


def render(count=108):
    frames = []
    for i in range(count):
        img = Image.new("RGB", (W*S, H*S), NAVY)
        draw_frame(ImageDraw.Draw(img), i / count)
        frames.append(img.resize((W, H), Image.Resampling.LANCZOS))
    # A single palette keeps stationary lines and text stable between frames.
    sample = Image.new("RGB", (W, H*6))
    for j in range(6):
        sample.paste(frames[j*count//6], (0, j*H))
    palette = sample.quantize(colors=128)
    frames = [im.quantize(palette=palette, dither=Image.Dither.NONE) for im in frames]
    path = Path(__file__).with_name("motion.gif")
    frames[0].save(path, save_all=True, append_images=frames[1:],
                   duration=70, loop=0, disposal=1, optimize=True)


if __name__ == "__main__":
    render()
