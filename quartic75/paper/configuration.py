"""Draw the nesting diagram of the 75 cycles.

Requires ReportLab (tested with 4.4.10). Run 'python configuration.py' to
write configuration.pdf in the working directory. The positions of the
individual rings are schematic. Only the conics and the cut in the left
panel use the field geometry, rounded here to plotting precision.
"""

from math import atan, degrees, sqrt
from pathlib import Path

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas


INK = "#162c40"
RULE = "#8495a0"
ELLIPSE = "#cae6e1"
OUTSIDE = "#e9eef7"
ATTRACT = "#005871"
REPEL = "#ab3d0f"
WIDTH, HEIGHT = 442, 340

# Each group is (size, stability of the outermost cycle, contour type).
# Groups and their cycles are ordered from outside to inside.
GROUPS = {
    38: ((22, "A", "clipped"), (16, "A", "uncut")),
    22: ((22, "R", "clipped"),),
    4: ((3, "R", "annular"), (1, "A", "uncut")),
    11: ((3, "A", "annular"), (8, "A", "clipped")),
}


def patterns():
    seq = {}
    for size, groups in GROUPS.items():
        rings = []
        for group, (n, first, _) in enumerate(groups):
            for i in range(n):
                attracting = (first == "A") == (i % 2 == 0)
                rings.append((group, attracting))
        assert len(rings) == size
        seq[size] = rings
    assert sum(len(r) for r in seq.values()) == 75
    assert sum(a for r in seq.values() for _, a in r) == 38
    return seq


def label(c, x, y, value, size=9.5, font="regular", align="center"):
    c.setFont(font, size)
    c.setFillColor(HexColor(INK))
    put = c.drawCentredString if align == "center" else c.drawString
    put(x, y - .355 * size, str(value))


def rule(c, x, y, length, width=.5, color=RULE):
    c.setDash()
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.line(x, y, x + length, y)


def ring_style(c, attracting):
    c.setStrokeColor(HexColor(ATTRACT if attracting else REPEL))
    c.setLineWidth(.85)
    if attracting:
        c.setDash()
    else:
        c.setDash(2.1, 1.25)


def cut_label(c, x, y):
    label(c, x - 9.3, y, "L", 9, "italic")
    label(c, x + 3, y, "= 0", 9)


def regions(c):
    p, q = 1.0257523480091, 12.531800086668
    d, t = .2576197811293, .1889044941478
    x, y, r = 78.5, 244, 73.5
    c.setLineWidth(.85)
    c.setFillColor(HexColor(OUTSIDE))
    c.setStrokeColor(HexColor(INK))
    c.circle(x, y, r, fill=1)
    c.saveState()
    c.translate(x, y)
    c.rotate(-2 * degrees(atan(t)))
    c.setFillColor(HexColor(ELLIPSE))
    c.setStrokeColor(HexColor(ATTRACT))
    c.ellipse(-r/sqrt(p), -r/sqrt(q), r/sqrt(p), r/sqrt(q), fill=1)
    c.restoreState()
    wall = y - d*r
    rule(c, 1.5, wall, 154, .8, INK)
    cut_label(c, 30, wall - 8.2)
    for dx, dy, size in [(-.26, .11, 38), (.57, -.352, 22),
                         (.30, .52, 4), (-.12, -.61, 11)]:
        label(c, x + r*dx, y + r*dy, size, 10.8, "bold")


def table(c):
    columns = 16, 62, 124
    label(c, 78.5, 145, "Cycles by contour type", 11, "bold")
    rule(c, 3, 132, 151, .8, INK)
    for x, key in zip(columns, ("Total", "Outer", "Inner")):
        label(c, x, 122, key, 9.4, "bold")
    rule(c, 3, 112, 151)
    for y, (n, groups) in zip((100, 81, 62, 43), GROUPS.items()):
        label(c, columns[0], y, n, 9.8, "bold")
        for x, (k, _, what) in zip(columns[1:], groups):
            label(c, x, y, f"{k} {what}", 9.4)
        if len(groups) == 1:
            rule(c, columns[2]-4, y-.5, 8, .8, INK)
    rule(c, 3, 31, 151, .8, INK)


def nest(c, rings, x, y, inner, step, skip):
    radius = inner
    previous_group = rings[-1][0]
    for i, (group, attracting) in enumerate(reversed(rings)):
        if previous_group != group:
            radius += skip
        previous_group = group
        ring_style(c, attracting)
        if i == 0:
            c.setFillColor(HexColor(ELLIPSE if len(rings) in (38, 22) else OUTSIDE))
        c.circle(x, y, radius, fill=int(i == 0))
        radius += step
    label(c, x, y, len(rings), 10.4, "bold")


def schematic(c):
    p = patterns()
    nest(c, p[38], 262, 224, 11.2, 2.08, 4.7)
    nest(c, p[4], 400, 257, 11.2, 5.7, 5)
    nest(c, p[11], 233, 61, 11.2, 3.1, 4.7)
    nest(c, p[22], 373, 61, 11.2, 2.21, 0)
    y = 125.5
    rule(c, 170, y, 117, .7, INK)
    cut_label(c, 304, y)
    rule(c, 321, y, 117, .7, INK)
    for y, text, a in [(191, "Attracting", True), (175, "Repelling", False)]:
        ring_style(c, a)
        c.line(362, y, 379, y)
        label(c, 384, y, text, 9.4, align="left")


def main():
    fonts = Path(reportlab.__file__).resolve().parent / "fonts"
    for name, file in (("regular", "Vera"), ("bold", "VeraBd"), ("italic", "VeraIt")):
        pdfmetrics.registerFont(TTFont(name, fonts / (file + ".ttf")))
    c = canvas.Canvas("configuration.pdf", pagesize=(WIDTH, HEIGHT),
                      invariant=True, initialFontName="regular")
    c.setTitle("Configuration of 75 limit cycles")
    c.setAuthor("")
    label(c, 78.5, 333, "Regions in the chart", 11, "bold")
    label(c, 304, 333, "Nesting and stability", 11, "bold")
    regions(c)
    table(c)
    schematic(c)
    c.showPage()
    c.save()


if __name__ == "__main__":
    main()
