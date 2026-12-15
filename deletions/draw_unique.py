"""Draw both 74-vertex trees from the construction in centers.py.

Run with Python 3.10+ and Pillow. Pass two font paths to override Segoe UI.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

from centers import audit, halves

SCALE = 3
INK = "#14293c"
MUTED = "#496275"
RULE = "#c9d5de"
PALETTE = {
    (0, 0, 2, 2): ("A", "#00796d"),
    (1, 1, 1, 1): ("B", "#aa4c0a"),
    (0, 1, 1, 2): ("C", "#6a4ab0"),
}


def draw(regular, bold):
    image = Image.new("RGB", (1200*SCALE, 684*SCALE), "#ffffff")
    canvas = ImageDraw.Draw(image)

    def text(x, y, label, size, color=INK, strong=False, anchor="lm"):
        font = ImageFont.truetype(bold if strong else regular, size*SCALE)
        canvas.text((x*SCALE, y*SCALE), label, font=font, anchor=anchor, fill=color)

    def line(x, y, u, v, color=RULE, width=2):
        canvas.line([x*SCALE, y*SCALE, u*SCALE, v*SCALE], fill=color, width=width*SCALE)

    def node(x, y, color, r):
        canvas.ellipse(tuple(a*SCALE for a in (x-r, y-r, x+r, y+r)), fill=color)

    text(40, 38, "The unique minimum pair at two rounds", 29, strong=True)
    text(1160, 38, "74 vertices per tree", 20, MUTED, anchor="rm")
    text(40, 84, "Leaf counts below the four children of each branch root", 19, MUTED)
    for index, (counts, (name, color)) in enumerate(PALETTE.items()):
        x = 570 + index*207
        text(x, 84, name, 21, color, True)
        text(x+28, 84, "  ".join(map(str, counts)), 19, color)
    line(40, 117, 1160, 117)
    for row, trees in enumerate(halves(2)):
        y = 170 + row*269
        text(40, y-8, f"Tree {row+1}", 20, strong=True)
        line(310, y, 890, y, INK, 4)
        seen = Counter()
        for side, branches in enumerate(trees):
            center = 310 + side*580
            for col, branch in enumerate(branches):
                seq = tuple(sorted(map(len, branch)))
                name, color = PALETTE[seq]
                seen[name] += 1
                x = center + (col-1.5)*142
                line(center, y, x, y+66, MUTED)
                for j, count in enumerate(seq):
                    child = x + (j-1.5)*30
                    line(x, y+66, child, y+113, color)
                    for a in range(count):
                        leaf = child + (2*a-count+1)*9
                        line(child, y+113, leaf, y+155, color)
                        node(leaf, y+155, color, 5)
                    node(child, y+113, color, 5)
                node(x, y+66, color, 8)
                text(x, y+191, name, 20, color, True, "mm")
            node(center, y, INK, 9)
        assert seen == Counter("AABBCCCC")
    line(40, 397, 1160, 397)
    image.resize((2400, 1368), Image.Resampling.LANCZOS).save(
        Path(__file__).with_name("unique-pair.png")
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--regular", default="C:/Windows/Fonts/segoeui.ttf")
    parser.add_argument("--bold", default="C:/Windows/Fonts/segoeuib.ttf")
    args = parser.parse_args()
    audit(2)
    draw(args.regular, args.bold)
