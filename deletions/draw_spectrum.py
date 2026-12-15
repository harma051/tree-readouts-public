"""Draw the two 36-vertex cospectral trees. Python 3.10+ and Pillow."""
from argparse import ArgumentParser
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont
from spectrum import family, check, halves, quiet_seed

INK = "#132e43"
LINE = "#b9ccd5"
MUTED = "#476273"
BLUE = "#155ba6"
GOLD = "#ac470a"
TEAL = "#0c776b"
PLUM = "#7d438d"


def draw(regular, bold):
    pair = family(1, 6, quiet=True)
    check(pair, 1, 32, 6, None)
    scale = 3
    width, height = 1200, 906
    im = Image.new("RGB", (width*scale, height*scale), "white")
    canvas = ImageDraw.Draw(im)

    def text(x, y, label, size=19, color=INK, strong=False, anchor="lm"):
        font = ImageFont.truetype(bold if strong else regular, size*scale)
        canvas.text((x*scale, y*scale), label, fill=color, font=font, anchor=anchor)

    def line(p, q, color=LINE, weight=2):
        canvas.line([v*scale for v in (*p, *q)], fill=color, width=weight*scale)

    def dot(p, r, color):
        x, y = p
        canvas.ellipse(tuple(v*scale for v in (x-r, y-r, x+r, y+r)), fill=color)

    def leaves(branch):
        return sum(map(leaves, branch)) or 1

    def subtree(t, x, y, color, radius=7):
        start = x-18*leaves(t)
        count = 1
        for child in t:
            length = 36*leaves(child)
            point = (start+length/2, y+53)
            line((x, y), point, color, 3)
            count += subtree(child, *point, color)
            start += length
        dot((x, y), radius, color)
        return count

    text(38, 42, "The same adjacency spectrum and the same distance table", 29, strong=True)
    text(38, 85, "32 vertices in each tree. The two large forests stay in place. Only the smaller forests switch sides.", 21, MUTED)
    line((38, 120), (1162, 120))

    for row, graph in enumerate(pair):
        y = 168+367*row
        line((320, y), (880, y), INK, 4)
        text(39, y, f"Tree {row+1}", 20, strong=True)
        total = 2
        for side, branch in enumerate(graph):
            center = (320+560*side, y)
            assert branch[:3] == quiet_seed(6)[side]
            small = side ^ row
            assert branch[3:] == halves(0)[small]
            for group, (x, name, color) in enumerate((
                (188+560*side, "PQ"[side], (TEAL, PLUM)[side]),
                (455+560*side, "AB"[small], (GOLD, BLUE)[small])
            )):
                trees = branch[:3] if group == 0 else branch[3:]
                for j, t in enumerate(trees):
                    root = (x+88*(j-(len(trees)-1)/2), y+55)
                    line(center, root, color, 3)
                    total += subtree(t, *root, color, 9)
                label = f"{name}   ·   {11 if group == 0 else 4} vertices"
                text(x, y+262, label, 19, color, True, "mm")
            dot(center, 10, INK)
        assert total == 32
        if not row:
            line((38, y+311), (1162, y+311))
    line((38, 839), (1162, 839))
    text(38, 872, "One distance round ties. A second distance round separates. Every closed-walk total agrees.", 20, INK, True)
    im.resize((2*width, 2*height), Image.Resampling.LANCZOS).save(
        Path(__file__).with_name("spectrum.png")
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--regular", default="C:/Windows/Fonts/segoeui.ttf")
    parser.add_argument("--bold", default="C:/Windows/Fonts/segoeuib.ttf")
    args = parser.parse_args()
    draw(args.regular, args.bold)
