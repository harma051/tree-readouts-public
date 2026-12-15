"""Draw the two minimum trees from TwoTen.lean. Requires Pillow."""

from argparse import ArgumentParser
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

from centers import halves, join
from distance import shells, step
from returns import diagonal, long_arm_tree


def draw(regular, bold):
    scale = 3
    image = Image.new("RGB", (1200*scale, 460*scale), "#ffffff")
    canvas = ImageDraw.Draw(image)
    ink, muted, rule = "#14293c", "#496275", "#cedce3"
    colors = ("#00796d", "#6a4ab0")

    def text(x, y, s, size, strong=False, anchor="mm", color=ink):
        face = ImageFont.truetype(bold if strong else regular, size*scale)
        canvas.text((x*scale, y*scale), s, font=face, fill=color, anchor=anchor)

    def line(a, b, color, width):
        canvas.line([v*scale for v in (*a, *b)], fill=color, width=width*scale)

    def panel(center, g, points, marks, diameter, separation):
        x, y = marks
        first = step(g, [0]*10, {})
        second = step(g, first, {})
        assert first[x] == first[y] and second[x] != second[y]
        profiles = shells(g, [0]*10)
        assert max(i for row in profiles for i, _ in row) == diameter
        assert (separation, y) in shells(g, range(10))[x]
        counts = [profiles[x][i, 0] for i in range(1, diameter+1)]
        walks = diagonal(g, 6)
        assert walks[x][:6] == walks[y][:6] and walks[x][6]-walks[y][6] == 2
        assert len(g) == len(points) == 10 and sum(map(len, g)) == 18
        unit = "edge" if separation == 1 else "edges"
        text(center, 122, f"Diameter {diameter}     /     {separation} {unit} apart", 22, True)
        for i, nbrs in enumerate(g):
            for j in nbrs:
                if i < j:
                    line(points[i], points[j], muted, 3)
        for i, (u, v) in enumerate(points):
            marked = i in marks
            r = 23 if marked else 9
            fill = colors[marks.index(i)] if marked else ink
            canvas.ellipse(tuple(n*scale for n in (u-r, v-r, u+r, v+r)), fill=fill)
            if marked:
                text(u, v-1, str(walks[i][6]), 21, True, color="white")
        row = "  ·  ".join(str(n) for n in counts if n)
        text(center, 406, "Shared row     " + row, 21, color=muted)

    text(42, 32, "The two smallest trees with a tie between different orbits", 29, True, "lm")
    text(42, 73, "Each colored vertex shows its number of closed walks of length six.", 21,
         anchor="lm", color=muted)
    line((600, 108), (600, 430), rule, 2)
    panel(300, join(halves(0)),
          [(249, 258), (166, 199), (166, 306), (90, 268), (90, 344),
           (351, 258), (434, 199), (510, 199), (434, 317), (510, 317)],
          (0, 5), 5, 1)
    panel(900, long_arm_tree(), [(662+68*i, 207) for i in range(8)] + [(866, 278), (866, 349)],
          (8, 5), 7, 3)
    image.resize((2400, 920), Image.Resampling.LANCZOS).save(
        Path(__file__).with_name("ten-trees.png")
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--regular", default="C:/Windows/Fonts/segoeui.ttf")
    parser.add_argument("--bold", default="C:/Windows/Fonts/segoeuib.ttf")
    args = parser.parse_args()
    draw(args.regular, args.bold)
