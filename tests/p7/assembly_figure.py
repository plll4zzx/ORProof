"""Rebuild the README figure from a fresh run, writing SVG to stdout."""
from frontends.experiment import GRID, experiment


def figure(rows):
    parts = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="940" height="532" viewBox="0 0 940 532"'
        ' role="img" aria-labelledby="title desc">',
        '<title id="title">When a sample hides an error</title>',
        '<desc id="desc">Each panel shows the same stock and parts grid. '
        'The serial program breaks its invariant on some inputs. The limited program '
        'always meets its guarantee but sometimes earns less than the optimum.</desc>',
        '<rect width="940" height="532" rx="16" fill="#f6f8fa"/>',
        '<g font-family="Arial, Helvetica, sans-serif" fill="#18293d">',
    ]

    def label(x, y, text, size=16, anchor="start", weight=400):
        parts.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}"'
                     f' text-anchor="{anchor}">{text}</text>')

    for start, name, heading, color, description in (
        (86, "serial", "Split update", "#b33152", "invariant failures"),
        (544, "limited", "Capped singles", "#b76206", "suboptimal scores"),
    ):
        inputs = {(r["a"], r["b"]): r for r in rows if r["program"] == name}
        label(start, 40, f"{name}  /  {heading}", 23, weight=700)
        marked = 0
        for b in reversed(GRID):
            for a in GRID:
                row = inputs[a, b]
                other = row["value"] != row["optimum"]
                marked += other
                fill = color if other else "#c8e5e3"
                value = row["diagnostic"] or f"score {row['value']} of {row['optimum']}"
                x, y = start+19*a, 94+19*(17-b)
                parts.append(f'<rect x="{x}" y="{y}" width="17" height="17" rx="2" fill="{fill}">'
                             f'<title>{name}, stock {a}, parts {b}, {value}</title></rect>')
        parts.append(f'<rect x="{start}" y="58" width="14" height="14" rx="2" fill="{color}"/>')
        label(start+23, 71, f"{marked} {description} in {len(inputs)} runs", 18)
        for tick in (0, 4, 8, 12, 17):
            label(start+19*tick+8, 458, tick, anchor="middle")
            label(start-11, 108+19*(17-tick), tick, anchor="end")
        label(start+170, 484, "Stock (a)", 17, "middle")
        parts.append(f'<text transform="translate({start-48} 264) rotate(-90)"'
                     ' text-anchor="middle" font-size="17">Parts (b)</text>')
        parts.append(f'<rect x="{start+246}" y="321" width="19" height="19" rx="3"'
                     ' fill="none" stroke="#18293d" stroke-width="3"/>')
    parts.extend([
        '<rect x="264" y="503" width="15" height="15" rx="2" fill="#c8e5e3"/>',
        '<rect x="440" y="503" width="15" height="15" rx="2" fill="none" stroke="#18293d" stroke-width="2"/>',
    ])
    label(289, 516, "Optimal score")
    label(466, 516, "Sample (13 stock, 5 parts)")
    parts.extend(["</g>", "</svg>"])
    return "\n".join(parts)+"\n"


if __name__ == "__main__":
    print(figure(experiment()[1]), end="")
