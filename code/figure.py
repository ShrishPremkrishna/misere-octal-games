"""Writes ../paper/figure.tex, the P-positions (x, y, T, 1) of misere 0.54 for T = 14 and T = 28."""
from pathlib import Path

from rule import loses

N, D = 42, 7
out = ["% Written by code/figure.py"]
for shift, big in ((0, 14), (50, 28)):
    out.append(f"\\begin{{scope}}[xshift={shift}*\\cell]")
    for y in range(1, N + 1):
        run = 0
        for x in range(1, N + 2):
            if x <= N and loses(3, (x, y, big, 1)):
                run += 1
            elif run:
                out.append(f"\\fill ({x - run - 1},{y - 1}) rectangle ({x - 1},{y});")
                run = 0
    out.append(f"\\draw[gray] (0,0) rectangle ({N},{N});")
    for k in range(D, N + 1, D):
        out.append(f"\\node[below,font=\\tiny] at ({k - .5},0) {{{k}}};")
        out.append(f"\\node[left,font=\\tiny] at (0,{k - .5}) {{{k}}};")
    for x, y in ((big, big - 1), (big - 1, big)):
        assert not loses(3, (x, y, big, 1))
        out.append(f"\\draw[thick] ({x - .5},{y - .5}) circle (1.1);")
    out.append(f"\\node[above,font=\\footnotesize] at ({N / 2},{N}) {{$(x,y,{big},1)$}};")
    out.append("\\end{scope}")
Path(__file__).parent.parent.joinpath("paper", "figure.tex").write_text("\n".join(out) + "\n")
