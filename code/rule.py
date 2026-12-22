"""The outcome rule for misere 0.54 and 0.145. Not part of the proof.

  python3 rule.py 0.54 21 20 14 1     who wins, and a winning move
  python3 rule.py 0.145 --letters 40  the letters of the heaps 1..40
  python3 rule.py --test 30           compares the rule with a search of all
                                      positions of at most 30 counters
"""
import sys

GAMES = {"0.54": 3, "0.145": 4}  # the number r


def letter(r, h):
    """Letter and index of a heap of h counters."""
    k, j = divmod(h, 2 * r + 1)
    if h == 2:
        return "e", 0
    if j == 0:
        return "X", k
    if j > r:
        return "b", 0
    if k == 0 or (k == 1 and j < r - 1):
        return "a", 0
    if j == r:
        return "Y", k
    return "c", 0


def loses(r, heaps):
    """True if the player to move loses, by the rule."""
    d = r - 3
    word = [letter(r, h) for h in heaps]
    count = {x: sum(l == x for l, _ in word) for x in "abcXY"}
    p = (count["a"] + count["c"] + count["Y"]) % 2
    q = count["b"] % 2
    z = count["b"] + count["c"] > 0
    xs = sorted((k for l, k in word if l == "X"), reverse=True)
    ys = sorted((k for l, k in word if l == "Y"), reverse=True)
    m, s = (ys + [0, 0])[:2]
    n = len(xs)
    balanced = n % 2 == p == q == 0
    if n >= 3:
        return balanced
    if n == 2:
        i, l = xs
        if i > l + d:
            return p == q == 1
        return balanced and (z or m <= max(l, s) + d)
    if n == 1:
        i = xs[0]
        return p == 1 and not z and (i > m + d + 1 or m > max(i, s) + d)
    paired = len(ys) >= 2 and m <= s + d
    return (balanced and (z or paired)) or (p == 1 and not z and not ys)


def moves(r, heaps):
    """All positions reachable in one move, from the octal code."""
    for n, h in enumerate(heaps):
        if h in heaps[:n]:
            continue
        rest = heaps[:n] + heaps[n + 1:]
        if h == 1 or (r == 4 and h == 3):
            yield h, (), rest
        for take in (r - 2, r - 1):
            for s in range(1, (h - take) // 2 + 1):
                yield h, (s, h - take - s), rest


def test(limit):
    def partitions(n, top):
        if n == 0:
            yield ()
        for k in range(min(n, top), 0, -1):
            for tail in partitions(n - k, k):
                yield (k,) + tail

    for name, r in GAMES.items():
        lost = {}
        for n in range(limit + 1):
            for heaps in partitions(n, n):
                after = [lost[tuple(sorted(new + rest, reverse=True))]
                         for _, new, rest in moves(r, heaps)]
                lost[heaps] = bool(after) and not any(after)
                if lost[heaps] != loses(r, heaps):
                    sys.exit(f"{name}: the rule is wrong for {heaps}")
        print(f"{name}: the rule is right for all {len(lost)} positions of at most {limit} counters")


def main(args):
    if len(args) == 2 and args[0] == "--test":
        return test(int(args[1]))
    if len(args) < 2 or args[0] not in GAMES:
        sys.exit(__doc__)
    r = GAMES[args[0]]
    if args[1] == "--letters":
        for h in range(1, int(args[2]) + 1):
            l, k = letter(r, h)
            print(h, l + (str(k) if k else ""))
        return
    heaps = tuple(sorted(map(int, args[1:]), reverse=True))
    if min(heaps) < 1:
        sys.exit("heaps must be positive")
    if loses(r, heaps):
        return print("The player to move loses.")
    options = list(moves(r, heaps))
    if not options:
        return print("No move is left, so the player to move wins.")
    for h, new, rest in options:
        if loses(r, new + rest):
            return print(f"The player to move wins, for instance by {h} -> {' + '.join(map(str, new)) or 'nothing'}.")


if __name__ == "__main__":
    main(sys.argv[1:])
