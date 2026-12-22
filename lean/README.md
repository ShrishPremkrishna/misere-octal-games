# Lean proof: the misère octal games 0.54 and 0.145

Lean 4.37.0-rc2 with Mathlib v4.37.0-rc2. There is no `sorry`, and every result uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

    lake exe cache get   # downloads a built Mathlib
    lake build
    lake env lean Audit.lean   # prints the statements and axioms, as in audit.txt

With a built Mathlib at hand, `LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh` does a clean build, compares with [audit.txt](audit.txt) and passes the proofs through the kernel a second time.

To check that the right things are proved, read `Misere/Game.lean`, `Misere/Rule.lean`, `Misere/Main.lean`, the definitions at the top of `Misere/Nim.lean` and `Misere/WeakPeriodicity.lean`. The rest is proofs.

| Statement | Lean (`_54` and `_145`) |
|---|---|
| The rule decides every position | `outcome` |
| The misère quotient is infinite | `infinite_misereQuotient` |
| Not algebraically periodic in the sense of Definition 2.2 of arXiv:2611.29198v3, for any parameters | `not_algebraicallyPeriodic` |
| Every two-heap reduction fails at every threshold, with at most four heaps | `no_two_heap_reduction` |
| With all other heaps at most `M`, one or two heaps of size at least `D(M+3)` can be changed by `D = 7` or `9` | `one_heap_bounded`, `two_heaps_bounded` |
| Weakly algebraically periodic, with explicit pre-periods | `weaklyAlgebraicallyPeriodic`, `hasReductionsUpTo` |
| Every algebraically periodic game is weakly algebraically periodic | `AlgebraicallyPeriodic.weakly` |
| Misère Nim is not weakly algebraically periodic | `not_weaklyAlgebraicallyPeriodic_nim` |

## How the statements match the paper

- A position is a finite multiset of positive integers. A move is any move allowed by the octal code: `g54 = [5, 4]`, `g145 = [1, 4, 5]`. `G54.heapMove_iff` and `G145.heapMove_iff` restate the legal moves in words.
- `IsP` is the misère recursion. A position with no move is an N-position. This includes any number of heaps of 2, not only the empty position.
- `MisereQuotient` is the monoid of positions modulo equal outcome in every context.
- `Losing r` is the rule of the paper, with `r = 3` for `0.54` and `r = 4` for `0.145`.
- `HasReductions` is Definition 2.2 of arXiv:2611.29198v3 with its two cases as two fields. `HasReductionsUpTo` is the same with all heaps after the two largest at most `M`. It takes the set of P-positions, since Nim has no finite octal code.

## Files

`Word.lean` tracks the numbers in the rule as heaps are added. `Moves.lean` states the move lemma and `Game54.lean`, `Game145.lean` prove it. `Outcome.lean` proves that no move joins two losing positions, `Winning.lean` that every other position with a move has a move to a losing one. `Consequences.lean` and `Bounded.lean` derive the rest from the rule. `WeakPeriodicity.lean` has the weak notion and `Nim.lean` the rule for misère Nim.

AI systems wrote this proof. No person has checked it. The code is under the [MIT license](LICENSE).
