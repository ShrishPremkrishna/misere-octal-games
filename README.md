# The misère octal games 0.54 and 0.145

Shrish Premkrishna · December 22, 2026

[Paper (PDF, 10 pages)](paper/misere.pdf) · [LaTeX source](paper/misere.tex) · [Lean proof](lean/README.md) · [The rule as a program](code/rule.py)

In the game 0.54 a move takes one or two counters from a heap and divides the rest of it into two smaller heaps, or it takes a heap of a single counter. In 0.145 a move takes two or three counters and divides the rest, or it takes a whole heap of one or three. Whoever makes the last move loses. Who wins?

**Theorem.** There is a short rule that decides this for every position of both games. It gives a letter to each heap, counts letters, and compares the sizes of a few heaps.

It follows that

- the misère quotients of both games are infinite;
- neither game is algebraically periodic in the sense of Liang ([arXiv:2611.29198v3](https://arxiv.org/abs/2611.29198v3), Definition 2.2), whatever the periods and pre-periods;
- the period 7 for 0.54 and 9 for 0.145 does work, from an explicit bound on, once all heaps except the one or two largest are bounded.

**Which questions this answers.** Plambeck and Siegel ([arXiv:math/0609825](https://arxiv.org/abs/math/0609825)) singled out the two games in 2006. The open problems in Siegel's lecture notes (*Games of No Chance 5*, page 201; [arXiv:math/0612616](https://arxiv.org/abs/math/0612616), page 28) include a proof of a solution for 0.54. The paper gives the outcome of every position, but not the quotient. Problem 3.4 of Liang ([arXiv:2608.13273](https://arxiv.org/abs/2608.13273)) asks for a notion of weak algebraic periodicity that includes both games. The paper gives one natural answer: the periods are fixed, and the pre-periods may depend on the third largest heap. It includes both games and every game that satisfies Liang's Definition 2.2, but not misère Nim. Open Problem 6.4 of Liang ([arXiv:2611.29198v3](https://arxiv.org/abs/2611.29198v3)) asks if the exceptions in these games come from a pre-period that is too small. For the games as a whole they do not, and if all but two heaps are fixed they do.

**What was known.** For 0.54 Allemang (1984, page 45) described a table of heap values with period 7. Plambeck and Siegel revisited the game, listed it as unsolved and expected an infinite quotient. Liang computed outcomes for both games and observed the exceptions. Other games in which heaps can be divided have been treated in full: 0.26 and 4.7 by Allemang and by Plambeck and Siegel, 0.734 and 0.735 by [Budnitz](https://github.com/budnitzjacob-design/portfolio/blob/815ed90e/manuscripts/octal-game-fa-insolubility.pdf), and 0.337 by [Davis](https://itsdavis.com/solved-conjectures/results/misere-domination-game/), who also shows that no parameters satisfy Liang's definition for 0.337. For the games 0.3102, 0.3122, 0.3123 and 0.3312 there is work of Weimerskirch, of Liang and of [Davis](https://itsdavis.com/solved-conjectures/results/plambeck-siegel-03312/). We found no earlier proof of the results for 0.54 and 0.145. The paper gives the full account.

**What is open.** The quotients are not described by generators and relations. We do not know which other games are weakly algebraically periodic.

**What is formal.** Lean proves all theorems, corollaries and propositions of the paper that are numbered in Sections 2 and 3.

| Result in the paper | Lean theorem, with `_54` and `_145` |
|---|---|
| Theorem 2.1, the rule | `outcome` |
| Corollary 3.1, infinite quotients | `infinite_misereQuotient` (and `X_not_equiv` for both games) |
| Theorem 3.3, no algebraic periodicity | `no_two_heap_reduction`, `not_algebraicallyPeriodic` |
| Theorem 3.4, bounded smaller heaps | `one_heap_bounded`, `two_heaps_bounded` |
| Corollary 3.6, weak algebraic periodicity | `weaklyAlgebraicallyPeriodic`, `hasReductionsUpTo` |
| Proposition 3.7, misère Nim | `not_weaklyAlgebraicallyPeriodic_nim` |

**Play.** `python3 code/rule.py 0.54 14 13 14 1` says who wins and gives a winning move. `make test` compares the rule with a full search of small positions. The proof does not depend on this program.

**Provenance.** AI systems (OpenAI Codex and Anthropic Claude) found the rule and the proofs, wrote the Lean formalization, searched the literature and wrote the paper. No person has checked the arguments. The literature search was not exhaustive.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). The code in `lean` and `code` is under the [MIT license](lean/LICENSE).
