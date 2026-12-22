import Mathlib.Data.Multiset.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Tactic

/-!
# Octal games under misère play

Everything a reader needs in order to check the *statements* of the results: octal games
given by their legal moves, the misère outcome, the misère quotient (Plambeck–Siegel) and
algebraic periodicity (Liang, arXiv:2611.29198v3, Definition 2.2).
-/

namespace Misere

/-- A position is a finite multiset of nonempty heaps. -/
abbrev Position := Multiset ℕ+

/-- An octal code `0.d₁d₂d₃…`, given by the list `[d₁, d₂, d₃, …]`. -/
abbrev Code := List ℕ

/-- The digit `d_k` of a code. It is `0` beyond the end of the list. -/
def Code.digit (c : Code) (k : ℕ+) : ℕ := c.getD (k - 1) 0

/-- `HeapMove c h O`: in the octal game with code `c` a single heap of `h` counters may be
replaced by the heaps in `O`. Removing `k` counters is allowed
* when they are the whole heap, if the digit `d_k` contains `1`;
* leaving exactly one nonempty heap, if `d_k` contains `2`;
* leaving exactly two nonempty heaps, if `d_k` contains `4`. -/
inductive HeapMove (c : Code) : ℕ+ → Position → Prop
  | whole (k : ℕ+) : (c.digit k).testBit 0 → HeapMove c k 0
  | shrink (k s : ℕ+) : (c.digit k).testBit 1 → HeapMove c (k + s) {s}
  | split (k s t : ℕ+) : (c.digit k).testBit 2 → HeapMove c (k + s + t) {s, t}

/-- `Move c G G'`: there is a legal move from `G` to `G'`, that is, a legal move in one heap. -/
def Move (c : Code) (G G' : Position) : Prop :=
  ∃ (h : ℕ+) (R O : Position), G = h ::ₘ R ∧ HeapMove c h O ∧ G' = O + R

/-- The number of counters in a position. -/
def counters (G : Position) : ℕ := (G.map (fun h : ℕ+ => (h : ℕ))).sum

theorem HeapMove.counters_lt {c : Code} {h : ℕ+} {O : Position} (m : HeapMove c h O) :
    counters O < h := by
  cases m with
  | whole k => simp [counters]
  | shrink k s => simp [counters]
  | split k s t => simp [counters, add_assoc]

theorem Move.counters_lt {c : Code} {G G' : Position} (m : Move c G G') :
    counters G' < counters G := by
  obtain ⟨h, R, O, rfl, m, rfl⟩ := m
  have := m.counters_lt
  simp only [counters, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
    Multiset.sum_cons] at *
  omega

/-- `IsP c G`: the position `G` is a misère P-position (the previous player wins).
A player who cannot move wins, because the last move loses. So `G` is a P-position exactly
when there is a legal move and every legal move leads to a position that is not a
P-position. -/
def IsP (c : Code) (G : Position) : Prop :=
  (∃ G', Move c G G') ∧ ∀ G', (_ : Move c G G') → ¬ IsP c G'
termination_by counters G
decreasing_by exact Move.counters_lt (by assumption)

/-- The misère recursion: a position is an N-position iff no move is available or some move
leads to a P-position. -/
theorem not_isP_iff (c : Code) (G : Position) :
    ¬ IsP c G ↔ (¬ ∃ G', Move c G G') ∨ ∃ G', Move c G G' ∧ IsP c G' := by
  rw [IsP, not_and_or]
  push Not
  rfl

/-- Two positions are equivalent when they have the same misère outcome in every context. -/
def misereCon (c : Code) : AddCon Position where
  r G H := ∀ X : Position, IsP c (G + X) ↔ IsP c (H + X)
  iseqv := ⟨fun _ _ => Iff.rfl, fun h X => (h X).symm, fun h k X => (h X).trans (k X)⟩
  add' := by
    intro G H G' H' h h' X
    have h1 := h (G' + X)
    have h2 := h' (H + X)
    rw [add_assoc, h1, add_left_comm, h2, add_left_comm, add_assoc]

/-- The misère quotient of an octal game. -/
abbrev MisereQuotient (c : Code) := (misereCon c).Quotient

/-- A single heap of `n` counters. For `n = 0` this is the empty position. -/
def heap (n : ℕ) : Position := if h : 0 < n then {n.toPNat h} else 0

/-- Liang's Definition 2.2 with fixed parameters. A position is written with its largest heap
`a`, its second largest heap `b` and the remaining heaps `T`.
* `one`: if `a ≥ p₁ + t₁` and all other heaps are below `p₂ + t₂`, then `a` may be replaced by
  `a - t₁`;
* `two`: if `a ≥ p₁ + t₁` and `b ≥ p₂ + t₂`, then both may be reduced by `t₂`. -/
structure HasReductions (c : Code) (p₁ t₁ p₂ t₂ : ℕ) : Prop where
  one : ∀ (a : ℕ) (T : Position), p₁ + t₁ ≤ a → (∀ x ∈ T, (x : ℕ) ≤ a ∧ (x : ℕ) < p₂ + t₂) →
    (IsP c (heap a + T) ↔ IsP c (heap (a - t₁) + T))
  two : ∀ (a b : ℕ) (T : Position), p₁ + t₁ ≤ a → p₂ + t₂ ≤ b → b ≤ a →
    (∀ x ∈ T, (x : ℕ) ≤ b) →
    (IsP c (heap a + heap b + T) ↔ IsP c (heap (a - t₂) + heap (b - t₂) + T))

/-- A game is algebraically periodic if it has such reductions for some pre-periods
`p₁, p₂` and some positive periods `t₁, t₂`. -/
def AlgebraicallyPeriodic (c : Code) : Prop :=
  ∃ p₁ t₁ p₂ t₂ : ℕ, 0 < t₁ ∧ 0 < t₂ ∧ HasReductions c p₁ t₁ p₂ t₂

/-- The octal game `0.54`. -/
def g54 : Code := [5, 4]

/-- The octal game `0.145`. -/
def g145 : Code := [1, 4, 5]

end Misere
