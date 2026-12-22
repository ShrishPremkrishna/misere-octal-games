import Misere.Word

/-!
# The move lemma, as an interface

`MoveLemma c r d` collects what the proof of the outcome rule uses about single heaps: every
move of the game has one of the shapes `Allowed`, and certain moves are always available.
It is proved for the two games in `Misere.Game54` and `Misere.Game145`.
-/

namespace Misere

open Letter in
/-- The possible letters of the two heaps left by a splitting move, given the letter of the
original heap. -/
def Allowed (d : ℕ) : Letter → Letter → Letter → Prop
  | a, a, a | a, a, b | a, b, a | a, b, e | a, e, b => True
  | b, X _, X _ | b, Y _, Y _ | b, b, e | b, e, b => False
  | b, _, _ => True
  | c, X _, X _ | c, Y _, Y _ => True
  | c, X _, a | c, X _, b | c, X _, c | c, a, X _ | c, b, X _ | c, c, X _ => True
  | c, Y _, a | c, Y _, b | c, Y _, c | c, a, Y _ | c, b, Y _ | c, c, Y _ => True
  | c, a, b | c, b, a | c, a, c | c, c, a | c, b, b | c, b, c | c, c, b => True
  | c, b, e | c, e, b => True
  | X i, X j, b | X i, b, X j => j < i
  | X i, Y j, e | X i, e, Y j => j + 1 = i
  | X _, Y _, Y _ | X _, Y _, a | X _, a, Y _ | X _, Y _, c | X _, c, Y _ => True
  | X i, a, a => i ≤ d + 1
  | X i, a, e | X i, e, a => i = 1
  | X _, a, b | X _, b, a | X _, a, c | X _, c, a | X _, b, b | X _, b, c | X _, c, b => True
  | X _, b, e | X _, e, b | X _, c, c => True
  | Y i, X j, e | Y i, e, X j => j = i
  | Y _, X _, a | Y _, a, X _ | Y _, X _, c | Y _, c, X _ | Y _, Y _, b | Y _, b, Y _ => True
  | Y _, a, a | Y _, a, b | Y _, b, a | Y _, a, c | Y _, c, a | Y _, b, b => True
  | Y _, b, c | Y _, c, b | Y _, b, e | Y _, e, b | Y _, c, c => True
  | _, _, _ => False

/-- The word of a position. -/
def word (r : ℕ) (G : Position) : Multiset Letter := G.map (fun h : ℕ+ => letter r h)

/-- From the heap `h` there is a move whose result has the given statistics. -/
def Reach (c : Code) (r : ℕ) (h : ℕ+) (n i l u m s p q z : ℕ) : Prop :=
  ∃ O, HeapMove c h O ∧ Stat (word r O) n i l u m s p q z

open Letter in
/-- The facts about single heaps used in the proof of the outcome rule. -/
structure MoveLemma (c : Code) (r d : ℕ) : Prop where
  /-- Every move has a listed shape. -/
  shape : ∀ h O, HeapMove c h O → (letter r h = a ∧ O = 0) ∨
    ∃ s t : ℕ+, O = {s, t} ∧ Allowed d (letter r h) (letter r s) (letter r t)
  /-- `a → e`. -/
  a_e : ∀ h : ℕ+, letter r h = a → Reach c r h 0 0 0 0 0 0 0 0 0
  /-- `b → e, a`, or `b → bb, c`. -/
  b_flip : ∀ h : ℕ+, letter r h = b → ∃ z, ∀ p < 2, Reach c r h 0 0 0 0 0 0 p 0 z
  /-- `c → b, ab`. -/
  c_b : ∀ h : ℕ+, letter r h = Letter.c → ∀ p < 2, Reach c r h 0 0 0 0 0 0 p 1 1
  /-- `c → bb`, or two near `X`, or two paired `Y`. -/
  c_bb : ∀ h : ℕ+, letter r h = Letter.c → Reach c r h 0 0 0 0 0 0 0 0 1 ∨
    (∃ i l, 1 ≤ l ∧ l ≤ i ∧ i ≤ l + d ∧ Reach c r h 2 i l 0 0 0 0 0 0) ∨
    (∃ m s, 1 ≤ s ∧ s ≤ m ∧ m ≤ s + d ∧ Reach c r h 0 0 0 2 m s 0 0 0)
  /-- `X → b, ab`. -/
  X_b : ∀ (h : ℕ+) (i : ℕ), letter r h = X i → ∀ p < 2, Reach c r h 0 0 0 0 0 0 p 1 1
  /-- `X → bb` except for the first `X`. -/
  X_bb : ∀ (h : ℕ+) (i : ℕ), letter r h = X i → 2 ≤ i → Reach c r h 0 0 0 0 0 0 0 0 1
  /-- `X₁ → e, a`. -/
  X1_drop : ∀ h : ℕ+, letter r h = X 1 → ∀ p < 2, Reach c r h 0 0 0 0 0 0 p 0 0
  /-- `Xᵢ → e` for `i ≤ d + 1`. -/
  X_e : ∀ (h : ℕ+) (i : ℕ), letter r h = X i → i ≤ d + 1 → Reach c r h 0 0 0 0 0 0 0 0 0
  /-- `Xᵢ → Yᵢ₋₁, aYᵢ₋₁`. -/
  X_Y : ∀ (h : ℕ+) (i : ℕ), letter r h = X i → 2 ≤ i → ∀ p < 2,
    Reach c r h 0 0 0 1 (i - 1) 0 p 0 0
  /-- `Xᵢ → bXⱼ` for `j < i`. -/
  X_bX : ∀ (h : ℕ+) (i j : ℕ), letter r h = X i → 1 ≤ j → j < i →
    Reach c r h 1 j 0 0 0 0 0 1 1
  /-- `Y → b, ab`. -/
  Y_b : ∀ (h : ℕ+) (i : ℕ), letter r h = Y i → ∀ p < 2, Reach c r h 0 0 0 0 0 0 p 1 1
  /-- `Y → bb`. -/
  Y_bb : ∀ (h : ℕ+) (i : ℕ), letter r h = Y i → Reach c r h 0 0 0 0 0 0 0 0 1
  /-- `Yᵢ → Xᵢ, aXᵢ`. -/
  Y_X : ∀ (h : ℕ+) (i : ℕ), letter r h = Y i → ∀ p < 2, Reach c r h 1 i 0 0 0 0 p 0 0
  /-- `Yᵢ → cX₁` for `i ≥ d + 2`. -/
  Y_cX : ∀ (h : ℕ+) (i : ℕ), letter r h = Y i → d + 2 ≤ i → Reach c r h 1 1 0 0 0 0 1 0 1
  /-- `Yᵢ → e` for `i ≤ d + 1`. -/
  Y_e : ∀ (h : ℕ+) (i : ℕ), letter r h = Y i → i ≤ d + 1 → Reach c r h 0 0 0 0 0 0 0 0 0

end Misere
