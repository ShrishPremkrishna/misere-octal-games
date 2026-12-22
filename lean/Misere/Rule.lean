import Misere.Game

/-!
# The outcome rule

The rule is stated for a parameter `r`, which is `3` for `0.54` and `4` for `0.145`.
We write `D = 2r + 1` and `d = r - 3`.
-/

namespace Misere

/-- Heaps are sorted into six kinds. The kinds `X` and `Y` carry an index. -/
inductive Letter
  | e | a | b | c
  | X (k : ℕ)
  | Y (k : ℕ)
  deriving DecidableEq

/-- The letter of a heap of `n = k * (2r+1) + j` counters, `0 ≤ j < 2r+1`. -/
def letter (r n : ℕ) : Letter :=
  let k := n / (2 * r + 1)
  let j := n % (2 * r + 1)
  if n = 2 then .e
  else if j = 0 then .X k
  else if r < j then .b
  else if k = 0 ∨ (k = 1 ∧ j < r - 1) then .a
  else if j = r then .Y k
  else .c

namespace Letter

/-- Counts the letter `X`. -/
def nX : Letter → ℕ | X _ => 1 | _ => 0
/-- Counts the letter `Y`. -/
def nY : Letter → ℕ | Y _ => 1 | _ => 0
/-- The index of an `X`, and `0` for other letters. -/
def iX : Letter → ℕ | X k => k | _ => 0
/-- The index of a `Y`, and `0` for other letters. -/
def iY : Letter → ℕ | Y k => k | _ => 0
/-- Counts the letters `a`, `c` and `Y`. -/
def acy : Letter → ℕ | a => 1 | c => 1 | Y _ => 1 | _ => 0
/-- Counts the letter `b`. -/
def nb : Letter → ℕ | b => 1 | _ => 0
/-- Counts the letters `b` and `c`. -/
def bc : Letter → ℕ | b => 1 | c => 1 | _ => 0

end Letter

/-- The largest element of a multiset of natural numbers, `0` if there is none. -/
def largest (s : Multiset ℕ) : ℕ := s.sup

/-- The second largest element, counted with multiplicity, `0` if there is none. -/
def second (s : Multiset ℕ) : ℕ := (s.erase s.sup).sup

/-- The rule in terms of the numbers it uses: `n` is the number of `X`'s, `i ≥ l` their two
largest indices, `u` the number of `Y`'s, `m ≥ s` their two largest indices, `p` the number of
`a`, `c`, `Y`, `q` the number of `b`, and `z` the number of `b`, `c`. -/
def Rule (d n i l u m s p q z : ℕ) : Prop :=
  (n = 0 ∧ ((p % 2 = 0 ∧ q % 2 = 0 ∧ (0 < z ∨ (2 ≤ u ∧ m ≤ s + d))) ∨
            (z = 0 ∧ u = 0 ∧ p % 2 = 1))) ∨
  (n = 1 ∧ p % 2 = 1 ∧ z = 0 ∧ (m + d + 1 < i ∨ max i s + d < m)) ∨
  (n = 2 ∧ l + d < i ∧ p % 2 = 1 ∧ q % 2 = 1) ∨
  (n = 2 ∧ i ≤ l + d ∧ p % 2 = 0 ∧ q % 2 = 0 ∧ (0 < z ∨ m ≤ max l s + d)) ∨
  (3 ≤ n ∧ n % 2 = 0 ∧ p % 2 = 0 ∧ q % 2 = 0)

/-- The sum of a letter statistic over a word. -/
def total (f : Letter → ℕ) (w : Multiset Letter) : ℕ := (w.map f).sum

/-- The rule for a multiset of letters. -/
def LosingWord (d : ℕ) (w : Multiset Letter) : Prop :=
  Rule d (total Letter.nX w) (largest (w.map Letter.iX)) (second (w.map Letter.iX))
    (total Letter.nY w) (largest (w.map Letter.iY)) (second (w.map Letter.iY))
    (total Letter.acy w) (total Letter.nb w) (total Letter.bc w)

/-- The rule for positions. -/
def Losing (r : ℕ) (G : Position) : Prop :=
  LosingWord (r - 3) (G.map (fun h : ℕ+ => letter r h))

end Misere
