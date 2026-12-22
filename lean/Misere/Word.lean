import Misere.Rule

/-!
# Statistics of words

How the numbers used by the rule change when heaps are added.
-/

namespace Misere

theorem largest_cons (i : ℕ) (s : Multiset ℕ) : largest (i ::ₘ s) = max i (largest s) := by
  simp [largest]

theorem second_le (s : Multiset ℕ) : second s ≤ largest s :=
  Multiset.sup_mono (Multiset.erase_subset _ _)

theorem second_cons (i : ℕ) (s : Multiset ℕ) :
    second (i ::ₘ s) = max (min i (largest s)) (second s) := by
  have h2 := second_le s
  by_cases h : s.sup ≤ i
  · have h1 : (i ::ₘ s).sup = i := by simp [h]
    have : second (i ::ₘ s) = largest s := by
      rw [second, h1, Multiset.erase_cons_head]; rfl
    rw [this]; simp only [largest] at *; omega
  · have h1 : (i ::ₘ s).sup = s.sup := by simp; omega
    have : second (i ::ₘ s) = max i (second s) := by
      rw [second, h1, Multiset.erase_cons_tail _ (by omega)]; simp [second]
    rw [this]; simp only [largest] at *; omega

theorem largest_add (s t : Multiset ℕ) : largest (s + t) = max (largest s) (largest t) := by
  simp [largest]

theorem second_add (s t : Multiset ℕ) :
    second (s + t) = max (max (second s) (second t)) (min (largest s) (largest t)) := by
  induction s using Multiset.induction_on with
  | empty => simp [second, largest]
  | cons a s ih =>
    have := second_le s
    have := second_le t
    rw [Multiset.cons_add, second_cons, second_cons, ih, largest_cons, largest_add]
    omega

@[simp] theorem total_zero (f : Letter → ℕ) : total f 0 = 0 := rfl

theorem total_cons (f : Letter → ℕ) (x : Letter) (w : Multiset Letter) :
    total f (x ::ₘ w) = f x + total f w := by simp [total]

theorem total_add (f : Letter → ℕ) (v w : Multiset Letter) :
    total f (v + w) = total f v + total f w := by simp [total]

/-- The nine numbers of a word. The parities and the presence of `b`, `c` are normalized. -/
structure Stat (w : Multiset Letter) (n i l u m s p q z : ℕ) : Prop where
  hn : total Letter.nX w = n
  hi : largest (w.map Letter.iX) = i
  hl : second (w.map Letter.iX) = l
  hu : total Letter.nY w = u
  hm : largest (w.map Letter.iY) = m
  hs : second (w.map Letter.iY) = s
  hp : total Letter.acy w % 2 = p
  hq : total Letter.nb w % 2 = q
  hz : min (total Letter.bc w) 1 = z

/-- Letters of actual heaps: an index is never zero. -/
def Letter.Valid : Letter → Prop
  | .X k => 1 ≤ k
  | .Y k => 1 ≤ k
  | _ => True

/-- Relations between the statistics of a word of actual heaps. -/
structure Inv (w : Multiset Letter) : Prop where
  x0 : total Letter.nX w = 0 → largest (w.map Letter.iX) = 0
  x1 : total Letter.nX w ≤ 1 → second (w.map Letter.iX) = 0
  x1' : 1 ≤ total Letter.nX w → 1 ≤ largest (w.map Letter.iX)
  x2 : 2 ≤ total Letter.nX w → 1 ≤ second (w.map Letter.iX)
  xl : second (w.map Letter.iX) ≤ largest (w.map Letter.iX)
  y0 : total Letter.nY w = 0 → largest (w.map Letter.iY) = 0
  y1 : total Letter.nY w ≤ 1 → second (w.map Letter.iY) = 0
  y1' : 1 ≤ total Letter.nY w → 1 ≤ largest (w.map Letter.iY)
  y2 : 2 ≤ total Letter.nY w → 1 ≤ second (w.map Letter.iY)
  yl : second (w.map Letter.iY) ≤ largest (w.map Letter.iY)
  b : total Letter.nb w ≤ total Letter.bc w
  c : total Letter.bc w + total Letter.nY w ≤ total Letter.acy w + total Letter.nb w

theorem inv_of_valid (w : Multiset Letter) (h : ∀ x ∈ w, x.Valid) : Inv w := by
  induction w using Multiset.induction_on with
  | empty => constructor <;> simp [largest, second]
  | cons x w ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have hx := h x (Multiset.mem_cons_self x w)
    constructor <;>
      simp only [total_cons, Multiset.map_cons, largest_cons, second_cons] <;>
      cases x <;>
      simp only [Letter.Valid, Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy,
        Letter.nb, Letter.bc] at * <;> omega

/-- The rule for a word in two parts, one of which has known statistics. -/
theorem losingWord_add {d : ℕ} {o w : Multiset Letter} {n i l u m s p q z : ℕ}
    (h : Stat o n i l u m s p q z) :
    LosingWord d (o + w) ↔
      Rule d (n + total Letter.nX w) (max i (largest (w.map Letter.iX)))
        (max (max l (second (w.map Letter.iX))) (min i (largest (w.map Letter.iX))))
        (u + total Letter.nY w) (max m (largest (w.map Letter.iY)))
        (max (max s (second (w.map Letter.iY))) (min m (largest (w.map Letter.iY))))
        (p + total Letter.acy w) (q + total Letter.nb w) (z + total Letter.bc w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [LosingWord, Multiset.map_add, largest_add, second_add, total_add, h1, h2, h3, h4,
    h5, h6]
  have e1 : (total Letter.acy o + total Letter.acy w) % 2 = (p + total Letter.acy w) % 2 := by omega
  have e2 : (total Letter.nb o + total Letter.nb w) % 2 = (q + total Letter.nb w) % 2 := by omega
  have e3 : (0 < total Letter.bc o + total Letter.bc w) = (0 < z + total Letter.bc w) := by
    apply propext; omega
  have e4 : (total Letter.bc o + total Letter.bc w = 0) = (z + total Letter.bc w = 0) := by
    apply propext; omega
  simp only [Rule, e1, e2, e3, e4]

theorem stat_nil : Stat 0 0 0 0 0 0 0 0 0 0 := by
  constructor <;> simp [largest, second]

/-- Statistics of a two-letter word. -/
theorem stat_pair (x y : Letter) :
    Stat {x, y} (x.nX + y.nX) (max x.iX y.iX) (min x.iX y.iX) (x.nY + y.nY)
      (max x.iY y.iY) (min x.iY y.iY) ((x.acy + y.acy) % 2) ((x.nb + y.nb) % 2)
      (min (x.bc + y.bc) 1) := by
  have e : ({x, y} : Multiset Letter) = x ::ₘ y ::ₘ 0 := rfl
  constructor <;> rw [e] <;>
    simp only [total_cons, Multiset.map_cons, largest_cons, second_cons, Multiset.map_zero,
      total_zero] <;> simp [largest, second]

end Misere
