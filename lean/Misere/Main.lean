import Misere.Game54
import Misere.Game145
import Misere.Bounded

/-!
# Results for `0.54` and `0.145`

The definitions these statements depend on are in `Misere.Game` (games, outcomes, quotient,
algebraic periodicity) and `Misere.Rule` (the outcome rule).
-/

namespace Misere

/-- The outcome rule for `0.54`: a position is a misère P-position iff `Losing 3` holds. -/
theorem outcome_54 (G : Position) : IsP g54 G ↔ Losing 3 G :=
  isP_iff_losingWord G54.moveLemma (by norm_num) G

/-- The outcome rule for `0.145`: a position is a misère P-position iff `Losing 4` holds. -/
theorem outcome_145 (G : Position) : IsP g145 G ↔ Losing 4 G :=
  isP_iff_losingWord G145.moveLemma (by norm_num) G

/-- The misère quotient of `0.54` is infinite. -/
theorem infinite_misereQuotient_54 : Infinite (MisereQuotient g54) :=
  infinite_quotient outcome_54 (by norm_num)

/-- The misère quotient of `0.145` is infinite. -/
theorem infinite_misereQuotient_145 : Infinite (MisereQuotient g145) :=
  infinite_quotient outcome_145 (by norm_num)

/-- `0.54` is not algebraically periodic, for any pre-periods and periods. -/
theorem not_algebraicallyPeriodic_54 : ¬ AlgebraicallyPeriodic g54 :=
  not_algebraicallyPeriodic outcome_54 (by norm_num) (by norm_num)

/-- `0.145` is not algebraically periodic, for any pre-periods and periods. -/
theorem not_algebraicallyPeriodic_145 : ¬ AlgebraicallyPeriodic g145 :=
  not_algebraicallyPeriodic outcome_145 (by norm_num) (by norm_num)

/-- In `0.54` every two-heap reduction fails, already for positions with at most four heaps:
for each period `t > 0` and threshold `N` there are heaps `a ≥ b ≥ N` and at most two further
heaps, none larger than `b`, such that reducing `a` and `b` by `t` changes the outcome. -/
theorem no_two_heap_reduction_54 (N t : ℕ) (ht : 0 < t) :
    ∃ (a b : ℕ) (T : Position), N ≤ b ∧ b ≤ a ∧ t < b ∧ (∀ x ∈ T, (x : ℕ) ≤ b) ∧
      Multiset.card T ≤ 2 ∧
      ¬ (IsP g54 (heap a + heap b + T) ↔ IsP g54 (heap (a - t) + heap (b - t) + T)) :=
  no_two_heap_reduction outcome_54 (by norm_num) (by norm_num) N t ht

/-- In `0.145` every two-heap reduction fails, already for positions with at most four
heaps. -/
theorem no_two_heap_reduction_145 (N t : ℕ) (ht : 0 < t) :
    ∃ (a b : ℕ) (T : Position), N ≤ b ∧ b ≤ a ∧ t < b ∧ (∀ x ∈ T, (x : ℕ) ≤ b) ∧
      Multiset.card T ≤ 2 ∧
      ¬ (IsP g145 (heap a + heap b + T) ↔ IsP g145 (heap (a - t) + heap (b - t) + T)) :=
  no_two_heap_reduction outcome_145 (by norm_num) (by norm_num) N t ht

/-- In `0.54` the period `7` does work once the other heaps are bounded. If all heaps of `T`
are at most `M`, then one heap of size at least `7 (M + 3)` may be changed by `7`. -/
theorem one_heap_bounded_54 (M a : ℕ) (T : Position) (hT : ∀ x ∈ T, (x : ℕ) ≤ M)
    (ha : 7 * (M + 3) ≤ a) : IsP g54 (heap a + T) ↔ IsP g54 (heap (a + 7) + T) :=
  one_heap_bounded outcome_54 (by norm_num) (by norm_num) M a T hT ha

/-- In `0.54`, if all heaps of `T` are at most `M`, then two heaps of size at least
`7 (M + 3)` may both be changed by `7`. -/
theorem two_heaps_bounded_54 (M a b : ℕ) (T : Position) (hT : ∀ x ∈ T, (x : ℕ) ≤ M)
    (ha : 7 * (M + 3) ≤ a) (hb : 7 * (M + 3) ≤ b) :
    IsP g54 (heap a + heap b + T) ↔ IsP g54 (heap (a + 7) + heap (b + 7) + T) :=
  two_heaps_bounded outcome_54 (by norm_num) (by norm_num) M a b T hT ha hb

/-- In `0.145` the period `9` works for one large heap once the other heaps are bounded. -/
theorem one_heap_bounded_145 (M a : ℕ) (T : Position) (hT : ∀ x ∈ T, (x : ℕ) ≤ M)
    (ha : 9 * (M + 3) ≤ a) : IsP g145 (heap a + T) ↔ IsP g145 (heap (a + 9) + T) :=
  one_heap_bounded outcome_145 (by norm_num) (by norm_num) M a T hT ha

/-- In `0.145` the period `9` works for two large heaps once the other heaps are bounded. -/
theorem two_heaps_bounded_145 (M a b : ℕ) (T : Position) (hT : ∀ x ∈ T, (x : ℕ) ≤ M)
    (ha : 9 * (M + 3) ≤ a) (hb : 9 * (M + 3) ≤ b) :
    IsP g145 (heap a + heap b + T) ↔ IsP g145 (heap (a + 9) + heap (b + 9) + T) :=
  two_heaps_bounded outcome_145 (by norm_num) (by norm_num) M a b T hT ha hb

end Misere
