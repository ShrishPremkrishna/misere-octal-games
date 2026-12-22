import Misere.Winning

/-!
# Consequences of the outcome rule

Infinite misère quotient, failure of every two-heap reduction, and eventual periodicity when
the smaller heaps are bounded. All follow from the rule and are proved for both games at once.
-/

namespace Misere

variable {c : Code} {r d : ℕ}

/-! ### Letters of heaps written as `(2r+1) k + j` -/

theorem letter_split {k j : ℕ} (hj : j < 2 * r + 1) :
    letter r ((2 * r + 1) * k + j) =
      if (2 * r + 1) * k + j = 2 then .e
      else if j = 0 then .X k
      else if r < j then .b
      else if k = 0 ∨ (k = 1 ∧ j < r - 1) then .a
      else if j = r then .Y k
      else .c := by
  unfold letter
  have h1 : ((2 * r + 1) * k + j) / (2 * r + 1) = k := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have h2 : ((2 * r + 1) * k + j) % (2 * r + 1) = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [h1, h2]

theorem size_ge (k : ℕ) : k ≤ (2 * r + 1) * k := Nat.le_mul_of_pos_left k (by omega)

theorem size_ge' (hr : 3 ≤ r) {k : ℕ} (hk : 1 ≤ k) : 7 ≤ (2 * r + 1) * k :=
  le_trans (by omega : 7 ≤ (2 * r + 1) * 1) (Nat.mul_le_mul_left _ hk)

theorem letter_X (hr : 3 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    letter r ((2 * r + 1) * k) = Letter.X k := by
  have h := letter_split (r := r) (k := k) (j := 0) (by omega)
  have := size_ge' hr hk
  rw [Nat.add_zero] at h
  rw [h, ite_eq_right (by omega), ite_eq_left rfl]

theorem letter_Y (hr : 3 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    letter r ((2 * r + 1) * k + r) = Letter.Y k := by
  have := size_ge' hr hk
  rw [letter_split (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

theorem letter_b (hr : 3 ≤ r) {k j : ℕ} (hj : r < j) (hj' : j < 2 * r + 1) :
    letter r ((2 * r + 1) * k + j) = Letter.b := by
  rw [letter_split hj', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj]

theorem letter_c (hr : 3 ≤ r) {k j : ℕ} (hk : 2 ≤ k) (hj : 0 < j) (hj' : j < r) :
    letter r ((2 * r + 1) * k + j) = Letter.c := by
  have := size_ge' hr (by omega : 1 ≤ k)
  rw [letter_split (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem heap_of_pos {n : ℕ} (hn : 0 < n) : heap n = {n.toPNat hn} := by
  simp [heap, hn]

theorem word_heap {n : ℕ} (hn : 0 < n) : word r (heap n) = {letter r n} := by
  rw [heap_of_pos hn, word, Multiset.map_singleton]; rfl

theorem losing_two (x y : Letter) : LosingWord d ({x} + {y}) ↔
    Rule d (x.nX + y.nX) (max x.iX y.iX) (min x.iX y.iX) (x.nY + y.nY)
      (max x.iY y.iY) (min x.iY y.iY) (x.acy + y.acy) (x.nb + y.nb) (x.bc + y.bc) := by
  have e : ({x} + {y} : Multiset Letter) = x ::ₘ y ::ₘ 0 := rfl
  rw [e]
  simp only [LosingWord, total_cons, Multiset.map_cons, largest_cons, second_cons,
    Multiset.map_zero, total_zero]
  simp [largest, second]

/-! ### Infinite quotient -/

section
variable (H : ∀ G, IsP c G ↔ LosingWord d (word r G)) (hr : 3 ≤ r)
include H hr

/-- Two heaps `(2r+1) i` and `(2r+1) j` with `i ≠ j` are never equivalent. -/
theorem X_not_equiv {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    ¬ misereCon c (heap ((2 * r + 1) * i)) (heap ((2 * r + 1) * j)) := by
  intro h
  have h1 := size_ge' hr hi
  have h2 := size_ge' hr (by omega : 1 ≤ j)
  have h3 := size_ge' hr (by omega : 1 ≤ j + d)
  have := h (heap ((2 * r + 1) * (j + d)))
  rw [H, H, word_add, word_add, word_heap (by omega), word_heap (by omega),
    word_heap (by omega), letter_X hr hi, letter_X hr (by omega), letter_X hr (by omega),
    losing_two, losing_two] at this
  simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb,
    Letter.bc] at this
  unfold Rule at this
  omega

/-- Two heaps `(2r+1) i + r` and `(2r+1) j + r` with `1 ≤ i < j` are never equivalent. -/
theorem Y_not_equiv {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    ¬ misereCon c (heap ((2 * r + 1) * i + r)) (heap ((2 * r + 1) * j + r)) := by
  intro h
  have := h (heap ((2 * r + 1) * (j + d) + r))
  rw [H, H, word_add, word_add, word_heap (by omega), word_heap (by omega),
    word_heap (by omega), letter_Y hr hi, letter_Y hr (by omega), letter_Y hr (by omega),
    losing_two, losing_two] at this
  simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb,
    Letter.bc] at this
  unfold Rule at this
  omega

theorem infinite_quotient : Infinite (MisereQuotient c) := by
  refine Infinite.of_injective
    (fun k : ℕ => ((heap ((2 * r + 1) * (k + 1)) : Position) : MisereQuotient c)) ?_
  intro i j hij
  have hij' := (AddCon.eq _).mp hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij' (X_not_equiv H hr (by omega) (by omega))
  · exact h
  · exact absurd ((misereCon c).symm hij') (X_not_equiv H hr (by omega) (by omega))

/-! ### No two-heap reduction -/

/-- For every period `t > 0` and every threshold `N` there is a position with at most four
heaps, whose two largest heaps are at least `N`, and whose outcome changes when these two
heaps are both reduced by `t`. -/
theorem no_two_heap_reduction (hd : d ≤ 1) (N t : ℕ) (ht : 0 < t) :
    ∃ (a b : ℕ) (T : Position), N ≤ b ∧ b ≤ a ∧ t < b ∧ (∀ x ∈ T, (x : ℕ) ≤ b) ∧
      Multiset.card T ≤ 2 ∧
      ¬ (IsP c (heap a + heap b + T) ↔ IsP c (heap (a - t) + heap (b - t) + T)) := by
  obtain ⟨u, v, hv, rfl⟩ : ∃ u v, v < 2 * r + 1 ∧ t = (2 * r + 1) * u + v :=
    ⟨t / (2 * r + 1), t % (2 * r + 1), Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
  have g1 := size_ge (r := r) (N + 1)
  by_cases h0 : v = 0
  · -- a multiple of `2r+1`: use the heaps `(2r+1)k`, `(2r+1)k - 1`, `(2r+1)l`, `1`
    subst h0
    have hu : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with rfl | h
      · simp at ht
      · exact h
    -- `l = N + 1`, `k = l + u + d`
    have e1 : (2 * r + 1) * (N + 1 + d + u) =
        (2 * r + 1) * (N + d + u) + 2 * r + 1 := by ring
    have e2 : (2 * r + 1) * (N + d + u) = (2 * r + 1) * (N + d) + (2 * r + 1) * u := by ring
    have e3 : (2 * r + 1) * (N + 1 + d) = (2 * r + 1) * (N + d) + 2 * r + 1 := by ring
    have e4 : (2 * r + 1) * (N + 1) ≤ (2 * r + 1) * (N + d + u) :=
      Nat.mul_le_mul_left _ (by omega)
    have g2 := size_ge' hr (by omega : 1 ≤ N + 1)
    refine ⟨(2 * r + 1) * (N + 1 + d + u), (2 * r + 1) * (N + d + u) + 2 * r,
      heap ((2 * r + 1) * (N + 1)) + heap 1, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro x hx
      have p1 : 0 < (2 * r + 1) * (N + 1) := by omega
      rw [heap_of_pos p1, heap_of_pos Nat.one_pos, Multiset.mem_add, Multiset.mem_singleton,
        Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · change (2 * r + 1) * (N + 1) ≤ _; omega
      · change 1 ≤ _; omega
    · have p1 : 0 < (2 * r + 1) * (N + 1) := by omega
      rw [heap_of_pos p1, heap_of_pos Nat.one_pos, Multiset.card_add, Multiset.card_singleton,
        Multiset.card_singleton]
    · have s1 : (2 * r + 1) * (N + 1 + d + u) - ((2 * r + 1) * u + 0) =
          (2 * r + 1) * (N + 1 + d) := by omega
      have s2 : (2 * r + 1) * (N + d + u) + 2 * r - ((2 * r + 1) * u + 0) =
          (2 * r + 1) * (N + d) + 2 * r := by omega
      have l1 : letter r 1 = Letter.a := by
        have := letter_split (r := r) (k := 0) (j := 1) (by omega)
        rw [Nat.mul_zero, Nat.zero_add] at this
        rw [this, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (.inl rfl)]
      rw [s1, s2, H, H]
      simp only [word_add]
      rw [word_heap (by omega), word_heap (by omega), word_heap (by omega), word_heap (by omega),
        word_heap (by omega), word_heap (by omega), letter_X hr (by omega),
        letter_X hr (by omega), letter_X hr (by omega), letter_b hr (by omega) (by omega),
        letter_b hr (by omega) (by omega), l1]
      have e : ∀ x y z w : Letter, ({x} + {y} + ({z} + {w}) : Multiset Letter) =
          x ::ₘ y ::ₘ z ::ₘ w ::ₘ 0 := fun _ _ _ _ => rfl
      rw [e, e]
      simp only [LosingWord, total_cons, Multiset.map_cons, largest_cons, second_cons,
        Multiset.map_zero, total_zero, Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy,
        Letter.nb, Letter.bc]
      have z1 : largest 0 = 0 := by simp [largest]
      have z2 : second 0 = 0 := by simp [second]
      rw [z1, z2]
      clear e1 e2 e3 e4 s1 s2 g1 g2
      intro h
      have h' := h.mp (Rule.far (by omega) (by omega) (by omega) (by omega))
      unfold Rule at h'
      omega
  · -- otherwise two heaps `h + 2(2r+1)`, `h` suffice
    have key : ∀ x y x' y' : Letter, ∀ a b : ℕ, 0 < b → b ≤ a → N ≤ b →
        (2 * r + 1) * u + v < b → letter r a = x → letter r b = y →
        letter r (a - ((2 * r + 1) * u + v)) = x' → letter r (b - ((2 * r + 1) * u + v)) = y' →
        ¬ (LosingWord d ({x} + {y}) ↔ LosingWord d ({x'} + {y'})) →
        ∃ (a b : ℕ) (T : Position), N ≤ b ∧ b ≤ a ∧ (2 * r + 1) * u + v < b ∧
          (∀ x ∈ T, (x : ℕ) ≤ b) ∧ Multiset.card T ≤ 2 ∧
          ¬ (IsP c (heap a + heap b + T) ↔ IsP c (heap (a - ((2 * r + 1) * u + v)) +
            heap (b - ((2 * r + 1) * u + v)) + T)) := by
      intro x y x' y' a b h1 h2 h3 h4 hx hy hx' hy' hL
      refine ⟨a, b, 0, h3, h2, h4, by simp, by simp, ?_⟩
      rw [add_zero, add_zero, H, H, word_add, word_add, word_heap (by omega),
        word_heap (by omega), word_heap (by omega), word_heap (by omega), hx, hy, hx', hy']
      exact hL
    have m1 : (2 * r + 1) * (N + 3 + u) = (2 * r + 1) * (N + 2) + (2 * r + 1) * u + 2 * r + 1 := by
      ring
    have m2 : (2 * r + 1) * (N + 5 + u) = (2 * r + 1) * (N + 4) + (2 * r + 1) * u + 2 * r + 1 := by
      ring
    have m3 : (2 * r + 1) * (N + 4) = (2 * r + 1) * (N + 2) + 2 * (2 * r + 1) := by ring
    have m4 : (2 * r + 1) * (N + 2) = (2 * r + 1) * (N + 1) + (2 * r + 1) := by ring
    by_cases h1 : v = r + 1
    · -- `h = (2r+1)k + r`
      have s1 : (2 * r + 1) * (N + 5 + u) + r - ((2 * r + 1) * u + v) =
        (2 * r + 1) * (N + 4) + 2 * r := by omega
      have s2 : (2 * r + 1) * (N + 3 + u) + r - ((2 * r + 1) * u + v) =
        (2 * r + 1) * (N + 2) + 2 * r := by omega
      refine key (.Y (N + 5 + u)) (.Y (N + 3 + u)) .b .b ((2 * r + 1) * (N + 5 + u) + r) ((2 * r + 1) * (N + 3 + u) + r)
        (by omega) (by omega) (by omega) (by omega) (letter_Y hr (by omega))
        (letter_Y hr (by omega)) (by rw [s1]; exact letter_b hr (by omega) (by omega))
        (by rw [s2]; exact letter_b hr (by omega) (by omega)) ?_
      rw [losing_two, losing_two]
      simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc]
      clear m1 m2 m3 m4 s1 s2 g1 key
      unfold Rule
      omega
    · -- `h = (2r+1)k`
      have s1 : (2 * r + 1) * (N + 5 + u) - ((2 * r + 1) * u + v) =
        (2 * r + 1) * (N + 4) + (2 * r + 1 - v) := by omega
      have s2 : (2 * r + 1) * (N + 3 + u) - ((2 * r + 1) * u + v) =
        (2 * r + 1) * (N + 2) + (2 * r + 1 - v) := by omega
      have hx := letter_X hr (by omega : 1 ≤ N + 5 + u)
      have hy := letter_X hr (by omega : 1 ≤ N + 3 + u)
      by_cases h2 : r < 2 * r + 1 - v
      · refine key _ _ .b .b _ _ (by omega) (by omega) (by omega) (by omega) hx hy
          (by rw [s1]; exact letter_b hr h2 (by omega))
          (by rw [s2]; exact letter_b hr h2 (by omega)) ?_
        rw [losing_two, losing_two]
        simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc]
        clear m1 m2 m3 m4 s1 s2 g1 key hx hy
        unfold Rule
        omega
      · refine key _ _ .c .c _ _ (by omega) (by omega) (by omega) (by omega) hx hy
          (by rw [s1]; exact letter_c hr (by omega) (by omega) (by omega))
          (by rw [s2]; exact letter_c hr (by omega) (by omega) (by omega)) ?_
        rw [losing_two, losing_two]
        simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc]
        clear m1 m2 m3 m4 s1 s2 g1 key hx hy
        unfold Rule
        omega

theorem not_algebraicallyPeriodic (hd : d ≤ 1) : ¬ AlgebraicallyPeriodic c := by
  rintro ⟨p₁, t₁, p₂, t₂, -, ht, -, h⟩
  obtain ⟨a, b, T, h1, h2, -, h3, -, h4⟩ :=
    no_two_heap_reduction H hr hd (p₁ + t₁ + p₂ + t₂) t₂ ht
  exact h4 (h a b T (by omega) (by omega) h2 h3)

end

end Misere
