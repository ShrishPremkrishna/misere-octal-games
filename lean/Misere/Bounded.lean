import Misere.Consequences

/-!
# Eventual periodicity when the smaller heaps are bounded
-/

namespace Misere

variable {c : Code} {r d : ℕ}

theorem index_le {M : ℕ} {T : Position} (hT : ∀ x ∈ T, (x : ℕ) ≤ M) :
    largest ((word r T).map Letter.iX) ≤ M ∧ largest ((word r T).map Letter.iY) ≤ M := by
  have key : ∀ n : ℕ, (letter r n).iX ≤ n ∧ (letter r n).iY ≤ n := by
    intro n
    have := Nat.div_le_self n (2 * r + 1)
    unfold letter
    simp only
    split_ifs <;> simp only [Letter.iX, Letter.iY] <;> omega
  constructor <;> refine Multiset.sup_le.mpr fun y hy => ?_ <;>
    simp only [word, Multiset.map_map, Multiset.mem_map, Function.comp_apply] at hy <;>
    obtain ⟨x, hx, rfl⟩ := hy
  · exact (key x).1.trans (hT x hx)
  · exact (key x).2.trans (hT x hx)

/-- Adding `2r+1` to a large heap keeps the letter and adds one to its index. -/
theorem letter_shift (hr : 3 ≤ r) {K a : ℕ} (hK : 2 ≤ K) (ha : (2 * r + 1) * K ≤ a) :
    (∃ k, K ≤ k ∧ letter r a = .X k ∧ letter r (a + (2 * r + 1)) = .X (k + 1)) ∨
    (∃ k, K ≤ k ∧ letter r a = .Y k ∧ letter r (a + (2 * r + 1)) = .Y (k + 1)) ∨
    (letter r a = .b ∧ letter r (a + (2 * r + 1)) = .b) ∨
    (letter r a = .c ∧ letter r (a + (2 * r + 1)) = .c) := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 2 * r + 1 ∧ a = (2 * r + 1) * k + j :=
    ⟨a / (2 * r + 1), a % (2 * r + 1), Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
  have hk : K ≤ k := by
    by_contra h
    have := Nat.mul_le_mul_left (2 * r + 1) (by omega : k + 1 ≤ K)
    have e : (2 * r + 1) * (k + 1) = (2 * r + 1) * k + (2 * r + 1) := by ring
    omega
  have e : (2 * r + 1) * k + j + (2 * r + 1) = (2 * r + 1) * (k + 1) + j := by ring
  rw [e]
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · left
    refine ⟨k, hk, ?_, ?_⟩
    · rw [Nat.add_zero]; exact letter_X hr (by omega)
    · rw [Nat.add_zero]; exact letter_X hr (by omega)
  rcases lt_trichotomy j r with h | rfl | h
  · exact .inr (.inr (.inr ⟨letter_c hr (by omega) h0 h, letter_c hr (by omega) h0 h⟩))
  · exact .inr (.inl ⟨k, hk, letter_Y hr (by omega), letter_Y hr (by omega)⟩)
  · exact .inr (.inr (.inl ⟨letter_b hr h hj, letter_b hr h hj⟩))

/-- The rule only depends on a few comparisons between the indices. -/
theorem Rule.congr {n i l u m s p q z i' l' m' s' : ℕ}
    (e0 : n = 0 → 2 ≤ u → (m ≤ s + d ↔ m' ≤ s' + d))
    (e1 : n = 1 → (m + d + 1 < i ↔ m' + d + 1 < i'))
    (e2 : n = 1 → (max i s + d < m ↔ max i' s' + d < m'))
    (e3 : n = 2 → (l + d < i ↔ l' + d < i'))
    (e4 : n = 2 → (m ≤ max l s + d ↔ m' ≤ max l' s' + d)) :
    Rule d n i l u m s p q z ↔ Rule d n i' l' u m' s' p q z := by
  have e3' : n = 2 → (i ≤ l + d ↔ i' ≤ l' + d) := fun h => by
    rw [← not_lt, ← not_lt, e3 h]
  unfold Rule
  refine or_congr (and_congr_right fun h => or_congr (and_congr_right fun _ =>
    and_congr_right fun _ => or_congr Iff.rfl (and_congr_right fun h' => e0 h h')) Iff.rfl) ?_
  refine or_congr (and_congr_right fun h => and_congr_right fun _ => and_congr_right fun _ =>
    or_congr (e1 h) (e2 h)) ?_
  refine or_congr (and_congr_right fun h => and_congr_left fun _ => e3 h) ?_
  refine or_congr (and_congr_right fun h => ?_) Iff.rfl
  exact and_congr (e3' h) (and_congr_right fun _ => and_congr_right fun _ =>
    or_congr Iff.rfl (e4 h))

/-- The arithmetic behind `one_heap_bounded` and `two_heaps_bounded`: shifting all indices above
`M` by one does not change the rule. -/
theorem shift_one {M n i l u m s p q z : ℕ} {x x' : Letter} (hd : d ≤ 1)
    (hx : (∃ k, M + 3 ≤ k ∧ x = .X k ∧ x' = .X (k + 1)) ∨
      (∃ k, M + 3 ≤ k ∧ x = .Y k ∧ x' = .Y (k + 1)) ∨ (x = .b ∧ x' = .b) ∨ (x = .c ∧ x' = .c))
    (hi : i ≤ M) (hl : l ≤ i) (hm : m ≤ M) (hs : s ≤ m) :
    Rule d (x.nX + n) (max x.iX i) (max (min x.iX i) l) (x.nY + u) (max x.iY m)
        (max (min x.iY m) s) (x.acy + p) (x.nb + q) (x.bc + z) ↔
      Rule d (x'.nX + n) (max x'.iX i) (max (min x'.iX i) l) (x'.nY + u) (max x'.iY m)
        (max (min x'.iY m) s) (x'.acy + p) (x'.nb + q) (x'.bc + z) := by
  rcases hx with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc]
    rw [(by omega : max k i = k), (by omega : max (k + 1) i = k + 1), (by omega : min k i = i),
      (by omega : min (k + 1) i = i), (by omega : max i l = i)]
    apply Rule.congr <;> intros <;> omega
  · simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc]
    rw [(by omega : max k m = k), (by omega : max (k + 1) m = k + 1), (by omega : min k m = m),
      (by omega : min (k + 1) m = m), (by omega : max m s = m)]
    apply Rule.congr <;> intros <;> omega
  · rfl
  · rfl

set_option maxHeartbeats 1000000 in
/-- The same for two large heaps. -/
theorem shift_two {M n i l u m s p q z : ℕ} {x x' y y' : Letter} (hd : d ≤ 1)
    (hx : (∃ k, M + 3 ≤ k ∧ x = .X k ∧ x' = .X (k + 1)) ∨
      (∃ k, M + 3 ≤ k ∧ x = .Y k ∧ x' = .Y (k + 1)) ∨ (x = .b ∧ x' = .b) ∨ (x = .c ∧ x' = .c))
    (hy : (∃ k, M + 3 ≤ k ∧ y = .X k ∧ y' = .X (k + 1)) ∨
      (∃ k, M + 3 ≤ k ∧ y = .Y k ∧ y' = .Y (k + 1)) ∨ (y = .b ∧ y' = .b) ∨ (y = .c ∧ y' = .c))
    (hi : i ≤ M) (hl : l ≤ i) (hm : m ≤ M) (hs : s ≤ m) :
    Rule d (x.nX + (y.nX + n)) (max x.iX (max y.iX i))
        (max (min x.iX (max y.iX i)) (max (min y.iX i) l)) (x.nY + (y.nY + u))
        (max x.iY (max y.iY m)) (max (min x.iY (max y.iY m)) (max (min y.iY m) s))
        (x.acy + (y.acy + p)) (x.nb + (y.nb + q)) (x.bc + (y.bc + z)) ↔
      Rule d (x'.nX + (y'.nX + n)) (max x'.iX (max y'.iX i))
        (max (min x'.iX (max y'.iX i)) (max (min y'.iX i) l)) (x'.nY + (y'.nY + u))
        (max x'.iY (max y'.iY m)) (max (min x'.iY (max y'.iY m)) (max (min y'.iY m) s))
        (x'.acy + (y'.acy + p)) (x'.nb + (y'.nb + q)) (x'.bc + (y'.bc + z)) := by
  have bc : ∀ {w w' : Letter}, (w = .b ∧ w' = .b) ∨ (w = .c ∧ w' = .c) → w' = w ∧ w.nX = 0 ∧
      w.iX = 0 ∧ w.nY = 0 ∧ w.iY = 0 := by
    rintro w w' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [Letter.nX, Letter.nY, Letter.iX, Letter.iY]
  rcases hx with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | hx <;>
    rcases hy with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | hy
  · -- two `X`
    simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc]
    rw [(by omega : max j i = j), (by omega : max (j + 1) i = j + 1), (by omega : min j i = i),
      (by omega : min (j + 1) i = i), (by omega : max i l = i),
      (by omega : max (min k j) i = min k j),
      (by omega : max (min (k + 1) (j + 1)) i = min (k + 1) (j + 1))]
    apply Rule.congr <;> intros <;> omega
  · -- `X`, `Y`
    simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc,
      Nat.zero_max, Nat.zero_min]
    rw [(by omega : max k i = k), (by omega : max (k + 1) i = k + 1), (by omega : min k i = i),
      (by omega : min (k + 1) i = i), (by omega : max i l = i), (by omega : max j m = j),
      (by omega : max (j + 1) m = j + 1), (by omega : min j m = m),
      (by omega : min (j + 1) m = m), (by omega : max m s = m)]
    apply Rule.congr <;> intros <;> omega
  · obtain ⟨rfl, h1, h2, h3, h4⟩ := bc hy
    rw [h1, h2, h3, h4]
    simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc,
      Nat.zero_max, Nat.zero_min]
    rw [(by omega : max k i = k), (by omega : max (k + 1) i = k + 1), (by omega : min k i = i),
      (by omega : min (k + 1) i = i), (by omega : max i l = i)]
    apply Rule.congr <;> intros <;> omega
  · -- `Y`, `X`
    simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc,
      Nat.zero_max, Nat.zero_min]
    rw [(by omega : max j i = j), (by omega : max (j + 1) i = j + 1), (by omega : min j i = i),
      (by omega : min (j + 1) i = i), (by omega : max i l = i), (by omega : max k m = k),
      (by omega : max (k + 1) m = k + 1), (by omega : min k m = m),
      (by omega : min (k + 1) m = m), (by omega : max m s = m)]
    apply Rule.congr <;> intros <;> omega
  · -- two `Y`
    simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc]
    rw [(by omega : max j m = j), (by omega : max (j + 1) m = j + 1), (by omega : min j m = m),
      (by omega : min (j + 1) m = m), (by omega : max m s = m),
      (by omega : max (min k j) m = min k j),
      (by omega : max (min (k + 1) (j + 1)) m = min (k + 1) (j + 1))]
    apply Rule.congr <;> intros <;> omega
  · obtain ⟨rfl, h1, h2, h3, h4⟩ := bc hy
    rw [h1, h2, h3, h4]
    simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc,
      Nat.zero_max, Nat.zero_min]
    rw [(by omega : max k m = k), (by omega : max (k + 1) m = k + 1), (by omega : min k m = m),
      (by omega : min (k + 1) m = m), (by omega : max m s = m)]
    apply Rule.congr <;> intros <;> omega
  · obtain ⟨rfl, h1, h2, h3, h4⟩ := bc hx
    rw [h1, h2, h3, h4]
    simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc,
      Nat.zero_max, Nat.zero_min]
    rw [(by omega : max j i = j), (by omega : max (j + 1) i = j + 1), (by omega : min j i = i),
      (by omega : min (j + 1) i = i), (by omega : max i l = i)]
    apply Rule.congr <;> intros <;> omega
  · obtain ⟨rfl, h1, h2, h3, h4⟩ := bc hx
    rw [h1, h2, h3, h4]
    simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc,
      Nat.zero_max, Nat.zero_min]
    rw [(by omega : max j m = j), (by omega : max (j + 1) m = j + 1), (by omega : min j m = m),
      (by omega : min (j + 1) m = m), (by omega : max m s = m)]
    apply Rule.congr <;> intros <;> omega
  · obtain ⟨rfl, -⟩ := bc hx
    obtain ⟨rfl, -⟩ := bc hy
    rfl

variable (H : ∀ G, IsP c G ↔ LosingWord d (word r G)) (hr : 3 ≤ r)
include H hr

/-- When all other heaps are at most `M`, one heap `a ≥ (2r+1)(M+3)` may be changed by
`2r+1`. -/
theorem one_heap_bounded (hd : d ≤ 1) (M a : ℕ) (T : Position) (hT : ∀ x ∈ T, (x : ℕ) ≤ M)
    (ha : (2 * r + 1) * (M + 3) ≤ a) :
    IsP c (heap a + T) ↔ IsP c (heap (a + (2 * r + 1)) + T) := by
  have p := size_ge (r := r) (M + 3)
  obtain ⟨b1, b2⟩ := index_le (r := r) hT
  have I := word_inv (r := r) T
  rw [H, H, word_add, word_add, word_heap (by omega), word_heap (by omega),
    Multiset.singleton_add, Multiset.singleton_add]
  simp only [LosingWord, total_cons, Multiset.map_cons, largest_cons, second_cons]
  exact shift_one hd (letter_shift hr (by omega) ha) b1 I.xl b2 I.yl

/-- When all other heaps are at most `M`, two heaps `a, b ≥ (2r+1)(M+3)` may both be changed
by `2r+1`. -/
theorem two_heaps_bounded (hd : d ≤ 1) (M a b : ℕ) (T : Position)
    (hT : ∀ x ∈ T, (x : ℕ) ≤ M) (ha : (2 * r + 1) * (M + 3) ≤ a)
    (hb : (2 * r + 1) * (M + 3) ≤ b) :
    IsP c (heap a + heap b + T) ↔
      IsP c (heap (a + (2 * r + 1)) + heap (b + (2 * r + 1)) + T) := by
  have p := size_ge (r := r) (M + 3)
  obtain ⟨b1, b2⟩ := index_le (r := r) hT
  have I := word_inv (r := r) T
  rw [H, H]
  simp only [word_add, add_assoc]
  rw [word_heap (by omega), word_heap (by omega), word_heap (by omega), word_heap (by omega)]
  simp only [Multiset.singleton_add, LosingWord, total_cons, Multiset.map_cons, largest_cons,
    second_cons]
  exact shift_two hd (letter_shift hr (by omega) ha) (letter_shift hr (by omega) hb) b1 I.xl b2
    I.yl

end Misere
