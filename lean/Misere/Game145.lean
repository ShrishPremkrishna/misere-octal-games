import Misere.Moves

/-!
# The move lemma for `0.145`

A heap of `n` counters has letter data `n / 9` and `n % 9`. A move takes `2` or `3`
counters and leaves two heaps, or removes a whole heap of size 1 or 3.
-/

namespace Misere.G145

/-- What the letter of a heap says about its size. -/
def Spec : Letter → ℕ → Prop
  | .e, n => n = 2
  | .a, n => n ≠ 2 ∧ n % 9 ≠ 0 ∧ n % 9 ≤ 4 ∧ (n / 9 = 0 ∨ (n / 9 = 1 ∧ n % 9 < 3))
  | .b, n => 4 < n % 9
  | .c, n => n % 9 ≠ 0 ∧ n % 9 < 4 ∧ 1 ≤ n / 9 ∧ (n / 9 = 1 → 3 ≤ n % 9)
  | .X k, n => n % 9 = 0 ∧ n / 9 = k ∧ n ≠ 2
  | .Y k, n => n % 9 = 4 ∧ n / 9 = k ∧ 1 ≤ k

theorem spec_letter (n : ℕ) : Spec (letter 4 n) n := by
  unfold letter
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub]
  split_ifs <;> simp only [Spec, true_and] <;> omega

theorem letter_eq {x : Letter} {n : ℕ} (h : Spec x n) : letter 4 n = x := by
  unfold letter
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub]
  cases x <;> simp only [Spec] at h <;> split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem heapMove_inv {h : ℕ+} {O : Position} (m : HeapMove g145 h O) :
    (O = 0 ∧ ((h : ℕ) = 1 ∨ (h : ℕ) = 3)) ∨
      ∃ s t : ℕ+, O = {s, t} ∧ ((h : ℕ) = 2 + s + t ∨ (h : ℕ) = 3 + s + t) := by
  have digits : ∀ k : ℕ+, (k : ℕ) ≤ 3 ∨ Code.digit g145 k = 0 := by
    intro k
    rcases Nat.lt_or_ge 3 k with hk | hk
    · right
      unfold Code.digit g145
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none
        (by simp only [List.length_cons, List.length_nil]; omega)]
      rfl
    · exact .inl hk
  cases m with
  | whole _ hk =>
    refine .inl ⟨rfl, ?_⟩
    rcases digits h with h1 | h1
    · have := h.pos
      obtain ⟨n, hn⟩ := h
      simp only [PNat.mk_coe] at *
      interval_cases n <;> simp_all [Code.digit, g145]
    · simp [h1] at hk
  | shrink k s hk =>
    exfalso
    rcases digits k with h1 | h1
    · have := k.pos
      obtain ⟨n, hn⟩ := k
      simp only [PNat.mk_coe] at *
      interval_cases n <;> simp_all [Code.digit, g145] <;> exact absurd hk (by decide)
    · simp [h1] at hk
  | split k s t hk =>
    refine .inr ⟨s, t, rfl, ?_⟩
    simp only [PNat.add_coe]
    rcases digits k with h1 | h1
    · have := k.pos
      obtain ⟨n, hn⟩ := k
      simp only [PNat.mk_coe] at *
      interval_cases n <;> simp_all [Code.digit, g145] <;> exact absurd hk (by decide)
    · simp [h1] at hk

/-- The legal moves of `0.145` in words: remove a whole heap of size 1 or 3, or take 2 or 3
counters and split the rest into two nonempty heaps. -/
theorem heapMove_iff (h : ℕ+) (O : Position) : HeapMove g145 h O ↔
    (O = 0 ∧ ((h : ℕ) = 1 ∨ (h : ℕ) = 3)) ∨
      ∃ s t : ℕ+, O = {s, t} ∧ ((h : ℕ) = 2 + s + t ∨ (h : ℕ) = 3 + s + t) := by
  refine ⟨heapMove_inv, ?_⟩
  rintro (⟨rfl, hh⟩ | ⟨s, t, rfl, hh⟩)
  · apply HeapMove.whole
    obtain ⟨n, hn⟩ := h
    simp only [PNat.mk_coe] at hh
    rcases hh with rfl | rfl <;> simp [Code.digit, g145, Nat.testBit]
  · rcases hh with hh | hh
    · rw [show h = 2 + s + t from PNat.eq (by simpa using hh)]
      exact HeapMove.split 2 s t (by decide)
    · rw [show h = 3 + s + t from PNat.eq (by simpa using hh)]
      exact HeapMove.split 3 s t (by decide)

theorem shape_aux {h s t : ℕ} {x y z : Letter} (hx : Spec x h) (hy : Spec y s) (hz : Spec z t)
    (hs : 0 < s) (ht : 0 < t) (hm : h = 2 + s + t ∨ h = 3 + s + t) : Allowed 1 x y z := by
  cases x <;> cases y <;> cases z <;> simp only [Spec] at hx hy hz <;> simp only [Allowed] <;>
    omega

theorem shape (h : ℕ+) (O : Position) (m : HeapMove g145 h O) :
    (letter 4 h = Letter.a ∧ O = 0) ∨ ∃ s t : ℕ+, O = {s, t} ∧
      Allowed 1 (letter 4 h) (letter 4 s) (letter 4 t) := by
  rcases heapMove_inv m with ⟨rfl, hm⟩ | ⟨s, t, rfl, hm⟩
  · exact .inl ⟨letter_eq (by simp only [Spec]; omega), rfl⟩
  · exact .inr ⟨s, t, rfl, shape_aux (spec_letter _) (spec_letter _) (spec_letter _) s.pos t.pos hm⟩

/-- Taking `k` counters and leaving heaps `s` and `h - k - s` with letters `x` and `y`. -/
theorem reach (h : ℕ+) (k s : ℕ) (x y : Letter) (hk : k = 2 ∨ k = 3) (hs : 0 < s)
    (hh : k + s < h) (hx : Spec x s) (hy : Spec y (h - k - s)) :
    Reach g145 4 h (x.nX + y.nX) (max x.iX y.iX) (min x.iX y.iX) (x.nY + y.nY)
      (max x.iY y.iY) (min x.iY y.iY) ((x.acy + y.acy) % 2) ((x.nb + y.nb) % 2)
      (min (x.bc + y.bc) 1) := by
  obtain ⟨S, rfl⟩ : ∃ S : ℕ+, (S : ℕ) = s := ⟨⟨s, hs⟩, rfl⟩
  obtain ⟨K, rfl⟩ : ∃ K : ℕ+, (K : ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ+, (T : ℕ) = h - K - S := ⟨⟨h - K - S, by omega⟩, rfl⟩
  rw [← hT] at hy
  have key : (Code.digit g145 K).testBit 2 := by
    obtain ⟨n, hn⟩ := K
    simp only [PNat.mk_coe] at hk
    rcases hk with rfl | rfl <;> simp [Code.digit, g145, Nat.testBit]
  have e : h = K + S + T := PNat.eq (by simp only [PNat.add_coe]; omega)
  refine ⟨{S, T}, ?_, ?_⟩
  · rw [e]; exact HeapMove.split K S T key
  · have e' : word 4 {S, T} = {x, y} := by
      simp only [word, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        letter_eq hx, letter_eq hy]
    rw [e']
    exact stat_pair x y

theorem reach_whole (h : ℕ+) (hh : (h : ℕ) = 1 ∨ (h : ℕ) = 3) :
    Reach g145 4 h 0 0 0 0 0 0 0 0 0 := by
  refine ⟨0, ?_, by simpa [word] using stat_nil⟩
  obtain ⟨n, hn⟩ := h
  simp only [PNat.mk_coe] at hh
  apply HeapMove.whole
  rcases hh with rfl | rfl <;> decide +revert

set_option hygiene false in
/-- `takes k s x y`: use `reach` for the heap `h` with these data. -/
macro "takes" k:num s:num x:term:max y:term:max : tactic =>
  `(tactic| (
    have R := reach h $k $s $x $y (by omega) (by omega) (by omega)
      (by simp only [Spec] <;> first | decide | omega) (by simp only [Spec] <;> omega)
    simpa [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc] using R))

/-- The move lemma for `0.145`. -/
theorem moveLemma : MoveLemma g145 4 1 where
  shape := shape
  a_e h hh := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    rcases (by omega : (h : ℕ) = 1 ∨ (h : ℕ) = 3 ∨ (h : ℕ) = 4 ∨ (h : ℕ) = 10 ∨ (h : ℕ) = 11) with q | q | q | q | q
    · exact reach_whole h (.inl q)
    · exact reach_whole h (.inr q)
    · takes 2 1 .a .a
    · takes 3 4 .a .a
    · takes 3 4 .a .a
  b_flip h hh := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    by_cases hz : (h : ℕ) = 5 ∨ (h : ℕ) = 6 ∨ (h : ℕ) = 7 ∨ (h : ℕ) = 8 ∨ (h : ℕ) = 14 ∨ (h : ℕ) = 15
    · refine ⟨0, fun p hp => ?_⟩
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;>
        rcases hz with q | q | q | q | q | q
      · takes 3 1 .a .a
      · takes 2 1 .a .a
      · takes 3 1 .a .a
      · takes 3 1 .a .a
      · takes 3 1 .a .a
      · takes 3 1 .a .a
      · takes 2 2 .e .a
      · takes 3 2 .e .a
      · takes 2 2 .e .a
      · takes 2 2 .e .a
      · takes 2 2 .e .a
      · takes 2 2 .e .a
    refine ⟨1, fun p hp => ?_⟩
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · takes 3 6 .b .b
    · by_cases j : (h : ℕ) % 9 = 8
      · takes 3 2 .e .c
      · takes 2 2 .e .c
  c_b h hh p hp := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · takes 2 2 .e .b
    · takes 3 1 .a .b
  c_bb h hh := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    by_cases j : (h : ℕ) % 9 = 2
    · -- split off two `X` with indices as equal as possible
      right; left
      obtain ⟨k, hk⟩ : ∃ k, (h : ℕ) = 9 * k + 2 := ⟨(h : ℕ) / 9, by omega⟩
      refine ⟨k - k / 2, k / 2, by omega, by omega, by omega, ?_⟩
      have R := reach h 2 (9 * (k / 2)) (.X (k / 2)) (.X (k - k / 2)) (by omega) (by omega)
        (by omega) (by simp only [Spec]; omega) (by simp only [Spec]; omega)
      have e1 : max (k / 2) (k - k / 2) = k - k / 2 := by omega
      have e2 : min (k / 2) (k - k / 2) = k / 2 := by omega
      simpa [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc, e1, e2]
        using R
    · left
      by_cases j' : (h : ℕ) % 9 = 1
      · takes 3 4 .a .c
      · takes 2 5 .b .b
  X_b h i hh p hp := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · takes 2 2 .e .b
    · takes 2 1 .a .b
  X_bb h i hh hi := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    takes 3 3 .a .c
  X1_drop h hh p hp := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · takes 2 3 .a .a
    · takes 3 2 .e .a
  X_e h i hh hi := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    first
    | (rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
       · takes 2 3 .a .a
       · takes 3 4 .a .a)
  X_Y h i hh hi p hp := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · takes 2 3 .a (.Y (i - 1))
    · takes 3 2 .e (.Y (i - 1))
  X_bX h i j hh hj hi := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    have R := reach h 2 (9 * j) (.X j) .b (by omega) (by omega) (by omega)
      (by simp only [Spec]; omega) (by simp only [Spec]; omega)
    simpa [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc] using R
  Y_b h i hh p hp := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · takes 3 2 .e .b
    · takes 2 3 .a .b
  Y_bb h i hh := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    takes 2 5 .b .b
  Y_X h i hh p hp := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · takes 2 2 .e (.X i)
    · takes 3 1 .a (.X i)
  Y_cX h i hh hi := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    takes 2 9 (.X 1) .c
  Y_e h i hh hi := by
    have h0 : 0 < (h : ℕ) := h.pos
    have H := spec_letter (h : ℕ); rw [hh] at H; simp only [Spec] at H
    takes 2 10 .a .a

end Misere.G145
