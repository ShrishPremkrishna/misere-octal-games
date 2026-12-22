import Misere.Moves

/-!
# The outcome rule from the move lemma
-/

namespace Misere

variable {c : Code} {r d : ℕ}

theorem word_cons (h : ℕ+) (R : Position) : word r (h ::ₘ R) = letter r h ::ₘ word r R := by
  simp [word]

theorem word_add (O R : Position) : word r (O + R) = word r O + word r R := by
  simp [word]

theorem letter_valid (h : ℕ+) : (letter r h).Valid := by
  have h0 := h.pos
  have h1 := Nat.div_add_mod (h : ℕ) (2 * r + 1)
  unfold letter
  simp only
  split_ifs <;> simp only [Letter.Valid]
  · refine Nat.one_le_iff_ne_zero.mpr fun hk => ?_
    rw [hk] at h1; omega
  · exact Nat.one_le_iff_ne_zero.mpr fun hk => by simp_all

theorem word_inv (G : Position) : Inv (word r G) := by
  apply inv_of_valid
  intro x hx
  simp only [word, Multiset.mem_map] at hx
  obtain ⟨h, _, rfl⟩ := hx
  exact letter_valid h

/-- Unfold all statistics of words. -/
macro "stats" "at" h:Lean.Parser.Tactic.locationHyp : tactic =>
  `(tactic| simp only [total_cons, Multiset.map_cons, largest_cons, second_cons, Letter.nX,
    Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc] at $h)

/-! ### No move joins two losing positions -/

set_option maxHeartbeats 4000000 in
/-- An allowed move out of a losing word gives a word that is not losing. -/
theorem allowed_no_losing (hd : d ≤ 1) {x y z : Letter} {w : Multiset Letter}
    (ha : Allowed d x y z) (hx : x.Valid) (hy : y.Valid) (hz : z.Valid) (hw : Inv w)
    (h1 : LosingWord d (x ::ₘ w)) (h2 : LosingWord d (y ::ₘ z ::ₘ w)) : False := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := hw
  simp only [LosingWord, total_cons, Multiset.map_cons, largest_cons, second_cons] at h1 h2
  generalize total Letter.nX w = n at *
  generalize largest (w.map Letter.iX) = i at *
  generalize second (w.map Letter.iX) = l at *
  generalize total Letter.nY w = u at *
  generalize largest (w.map Letter.iY) = m at *
  generalize second (w.map Letter.iY) = s at *
  generalize total Letter.acy w = p at *
  generalize total Letter.nb w = q at *
  generalize total Letter.bc w = t at *
  cases x <;> cases y <;> cases z <;> simp only [Allowed] at ha <;>
    simp only [Letter.Valid] at hx hy hz <;>
    simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb,
      Letter.bc] at h1 h2 <;>
    unfold Rule at h1 <;>
    rcases h1 with ⟨a1, ⟨a2, a3, a4⟩ | ⟨a2, a3, a4⟩⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
      ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ <;>
    unfold Rule at h2 <;> omega

theorem a_no_losing {w : Multiset Letter} (hw : Inv w)
    (h1 : LosingWord d (Letter.a ::ₘ w)) (h2 : LosingWord d w) : False := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := hw
  simp only [LosingWord, total_cons, Multiset.map_cons, largest_cons, second_cons, Letter.nX,
    Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb, Letter.bc] at h1 h2
  unfold Rule at h1 h2
  omega

theorem no_losing_move (M : MoveLemma c r d) (hd : d ≤ 1) {G G' : Position}
    (m : Move c G G') (h1 : LosingWord d (word r G)) : ¬ LosingWord d (word r G') := by
  intro h2
  obtain ⟨h, R, O, rfl, hm, rfl⟩ := m
  rw [word_cons] at h1
  rcases M.shape h O hm with ⟨ha, rfl⟩ | ⟨s, t, rfl, ha⟩
  · rw [ha] at h1
    rw [zero_add] at h2
    exact a_no_losing (word_inv R) h1 h2
  · have e : word r ({s, t} + R) = letter r s ::ₘ letter r t ::ₘ word r R := by
      simp [word]
    rw [e] at h2
    exact allowed_no_losing hd ha (letter_valid _) (letter_valid _) (letter_valid _)
      (word_inv R) h1 h2

/-! ### Finding heaps -/

theorem exists_largest {f : Letter → ℕ} (G : Position)
    (h : 1 ≤ largest ((word r G).map f)) :
    ∃ x R, G = x ::ₘ R ∧ f (letter r x) = largest ((word r G).map f) := by
  have key : ∀ s : Multiset ℕ, 1 ≤ largest s → largest s ∈ s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp [largest]
    | cons a s ih =>
      intro hs
      rw [largest_cons] at hs ⊢
      rcases le_total (largest s) a with h | h
      · rw [max_eq_left h]; exact Multiset.mem_cons_self _ _
      · rw [max_eq_right h] at hs ⊢; exact Multiset.mem_cons_of_mem (ih hs)
  have := key _ h
  simp only [word, Multiset.mem_map, Multiset.map_map] at this
  obtain ⟨x, hx, e⟩ := this
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hx
  exact ⟨x, R, hR, by simpa [word, Multiset.map_map] using e⟩

theorem exists_X (G : Position) (h : 1 ≤ total Letter.nX (word r G)) :
    ∃ x R, G = x ::ₘ R ∧
      letter r x = Letter.X (largest ((word r G).map Letter.iX)) := by
  have h1 := (word_inv (r := r) G).x1' h
  obtain ⟨x, R, hG, e⟩ := exists_largest G h1
  refine ⟨x, R, hG, ?_⟩
  rw [← e]; rw [← e] at h1
  cases hx : letter r x <;> simp_all [Letter.iX]

theorem exists_Y (G : Position) (h : 1 ≤ total Letter.nY (word r G)) :
    ∃ x R, G = x ::ₘ R ∧
      letter r x = Letter.Y (largest ((word r G).map Letter.iY)) := by
  have h1 := (word_inv (r := r) G).y1' h
  obtain ⟨x, R, hG, e⟩ := exists_largest G h1
  refine ⟨x, R, hG, ?_⟩
  rw [← e]; rw [← e] at h1
  cases hx : letter r x <;> simp_all [Letter.iY]

theorem exists_b (G : Position) (h : 1 ≤ total Letter.nb (word r G)) :
    ∃ x R, G = x ::ₘ R ∧ letter r x = Letter.b := by
  induction G using Multiset.induction_on with
  | empty => simp [word] at h
  | cons x G ih =>
    by_cases hx : letter r x = Letter.b
    · exact ⟨x, G, rfl, hx⟩
    · obtain ⟨y, R, rfl, hy⟩ := ih (by
        rw [word_cons, total_cons] at h
        cases e : letter r x <;> simp_all [Letter.nb])
      exact ⟨y, x ::ₘ R, Multiset.cons_swap _ _ _, hy⟩

theorem exists_c (G : Position)
    (h : total Letter.nb (word r G) < total Letter.bc (word r G)) :
    ∃ x R, G = x ::ₘ R ∧ letter r x = Letter.c := by
  induction G using Multiset.induction_on with
  | empty => simp [word] at h
  | cons x G ih =>
    by_cases hx : letter r x = Letter.c
    · exact ⟨x, G, rfl, hx⟩
    · obtain ⟨y, R, rfl, hy⟩ := ih (by
        rw [word_cons, total_cons, total_cons] at h
        cases e : letter r x <;> simp_all [Letter.nb, Letter.bc])
      exact ⟨y, x ::ₘ R, Multiset.cons_swap _ _ _, hy⟩

theorem exists_a (G : Position)
    (h : total Letter.bc (word r G) + total Letter.nY (word r G) <
      total Letter.acy (word r G) + total Letter.nb (word r G)) :
    ∃ x R, G = x ::ₘ R ∧ letter r x = Letter.a := by
  induction G using Multiset.induction_on with
  | empty => simp [word] at h
  | cons x G ih =>
    by_cases hx : letter r x = Letter.a
    · exact ⟨x, G, rfl, hx⟩
    · obtain ⟨y, R, rfl, hy⟩ := ih (by
        simp only [word_cons, total_cons] at h
        cases e : letter r x <;>
          simp_all [Letter.nb, Letter.bc, Letter.nY, Letter.acy] <;> omega)
      exact ⟨y, x ::ₘ R, Multiset.cons_swap _ _ _, hy⟩

end Misere
