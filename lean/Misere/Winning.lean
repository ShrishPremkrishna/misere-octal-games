import Misere.Outcome

/-!
# Every other position with a move has a move to a losing position
-/

namespace Misere

variable {c : Code} {r d : ℕ}

/-! Four sufficient conditions for the rule. -/

section rows
variable {n i l u m s p q z : ℕ}

theorem Rule.even (hn : n % 2 = 0) (hp : p % 2 = 0) (hq : q % 2 = 0)
    (h0 : n = 0 → 0 < z ∨ (2 ≤ u ∧ m ≤ s + d))
    (h2 : n = 2 → i ≤ l + d) (h2' : n = 2 → 0 < z ∨ m ≤ max l s + d) :
    Rule d n i l u m s p q z := by
  rcases (by omega : n = 0 ∨ n = 2 ∨ 3 ≤ n) with h | h | h
  · exact .inl ⟨h, .inl ⟨hp, hq, h0 h⟩⟩
  · exact .inr (.inr (.inr (.inl ⟨h, h2 h, hp, hq, h2' h⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h, hn, hp, hq⟩)))

theorem Rule.pureA (hn : n = 0) (hz : z = 0) (hu : u = 0) (hp : p % 2 = 1) :
    Rule d n i l u m s p q z := .inl ⟨hn, .inr ⟨hz, hu, hp⟩⟩

theorem Rule.domX (hn : n = 1) (hp : p % 2 = 1) (hz : z = 0) (h : m + d + 1 < i) :
    Rule d n i l u m s p q z := .inr (.inl ⟨hn, hp, hz, .inl h⟩)

theorem Rule.domY (hn : n = 1) (hp : p % 2 = 1) (hz : z = 0) (h : max i s + d < m) :
    Rule d n i l u m s p q z := .inr (.inl ⟨hn, hp, hz, .inr h⟩)

theorem Rule.far (hn : n = 2) (hp : p % 2 = 1) (hq : q % 2 = 1) (h : l + d < i) :
    Rule d n i l u m s p q z := .inr (.inr (.inl ⟨hn, h, hp, hq⟩))

end rows

/-- Prove an instance of `Rule` by one of the sufficient conditions. -/
macro "rows" : tactic =>
  `(tactic| first
    | exact Rule.even (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    | exact Rule.pureA (by omega) (by omega) (by omega) (by omega)
    | exact Rule.domX (by omega) (by omega) (by omega) (by omega)
    | exact Rule.domY (by omega) (by omega) (by omega) (by omega)
    | exact Rule.far (by omega) (by omega) (by omega) (by omega))

set_option maxHeartbeats 2000000

attribute [local irreducible] total largest second word

/-- A move in the heap `h` with known statistics leads to a losing position. -/
theorem win {G : Position} {h : ℕ+} {R : Position} {n i l u m s p q z : ℕ}
    (hG : G = h ::ₘ R) (hr : Reach c r h n i l u m s p q z)
    (hL : Rule d (n + total Letter.nX (word r R)) (max i (largest ((word r R).map Letter.iX)))
        (max (max l (second ((word r R).map Letter.iX)))
          (min i (largest ((word r R).map Letter.iX))))
        (u + total Letter.nY (word r R)) (max m (largest ((word r R).map Letter.iY)))
        (max (max s (second ((word r R).map Letter.iY)))
          (min m (largest ((word r R).map Letter.iY))))
        (p + total Letter.acy (word r R)) (q + total Letter.nb (word r R))
        (z + total Letter.bc (word r R))) :
    ∃ G', Move c G G' ∧ LosingWord d (word r G') := by
  obtain ⟨O, hO, hs⟩ := hr
  refine ⟨O + R, ⟨h, R, O, hG, hO, rfl⟩, ?_⟩
  rw [word_add, losingWord_add hs]
  exact hL

/-- `Xᵢ` can be dropped with either effect on `p` and no effect on `q`, leaving at most a
`Y` of index `i - 1`. -/
theorem MoveLemma.X_drop (M : MoveLemma c r d) (h : ℕ+) (i : ℕ) (hi : letter r h = Letter.X i) :
    ∃ u ≤ 1, (u = 0 → i = 1) ∧ (u = 1 → 2 ≤ i) ∧
      ∀ p < 2, Reach c r h 0 0 0 u (i - 1) 0 p 0 0 := by
  have hv : 1 ≤ i := by have := letter_valid (r := r) h; rwa [hi] at this
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · obtain rfl : i = 1 := by omega
    exact ⟨0, by omega, by omega, by omega, M.X1_drop h hi⟩
  · exact ⟨1, by omega, by omega, by omega, M.X_Y h i hi h2⟩

/-- The statistics of `G` and of `R`, when `G` is `R` with one more heap of known letter. -/
structure Split (r : ℕ) (x : Letter) (G R : Position) : Prop where
  n : total Letter.nX (word r G) = x.nX + total Letter.nX (word r R)
  i : largest ((word r G).map Letter.iX) = max x.iX (largest ((word r R).map Letter.iX))
  l : second ((word r G).map Letter.iX) =
    max (min x.iX (largest ((word r R).map Letter.iX))) (second ((word r R).map Letter.iX))
  u : total Letter.nY (word r G) = x.nY + total Letter.nY (word r R)
  m : largest ((word r G).map Letter.iY) = max x.iY (largest ((word r R).map Letter.iY))
  s : second ((word r G).map Letter.iY) =
    max (min x.iY (largest ((word r R).map Letter.iY))) (second ((word r R).map Letter.iY))
  p : total Letter.acy (word r G) = x.acy + total Letter.acy (word r R)
  q : total Letter.nb (word r G) = x.nb + total Letter.nb (word r R)
  z : total Letter.bc (word r G) = x.bc + total Letter.bc (word r R)
  inv : Inv (word r R)

theorem split_of {G R : Position} {h : ℕ+} {x : Letter} (hG : G = h ::ₘ R)
    (hx : letter r h = x) : Split r x G R := by
  subst hG
  constructor
  case inv => exact word_inv R
  all_goals simp only [word_cons, total_cons, Multiset.map_cons, largest_cons, second_cons, hx]

/-- Close a goal `∃ G', Move c G G' ∧ LosingWord d (word r G')` by a move with known
statistics in a heap found before. -/
macro "winby" hG:term "," hr:term "," S:term : tactic =>
  `(tactic| (
    refine win $hG $hr ?_
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,
      w12⟩⟩ := $S
    simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb,
      Letter.bc] at s1 s2 s3 s4 s5 s6 s7 s8 s9
    rows))

/-- As `winby`, using also the splitting of the rest. -/
macro "winby₂" hG:term "," hr:term "," S:term "," T:term : tactic =>
  `(tactic| (
    refine win $hG $hr ?_
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,
      w12⟩⟩ := $S
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
      v12⟩⟩ := $T
    simp only [Letter.nX, Letter.nY, Letter.iX, Letter.iY, Letter.acy, Letter.nb,
      Letter.bc] at s1 s2 s3 s4 s5 s6 s7 s8 s9 t1 t2 t3 t4 t5 t6 t7 t8 t9
    rows))

local notation "nX'" => total Letter.nX
local notation "nY'" => total Letter.nY
local notation "acy'" => total Letter.acy
local notation "nb'" => total Letter.nb
local notation "bc'" => total Letter.bc
local notation "X₁" => fun w : Multiset Letter => largest (w.map Letter.iX)
local notation "X₂" => fun w : Multiset Letter => second (w.map Letter.iX)
local notation "Y₁" => fun w : Multiset Letter => largest (w.map Letter.iY)
local notation "Y₂" => fun w : Multiset Letter => second (w.map Letter.iY)

theorem mod_lt2 (n : ℕ) : n % 2 < 2 := Nat.mod_lt _ (by norm_num)

/-- An odd number of `X`'s, at least five. -/
theorem win_five (M : MoveLemma c r d) (G : Position) (h5 : 5 ≤ nX' (word r G))
    (ho : nX' (word r G) % 2 = 1) : ∃ G', Move c G G' ∧ LosingWord d (word r G') := by
  obtain ⟨h, R, hG, hx⟩ := exists_X (r := r) G (by omega)
  have S := split_of hG hx
  by_cases hq : nb' (word r G) % 2 = 1
  · winby hG, M.X_b h _ hx _ (mod_lt2 (acy' (word r G))), S
  · obtain ⟨u, hu, _, _, hr⟩ := M.X_drop h _ hx
    winby hG, hr _ (mod_lt2 (acy' (word r G))), S

/-- Three `X`'s. -/
theorem win_three (M : MoveLemma c r d) (G : Position) (h3 : nX' (word r G) = 3) :
    ∃ G', Move c G G' ∧ LosingWord d (word r G') := by
  obtain ⟨h₁, R₁, hG₁, hx₁⟩ := exists_X (r := r) G (by omega)
  have S₁ := split_of hG₁ hx₁
  have n₁ : nX' (word r R₁) = 2 := by have := S₁.n; simp only [Letter.nX] at this; omega
  obtain ⟨h₂, R₂, hG₂, hx₂⟩ := exists_X (r := r) R₁ (by omega)
  have S₂ := split_of hG₂ hx₂
  have n₂ : nX' (word r R₂) = 1 := by have := S₂.n; simp only [Letter.nX] at this; omega
  obtain ⟨h₃, R₃, hG₃, hx₃⟩ := exists_X (r := r) R₂ (by omega)
  have S₃ := split_of hG₃ hx₃
  -- the same position seen from the middle and from the smallest `X`
  have hM : G = h₂ ::ₘ h₁ ::ₘ R₂ := by rw [hG₁, hG₂, Multiset.cons_swap]
  have hS : G = h₃ ::ₘ h₁ ::ₘ h₂ ::ₘ R₃ := by
    rw [hG₁, hG₂, hG₃, Multiset.cons_swap h₂, Multiset.cons_swap h₁]
  have TM := split_of hM hx₂
  have TM' := split_of (rfl : h₁ ::ₘ R₂ = _) hx₁
  have TS := split_of hS hx₃
  have TS' := split_of (rfl : h₁ ::ₘ h₂ ::ₘ R₃ = _) hx₁
  have TS'' := split_of (rfl : h₂ ::ₘ R₃ = _) hx₂
  have o₁ := S₁.i
  have o₂ := S₂.i
  have hR₃ : nX' (word r R₃) = 0 := by have := S₃.n; simp only [Letter.nX] at this; omega
  have hi₃ := S₃.inv.x0 hR₃
  have hl₃ := S₃.inv.x1 (by omega)
  have a1 := TS''.i
  have a2 := TS''.l
  have a3 := TS''.n
  have a4 := S₃.i
  simp only [Letter.iX, Letter.nX, hi₃, hR₃, hl₃] at o₁ o₂ a1 a2 a3 a4
  by_cases hq : nb' (word r G) % 2 = 1
  · by_cases hf : largest ((word r R₂).map Letter.iX) + d < largest ((word r G).map Letter.iX)
    · obtain ⟨u, hu, _, _, hr⟩ := M.X_drop h₂ _ hx₂
      winby₂ hM, hr _ (mod_lt2 (acy' (word r G) + 1)), TM, TM'
    · winby₂ hS, M.X_b h₃ _ hx₃ _ (mod_lt2 (acy' (word r G))), TS, TS'
  · by_cases hf : largest ((word r R₂).map Letter.iX) + d < largest ((word r G).map Letter.iX)
    · winby₂ hM, M.X_b h₂ _ hx₂ _ (mod_lt2 (acy' (word r G) + 1)), TM, TM'
    · by_cases hu : 1 ≤ nY' (word r G)
      · obtain ⟨h, R, hG, hy⟩ := exists_Y (r := r) G hu
        have S := split_of hG hy
        winby hG, M.Y_X h _ hy _ (mod_lt2 (acy' (word r G) + 1)), S
      · obtain ⟨u, hu, _, _, hr⟩ := M.X_drop h₃ _ hx₃
        winby₂ hS, hr _ (mod_lt2 (acy' (word r G))), TS, TS'

/-- An even number of `X`'s without a far pair, and `q = 1`. -/
theorem win_even_q (M : MoveLemma c r d) (G : Position) (hn : nX' (word r G) % 2 = 0)
    (hf : nX' (word r G) = 2 → X₁ (word r G) ≤ X₂ (word r G) + d)
    (hq : nb' (word r G) % 2 = 1) : ∃ G', Move c G G' ∧ LosingWord d (word r G') := by
  beta_reduce at hf
  by_cases hu : 1 ≤ nY' (word r G)
  · obtain ⟨h, R, hG, hy⟩ := exists_Y (r := r) G hu
    have S := split_of hG hy
    winby hG, M.Y_b h _ hy _ (mod_lt2 (acy' (word r G) + 1)), S
  · obtain ⟨h, R, hG, hb⟩ := exists_b (r := r) G (by omega)
    have S := split_of hG hb
    obtain ⟨z, hz⟩ := M.b_flip h hb
    by_cases h0 : nX' (word r G) = 0 ∧ z + bc' (word r R) = 0
    · winby hG, hz _ (mod_lt2 (acy' (word r G) + 1)), S
    · winby hG, hz _ (mod_lt2 (acy' (word r G))), S

/-- An even number of `X`'s without a far pair, `q = 0` and `p = 1`. -/
theorem win_even_p (M : MoveLemma c r d) (G : Position) (hn : nX' (word r G) % 2 = 0)
    (hf : nX' (word r G) = 2 → X₁ (word r G) ≤ X₂ (word r G) + d)
    (hq : nb' (word r G) % 2 = 0) (hp : acy' (word r G) % 2 = 1)
    (hL : ¬ LosingWord d (word r G)) : ∃ G', Move c G G' ∧ LosingWord d (word r G') := by
  beta_reduce at hf
  unfold LosingWord Rule at hL
  by_cases hu : 1 ≤ nY' (word r G)
  · obtain ⟨h, R, hG, hy⟩ := exists_Y (r := r) G hu
    have S := split_of hG hy
    winby hG, M.Y_bb h _ hy, S
  · by_cases ha : bc' (word r G) + nY' (word r G) < acy' (word r G) + nb' (word r G)
    · obtain ⟨h, R, hG, ha⟩ := exists_a G ha
      have S := split_of hG ha
      winby hG, M.a_e h ha, S
    · obtain ⟨h, R, hG, hc⟩ := exists_c (r := r) G (by omega)
      have S := split_of hG hc
      rcases M.c_bb h hc with hr | ⟨i, l, h1, h2, h3, hr⟩ | ⟨m, s, h1, h2, h3, hr⟩
      · winby hG, hr, S
      · winby hG, hr, S
      · winby hG, hr, S

/-- An even number of `X`'s without a far pair, `p = q = 0`. Here some letter is not `e`. -/
theorem win_even_zero (M : MoveLemma c r d) (hd : d ≤ 1) (G : Position)
    (hn : nX' (word r G) % 2 = 0)
    (hf : nX' (word r G) = 2 → X₁ (word r G) ≤ X₂ (word r G) + d)
    (hq : nb' (word r G) % 2 = 0) (hp : acy' (word r G) % 2 = 0)
    (hne : 1 ≤ nX' (word r G) + acy' (word r G) + nb' (word r G))
    (hL : ¬ LosingWord d (word r G)) : ∃ G', Move c G G' ∧ LosingWord d (word r G') := by
  beta_reduce at hf
  unfold LosingWord Rule at hL
  have I := word_inv (r := r) G
  have i1 := I.b
  have i2 := I.c
  by_cases h2 : 1 ≤ nX' (word r G)
  · obtain ⟨h, R, hG, hx⟩ := exists_X (r := r) G h2
    have S := split_of hG hx
    obtain ⟨u, hu, _, _, hr⟩ := M.X_drop h _ hx
    winby hG, hr 1 (by norm_num), S
  · by_cases hu : 1 ≤ nY' (word r G)
    · obtain ⟨h, R, hG, hy⟩ := exists_Y (r := r) G hu
      have S := split_of hG hy
      by_cases hu2 : 2 ≤ nY' (word r G)
      · have n₁ : 1 ≤ nY' (word r R) := by
          have := S.u; simp only [Letter.nY] at this; omega
        obtain ⟨h', R', hG', hy'⟩ := exists_Y (r := r) R n₁
        have hT : G = h' ::ₘ h ::ₘ R' := by rw [hG, hG', Multiset.cons_swap]
        have T := split_of hT hy'
        have T' := split_of (rfl : h ::ₘ R' = _) hy
        have S' := split_of hG' hy'
        refine win hT (M.Y_X h' _ hy' 0 (by norm_num)) ?_
        have b1 := S.m
        have b2 := S.s
        have b3 := S'.m
        have t1 := T.n
        have t2 := T.p
        have t3 := T.z
        have t4 := T'.m
        have t5 := T'.s
        have t6 := second_le ((word r R').map Letter.iY)
        have hm : second ((word r G).map Letter.iY) + d < largest ((word r G).map Letter.iY) := by
          clear b1 b2 b3 t1 t2 t3 t4 t5 t6; omega
        have hz : bc' (word r G) = 0 := by
          clear b1 b2 b3 t1 t2 t3 t4 t5 t6; omega
        simp only [Letter.iY, Letter.nX, Letter.acy, Letter.bc] at b1 b2 b3 t1 t2 t3 t4 t5
        have e0 : nX' (word r (h ::ₘ R')) = 0 := by clear hL; omega
        have e1 := T.inv.x0 e0
        have e2 := T.inv.x1 (by clear hL; omega)
        rw [e0, e1, e2, t4, t5]
        clear hL hn hf I i1 i2 e1 e2 S T T' S' hu2 n₁ h2 hu
        exact Rule.domY (by omega) (by omega) (by omega) (by omega)
      · by_cases hm : largest ((word r G).map Letter.iY) ≤ d + 1
        · winby hG, M.Y_e h _ hy hm, S
        · winby hG, M.Y_X h _ hy _ (mod_lt2 0), S
    · obtain ⟨h, R, hG, ha⟩ := exists_a (r := r) G (by omega)
      have S := split_of hG ha
      winby hG, M.a_e h ha, S

/-- Two far `X`'s. -/
theorem win_far (M : MoveLemma c r d) (G : Position) (hn : nX' (word r G) = 2)
    (hf : X₂ (word r G) + d < X₁ (word r G))
    (hL : ¬ LosingWord d (word r G)) : ∃ G', Move c G G' ∧ LosingWord d (word r G') := by
  beta_reduce at hf
  unfold LosingWord Rule at hL
  have I := word_inv (r := r) G
  have i1 := I.b
  have i2 := I.c
  obtain ⟨h, R, hG, hx⟩ := exists_X (r := r) G (by omega)
  have S := split_of hG hx
  by_cases hq : nb' (word r G) % 2 = 1
  · winby hG, M.X_bX h _ (second ((word r G).map Letter.iX)) hx (I.x2 (by omega)) (by omega), S
  · by_cases hu : 1 ≤ nY' (word r G)
    · obtain ⟨h, R, hG, hy⟩ := exists_Y (r := r) G hu
      have S := split_of hG hy
      winby hG, M.Y_b h _ hy _ (mod_lt2 (acy' (word r G))), S
    · by_cases hc : nb' (word r G) < bc' (word r G)
      · obtain ⟨h, R, hG, hc⟩ := exists_c (r := r) G hc
        have S := split_of hG hc
        winby hG, M.c_b h hc _ (mod_lt2 (acy' (word r G))), S
      · by_cases hb : 1 ≤ nb' (word r G)
        · obtain ⟨h, R, hG, hb⟩ := exists_b (r := r) G hb
          have S := split_of hG hb
          obtain ⟨z, hz⟩ := M.b_flip h hb
          winby hG, hz _ (mod_lt2 (acy' (word r G) + 1)), S
        · have n₁ : 1 ≤ nX' (word r R) := by
            have := S.n; simp only [Letter.nX] at this; omega
          obtain ⟨h', R', hG', hx'⟩ := exists_X (r := r) R n₁
          have hT : G = h' ::ₘ h ::ₘ R' := by rw [hG, hG', Multiset.cons_swap]
          have T := split_of hT hx'
          have T' := split_of (rfl : h ::ₘ R' = _) hx
          have S' := split_of hG' hx'
          have b1 := S.i
          have b2 := S.l
          have b3 := S'.i
          have b4 := S.inv.x1 (by have := S.n; simp only [Letter.nX] at this; omega)
          simp only [Letter.iX] at b1 b2 b3
          obtain ⟨u, hu, _, _, hr⟩ := M.X_drop h' _ hx'
          winby₂ hT, hr _ (mod_lt2 (acy' (word r G) + 1)), T, T'

/-- One `X`. -/
theorem win_one (M : MoveLemma c r d) (hd : d ≤ 1) (G : Position) (hn : nX' (word r G) = 1)
    (hL : ¬ LosingWord d (word r G)) : ∃ G', Move c G G' ∧ LosingWord d (word r G') := by
  unfold LosingWord Rule at hL
  have I := word_inv (r := r) G
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12⟩ := I
  obtain ⟨h, R, hG, hx⟩ := exists_X (r := r) G (by omega)
  have S := split_of hG hx
  by_cases hq : nb' (word r G) % 2 = 1
  · winby hG, M.X_b h _ hx _ (mod_lt2 (acy' (word r G))), S
  obtain ⟨u, hu, hu0, hu1, hr⟩ := M.X_drop h _ hx
  by_cases hz : 1 ≤ bc' (word r G)
  · winby hG, hr _ (mod_lt2 (acy' (word r G))), S
  by_cases hp : acy' (word r G) % 2 = 0
  · by_cases hi : 2 ≤ largest ((word r G).map Letter.iX)
    · winby hG, M.X_bb h _ hx hi, S
    · by_cases hy : 1 ≤ nY' (word r G)
      · obtain ⟨h', R', hG', hy'⟩ := exists_Y (r := r) G hy
        have T := split_of hG' hy'
        by_cases hm : largest ((word r G).map Letter.iY) ≤ d + 1
        · winby hG', M.Y_X h' _ hy' 1 (by norm_num), T
        · winby hG', M.Y_cX h' _ hy' (by omega), T
      · winby hG, hr 1 (by norm_num), S
  · by_cases hy : 1 ≤ nY' (word r G)
    · by_cases h1 : largest ((word r G).map Letter.iX) + d < largest ((word r G).map Letter.iY)
      · winby hG, hr 1 (by norm_num), S
      · by_cases h2 : largest ((word r G).map Letter.iX) ≤
            largest ((word r G).map Letter.iY) + d
        · obtain ⟨h', R', hG', hy'⟩ := exists_Y (r := r) G hy
          have T := split_of hG' hy'
          winby hG', M.Y_X h' _ hy' 0 (by norm_num), T
        · winby hG, hr 1 (by norm_num), S
    · winby hG, M.X_e h _ hx (by omega), S

/-- A position with a letter other than `e` that is not losing has a move to a losing one. -/
theorem exists_losing_move (M : MoveLemma c r d) (hd : d ≤ 1) (G : Position)
    (hne : 1 ≤ nX' (word r G) + acy' (word r G) + nb' (word r G))
    (hL : ¬ LosingWord d (word r G)) : ∃ G', Move c G G' ∧ LosingWord d (word r G') := by
  by_cases ho : nX' (word r G) % 2 = 1
  · by_cases h1 : nX' (word r G) = 1
    · exact win_one M hd G h1 hL
    · by_cases h3 : nX' (word r G) = 3
      · exact win_three M G h3
      · exact win_five M G (by omega) ho
  · by_cases hf : nX' (word r G) = 2 ∧ X₂ (word r G) + d < X₁ (word r G)
    · exact win_far M G hf.1 hf.2 hL
    · have hf' : nX' (word r G) = 2 → X₁ (word r G) ≤ X₂ (word r G) + d := by
        intro h; exact not_lt.mp fun h' => hf ⟨h, h'⟩
      by_cases hq : nb' (word r G) % 2 = 1
      · exact win_even_q M G (by omega) hf' hq
      · by_cases hp : acy' (word r G) % 2 = 1
        · exact win_even_p M G (by omega) hf' (by omega) hp hL
        · exact win_even_zero M hd G (by omega) hf' (by omega) (by omega) hne hL

/-- A position with a letter other than `e` is not terminal. -/
theorem exists_move (M : MoveLemma c r d) (G : Position)
    (hne : 1 ≤ nX' (word r G) + acy' (word r G) + nb' (word r G)) : ∃ G', Move c G G' := by
  have go : ∀ {h R n i l u m s p q z}, G = h ::ₘ R → Reach c r h n i l u m s p q z →
      ∃ G', Move c G G' := fun hG ⟨O, hO, _⟩ => ⟨O + _, _, _, O, hG, hO, rfl⟩
  have I := word_inv (r := r) G
  have i1 := I.b
  have i2 := I.c
  by_cases h1 : 1 ≤ nX' (word r G)
  · obtain ⟨h, R, hG, hx⟩ := exists_X (r := r) G h1
    exact go hG (M.X_b h _ hx 0 (by norm_num))
  by_cases h2 : 1 ≤ nY' (word r G)
  · obtain ⟨h, R, hG, hx⟩ := exists_Y (r := r) G h2
    exact go hG (M.Y_bb h _ hx)
  by_cases h3 : 1 ≤ nb' (word r G)
  · obtain ⟨h, R, hG, hx⟩ := exists_b (r := r) G h3
    obtain ⟨z, hz⟩ := M.b_flip h hx
    exact go hG (hz 0 (by norm_num))
  by_cases h4 : nb' (word r G) < bc' (word r G)
  · obtain ⟨h, R, hG, hx⟩ := exists_c (r := r) G h4
    exact go hG (M.c_b h hx 0 (by norm_num))
  · obtain ⟨h, R, hG, hx⟩ := exists_a (r := r) G (by omega)
    exact go hG (M.a_e h hx)

/-- The outcome rule, for every game whose moves satisfy the move lemma. -/
theorem isP_iff_losingWord (M : MoveLemma c r d) (hd : d ≤ 1) (G : Position) :
    IsP c G ↔ LosingWord d (word r G) := by
  induction hk : counters G using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    subst hk
    have ih' : ∀ G', Move c G G' → (IsP c G' ↔ LosingWord d (word r G')) :=
      fun G' m => ih _ m.counters_lt G' rfl
    have hne : LosingWord d (word r G) ∨ (∃ G', Move c G G') →
        1 ≤ nX' (word r G) + acy' (word r G) + nb' (word r G) := by
      rintro (h | ⟨G', h, R, O, rfl, hO, -⟩)
      · by_contra h0
        have I := word_inv (r := r) G
        have i1 := I.c
        have i2 := I.b
        unfold LosingWord Rule at h
        omega
      · rw [word_cons]
        simp only [total_cons]
        rcases M.shape h O hO with ⟨h1, -⟩ | ⟨s, t, -, h1⟩
        · simp only [h1, Letter.acy]; omega
        · cases e : letter r h <;> rw [e] at h1 <;>
            simp only [Letter.acy, Letter.nb, Letter.nX] <;> first | omega | simp [Allowed] at h1
    rw [IsP]
    constructor
    · rintro ⟨hm, h⟩
      by_contra hL
      obtain ⟨G', m, hL'⟩ := exists_losing_move M hd G (hne (.inr hm)) hL
      exact h G' m ((ih' G' m).mpr hL')
    · intro hL
      exact ⟨exists_move M G (hne (.inl hL)),
        fun G' m h => no_losing_move M hd m hL ((ih' G' m).mp h)⟩

end Misere
