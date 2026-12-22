import Misere.Game
import Mathlib.Data.Nat.Bitwise

/-!
# Misère Nim

Nim is the octal game whose digits are all `3`, so it has no finite code and gets its own
definition here. `nimIsP_iff` is Bouton's rule: a position with a heap of at least two counters
is a P-position iff its nim-sum is `0`, and any other position iff its nim-sum is `1`.
-/

namespace Misere

/-- A move in Nim: one heap is made smaller, possibly empty. -/
def NimMove (G G' : Position) : Prop :=
  ∃ (h : ℕ+) (R : Position) (s : ℕ), G = h ::ₘ R ∧ s < h ∧ G' = heap s + R

theorem counters_heap (s : ℕ) : counters (heap s) = s := by
  unfold heap
  split_ifs with h
  · rw [counters, Multiset.map_singleton, Multiset.sum_singleton]; rfl
  · simp [counters]; omega

theorem NimMove.counters_lt {G G' : Position} (m : NimMove G G') : counters G' < counters G := by
  obtain ⟨h, R, s, rfl, hs, rfl⟩ := m
  have := counters_heap s
  simp only [counters, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
    Multiset.sum_cons] at *
  omega

/-- `NimIsP G`: the position `G` is a P-position of misère Nim. -/
def NimIsP (G : Position) : Prop :=
  (∃ G', NimMove G G') ∧ ∀ G', (_ : NimMove G G') → ¬ NimIsP G'
termination_by counters G
decreasing_by exact NimMove.counters_lt (by assumption)

/-- The nim-sum of the heaps. -/
def nimSum (G : Position) : ℕ := (G.map (fun h : ℕ+ => (h : ℕ))).fold (· ^^^ ·) 0

theorem nimSum_cons (h : ℕ+) (G : Position) : nimSum (h ::ₘ G) = (h : ℕ) ^^^ nimSum G := by
  simp [nimSum]

theorem nimSum_heap_add (s : ℕ) (G : Position) : nimSum (heap s + G) = s ^^^ nimSum G := by
  unfold heap
  split_ifs with h
  · rw [Multiset.singleton_add, nimSum_cons]; rfl
  · have : s = 0 := by omega
    simp [this]

/-- Some heap has at least two counters. -/
def Big (G : Position) : Prop := ∃ h ∈ G, 2 ≤ (h : ℕ)

theorem big_heap_add (s : ℕ) (G : Position) : Big (heap s + G) ↔ 2 ≤ s ∨ Big G := by
  unfold Big heap
  split_ifs with h
  · rw [Multiset.singleton_add]
    simp only [Multiset.mem_cons, exists_eq_or_imp]
    rfl
  · simp; omega

theorem nimSum_le_one {G : Position} (hG : ¬ Big G) : nimSum G ≤ 1 := by
  induction G using Multiset.induction_on with
  | empty => simp [nimSum]
  | cons h G ih =>
    have h1 : ¬ 2 ≤ (h : ℕ) := fun e => hG ⟨h, by simp, e⟩
    have h2 := ih fun ⟨x, hx, e⟩ => hG ⟨x, by simp [hx], e⟩
    have h3 : (h : ℕ) = 1 := by have := h.pos; omega
    rw [nimSum_cons, h3]
    interval_cases nimSum G <;> decide

theorem exists_testBit {G : Position} {k : ℕ} (hk : (nimSum G).testBit k = true) :
    ∃ h ∈ G, (h : ℕ).testBit k = true := by
  induction G using Multiset.induction_on with
  | empty => simp [nimSum] at hk
  | cons h G ih =>
    by_cases hh : (h : ℕ).testBit k = true
    · exact ⟨h, by simp, hh⟩
    · rw [nimSum_cons, Nat.testBit_xor] at hk
      obtain ⟨x, hx, e⟩ := ih (by simpa [hh] using hk)
      exact ⟨x, by simp [hx], e⟩

theorem xor_lt {x y k : ℕ} (hx : x.testBit k = true) (hy : y.testBit k = true)
    (hj : ∀ j, k < j → y.testBit j = false) : x ^^^ y < x :=
  Nat.lt_of_testBit k (by simp [hx, hy]) hx fun j h => by simp [hj j h]

/-- The rule for misère Nim (Bouton). -/
def NimRule (G : Position) : Prop := (Big G ∧ nimSum G = 0) ∨ (¬ Big G ∧ nimSum G = 1)

theorem nimRule_no_move {G G' : Position} (m : NimMove G G') (h1 : NimRule G) :
    ¬ NimRule G' := by
  obtain ⟨h, R, s, rfl, hs, rfl⟩ := m
  have hb : Big (h ::ₘ R) ↔ 2 ≤ (h : ℕ) ∨ Big R := by simp [Big]
  unfold NimRule at *
  rw [nimSum_cons, hb] at h1
  rw [nimSum_heap_add, big_heap_add]
  have cancel : (h : ℕ) ^^^ nimSum R = s ^^^ nimSum R → False := fun e => by
    have := Nat.xor_left_injective e
    omega
  rintro (⟨g1, g2⟩ | ⟨g1, g2⟩) <;> rcases h1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact cancel (k2.trans g2.symm)
  · rcases g1 with g | g
    · exact k1 (Or.inl (by omega))
    · exact k1 (Or.inr g)
  · have h3 := nimSum_le_one fun e => g1 (Or.inr e)
    have h4 : (h : ℕ) = nimSum R := by simpa using k2
    rcases k1 with k | k
    · omega
    · exact g1 (Or.inr k)
  · exact cancel (k2.trans g2.symm)

theorem nimRule_move {G : Position} (h0 : G ≠ 0) (h1 : ¬ NimRule G) :
    ∃ G', NimMove G G' ∧ NimRule G' := by
  by_cases hb : Big G
  · have hx : nimSum G ≠ 0 := fun e => h1 (Or.inl ⟨hb, e⟩)
    obtain ⟨h, hG, hh⟩ := exists_testBit (Nat.testBit_log2 hx)
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hG
    have hlt : (h : ℕ) ^^^ nimSum (h ::ₘ R) < h := by
      refine xor_lt hh (Nat.testBit_log2 hx) fun j hj => Nat.testBit_lt_two_pow ?_
      exact lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) hj)
    have e : (h : ℕ) ^^^ nimSum (h ::ₘ R) = nimSum R := by
      rw [nimSum_cons, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [e] at hlt
    by_cases hR : Big (heap (nimSum R) + R)
    · exact ⟨_, ⟨h, R, _, rfl, hlt, rfl⟩, Or.inl ⟨hR, by simp [nimSum_heap_add]⟩⟩
    · have hR' : ¬ Big R := fun e => hR ((big_heap_add _ _).mpr (Or.inr e))
      have h2 : 2 ≤ (h : ℕ) := by
        obtain ⟨x, hx, hx2⟩ := hb
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hx2
        · exact absurd ⟨x, hx, hx2⟩ hR'
      have h3 := nimSum_le_one hR'
      have h4 : 1 ^^^ nimSum R ≤ 1 ∧ (1 ^^^ nimSum R) ^^^ nimSum R = 1 := by
        interval_cases nimSum R <;> decide
      exact ⟨_, ⟨h, R, 1 ^^^ nimSum R, rfl, by omega, rfl⟩,
        Or.inr ⟨by rw [big_heap_add]; rintro (g | g); omega; exact hR' g,
          by rw [nimSum_heap_add]; exact h4.2⟩⟩
  · obtain ⟨h, hG⟩ := Multiset.exists_mem_of_ne_zero h0
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hG
    have hR : ¬ Big R := fun ⟨x, hx, e⟩ => hb ⟨x, by simp [hx], e⟩
    have h2 : (h : ℕ) = 1 := by
      have := h.pos
      have : ¬ 2 ≤ (h : ℕ) := fun e => hb ⟨h, by simp, e⟩
      omega
    have h3 := nimSum_le_one hR
    have h4 : nimSum (h ::ₘ R) ≠ 1 := fun e => h1 (Or.inr ⟨hb, e⟩)
    refine ⟨_, ⟨h, R, 0, rfl, h.pos, rfl⟩, Or.inr ⟨by rw [big_heap_add]; simpa using hR, ?_⟩⟩
    rw [nimSum_cons, h2] at h4
    rw [nimSum_heap_add]
    interval_cases nimSum R <;> simp_all

theorem nimIsP_iff (G : Position) : NimIsP G ↔ NimRule G := by
  induction hn : counters G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    subst hn
    rw [NimIsP]
    constructor
    · rintro ⟨⟨G', m⟩, h2⟩
      by_contra h
      have h0 : G ≠ 0 := by
        rintro rfl
        obtain ⟨h, R, s, e, -⟩ := m
        simp at e
      obtain ⟨G'', m', r⟩ := nimRule_move h0 h
      exact h2 G'' m' ((ih _ m'.counters_lt G'' rfl).mpr r)
    · intro h
      refine ⟨?_, fun G' m r => nimRule_no_move m h ((ih _ m.counters_lt G' rfl).mp r)⟩
      rcases Multiset.empty_or_exists_mem G with rfl | ⟨x, hx⟩
      · simp [NimRule, Big, nimSum] at h
      · obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hx
        exact ⟨_, x, R, 0, rfl, x.pos, rfl⟩

end Misere
