import Misere.Main
import Misere.Nim

/-!
# Weak algebraic periodicity

Liang's Definition 2.2 (arXiv:2611.29198v3) asks for one pair of pre-periods that works for all
positions. Here the pre-periods may depend on a bound `M` for the third largest heap. The
periods may not.
-/

namespace Misere

/-- The two reductions of `HasReductions`, required only when all heaps after the two largest
are at most `M`. The game enters only through the set `P` of its P-positions. A position is
written with its largest heap `a`, its second largest heap `b` (`0` if there is none) and the
remaining heaps `T`. -/
structure HasReductionsUpTo (P : Position → Prop) (M p₁ t₁ p₂ t₂ : ℕ) : Prop where
  one : ∀ (a b : ℕ) (T : Position), p₁ + t₁ ≤ a → b < p₂ + t₂ → b ≤ a →
    (∀ x ∈ T, (x : ℕ) ≤ b ∧ (x : ℕ) ≤ M) →
    (P (heap a + heap b + T) ↔ P (heap (a - t₁) + heap b + T))
  two : ∀ (a b : ℕ) (T : Position), p₁ + t₁ ≤ a → p₂ + t₂ ≤ b → b ≤ a →
    (∀ x ∈ T, (x : ℕ) ≤ b ∧ (x : ℕ) ≤ M) →
    (P (heap a + heap b + T) ↔ P (heap (a - t₂) + heap (b - t₂) + T))

/-- A game is weakly algebraically periodic if there are positive periods `t₁, t₂` and, for
every bound `M`, pre-periods `p₁, p₂` that work whenever all heaps after the two largest are
at most `M`. -/
def WeaklyAlgebraicallyPeriodic (P : Position → Prop) : Prop :=
  ∃ t₁ t₂ : ℕ, 0 < t₁ ∧ 0 < t₂ ∧ ∀ M : ℕ, ∃ p₁ p₂ : ℕ, HasReductionsUpTo P M p₁ t₁ p₂ t₂

/-- An algebraically periodic game is weakly algebraically periodic. -/
theorem AlgebraicallyPeriodic.weakly {c : Code} (h : AlgebraicallyPeriodic c) :
    WeaklyAlgebraicallyPeriodic (IsP c) := by
  obtain ⟨p₁, t₁, p₂, t₂, h₁, h₂, h⟩ := h
  refine ⟨t₁, t₂, h₁, h₂, fun M => ⟨p₁, p₂, ⟨fun a b T ha hb hba hT => ?_,
    fun a b T ha hb hba hT => h.two a b T ha hb hba fun x hx => (hT x hx).1⟩⟩⟩
  rw [add_assoc, add_assoc]
  refine h.one a (heap b + T) ha fun x hx => ?_
  rcases Multiset.mem_add.mp hx with hx | hx
  · unfold heap at hx
    split_ifs at hx with h0
    · rw [Multiset.mem_singleton] at hx
      subst hx
      exact ⟨hba, hb⟩
    · simp at hx
  · exact ⟨(hT x hx).1.trans hba, (hT x hx).1.trans_lt hb⟩

/-- Reductions from the bounded theorems, with explicit pre-periods. -/
theorem hasReductionsUpTo {c : Code} {D : ℕ}
    (h1 : ∀ (M a : ℕ) (T : Position), (∀ x ∈ T, (x : ℕ) ≤ M) → D * (M + 3) ≤ a →
      (IsP c (heap a + T) ↔ IsP c (heap (a + D) + T)))
    (h2 : ∀ (M a b : ℕ) (T : Position), (∀ x ∈ T, (x : ℕ) ≤ M) → D * (M + 3) ≤ a →
      D * (M + 3) ≤ b →
      (IsP c (heap a + heap b + T) ↔ IsP c (heap (a + D) + heap (b + D) + T))) (M : ℕ) :
    HasReductionsUpTo (IsP c) M (D * (D * (M + 4) + 3)) D (D * (M + 3)) D := by
  have e : D * (M + 4) = D * (M + 3) + D := by ring
  refine ⟨fun a b T ha hb _ hT => ?_, fun a b T ha hb hba hT => ?_⟩
  · have := h1 (D * (M + 4)) (a - D) (heap b + T) (fun x hx => ?_) (by omega)
    · rw [Nat.sub_add_cancel (by omega)] at this
      rw [add_assoc, add_assoc]
      exact this.symm
    · rcases Multiset.mem_add.mp hx with hx | hx
      · unfold heap at hx
        split_ifs at hx with h0
        · rw [Multiset.mem_singleton] at hx
          subst hx
          show b ≤ _
          omega
        · simp at hx
      · exact (hT x hx).1.trans (by omega)
  · have := h2 M (a - D) (b - D) T (fun x hx => (hT x hx).2) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this
    exact this.symm

/-- The two reductions for `0.54` with explicit pre-periods. -/
theorem hasReductionsUpTo_54 (M : ℕ) :
    HasReductionsUpTo (IsP g54) M (7 * (7 * (M + 4) + 3)) 7 (7 * (M + 3)) 7 :=
  hasReductionsUpTo one_heap_bounded_54 two_heaps_bounded_54 M

/-- The two reductions for `0.145` with explicit pre-periods. -/
theorem hasReductionsUpTo_145 (M : ℕ) :
    HasReductionsUpTo (IsP g145) M (9 * (9 * (M + 4) + 3)) 9 (9 * (M + 3)) 9 :=
  hasReductionsUpTo one_heap_bounded_145 two_heaps_bounded_145 M

/-- `0.54` is weakly algebraically periodic, with periods `7`. -/
theorem weaklyAlgebraicallyPeriodic_54 : WeaklyAlgebraicallyPeriodic (IsP g54) :=
  ⟨7, 7, by norm_num, by norm_num, fun M => ⟨_, _, hasReductionsUpTo_54 M⟩⟩

/-- `0.145` is weakly algebraically periodic, with periods `9`. -/
theorem weaklyAlgebraicallyPeriodic_145 : WeaklyAlgebraicallyPeriodic (IsP g145) :=
  ⟨9, 9, by norm_num, by norm_num, fun M => ⟨_, _, hasReductionsUpTo_145 M⟩⟩

/-- Misère Nim is not weakly algebraically periodic: for every period `t` there are
arbitrarily large heaps `a` for which `(a + 2 ^ t, a, 2 ^ t)` is a P-position and
`(a - t + 2 ^ t, a - t, 2 ^ t)` is not. -/
theorem not_weaklyAlgebraicallyPeriodic_nim : ¬ WeaklyAlgebraicallyPeriodic NimIsP := by
  rintro ⟨t₁, t, h₁, h₂, h⟩
  obtain ⟨p₁, p₂, h⟩ := h (2 ^ t)
  have ht : t < 2 ^ t := Nat.lt_two_pow_self
  have key : ∀ x : ℕ, 1 ≤ x → (NimIsP (heap (x + 2 ^ t) + heap x + heap (2 ^ t)) ↔
      (x + 2 ^ t) ^^^ x = 2 ^ t) := by
    intro x hx
    have big : Big (heap (x + 2 ^ t) + heap x + heap (2 ^ t)) := by
      rw [add_assoc, big_heap_add]; left; omega
    have e : nimSum (heap (x + 2 ^ t) + heap x + heap (2 ^ t)) =
        (x + 2 ^ t) ^^^ x ^^^ 2 ^ t := by
      rw [add_assoc, nimSum_heap_add, nimSum_heap_add, ← add_zero (heap (2 ^ t)),
        nimSum_heap_add, ← Nat.xor_assoc]
      simp [nimSum]
    rw [nimIsP_iff, NimRule, e]
    simp [big]
  -- a large multiple `a` of `2 ^ (t + 1)`
  obtain ⟨q, hq⟩ : ∃ q, q = p₁ + t₁ + p₂ + t + 1 := ⟨_, rfl⟩
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  have ha : q ≤ 2 ^ t * (2 * q) := by nlinarith
  have before : (2 ^ t * (2 * q) + 2 ^ t) ^^^ (2 ^ t * (2 * q)) = 2 ^ t := by
    have e1 : 2 ^ t * (2 * q) + 2 ^ t = (2 * q + 1) <<< t := by
      rw [Nat.shiftLeft_eq]; ring
    have e2 : 2 ^ t * (2 * q) = (2 * q) <<< t := by rw [Nat.shiftLeft_eq]; ring
    rw [e1, e2, ← Nat.shiftLeft_xor_distrib]
    have : (2 * q + 1) ^^^ (2 * q) = 1 := by
      apply Nat.eq_of_testBit_eq
      intro j
      cases j with
      | zero => simp
      | succ j =>
        rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
          (by omega : (2 * q + 1) / 2 = q), (by omega : 2 * q / 2 = q)]
        simp
    rw [this, Nat.one_shiftLeft]
  have after : (2 ^ t * (2 * q) - t + 2 ^ t) ^^^ (2 ^ t * (2 * q) - t) ≠ 2 ^ t := by
    intro e
    have hb : (2 ^ t * (2 * q) - t).testBit t = true := by
      have : 2 ^ t * (2 * q) - t = 2 ^ t * (2 * q - 1) + (2 ^ t - t) := by
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have : 2 * (q' + 1) - 1 = 2 * q' + 1 := by omega
        rw [this]
        have : 2 ^ t * (2 * (q' + 1)) = 2 ^ t * (2 * q' + 1) + 2 ^ t := by ring
        omega
      rw [Nat.testBit_eq_decide_div_mod_eq, this, Nat.mul_add_div hp,
        Nat.div_eq_of_lt (by omega)]
      simp; omega
    have lt := xor_lt hb (Nat.testBit_two_pow_self (n := t))
      fun j hj => Nat.testBit_two_pow_of_ne (by omega)
    have : 2 ^ t * (2 * q) - t + 2 ^ t =
        (2 ^ t * (2 * q) - t) ^^^ 2 ^ t := by
      generalize 2 ^ t * (2 * q) - t = y at e
      calc y + 2 ^ t = y ^^^ ((y + 2 ^ t) ^^^ y) := by
            rw [Nat.xor_comm (y + 2 ^ t), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        _ = y ^^^ 2 ^ t := by rw [e]
    omega
  have := h.two (2 ^ t * (2 * q) + 2 ^ t) (2 ^ t * (2 * q)) (heap (2 ^ t)) (by omega) (by omega)
    (by omega) (fun x hx => by
      have : (x : ℕ) = 2 ^ t := by
        unfold heap at hx
        rw [dite_eq_left hp, Multiset.mem_singleton] at hx
        subst hx; rfl
      constructor
      · rw [this]; nlinarith
      · omega)
  rw [show 2 ^ t * (2 * q) + 2 ^ t - t = 2 ^ t * (2 * q) - t + 2 ^ t by omega,
    key _ (by omega), key _ (by omega)] at this
  exact after (this.mp before)

end Misere
