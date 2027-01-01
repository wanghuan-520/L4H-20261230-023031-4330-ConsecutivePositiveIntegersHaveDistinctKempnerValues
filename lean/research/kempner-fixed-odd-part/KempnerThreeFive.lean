import Target
import Mathlib

namespace KempnerThreeFive

private theorem three_threshold_upper (D : ℕ) :
    3^(5*D) ∣ (12*D).factorial := by
  have hp : Nat.Prime 3 := by decide
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)]
  rw [show 12*D = 3*(4*D) by omega, Nat.factorization_factorial_mul hp]
  have h := Nat.factorization_factorial_mul (n := (4*D)/3) hp
  have hl : 3*((4*D)/3) ≤ 4*D := by omega
  have hdiv := Nat.factorial_dvd_factorial hl
  have hle := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)).mpr hdiv 3
  omega

/-- The first factorial index cannot be at or below 3(2D+1), and it
is at most 12D. The upper bound uses just the multiples of 3 and 9. -/
theorem threshold_window {D t : ℕ} (hD : 0 < D)
    (hd : 3^(5*D) ∣ (3*t).factorial)
    (hmin : ∀ j : ℕ, 0 < j → j < 3*t → ¬ 3^(5*D) ∣ j.factorial) :
    2*D+1 < t ∧ t ≤ 4*D := by
  have hp : Nat.Prime 3 := by decide
  have hlow := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hd
  have hhigh := Nat.factorization_factorial_le_div_pred hp (3*t)
  refine ⟨by omega, ?_⟩
  by_contra h
  exact hmin (12*D) (by omega) (by omega) (three_threshold_upper D)

/-- The candidate t = 2Dc+b cannot be in the valuation window. -/
theorem exclude_candidate {D t c b : ℕ}
    (hb : 0 < b) (hbc : b ≤ c) (he : t = 2*D*c+b)
    (hwindow : 2*D+1 < t ∧ t ≤ 4*D) : False := by
  by_cases hc : 2 ≤ c
  · have hm := Nat.mul_le_mul_left (2*D) hc
    omega
  · have hc' : c = 1 := by omega
    rw [hc', mul_one] at he
    omega

private theorem prime_support_step {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hd : n ∣ m.factorial) (hprev : ¬ n ∣ (m-1).factorial) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ m ∧
      (m-1).factorial.factorization q < n.factorization q := by
  have hlt : ¬ n.factorization ≤ (m-1).factorial.factorization :=
    fun h => hprev ((Nat.factorization_le_iff_dvd hn.ne' (Nat.factorial_ne_zero _)).mp h)
  change ¬ ∀ q, n.factorization q ≤ (m-1).factorial.factorization q at hlt
  push Not at hlt
  obtain ⟨q,hq⟩ := hlt
  have hp : q.Prime ∧ q ∣ n := by
    have hne : n.factorization q ≠ 0 := by omega
    simpa [Nat.factorization_eq_zero_iff, hn.ne'] using hne
  have hle := (Nat.factorization_le_iff_dvd hn.ne' (Nat.factorial_ne_zero _)).mpr hd q
  have hfac : m.factorial = m * (m-1).factorial := by
    cases m with
    | zero => omega
    | succ m => exact Nat.factorial_succ m
  rw [hfac, Nat.factorization_mul hm.ne' (Nat.factorial_ne_zero _), Finsupp.add_apply] at hle
  refine ⟨q,hp.1,hp.2,?_,hq⟩
  by_contra he
  rw [Nat.factorization_eq_zero_of_not_dvd he] at hle
  omega

private theorem order_congruence (s q : ℕ) (hq : q.Prime) (hodd : 2 < q)
    (hd : q ∣ 3^(5*2^s)+1) : 2*2^s ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (2 < q) := ⟨hodd⟩
  let x : ZMod q := 3^5
  have hneg : x^(2^s) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, pow_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hne : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hneg
    exact neg_ne_zero.mpr one_ne_zero hneg.symm
  have horder : orderOf x = 2*2^s := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
    · rw [mul_comm, pow_mul, hneg]
      norm_num
    · intro p hp hdiv
      rw [← pow_succ'] at hdiv
      have he : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow hdiv)
      rw [he, Nat.mul_div_cancel_left _ (by decide), hneg]
      exact ZMod.neg_one_ne_one
  rw [← horder]
  exact ZMod.orderOf_dvd_card_sub_one hne

private theorem four_not_dvd_neighbor (s : ℕ) :
    ¬ 4 ∣ 3^(5*2^(s+1))+1 := by
  intro h
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one,
    show 5*2^(s+1) = 10*2^s by rw [pow_succ]; ring, pow_mul] at hh
  change ((3 : ZMod 4)^10)^(2^s)+1 = 0 at hh
  rw [show (3 : ZMod 4)^10 = 1 by decide, one_pow] at hh
  exact (by decide : (1 : ZMod 4)+1 ≠ 0) hh

/-- The complete upper-neighbor subfamily with a positive power of two
in the exponent. Its statement uses the frozen coincidence predicate. -/
theorem no_collision_succ (s : ℕ) :
    ¬ sameKempnerValue (3^(5*2^(s+1))) (3^(5*2^(s+1))+1) := by
  let D : ℕ := 2^(s+1)
  have hD : 0 < D := by positivity
  have h3 : Nat.Prime 3 := by decide
  let n : ℕ := 3^(5*D)
  have hn : 0 < n := by positivity
  intro h
  obtain ⟨m,hm,hnm,hNm,hmin⟩ := h
  change n ∣ m.factorial at hnm
  change n+1 ∣ m.factorial at hNm
  have hfacLower : 5*D ≤ m.factorial.factorization 3 :=
    (h3.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hnm
  have hfacUpper := Nat.factorization_factorial_le_div_pred h3 m
  have hmlarge : 10*D ≤ m := by omega
  have hprev (N : ℕ) (he : N = n ∨ N = n+1) : ¬ N ∣ (m-1).factorial := by
    have h := hmin (m-1) (by omega) (by omega)
    rcases he with rfl | rfl
    · exact h.1
    · exact h.2
  obtain ⟨p,hp,hpn,hpm,_⟩ := prime_support_step hn hm hnm (hprev n (Or.inl rfl))
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp h3).mp
    (hp.dvd_of_dvd_pow hpn)
  obtain ⟨t,ht⟩ := (hp3 ▸ hpm : 3 ∣ m)
  obtain ⟨q,hq,hqn,hqm,hqcritical⟩ := prime_support_step (by omega : 0 < n+1) hm hNm
    (hprev (n+1) (Or.inr rfl))
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    have htwo : 2 ∣ (m-1).factorial := by
      exact (show 2 ∣ (Nat.factorial 2) by decide).trans (Nat.factorial_dvd_factorial (by omega))
    have hval := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
      (show 2^1 ∣ (m-1).factorial by simpa using htwo)
    have h4 : 4 ∣ n+1 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n+1 ≠ 0)).mpr
        (show 2 ≤ (n+1).factorization 2 by omega)
    exact four_not_dvd_neighbor s h4
  have hq3 : q ≠ 3 := by
    intro he
    subst q
    have hdn : 3 ∣ n := by
      exact dvd_pow_self 3 (by omega : 5*D ≠ 0)
    exact (by decide : ¬ 3 ∣ 1) ((Nat.dvd_add_iff_right (n := 1) hdn).mpr hqn)
  have hqt : q ∣ t := by
    rw [ht] at hqm
    exact (hq.dvd_mul.mp hqm).resolve_left
      (fun he => hq3 ((Nat.prime_dvd_prime_iff_eq hq h3).mp he))
  have horder : 2*D ∣ q-1 := order_congruence (s+1) q hq (by have := hq.two_le; omega) hqn
  obtain ⟨a,ha⟩ := horder
  obtain ⟨b,hb⟩ := hqt
  have hqpos := hq.two_le
  have ha' : 0 < a := by
    by_contra h
    have hzero : a = 0 := by omega
    simp [hzero] at ha
    omega
  have hb' : 0 < b := by
    by_contra h
    have : b = 0 := by omega
    simp [this] at hb
    omega
  have hEq : t = 2*D*(a*b)+b := by
    have hqval : q = 2*D*a+1 := by omega
    rw [hb,hqval]
    ring
  have hwin := threshold_window hD (ht ▸ hnm)
    (fun j hj hjt => (hmin j hj (ht.symm ▸ hjt)).1)
  exact exclude_candidate hb' (by simpa using Nat.mul_le_mul_right b ha') hEq hwin

/-- For the zero dyadic exponent, the prime 61 divides the upper neighbor
while the power of three already divides 12!. -/
theorem no_collision_zero : ¬ sameKempnerValue (3^5) (3^5+1) := by
  rintro ⟨m,_,_,hB,hmin⟩
  have hm : m ≤ 12 := by
    by_contra h
    exact (hmin 12 (by decide) (by omega)).1 (by decide)
  have hd : 61 ∣ (Nat.factorial 12) :=
    (show 61 ∣ 3^5+1 by decide).trans (hB.trans (Nat.factorial_dvd_factorial hm))
  have hp : Nat.Prime 61 := by decide
  exact (by decide : ¬ 61 ≤ 12) ((hp.dvd_factorial).mp hd)

/-- An unconditional restriction of the frozen consecutive-integer target. -/
theorem no_collision (s : ℕ) :
    ¬ sameKempnerValue (3^(5*2^s)) (3^(5*2^s)+1) := by
  cases s with
  | zero => exact no_collision_zero
  | succ s => exact no_collision_succ s

#print axioms threshold_window
#print axioms exclude_candidate
#print axioms no_collision
end KempnerThreeFive
