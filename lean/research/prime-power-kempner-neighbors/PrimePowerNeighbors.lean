import Target
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace KempnerPower

def threshold (m p : ℕ) : ℕ := p ^ ((m - 1).factorial.factorization p + 1)

private theorem exists_critical {k m : ℕ} (hk : 0 < k) (hm : 1 < m)
    (hd : k ∣ m.factorial) (hn : ¬ k ∣ (m - 1).factorial) :
    ∃ p, p.Prime ∧ p ∣ m ∧ threshold m p ∣ k := by
  have hf := Nat.factorial_ne_zero (m - 1)
  have hnot : ¬ ∀ p, k.factorization p ≤ (m - 1).factorial.factorization p := by
    intro h
    exact hn ((Nat.factorization_le_iff_dvd hk.ne' hf).1 h)
  push Not at hnot
  obtain ⟨p, hp⟩ := hnot
  have hprime : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime k hnp] at hp
    omega
  have hs : k.factorization p ≤ m.factorial.factorization p :=
    (Nat.factorization_le_iff_dvd hk.ne' (Nat.factorial_ne_zero m)).2 hd p
  have hmul : m.factorial = m * (m - 1).factorial := by
    cases m with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  rw [hmul, Nat.factorization_mul (by omega : m ≠ 0) hf, Finsupp.add_apply] at hs
  have hpos : 0 < m.factorization p := by omega
  exact ⟨p, hprime, Nat.dvd_of_factorization_pos hpos.ne',
    (hprime.pow_dvd_iff_le_factorization hk.ne').2 hp⟩

private theorem lower_threshold_exponent {p r : ℕ} (hp : p.Prime) :
    r ≤ (p * r - 1).factorial.factorization p + 1 := by
  let n := p * r - 1
  let b := Nat.log p n + 2
  have hdiv : r ≤ n / p + 1 := by
    cases r with
    | zero => exact Nat.zero_le _
    | succ r =>
      have h : r ≤ (p * (r + 1) - 1) / p := by
        apply (Nat.le_div_iff_mul_le hp.pos).2
        have hp0 := hp.pos
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm r p]
        omega
      simpa [n, Nat.succ_eq_add_one] using Nat.succ_le_succ h
  change r ≤ n.factorial.factorization p + 1
  rw [Nat.factorization_factorial hp (n := n) (b := b) (by dsimp [b]; omega)]
  have hm : (1 : ℕ) ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr
    ⟨le_rfl, by dsimp [b]; omega⟩
  have hterm := Finset.single_le_sum (f := fun i => n / p ^ i)
    (fun i _ => Nat.zero_le _) hm
  rw [pow_one] at hterm
  omega

/-- An endpoint distinct from the prime power by one forces a different critical prime. -/
theorem critical_neighbor {p r k : ℕ} (hp : p.Prime) (hr : 0 < r) (hk : 0 < k)
    (hne : ¬ p ∣ k) (h : sameKempnerValue (p ^ r) k) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ≤ r ∧ q ^ p ∣ k := by
  obtain ⟨m, hm, ha, hb, hmin⟩ := h
  have ha0 : 0 < p ^ r := pow_pos hp.pos _
  have hm1 : 1 < m := by
    by_contra! hle
    have he : m = 1 := by omega
    rw [he, Nat.factorial_one, Nat.dvd_one] at ha
    exact (ne_of_gt (one_lt_pow₀ hp.one_lt hr.ne')) ha
  have hprev := hmin (m - 1) (by omega) (by omega)
  obtain ⟨p', hp', hp'm, hp'a⟩ := exists_critical ha0 hm1 ha hprev.1
  have hp'd : p' ∣ p ^ r :=
    (dvd_pow_self p' (Nat.succ_ne_zero _)).trans hp'a
  have hp'e : p' = p := (Nat.prime_dvd_prime_iff_eq hp' hp).1 (hp'.dvd_of_dvd_pow hp'd)
  subst p'
  obtain ⟨q, hq, hqm, hqb⟩ := exists_critical hk hm1 hb hprev.2
  have hne' : q ≠ p := by
    intro he
    subst q
    exact hne ((dvd_pow_self p (Nat.succ_ne_zero _)).trans hqb)
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.2
    (fun hd => hne' ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd).symm)
  obtain ⟨u, hu⟩ := hcop.mul_dvd_of_dvd_of_dvd hp'm hqm
  have hu1 : 1 ≤ u := by
    by_contra! hn
    have hz : u = 0 := by omega
    simp [hz] at hu
    omega
  have hprod : p * q ≤ m := by
    rw [hu]
    simpa using Nat.mul_le_mul_left (p * q) hu1
  have hbound : m ≤ p * r := by
    by_contra! hlarge
    have hf : p ^ r ∣ (p * r).factorial := by
      rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
        Nat.factorization_factorial_mul hp]
      omega
    exact (hmin _ (Nat.mul_pos hp.pos hr) hlarge).1 hf
  have hle : q ≤ r := Nat.le_of_mul_le_mul_left (hprod.trans hbound) hp.pos
  have hfactor : p ≤ p * u := by
    simpa using Nat.mul_le_mul_left p hu1
  have he : p ≤ (m - 1).factorial.factorization q + 1 := by
    apply hfactor.trans
    rw [hu, show p * q * u = q * (p * u) by ring]
    exact lower_threshold_exponent hq
  exact ⟨q, hq, hne', hle, (pow_dvd_pow q he).trans hqb⟩

theorem upper_neighbor_critical {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (h : sameKempnerValue (p ^ r) (p ^ r + 1)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ≤ r ∧ q ^ p ∣ p ^ r + 1 := by
  have hd : p ∣ p ^ r := dvd_pow_self p hr.ne'
  apply critical_neighbor hp hr (by omega) _ h
  intro hc
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hd).2 hc)

theorem lower_neighbor_critical {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (h : sameKempnerValue (p ^ r - 1) (p ^ r)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ≤ r ∧ q ^ p ∣ p ^ r - 1 := by
  have hpos : 1 < p ^ r := one_lt_pow₀ hp.one_lt hr.ne'
  have hadd : p ^ r - 1 + 1 = p ^ r := by omega
  have hd : p ∣ p ^ r := dvd_pow_self p hr.ne'
  have hs : sameKempnerValue (p ^ r) (p ^ r - 1) := by
    obtain ⟨m, hm, ha, hb, hmmin⟩ := h
    exact ⟨m, hm, hb, ha, fun i hi him => (hmmin i hi him).symm⟩
  apply critical_neighbor hp hr (by omega) _ hs
  intro hc
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hc).2 (hadd.symm ▸ hd))

#print axioms KempnerPower.critical_neighbor
#print axioms KempnerPower.upper_neighbor_critical
#print axioms KempnerPower.lower_neighbor_critical

end KempnerPower
