import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Prime.Basic

namespace FermatSexticPowerDescent

private theorem grouped {a b d m : ℕ} (cop : a.Coprime b) (hm : m≠0)
    (eqn : a*b=d^m) : ∃ u v : ℕ, a=u^m ∧ b=v^m ∧ u*v=d := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd a b) by change IsUnit (Nat.gcd a b); rw [cop.gcd_eq_one]; exact isUnit_one) eqn
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd b a) by change IsUnit (Nat.gcd b a); rw [cop.symm.gcd_eq_one]; exact isUnit_one)
    (show b*a=d^m by rw [Nat.mul_comm b a,eqn])
  exact ⟨u,v,hu,hv,Nat.pow_left_injective hm (by change (u*v)^m=d^m; rw [mul_pow,←hu,←hv,eqn])⟩

/-- A primitive Newton-sum equation has one of two power decompositions.
Both denominators and the prime dividing the degree are kept. -/
theorem power_alternatives {p a b d m : ℕ} (hp : p.Prime) (hm : m≠0)
    (cop : a.Coprime b) (eqn : p*a*b=d^m) :
    (∃ u v : ℕ, p*a=u^m ∧ b=v^m ∧ u*v=d) ∨
    (∃ u v : ℕ, a=u^m ∧ p*b=v^m ∧ u*v=d) := by
  by_cases h : p ∣ a
  · exact Or.inl (grouped ((cop.coprime_dvd_left h).mul_left cop) hm eqn)
  · apply Or.inr
    apply grouped ((hp.coprime_iff_not_dvd.mpr h).symm.mul_right cop) hm
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using eqn

#print axioms power_alternatives
end FermatSexticPowerDescent
