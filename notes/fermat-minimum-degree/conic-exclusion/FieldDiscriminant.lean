import Mathlib.NumberTheory.NumberField.Discriminant.Different

namespace FermatDiscriminant

open NumberField
open scoped BigOperators

variable (K : Type*) [Field K] [NumberField K]

/-- Any finite selection of distinct nonzero maximal ideals contributes at least
the product of its tame different bounds to the absolute field discriminant.
The inequality underlying this divisibility also holds at wild primes. -/
theorem selected_places_dvd (s : Finset (Ideal (𝓞 K)))
    (hmax : ∀ P ∈ s, P.IsMaximal) (hnz : ∀ P ∈ s, P ≠ ⊥) :
    (∏ P ∈ s, Ideal.absNorm P ^ (P.ramificationIdx ℤ - 1)) ∣ (discr K).natAbs := by
  classical
  let weight (P : Ideal (𝓞 K)) := P ^ (P.ramificationIdx ℤ - 1)
  have divides (P : Ideal (𝓞 K)) (hP : P ∈ s) :
      weight P ∣ differentIdeal ℤ (𝓞 K) := by
    let := hmax P hP
    have h0 : P.under ℤ ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot (hnz P hP)
    apply pow_sub_one_dvd_differentIdeal ℤ P (P.ramificationIdx ℤ) h0
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx (P.under ℤ) P h0]
    exact Ideal.dvd_iff_le.mpr Ideal.le_pow_ramificationIdx'
  have hprod : (∏ P ∈ s, weight P) ∣ differentIdeal ℤ (𝓞 K) := by
    apply Finset.prod_dvd_of_coprime _ divides
    intro P hP Q hQ hne
    let := hmax P hP
    let := hmax Q hQ
    exact (Ideal.isCoprime_of_isMaximal hne).pow
  have hnorm := map_dvd Ideal.absNorm hprod
  simpa [weight, NumberField.absNorm_differentIdeal K (𝓞 K)] using hnorm

/-- For distinct places over one rational prime the exponents add, including
when more than one selected place belongs to the same global number field. -/
theorem residue_degree_sum_dvd (q : ℤ) (s : Finset (Ideal (𝓞 K)))
    (hmax : ∀ P ∈ s, P.IsMaximal) (hnz : ∀ P ∈ s, P ≠ ⊥)
    (hover : ∀ P ∈ s, P.LiesOver (Ideal.span {q})) :
    q.natAbs ^ (∑ P ∈ s, P.inertiaDeg ℤ * (P.ramificationIdx ℤ - 1)) ∣
      (discr K).natAbs := by
  have heq : q.natAbs ^ (∑ P ∈ s, P.inertiaDeg ℤ * (P.ramificationIdx ℤ - 1)) =
      ∏ P ∈ s, Ideal.absNorm P ^ (P.ramificationIdx ℤ - 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro P hP
    let := hmax P hP
    let := hover P hP
    rw [pow_mul, Ideal.natAbs_pow_inertiaDeg q P]
  rw [heq]
  exact selected_places_dvd K s hmax hnz

#print axioms selected_places_dvd
#print axioms residue_degree_sum_dvd
end FermatDiscriminant
