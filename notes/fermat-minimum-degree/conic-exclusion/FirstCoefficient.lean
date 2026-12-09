import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Ring

namespace FermatFirstCoefficient

open IsLocalRing IsDiscreteValuationRing
open scoped BigOperators

/-- If all earlier coefficients vanish modulo t^p, the first nonvanishing
coefficient modulo t determines the value modulo t^(r+1), for r < p. -/
theorem first_coefficient {R : Type*} [CommRing R] (s : Finset ℕ) (a : ℕ → R) (t : R)
    {r p : ℕ} (hr : r ∈ s) (hlt : r < p) (hsmall : ∀ i ∈ s, i < r → t^p ∣ a i) :
    t^(r+1) ∣ (∑ i ∈ s, a i * t^i) - a r * t^r := by
  classical
  rw [← Finset.sum_erase_add s (fun i => a i * t^i) hr, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
  rcases lt_or_gt_of_ne hne with h | h
  · apply dvd_mul_of_dvd_left _ _
    exact (pow_dvd_pow t hlt).trans (hsmall i his h)
  · exact dvd_mul_of_dvd_right (pow_dvd_pow t h) _

/-- At an Eisenstein uniformizer the normalized valuation is the index r. -/
theorem eval_order {V : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (s : Finset ℕ) (a : ℕ → V) {t : V} (ht : Irreducible t)
    {r p : ℕ} (hr : r ∈ s) (hlt : r < p) (hunit : IsUnit (a r))
    (hsmall : ∀ i ∈ s, i < r → t^p ∣ a i) :
    addVal V (∑ i ∈ s, a i * t^i) = (r : ℕ∞) := by
  obtain ⟨b, hb⟩ := first_coefficient s a t hr hlt hsmall
  have hsum : (∑ i ∈ s, a i * t^i) = (a r + t*b) * t^r := by
    rw [sub_eq_iff_eq_add] at hb
    rw [hb, pow_succ]
    ring
  have hzero : residue V t = 0 := (residue_eq_zero_iff _).mpr ht.not_isUnit
  have hu : IsUnit (a r + t*b) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa [map_add, map_mul, hzero] using (residue_ne_zero_iff_isUnit _).mpr hunit
  rw [hsum, addVal_mul, addVal_eq_zero_iff.mpr hu, zero_add, ht.addVal_pow]

#print axioms first_coefficient
#print axioms eval_order
end FermatFirstCoefficient
