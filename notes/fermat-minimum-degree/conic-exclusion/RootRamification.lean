import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

namespace FermatDiscriminant

open IsLocalRing IsDiscreteValuationRing

/-- In the valuation ring of a point field a root in the critical disk has
valuation exactly one r-th of the valuation of the base uniformizer. -/
theorem root_valuation {V : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {t π u b : V} {r : ℕ} (ht : t ∈ maximalIdeal V) (hu : IsUnit u)
    (heq : t ^ r = π * (u + t * b)) :
    addVal V π = r • addVal V t := by
  have hunit : IsUnit (u + t * b) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa [map_add, map_mul, (residue_eq_zero_iff _).mpr ht]
      using (residue_ne_zero_iff_isUnit _).mpr hu
  simpa [addVal_pow, addVal_mul, addVal_eq_zero_iff.mpr hunit] using
    (congrArg (addVal V) heq).symm

/-- A uniformizer-preserving extension of DVRs preserves normalized valuations.
This allows the local root and critical center to be taken in a completion. -/
theorem map_addVal {V W : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (ι : V →+* W)
    {ϖ : V} (hϖ : Irreducible ϖ) (hι : Irreducible (ι ϖ)) (a : V) :
    addVal W (ι a) = addVal V a := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨n,v,hv⟩ := eq_unit_mul_pow_irreducible ha hϖ
  rw [addVal_def a v hϖ n hv, hv, map_mul, map_pow, addVal_mul,
    addVal_eq_zero_iff.mpr (v.isUnit.map ι), hι.addVal_pow, zero_add]

/-- The root equation can hold in the completed point ring, whereas the
conclusion is about the ramification index of the original prime. -/
theorem disk_order_dvd_ramification {A S W : Type*} [CommRing A] [CommRing S] [Algebra A S]
    (P : Ideal S) [P.IsPrime] (π : A) [P.LiesOver (Ideal.span {π})]
    [IsDomain (Localization.AtPrime P)] [IsDiscreteValuationRing (Localization.AtPrime P)]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (ι : Localization.AtPrime P →+* W)
    {ϖ : Localization.AtPrime P} (hϖ : Irreducible ϖ) (hι : Irreducible (ι ϖ))
    {t u b : W} {r : ℕ} (hn : t ≠ 0) (ht : t ∈ maximalIdeal W) (hu : IsUnit u)
    (heq : t ^ r = ι (algebraMap A (Localization.AtPrime P) π) * (u + t * b)) :
    r ∣ P.ramificationIdx A := by
  let V := Localization.AtPrime P
  obtain ⟨n,v,hv⟩ := eq_unit_mul_pow_irreducible hn hι
  have hvπ := root_valuation ht hu heq
  rw [map_addVal ι hϖ hι, addVal_def t v hι n hv] at hvπ
  have hvπ' : addVal V (algebraMap A V π) = ((r*n : ℕ) : ℕ∞) := by
    simpa [nsmul_eq_mul] using hvπ
  refine ⟨n, Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow (Ideal.span {π}) P _ ?_⟩
  rw [Ideal.map_span, Set.image_singleton, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton, ← addVal_eq_iff_associated, hϖ.addVal_pow]
  exact hvπ'

#print axioms disk_order_dvd_ramification
end FermatDiscriminant
