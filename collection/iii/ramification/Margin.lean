import Mathlib.LinearAlgebra.Charpoly.Basic

/-! Integral polynomial annihilation in a normalizer. -/
namespace Uniformity.Margin
open Polynomial

section Detector
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (A : Module.End R V) (B : Module.End R W)
    (q : V →ₗ[R] W) (L : Submodule R V)

theorem stablePolynomial (h : ∀ v ∈ L, A v ∈ L)
    (f : R[X]) {v : V} (hv : v ∈ L) : aeval A f v ∈ L := by
  refine f.induction_on ?_ ?_ ?_
  · intro a
    simpa only [aeval_C, Module.algebraMap_end_apply] using
      (show a • v ∈ L from L.smul_mem a hv)
  · intro u w hu hw
    rw [map_add, LinearMap.add_apply]
    exact L.add_mem hu hw
  · intro n a ih
    rw [pow_succ, ← mul_assoc, mul_comm, map_mul, aeval_X,
        mul_apply_eq_comp]
    exact h _ ih

theorem projectPolynomial (h : ∀ v, q (A v) = B (q v))
    (f : R[X]) (v : V) : q (aeval A f v) = aeval B f (q v) := by
  refine f.induction_on ?_ ?_ ?_
  · intro a
    simp [Module.algebraMap_end_apply]
  · intro u w hu hw
    rw [map_add, LinearMap.add_apply, map_add, hu, hw, map_add, LinearMap.add_apply]
  · intro n a ih
    rw [pow_succ, ← mul_assoc, mul_comm, map_mul (aeval A), map_mul (aeval B), aeval_X, aeval_X,
        mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

/-- The ambient and complementary lattices can be different.
No hypothesis that the logarithm lattice splits is used. -/
theorem killComplement [Module.Free R W] [Module.Finite R W]
    (h : ∀ v ∈ L, A v ∈ L) (hq : ∀ v, q (A v) = B (q v))
    {v : V} (hv : v ∈ L) :
    aeval A B.charpoly v ∈ L ⊓ LinearMap.ker q := by
  refine ⟨stablePolynomial A L h _ hv, ?_⟩
  change q (aeval A B.charpoly v) = 0
  rw [projectPolynomial A B q hq, B.aeval_self_charpoly]
  rfl
end Detector

#print axioms stablePolynomial
#print axioms projectPolynomial
#print axioms killComplement
end Uniformity.Margin
