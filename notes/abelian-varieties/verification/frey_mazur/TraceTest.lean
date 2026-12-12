import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-! Second proof of the test-operator calculation.
Over ℤ use an integral basis of the saturated order. Over 𝔽ₚ use its
reductions. Only the determinant of its ordinary trace matrix matters. -/
namespace Coleman.TraceTest
open Module Matrix
variable {k V J : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  [Fintype J] [DecidableEq J]
variable (tr : Module.End k V →ₗ[k] k) (a : J → Module.End k V)

noncomputable def gram : Matrix J J k :=
  Matrix.of fun i j => tr (a i * a j)

/-- The integral test is constructed using a polynomial adjugate.
No scalar division or assumption on the characteristic is needed. -/
noncomputable def probe (φ : V →ₗ[k] k) (x : V) : Module.End k V :=
  ∑ i, ((gram tr a).cramer (fun j => φ (a j x)) i) • a i

theorem probe_mem (φ : V →ₗ[k] k) (x : V) :
    probe tr a φ x ∈ Submodule.span k (Set.range a) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem pair (φ : V →ₗ[k] k) (x : V) (s : Module.End k V)
    (hs : s ∈ Submodule.span k (Set.range a)) :
    tr (s * probe tr a φ x) = (gram tr a).det * φ (s x) := by
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨j,rfl⟩ := hs
    have h := congrFun (Matrix.mulVec_cramer (gram tr a) (fun i => φ (a i x))) j
    simp only [probe, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    simp only [mulVec, dotProduct, gram, of_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [gram, mul_comm] using h
  | zero => simp
  | add s t _ _ ih jh => rw [add_mul, map_add, ih, jh, LinearMap.add_apply, map_add, mul_add]
  | smul c s _ ih =>
    rw [smul_mul_assoc, map_smul, ih, LinearMap.smul_apply, map_smul, smul_eq_mul,
      smul_eq_mul, mul_left_comm]

/-- The vector test x ↦ P(x)v commutes with the entire order. -/
theorem intertwines (S : Subalgebra k (Module.End k V))
    (span : Submodule.span k (Set.range a) = S.toSubmodule)
    (sep : ∀ z ∈ S, (∀ b ∈ S, tr (b * z) = 0) → z = 0)
    (s : Module.End k V) (hs : s ∈ S) (φ : V →ₗ[k] k) (x v : V) :
    probe tr a φ (s x) v = s (probe tr a φ x v) := by
  have mem (y : V) : probe tr a φ y ∈ S := by
    change probe tr a φ y ∈ S.toSubmodule
    rw [← span]
    exact probe_mem tr a φ y
  have h : probe tr a φ (s x) - s * probe tr a φ x = 0 := by
    apply sep _ (S.sub_mem (mem _) (S.mul_mem hs (mem _)))
    intro b hb
    have hb' : b ∈ Submodule.span k (Set.range a) := by rw [span]; exact hb
    have hbs : b * s ∈ Submodule.span k (Set.range a) := by rw [span]; exact S.mul_mem hb hs
    rw [mul_sub, map_sub, ← mul_assoc, pair tr a φ _ _ hb', pair tr a φ _ _ hbs]
    exact sub_self _
  exact DFunLike.congr_fun (sub_eq_zero.mp h) v

section Residue
variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U]
variable (τ : Module.End F U →ₗ[F] F) (b : J → Module.End F U)

/-- Any vector whose entire family of tests lies in a scaled graph
has zero second coordinate. Neither irreducibility nor faithfulness
of the Galois representation is required. -/
theorem graph_zero {I : Type*} (φ : I → U →ₗ[F] F)
    (sep : ∀ y, (∀ i, φ i y = 0) → y = 0)
    (unit : (1 : Module.End F U) ∈ Submodule.span F (Set.range b))
    (good : (gram τ b).det ≠ 0)
    (f : Module.End F U) (orth : ∀ i, τ (f * b i) = 0)
    (t : F) (x y : U)
    (test : ∀ i v, probe τ b (φ i) y v = t • f (probe τ b (φ i) x v)) :
    y = 0 := by
  apply sep
  intro i
  have eq : probe τ b (φ i) y = t • (f * probe τ b (φ i) x) :=
    LinearMap.ext (test i)
  have h := pair τ b (φ i) y 1 unit
  rw [one_mul, eq, map_smul, one_apply_eq_self] at h
  have hz : τ (f * probe τ b (φ i) x) = 0 := by
    simp [probe, Finset.mul_sum, map_sum, orth]
  rw [hz, smul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left good
end Residue

#print axioms pair
#print axioms intertwines
#print axioms graph_zero
end Coleman.TraceTest
