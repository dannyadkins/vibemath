import frey_mazur.IntegralTate
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.LinearMap.End

namespace Coleman
open Module Matrix

section Residual
variable {k V J : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype J]

/-- The nonzero residual map can be chosen even if the trace on the
entire endomorphism algebra is degenerate modulo p. -/
theorem perpendicular_witness (E : Submodule k (Module.End k V)) [FiniteDimensional k E]
    (τ : Module.End k V →ₗ[k] k) (a : J → Module.End k V)
    (proper : Fintype.card J < Module.finrank k E) :
    ∃ f ∈ E, f ≠ (0 : Module.End k V) ∧ ∀ i, τ (f * a i) = 0 := by
  let L : E →ₗ[k] (J → k) :=
    { toFun := fun f j => τ (f.val * a j)
      map_add' := by intro x y; funext i; simp [add_mul]
      map_smul' := by intro r x; funext i; simp }
  have h : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_pi]; exact proper)
  obtain ⟨f,hker,nf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨f, f.property, fun h0 => nf (Subtype.ext h0),
    fun i => congrFun (LinearMap.mem_ker.mp hker) i⟩
end Residual

section Integral
variable {R J : Type*} [Ring R] [Fintype J] [DecidableEq J]

/-- Index rows by the argument z and columns by the unknown w in T(wz). -/
noncomputable def traceMatrix (T : R →+ ℤ) (a : J → R) : Matrix J J ℤ :=
  Matrix.of fun i j => T (a j * a i)

theorem trace_representative (T L : R →+ ℤ) (a : J → R)
    (span : Submodule.span ℤ (Set.range a) = ⊤)
    (D : ℕ) (div : (traceMatrix T a).det ∣ (D : ℤ)) :
    ∃ w : R, ∀ z, T (w * z) = D • L z := by
  obtain ⟨c,hc⟩ := div
  let b := fun i => L (a i)
  let v := (traceMatrix T a).cramer b
  let w := ∑ i, v i • a i
  have row (j : J) : T (w * a j) = (traceMatrix T a).det * L (a j) := by
    have h := congrFun (Matrix.mulVec_cramer (traceMatrix T a) b) j
    simp only [w, Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id]
    simp only [mulVec, dotProduct, traceMatrix, of_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [v,b,traceMatrix,mul_comm] using h
  refine ⟨c • w, fun z => ?_⟩
  have hz : z ∈ Submodule.span ℤ (Set.range a) := by rw [span]; trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    rw [smul_mul_assoc, map_zsmul, row, zsmul_eq_mul, nsmul_eq_mul, hc, mul_left_comm,
      mul_assoc, Int.cast_id]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, smul_add]
  | smul r x _ hx => rw [mul_smul_comm, map_zsmul, hx, map_zsmul, smul_comm]

/-- After extending the saturated-sublattice functional L there is no
further denominator assumption beyond divisibility by the discriminant. -/
theorem retraction_from_discriminant (T L : R →+ ℤ) (a : J → R)
    (span : Submodule.span ℤ (Set.range a) = ⊤)
    (D : ℕ) (div : (traceMatrix T a).det ∣ (D : ℤ))
    (e b i : R) (cyclic : ∀ x y, T (x * y) = T (y * x))
    (bb : b * b = b) (ei : e * i = i) (ib : i * b = i)
    (extend : ∀ x, b * x = x → x * b = x → L (i * x) = T x)
    (perfect : ∀ z, b * z = z → z * b = z →
      (∀ x, b * x = x → x * b = x → T (z * x) = 0) → z = 0) :
    ∃ w, (b * w * e) * i = D • b := by
  obtain ⟨w,rep⟩ := trace_representative T L a span D div
  exact ⟨w, trace_retraction e b i w D T cyclic bb ei ib
    (by intro x hx hy; rw [rep, extend x hx hy]) perfect⟩
end Integral

#print axioms perpendicular_witness
#print axioms trace_representative
#print axioms retraction_from_discriminant
end Coleman
