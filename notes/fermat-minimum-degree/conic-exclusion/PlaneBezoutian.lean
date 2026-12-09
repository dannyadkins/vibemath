import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.Tactic

namespace FermatPlaneBezoutian

open MvPolynomial

/-- A divided difference in the two indeterminates, integral over the
coefficient ring and specializing to the two partial derivatives. -/
theorem polynomial_differences {R : Type*} [CommRing R] (w : Fin 2 → R)
    (f : MvPolynomial (Fin 2) R) :
    ∃ a b : MvPolynomial (Fin 2) R,
      f - C (eval w f) = (X 0 - C (w 0)) * a + (X 1 - C (w 1)) * b ∧
      eval w a = eval w (pderiv 0 f) ∧ eval w b = eval w (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, 0, by simp, by simp, by simp⟩
  | add f g hf hg =>
    obtain ⟨a,b,h,ha,hb⟩ := hf
    obtain ⟨c,d,k,hc,hd⟩ := hg
    refine ⟨a+c,b+d,?_,by simp [ha,hc],by simp [hb,hd]⟩
    simp only [map_add]
    linear_combination h + k
  | mul_X f i ih =>
    obtain ⟨a,b,h,ha,hb⟩ := ih
    rcases (show ∀ j : Fin 2, j=0 ∨ j=1 by decide) i with rfl | rfl
    · refine ⟨a*X 0+C (eval w f), b*X 0, ?_, ?_, ?_⟩
      · simp only [map_mul,eval_X]
        linear_combination X 0 * h
      · simp [ha, add_comm, mul_comm]
      · simp [hb, mul_comm]
    · refine ⟨a*X 1, b*X 1+C (eval w f), ?_, ?_, ?_⟩
      · simp only [map_mul,eval_X]
        linear_combination X 1 * h
      · simp [ha, mul_comm]
      · simp [hb, add_comm, mul_comm]

/-- One integral polynomial separates a given simultaneous root from
every different simultaneous root over any field, with the Jacobian as
its exact value at the chosen root. No affine projection is involved. -/
theorem separator {R : Type*} [CommRing R] (w : Fin 2 → R)
    (f g : MvPolynomial (Fin 2) R) (hf : eval w f = 0) (hg : eval w g = 0) :
    ∃ D : MvPolynomial (Fin 2) R,
      eval w D = eval w (pderiv 0 f) * eval w (pderiv 1 g) -
        eval w (pderiv 1 f) * eval w (pderiv 0 g) ∧
      ∀ (S : Type) [Field S] (φ : R →+* S) (v : Fin 2 → S),
        eval₂ φ v f = 0 → eval₂ φ v g = 0 → v ≠ φ ∘ w → eval₂ φ v D = 0 := by
  obtain ⟨a,b,h,ha,hb⟩ := polynomial_differences w f
  obtain ⟨c,d,k,hc,hd⟩ := polynomial_differences w g
  refine ⟨a*d-b*c, by simp [ha,hb,hc,hd], ?_⟩
  intro S _ φ v vf vg ne
  let ψ := eval₂Hom φ v
  have row (P u z : MvPolynomial (Fin 2) R) (hw : eval w P=0)
      (hv : eval₂ φ v P=0)
      (e : P-C (eval w P)=(X 0-C (w 0))*u+(X 1-C (w 1))*z) :
      0 = (v 0-φ (w 0))*ψ u+(v 1-φ (w 1))*ψ z := by
    have hh := congrArg ψ e
    simpa [ψ, hw, hv] using hh
  have r := row f a b hf vf h
  have s := row g c d hg vg k
  change ψ (a*d-b*c)=0
  simp only [map_sub,map_mul]
  by_contra nz
  apply ne
  funext i
  rcases (show ∀ j : Fin 2, j=0 ∨ j=1 by decide) i with rfl | rfl
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (v 0-φ (w 0))*(ψ a*ψ d-ψ b*ψ c)=0 by
      linear_combination -(ψ d)*r + (ψ b)*s)).resolve_right nz
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (v 1-φ (w 1))*(ψ a*ψ d-ψ b*ψ c)=0 by
      linear_combination (ψ c)*r - (ψ a)*s)).resolve_right nz

private noncomputable def tangent {R : Type*} [CommRing R] (f h : MvPolynomial (Fin 2) R) :=
  pderiv 1 f * pderiv 0 h - pderiv 0 f * pderiv 1 h

/-- Compress the Jacobian of a power equation to an expression of
bounded degree modulo the equations, in any characteristic. -/
theorem power_jacobian {R : Type*} [CommRing R] (f a b : MvPolynomial (Fin 2) R) (n : ℕ) :
    let u := X (R := R) (0 : Fin 2)
    let h := u^n*b-a
    u*b*tangent f h =
      n*a*b*pderiv 1 f + u*a*tangent f b - u*b*tangent f a +
        h*(n*b*pderiv 1 f + u*tangent f b) := by
  cases n with
  | zero => simp [tangent, map_sub]; ring
  | succ n =>
    simp only [tangent, map_sub, pderiv_mul, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.add_one_sub_one,
      mul_one, mul_zero, zero_mul, zero_add, Nat.cast_succ]
    rw [pow_succ]
    ring

/-- Coefficientwise trace of a separator descends it to the base ring.
The trace-integrality premise applies to arbitrary weights in the
codifferent. The two point coordinates may have the same projections
as other conjugate points. -/
theorem trace_interpolates {R O K L E : Type} [CommRing R] [CommRing O]
    [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E] [IsAlgClosed E]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (r : R →+* K) (ι : O →+* L) (D : MvPolynomial (Fin 2) O)
    (z : L) (τ : L →ₐ[K] E) (v : Fin 2 → E)
    (lift : ∀ a : O, ∃ c : R, r c = Algebra.trace K L (z * ι a))
    (van : ∀ σ : L →ₐ[K] E, σ ≠ τ → eval₂ (σ.toRingHom.comp ι) v D = 0) :
    ∃ P : MvPolynomial (Fin 2) R,
      eval₂ ((algebraMap K E).comp r) v P = τ z * eval₂ (τ.toRingHom.comp ι) v D := by
  classical
  choose c hc using lift
  refine ⟨∑ m ∈ D.support, monomial m (c (D.coeff m)), ?_⟩
  simp only [eval₂_sum, eval₂_monomial, RingHom.comp_apply, hc,
    trace_eq_sum_embeddings E, Finset.sum_mul]
  rw [Finset.sum_comm]
  have row (σ : L →ₐ[K] E) :
      (∑ m ∈ D.support, σ (z * ι (D.coeff m)) * m.prod (fun i j => v i ^ j)) =
      σ z * eval₂ (σ.toRingHom.comp ι) v D := by
    rw [eval₂_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp [Finsupp.prod, mul_assoc]
  simp_rw [row]
  exact Finset.sum_eq_single τ (fun σ _ ne => by rw [van σ ne, mul_zero])
    (fun h => (h (Finset.mem_univ τ)).elim)

/-- Every codifferent weight times the Jacobian is in the actual
two-coordinate order. This works over a local or global base ring. -/
theorem jacobian_times_trace_dual {R O K L E : Type} [CommRing R] [CommRing O]
    [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E] [IsAlgClosed E]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (b : R →+* O) (r : R →+* K) (ι : O →+* L) (τ : L →ₐ[K] E)
    (base : ι.comp b = (algebraMap K L).comp r) (w : Fin 2 → O)
    (gen : Function.Injective (fun σ : L →ₐ[K] E => fun i => σ (ι (w i))))
    (f g : MvPolynomial (Fin 2) R)
    (hf : eval w (map b f) = 0) (hg : eval w (map b g) = 0)
    (z : L) (lift : ∀ x : O, ∃ c : R, r c = Algebra.trace K L (z * ι x)) :
    ∃ P : MvPolynomial (Fin 2) R, ι (eval₂ b w P) =
      z * ι (eval w (pderiv 0 (map b f))*eval w (pderiv 1 (map b g)) -
        eval w (pderiv 1 (map b f))*eval w (pderiv 0 (map b g))) := by
  obtain ⟨D, diag, off⟩ := separator w (map b f) (map b g) hf hg
  let v := fun i => τ (ι (w i))
  have scalar (σ : L →ₐ[K] E) :
      (σ.toRingHom.comp ι).comp b = (algebraMap K E).comp r := by
    ext a
    change σ ((ι.comp b) a) = _
    rw [base]
    exact σ.commutes _
  have transport (P : MvPolynomial (Fin 2) R) :
      (τ.toRingHom.comp ι) (eval₂ b w P) = eval₂ ((algebraMap K E).comp r) v P := by
    rw [hom_eval₂, scalar]
    rfl
  have same (σ : L →ₐ[K] E) (P : MvPolynomial (Fin 2) R) :
      eval₂ (σ.toRingHom.comp ι) v (map b P) = (τ.toRingHom.comp ι) (eval w (map b P)) := by
    rw [← eval₂_eq_eval_map, transport]
    change eval₂Hom _ v (map b P) = _
    rw [eval₂Hom_map_hom, scalar]
    rfl
  have van (σ : L →ₐ[K] E) (ne : σ ≠ τ) : eval₂ (σ.toRingHom.comp ι) v D = 0 := by
    apply off E _ v
    · rw [same, hf, map_zero]
    · rw [same, hg, map_zero]
    · intro eq
      exact ne (gen eq.symm)
  obtain ⟨P,hP⟩ := trace_interpolates r ι D z τ v lift van
  refine ⟨P, τ.injective ?_⟩
  rw [map_mul, ← diag]
  change (τ.toRingHom.comp ι) (eval₂ b w P) = τ z * (τ.toRingHom.comp ι) (eval w D)
  rw [transport, hP, map_eval, ← eval₂_eq_eval_map]
  rfl

open scoped nonZeroDivisors

/-- An integral generating pair puts its plane Jacobian in the different
ideal itself. There is no assumption that one of the two coordinates
generates the residue field or the field of fractions. -/
theorem jacobian_mem_different (A K L B : Type) [CommRing A] [Field K] [Field L]
    [CommRing B] [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsDomain A] [IsFractionRing A K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
    [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [IsFractionRing B L]
    (w : Fin 2 → B) (gen : Algebra.adjoin K (Set.range (fun i => algebraMap B L (w i))) = ⊤)
    (f g : MvPolynomial (Fin 2) A) (hf : eval w (map (algebraMap A B) f) = 0)
    (hg : eval w (map (algebraMap A B) g) = 0) :
    eval w (pderiv 0 (map (algebraMap A B) f)) * eval w (pderiv 1 (map (algebraMap A B) g)) -
      eval w (pderiv 1 (map (algebraMap A B) f)) * eval w (pderiv 0 (map (algebraMap A B) g))
      ∈ differentIdeal A B := by
  classical
  let J := eval w (pderiv 0 (map (algebraMap A B) f)) * eval w (pderiv 1 (map (algebraMap A B) g)) -
    eval w (pderiv 1 (map (algebraMap A B) f)) * eval w (pderiv 0 (map (algebraMap A B) g))
  let τ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have inject : Function.Injective (fun σ : L →ₐ[K] AlgebraicClosure K =>
      fun i => σ (algebraMap B L (w i))) := by
    intro σ η e
    apply AlgHom.ext_of_adjoin_eq_top gen
    rintro _ ⟨i,rfl⟩
    exact congrFun e i
  have hJ : algebraMap B L J ∈ (differentIdeal A B : FractionalIdeal B⁰ L) := by
    rw [coeIdeal_differentIdeal A K L B, FractionalIdeal.mem_inv_iff
      (FractionalIdeal.dual_ne_zero A K one_ne_zero)]
    intro z hz
    have lift (x : B) : ∃ c : A, algebraMap A K c = Algebra.trace K L (z * algebraMap B L x) := by
      exact (FractionalIdeal.mem_dual one_ne_zero).mp hz _
        ((FractionalIdeal.mem_one_iff B⁰).mpr ⟨x,rfl⟩)
    have base := (IsScalarTower.algebraMap_eq A B L).symm.trans (IsScalarTower.algebraMap_eq A K L)
    obtain ⟨P,value⟩ := jacobian_times_trace_dual (algebraMap A B) (algebraMap A K)
      (algebraMap B L) τ base w inject f g hf hg z lift
    exact (FractionalIdeal.mem_one_iff B⁰).mpr ⟨eval₂ (algebraMap A B) w P, by
      rw [mul_comm]; exact value⟩
  obtain ⟨a,ha,e⟩ := (FractionalIdeal.mem_coeIdeal B⁰).mp hJ
  change J ∈ differentIdeal A B
  rwa [← IsFractionRing.injective B L e]

#print axioms jacobian_mem_different
#print axioms power_jacobian
#print axioms polynomial_differences
#print axioms separator
#print axioms trace_interpolates
#print axioms jacobian_times_trace_dual
end FermatPlaneBezoutian
