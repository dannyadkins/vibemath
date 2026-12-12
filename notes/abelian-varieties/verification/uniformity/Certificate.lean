import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic

/- A coefficient field, variables and equation labels can all be infinite.
   The geometric input to 'certificate' is the absence of a solution over
   every field extension. No finite bound is assumed. -/
namespace EffectiveUniformity
open MvPolynomial
variable {k σ ι : Type} [Field k]
variable (eqs : ι → MvPolynomial σ k)

theorem certificate
    (impossible : ∀ (L : Type) [Field L] [Algebra k L] (x : σ → L),
      (∀ i, aeval x (eqs i) = 0) → False) :
    ∃ (s : Finset ι) (c : ι → MvPolynomial σ k), ∑ i ∈ s, c i * eqs i = 1 := by
  classical
  let I : Ideal (MvPolynomial σ k) := Ideal.span (Set.range eqs)
  have whole : I = ⊤ := by
    by_contra h
    obtain ⟨M,hM,hIM⟩ := Ideal.exists_le_maximal I h
    let := Ideal.Quotient.field M
    let q := Ideal.Quotient.mkₐ k M
    let x := fun i : σ => q (X i)
    have E : aeval x = q := MvPolynomial.algHom_ext (fun i => aeval_X x i)
    apply impossible _ x
    intro i
    rw [E]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span (Set.mem_range_self i)))
  have one := (Ideal.eq_top_iff_one I).mp whole
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp one
  exact ⟨c.support, c, hc⟩

theorem excludes {s : Finset ι} {c : ι → MvPolynomial σ k}
    (w : ∑ i ∈ s, c i * eqs i = 1)
    {L : Type} [Field L] [Algebra k L] (x : σ → L)
    (hx : ∀ i ∈ s, aeval x (eqs i) = 0) : False := by
  have h := congrArg (aeval x) w
  rw [map_sum, map_one, Finset.sum_eq_zero (fun i hi => by rw [map_mul, hx i hi, mul_zero])] at h
  exact zero_ne_one h

/-- A filtration by finite search stages eventually contains a refutation.
    A stage may mix constraints on many different points. -/
theorem finiteStage
    (impossible : ∀ (L : Type) [Field L] [Algebra k L] (x : σ → L),
      (∀ i, aeval x (eqs i) = 0) → False)
    (stage : ι → ℕ) :
    ∃ n : ℕ, ∀ (L : Type) [Field L] [Algebra k L] (x : σ → L),
      (∀ i, stage i ≤ n → aeval x (eqs i) = 0) → False := by
  obtain ⟨s,c,h⟩ := certificate eqs impossible
  refine ⟨s.sup stage, ?_⟩
  intro L f a x hx
  exact excludes eqs h x (fun i hi => hx i (Finset.le_sup (f := stage) hi))

#print axioms certificate
#print axioms excludes
#print axioms finiteStage
end EffectiveUniformity
