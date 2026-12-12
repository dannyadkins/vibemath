import frey_mazur.formal.Structure

set_option autoImplicit false
noncomputable section
namespace Coleman.Independent
open scoped TensorProduct
open Module
variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra K L] {ι : Type}

theorem point [IsAlgClosed K] [IsDomain R] [Algebra.FiniteType K R] {x : R} (hx : x ≠ 0) :
    ∃ f : R →ₐ[K] K, f x ≠ 0 := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  have e : (⊥ : Ideal R).jacobson = ⊥ := by
    rw [← Ideal.radical_eq_jacobson]
    exact (inferInstance : (⊥ : Ideal R).IsPrime).isRadical.radical
  obtain ⟨m,⟨_,hm⟩,h⟩ := Ideal.eq_jacobson_iff_notMem.mp e x hx
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  let i := AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨i.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m),?_⟩
  change i.symm (Ideal.Quotient.mk m x) ≠ 0
  rw [Ne,map_eq_zero_iff _ i.symm.injective,Ideal.Quotient.eq_zero_iff_mem]
  exact h

def test (f : R →ₐ[K] K) : R ⊗[K] L →ₐ[K] L :=
  Algebra.TensorProduct.lift ((Algebra.ofId K L).comp f) (.id _ _)
    (fun _ _ => Commute.all _ _)

theorem repr (b : Basis ι K L) (i : ι) (f : R →ₐ[K] K) (x : R ⊗[K] L) :
    b.repr (test f x) i = f ((b.baseChange R).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a l =>
    rw [Basis.baseChange_repr_tmul]
    change b.repr (algebraMap K L (f a) * l) i = _
    rw [← Algebra.smul_def,map_smul,Finsupp.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  | add a b ha hb => simp only [map_add,Finsupp.add_apply,ha,hb]

theorem detect (b : Basis ι K L) (x : R ⊗[K] L) (hx : x ≠ 0) :
    ∃ r : R, r ≠ 0 ∧ ∀ f : R →ₐ[K] K, f r ≠ 0 → test f x ≠ 0 := by
  have ne : ∃ i, (b.baseChange R).repr x i ≠ 0 := by
    by_contra! h
    apply hx
    apply (b.baseChange R).repr.injective
    rw [map_zero]
    ext i
    exact h i
  obtain ⟨i,hi⟩ := ne
  refine ⟨_,hi,fun f hf e => hf ?_⟩
  rw [← repr b i f x,e,map_zero,Finsupp.zero_apply]

theorem domain [IsAlgClosed K] [IsDomain R] [Algebra.FiniteType K R] :
    IsDomain (R ⊗[K] L) := by
  let b := Module.Free.chooseBasis K L
  have : NoZeroDivisors (R ⊗[K] L) := by
    constructor
    intro x y eq
    by_contra! ne
    obtain ⟨r,hr,er⟩ := detect b x ne.1
    obtain ⟨s,hs,es⟩ := detect b y ne.2
    obtain ⟨f,hf⟩ := point (K := K) (mul_ne_zero hr hs)
    rw [map_mul,mul_ne_zero_iff] at hf
    exact mul_ne_zero (er f hf.1) (es f hf.2) (by rw [← map_mul,eq,map_zero])
  exact NoZeroDivisors.to_isDomain _

#print axioms point
#print axioms domain

end Coleman.Independent
end
