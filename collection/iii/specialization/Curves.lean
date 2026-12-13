import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith

/-! Algebra in the finite test, the fixed-part obstruction and the depth recursion. -/
namespace Uniformity.Curves
open scoped commutatorElement

section Detection
variable {G Q : Type*} [Group G] [Group Q]

/-- An arithmetic specialization can surject onto a finite test even if it is
proper. The discrepancy of two commutators lies in the derived group as well
as in the kernel. A target subgroup J may contain the closure of H'. -/
theorem liftDerived (f : G →* Q) (B H J : Subgroup G)
    (hper : ⁅H,H⁆ ≤ J)
    (hsmall : commutator G ⊓ f.ker ≤ J)
    (hcover : B.map f ≤ H.map f) : ⁅B,B⁆ ≤ J := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  obtain ⟨a,ha,ha'⟩ := hcover (show f x ∈ B.map f from ⟨x,hx,rfl⟩)
  obtain ⟨b,hb,hb'⟩ := hcover (show f y ∈ B.map f from ⟨y,hy,rfl⟩)
  have hcomm (s t : G) : ⁅s,t⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top s) (Subgroup.mem_top t)
  have hd : ⁅x,y⁆ * ⁅a,b⁆⁻¹ ∈ J := by
    refine hsmall ⟨(commutator G).mul_mem (hcomm x y)
       ((commutator G).inv_mem (hcomm a b)),?_⟩
    change f _ = 1
    rw [map_mul,map_inv,map_commutatorElement,map_commutatorElement,ha',hb',mul_inv_cancel]
  have hj := hper (Subgroup.commutator_mem_commutator ha hb)
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using J.mul_mem hd hj
end Detection

section FixedPart
variable {K V W R : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup R] [Module K R]

/-- An absolute moving ideal missing from the pure kernel factors through
the complementary image. This version includes the intertwining equality. -/
theorem fixedFactor (p : V →ₗ[K] W) (q : V →ₗ[K] R)
    (ker : LinearMap.ker q ≤ LinearMap.ker p)
    (surj : Function.Surjective p)
    (tv : V →ₗ[K] V) (tw : W →ₗ[K] W) (tr : R →ₗ[K] R)
    (hp : ∀ v, p (tv v) = tw (p v))
    (hq : ∀ v, q (tv v) = tr (q v))
    (a : R →ₗ[K] V) (ha : ∀ v, q (a (q v)) = q v) :
    ∃ b : R →ₗ[K] W, (∀ v, b (q v) = p v) ∧ Function.Surjective b ∧
        (∀ v, b (tr (q v)) = tw (b (q v))) := by
  let b := p.comp a
  have hb (v : V) : b (q v) = p v := by
    have h : a (q v) - v ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker,map_sub,ha,sub_self]
    have hx := LinearMap.mem_ker.mp (ker h)
    rw [map_sub,sub_eq_zero] at hx
    exact hx
  refine ⟨b,hb,?_,?_⟩
  · intro w
    obtain ⟨v,rfl⟩ := surj w
    exact ⟨q v,hb v⟩
  · intro v
    rw [← hq, hb, hb, hp]
end FixedPart

/-- The mixed-modulus recursion leaves room for the matrix commutator error
and for replacing commutator inputs at the previously reached precision. -/
theorem depth (t c : ℕ) (h : 12*c+32 ≤ t) :
    let i := t/2-c
    let j := (t+1)/2
    let u := (5*t+3)/4
    i+j+c=t ∧ i≤j ∧ i≥1 ∧ u+2≤i+j+i ∧ u≤t+i ∧ t<u := by
  dsimp
  omega

#print axioms liftDerived
#print axioms fixedFactor
#print axioms depth
end Uniformity.Curves
