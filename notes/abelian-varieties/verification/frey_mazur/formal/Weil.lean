import frey_mazur.formal.Positive
import frey_mazur.formal.Dual

set_option autoImplicit false
noncomputable section
namespace Coleman.Weil
open AV AV.Change AV.Power Model Module _root_.Coleman.Dual
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [NumberField K] {A : AV K}
    {H : Family K} {m : ℕ}

def PositiveTrace (a : Data A) : Prop :=
  ∃ T : A.geometric.EndRing →+ ℤ, ∀ x y, Rel a a x y → x ≠ 0 → 0 < T (x * y)

structure Principal (H : Family K) (A : AV K) (m : ℕ) where
  a : H.label A
  prod : H.label (X A)
  product : IsProduct (H.data a) (H.data prod)
  dual : Admits (H.data a)
  trace : PositiveTrace (H.data a)
  desc : Descend H (X A) m prod

def Principal.positive (h : Principal H A m) : Positive.Principal H.adjoint A m := by
  let E := Uniformization.betti A
  let t := h.trace.choose
  have p := h.trace.choose_spec
  refine ⟨h.a,h.prod,h.product.axes,⟨t,h.dual.dagger E,h.dual.iff_dagger E,?_⟩,
    fun σ _ _ e => Rel.galois e σ, fun q _ gt => ⟨Dual.weil E h.product h.dual h.desc q gt⟩⟩
  exact fun u nz => p u _ ((h.dual.iff_dagger E u _).mpr rfl) nz

#print axioms Principal.positive
open AV.Power.Zarhin Tables Constants UniformBombieriLang.UniformPoints.PointBounds
def Inputs (g : ℕ) : Prop :=
  ∃ (m b N : ℕ) (T : Fin b → Set (Poly (AlgebraicClosure ℚ) N)),
    2 < m ∧ (∀ i, Forms.Hyperbolic (T i)) ∧
    ∀ (K : Type) [Field K] [NumberField K], ∃ (H : Family K),
      (∀ n, n ≤ (m ^ (16*g))^4 →
        Nonempty (Selected H.adjoint (fun i => Constants.transfer (Constants.closure K) (T i)) g m n)) ∧
      (∀ A : AV K, Nonempty (Polarizable H.adjoint A)) ∧
      (∀ Z : AV K, Nonempty (H.label Z) → Nonempty (Principal H Z m))

theorem Inputs.positive {g : ℕ} (h : Inputs g) : Positive.Inputs g := by
  obtain ⟨m,b,N,T,hm,hyp,all⟩ := h
  refine ⟨m,b,N,T,hm,hyp,?_⟩
  intro K _ _
  obtain ⟨D,sel,pol,pp⟩ := all K
  exact ⟨D.adjoint,sel,pol,fun Z hZ => ⟨(pp Z hZ).some.positive⟩⟩

#print axioms Inputs.positive
theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Positive.coleman input h.positive deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Positive.tate input h.positive deg

#print axioms coleman
#print axioms tate
end Coleman.Weil
end
