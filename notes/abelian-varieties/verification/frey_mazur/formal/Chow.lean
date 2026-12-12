import frey_mazur.formal.BoundedDim
import frey_mazur.formal.Vanish
import frey_mazur.formal.Criterion

set_option autoImplicit false
noncomputable section
namespace Coleman.Chow
open AlgebraicGeometry CategoryTheory AV GraphMap
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K]

section
variable [CharZero K] [Algebra (AlgebraicClosure K) ℂ] {A B : AV K} (Q : Map A B)

theorem dimension : Zariski.Small Q := by
  apply BoundedDim.closed B.geometric.G.X.hom
  intro R v hv w
  exact Vanish.on_hull Q v w

theorem algebraic : ∃ f : A.geometric.Hom B.geometric, Cross.action f = Q.F :=
  Zariski.algebraic Q (dimension Q.graph)

#print axioms dimension
#print axioms algebraic
end

open UniformBombieriLang.UniformPoints.PointBounds Module Model

theorem graph (K : Type) [Field K] [NumberField K] [Algebra (AlgebraicClosure K) ℂ] :
    Criterion.Dimension K := fun Q => dimension Q.graph

def Inputs (g : ℕ) : Prop :=
  ∃ (m t N : ℕ) (T : Fin t → Set (Constants.Poly (AlgebraicClosure ℚ) N)),
    2 < m ∧ (∀ i, Forms.Hyperbolic (T i)) ∧
    ∀ (K : Type) [Field K] [NumberField K], ∃ (_ : Algebra (AlgebraicClosure K) ℂ)
      (D : Criterion.Forms K), Nonempty
        (Siegel.Charts (Criterion.hodge (graph K) D)
          (fun i => Constants.transfer (Constants.closure K) (T i)) g m)

theorem Inputs.criterion {g : ℕ} (h : Inputs g) : Criterion.Inputs g := by
  obtain ⟨m,t,N,T,hm,hyp,all⟩ := h
  refine ⟨m,t,N,T,hm,hyp,?_⟩
  intro K _ _
  obtain ⟨alg,D,charts⟩ := all K
  exact ⟨alg,graph K,D,charts⟩

theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Criterion.coleman input h.criterion deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Criterion.tate input h.criterion deg

#print axioms graph
#print axioms Inputs.criterion
#print axioms coleman
#print axioms tate
end Coleman.Chow
end
