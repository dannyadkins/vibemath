import frey_mazur.formal.Zariski
import frey_mazur.formal.Siegel

set_option autoImplicit false
noncomputable section
namespace Coleman.Criterion
open AV AV.Change Model Period Riemann Constants Differentiation
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix

variable {K : Type} [Field K] [NumberField K] [Algebra (AlgebraicClosure K) ℂ]

def Dimension (K : Type) [Field K] [NumberField K] [Algebra (AlgebraicClosure K) ℂ] : Prop :=
  ∀ {A B : AV K} (Q : GraphMap.Map A B), Zariski.Small Q.graph

structure Forms (K : Type) [Field K] [NumberField K] [Algebra (AlgebraicClosure K) ℂ] where
  M : ∀ A : AV K, Rect (d A) (d A)
  skew : ∀ A, (M A)ᵀ = - M A
  symm : ∀ A x y, real (M A) x (J A y) = real (M A) y (J A x)
  pos : ∀ A x, x ≠ 0 → 0 < real (M A) x (J A x)
  gal : ∀ n : ℕ, 0 < n → ∀ σ : Gal K, ∃ c : Values.W → Values.W,
    ∀ (A : AV K) (x y : A.Points), n • x = 0 → n • y = 0 →
      PeriodForm.evaluate A (M A) n (action A σ x) (action A σ y) =
        c (PeriodForm.evaluate A (M A) n x y)

def hodge (h : Dimension K) (D : Forms K) : Hodge.System K where
  H A := ⟨J A,square A,D.M A,D.skew A,D.symm A,D.pos A⟩
  linear f := intertwine f
  algebraic F p l := Zariski.algebraic ⟨F,p,l⟩ (h _)
  gal := D.gal

open UniformBombieriLang.UniformPoints.PointBounds Module

def Inputs (g : ℕ) : Prop :=
  ∃ (m t N : ℕ) (T : Fin t → Set (Poly (AlgebraicClosure ℚ) N)),
    2 < m ∧ (∀ i, Coleman.Forms.Hyperbolic (T i)) ∧
    ∀ (K : Type) [Field K] [NumberField K], ∃ (_ : Algebra (AlgebraicClosure K) ℂ)
      (h : Dimension K) (D : Forms K), Nonempty
        (Siegel.Charts (hodge h D) (fun i => Constants.transfer (Constants.closure K) (T i)) g m)

theorem Inputs.siegel {g : ℕ} (h : Inputs g) : Siegel.Inputs g := by
  obtain ⟨m,t,N,T,hm,hyp,all⟩ := h
  refine ⟨m,t,N,T,hm,hyp,?_⟩
  intro K _ _
  obtain ⟨alg,j,D,charts⟩ := all K
  exact ⟨alg,hodge j D,charts⟩

#print axioms hodge
#print axioms Inputs.siegel

theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Siegel.coleman input h.siegel deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Siegel.tate input h.siegel deg

#print axioms coleman
#print axioms tate
end Coleman.Criterion
end
