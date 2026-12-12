import frey_mazur.formal.Chow
import frey_mazur.formal.Automorphy
import frey_mazur.formal.Adjust
import frey_mazur.formal.ByPeriod

set_option autoImplicit false
noncomputable section
namespace Coleman.Cubical
open AV AV.Change AV.ExtensionPoints Model Period Differentiation Multiplier
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ] {A : AV K}
local notation "Ω" => AlgebraicClosure K

structure Data (A : AV K) where
  β : A.Points → A.Points → Ω
  b : Values A ℂ → Values A ℂ → ℂ
  nz : ∀ u v, β u v ≠ 0
  equiv : ∀ σ : Gal K, ∀ u v, σ (β u v) = β (action A σ u) (action A σ v)
  ext : ∀ x y, b (includePt ℂ A x) (includePt ℂ A y) = algebraMap Ω ℂ (β x y)
  analytic : Nonempty (Seed (Universal.cover A) b)

theorem periods (A : AV K) (z : Holomorphic.V A) :
    Universal.cover A z = 0 ↔ ∃ w, (L A).toLinearEquiv (ByPeriod.v w) = z := by
  obtain ⟨x,rfl⟩ := (L A).surjective z
  rw [Universal.evaluate,(Cross.T A).period]
  exact exists_congr fun w => (L A).injective.eq_iff.symm

def realize (D : Data A) : Automorphy.Data A where
  β := D.β
  nz := D.nz
  equiv := D.equiv
  lift := by
    let S := D.analytic.some
    let h := ByPeriod.result S (L A).toLinearEquiv (periods A)
    exact Adjust.lift S h.choose _ _ D.ext h.choose_spec

#print axioms periods
#print axioms realize

open UniformBombieriLang.UniformPoints.PointBounds Module

def Inputs (g : ℕ) : Prop :=
  ∃ (m t N : ℕ) (T : Fin t → Set (Constants.Poly (AlgebraicClosure ℚ) N)),
    2 < m ∧ (∀ i, Forms.Hyperbolic (T i)) ∧
    ∀ (k : Type) [Field k] [NumberField k], ∃ (_ : Algebra (AlgebraicClosure k) ℂ)
      (D : ∀ A : AV k, Data A), Nonempty
        (Siegel.Charts (Criterion.hodge (Chow.graph k) (Automorphy.forms (fun A => realize (D A))))
          (fun i => Constants.transfer (Constants.closure k) (T i)) g m)

theorem Inputs.chow {g : ℕ} (h : Inputs g) : Chow.Inputs g := by
  obtain ⟨m,t,N,T,hm,hyp,all⟩ := h
  refine ⟨m,t,N,T,hm,hyp,?_⟩
  intro k _ _
  obtain ⟨alg,D,charts⟩ := all k
  exact ⟨alg,Automorphy.forms (fun A => realize (D A)),charts⟩

theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (k : Type) [Field k] [NumberField k],
      finrank ℚ k ≤ deg → ∀ A : AV k, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Chow.coleman input h.chow deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (k : Type) [Field k] [NumberField k],
      finrank ℚ k ≤ deg → ∀ A B : AV k, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Chow.tate input h.chow deg

#print axioms Inputs.chow
#print axioms coleman
#print axioms tate
end Coleman.Cubical
end
