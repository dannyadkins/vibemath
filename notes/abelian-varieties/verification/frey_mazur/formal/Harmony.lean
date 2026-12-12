import frey_mazur.formal.Hodge
import frey_mazur.formal.Construction

set_option autoImplicit false
noncomputable section
namespace Coleman.Harmony
open AV AV.Power Model Period Construction
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
variable {K : Type} [Field K] [NumberField K] [Algebra (AlgebraicClosure K) ℂ]
    (S : Hodge.System K)

def data : Construction.Data K where
  form := S.start
  gal A B p hp σ x y u v eq := by
    obtain ⟨c,h⟩ := S.gal p hp.pos σ
    exact (h A _ _ x.property y.property).trans
      ((congrArg c eq).trans (h B _ _ u.property v.property).symm)
  rational {A B} q := by
    obtain ⟨r,D,hd,h⟩ := S.adjoint q
    exact ⟨r,D,hd,PeriodForm.scaled (S.H A).M (q := q) (r := r) (S.H B).M h⟩

theorem positive : (data S).Trace := S.trace

def cone := (data S).cone (positive S)

#print axioms data
#print axioms positive
#print axioms cone

open Tables Constants UniformBombieriLang.UniformPoints.PointBounds Module

def Inputs (g : ℕ) : Prop :=
  ∃ (m b N : ℕ) (T : Fin b → Set (Poly (AlgebraicClosure ℚ) N)),
    2 < m ∧ (∀ i, Forms.Hyperbolic (T i)) ∧
    ∀ (K : Type) [Field K] [NumberField K], ∃ (_ : Algebra (AlgebraicClosure K) ℂ)
      (S : Hodge.System K), ∀ n, n ≤ (m ^ (16*g))^4 →
        Nonempty (Selected (cone S).family.adjoint
          (fun i => Constants.transfer (Constants.closure K) (T i)) g m n)

theorem Inputs.construction {g : ℕ} (h : Inputs g) : Construction.Inputs g := by
  obtain ⟨m,b,N,T,hm,hyp,all⟩ := h
  refine ⟨m,b,N,T,hm,hyp,?_⟩
  intro K _ _
  obtain ⟨alg,U,sel⟩ := all K
  exact ⟨data U,positive U,sel⟩

theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Construction.coleman input h.construction deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Construction.tate input h.construction deg

#print axioms Inputs.construction
#print axioms coleman
#print axioms tate
end Coleman.Harmony
end
