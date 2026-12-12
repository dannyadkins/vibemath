import frey_mazur.formal.Presentation
import frey_mazur.formal.Constants

set_option autoImplicit false
noncomputable section
namespace Coleman.Charts
open AV AV.Power AV.Power.Zarhin Tables Module Constants
open UniformBombieriLang.UniformPoints.PointBounds

/-- The same affine charts over the algebraic numbers are used for every K.
There is no degree or finite generation requirement on the sets of equations. -/
def Inputs (g : ℕ) : Prop :=
  ∃ (m b N : ℕ) (T : Fin b → Set (Poly (AlgebraicClosure ℚ) N)),
    2 < m ∧ (∀ i, Forms.Hyperbolic (T i)) ∧
    ∀ (K : Type) [Field K] [NumberField K], ∃ (D : Adjoint K),
      (∀ n, n ≤ (m ^ (16*g))^4 →
        Nonempty (Selected D (fun i => Constants.transfer (Constants.closure K) (T i)) g m n)) ∧
      (∀ A : AV K, Nonempty (Polarizable D A)) ∧
      (∀ Z : AV K, Nonempty (D.Pol Z) → Nonempty (Pairing.Principal D Z m))

theorem Inputs.presentation {g : ℕ} (h : Inputs g) : Presentation.Inputs g := by
  obtain ⟨m,b,N,T,hm,hyp,all⟩ := h
  obtain ⟨s,S,sub,bd,hh⟩ := bounded hyp
  refine ⟨m,b,N,s,hm,?_⟩
  intro K _ _
  obtain ⟨D,sel,pol,pp⟩ := all K
  let e := Constants.closure K
  refine ⟨D,fun i => Constants.transfer e (S i),fun i => Constants.degree e (bd i),
    fun i => hyperbolic e (hh i),?_,pol,pp⟩
  intro n hn
  obtain ⟨B⟩ := sel n hn
  refine ⟨⟨B.index,B.basis,B.coord,?_,B.fixed,B.iso⟩⟩
  intro Y d u a f hf
  exact B.mem Y d u a f (Set.image_mono (sub _) hf)

#print axioms Inputs.presentation
theorem coleman {g : ℕ} (input : Count) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Presentation.coleman input h.presentation deg

theorem tate {g : ℕ} (input : Count) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Presentation.tate input h.presentation deg

#print axioms coleman
#print axioms tate
end Coleman.Charts
end
