import frey_mazur.formal.Tables
import frey_mazur.formal.Pairing

set_option autoImplicit false
noncomputable section
namespace Coleman.Presentation
open AV AV.Power AV.Power.Zarhin Coleman.Union Tables Module MvPolynomial
open UniformBombieriLang.UniformPoints.PointBounds

def Inputs (g : ℕ) : Prop :=
  ∃ (m b N s : ℕ) (Bnd : ℕ → ℕ), 2 < m ∧ ∀ (K : Type) [Field K] [NumberField K],
    ∃ (D : Adjoint K) (T : Fin b → Set (Poly (AlgebraicClosure K) N)),
      (∀ i, ∀ f ∈ T i, totalDegree f ≤ s) ∧ (∀ i, Forms.Hyperbolic (T i)) ∧
      Coleman.Level.Capped Bnd {x | ∀ f ∈ equations (copies ((m ^ (16*g))^4) T), eval x f = 0} ∧
      (∀ n, n ≤ (m ^ (16*g))^4 → Nonempty (Selected D T g m n)) ∧
      (∀ A : AV K, Nonempty (Polarizable D A)) ∧
      (∀ Z : AV K, Nonempty (D.Pol Z) → Nonempty (Pairing.Principal D Z m))

theorem Inputs.pairing {g : ℕ} (h : Inputs g) : Pairing.Inputs g := by
  obtain ⟨m,b,N,s,Bnd,hm,all⟩ := h
  let M := (m ^ (16*g))^4
  refine ⟨m,N+1,N+1+(b*M.factorial+s),Bnd,hm,?_⟩
  intro K _ _
  obtain ⟨D,T,bound,hyp,cap,sel,pol,pp⟩ := all K
  refine ⟨D,equations (copies M T),Nat.le_add_right _ _,
    fun f hf => (Union.degree (T := copies M T)
      (fun i => bound ((tag b M).symm i).1) f hf).trans (Nat.le_add_left _ _),
    Union.hyperbolic (fun i => hyp ((tag b M).symm i).1),cap,?_,pol,pp⟩
  intro n hn
  obtain ⟨B⟩ := sel n hn
  exact ⟨B.fine hn bound hyp⟩

#print axioms Inputs.pairing
theorem coleman {g : ℕ} (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Pairing.coleman h.pairing deg

theorem tate {g : ℕ} (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Pairing.tate h.pairing deg

#print axioms coleman
#print axioms tate
end Coleman.Presentation
end
