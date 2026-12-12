import frey_mazur.formal.Presentation
import frey_mazur.formal.Constants

set_option autoImplicit false
noncomputable section
namespace Coleman.Charts
open AV AV.Power AV.Power.Zarhin Tables Module Constants
open UniformBombieriLang.UniformPoints.PointBounds

/-- The bound is chosen *after* fixing the equations and the number of copies.
Only one field at a time is counted. No explicit growth bound is required. -/
def FixedCount : Prop :=
  ∀ (b N M : ℕ) (T : Fin b → Set (Poly (AlgebraicClosure ℚ) N)),
    (∀ i, Forms.Hyperbolic (T i)) →
      ∃ Bnd : ℕ → ℕ, ∀ (K : Type) [Field K] [NumberField K],
        Coleman.Level.Capped Bnd {x | ∀ f ∈ Union.equations
          (copies M (fun i => Constants.transfer (Constants.closure K) (T i))),
          MvPolynomial.eval x f = 0}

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

theorem Inputs.presentation {g : ℕ} (h : Inputs g) (input : FixedCount) : Presentation.Inputs g := by
  obtain ⟨m,b,N,T,hm,hyp,all⟩ := h
  obtain ⟨s,S,sub,bd,hh⟩ := bounded hyp
  obtain ⟨Bnd,cap⟩ := input b N ((m ^ (16*g))^4) S hh
  refine ⟨m,b,N,s,Bnd,hm,?_⟩
  intro K _ _
  obtain ⟨D,sel,pol,pp⟩ := all K
  let e := Constants.closure K
  refine ⟨D,fun i => Constants.transfer e (S i),fun i => Constants.degree e (bd i),
    fun i => hyperbolic e (hh i),cap K,?_,pol,pp⟩
  intro n hn
  obtain ⟨B⟩ := sel n hn
  refine ⟨⟨B.index,B.basis,B.coord,?_,B.fixed,B.iso⟩⟩
  intro Y d u a f hf
  exact B.mem Y d u a f (Set.image_mono (sub _) hf)

#print axioms Inputs.presentation
theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Presentation.coleman (h.presentation input) deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Presentation.tate (h.presentation input) deg

#print axioms coleman
#print axioms tate
end Coleman.Charts
end

set_option autoImplicit false
noncomputable section
namespace Coleman.Charts
open Tables Constants UniformBombieriLang UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition

/-- The explicit counting hypothesis is one source of the qualitative
bound on a fixed collection of charts. -/
theorem FixedCount.ofCount (h : Count) : FixedCount := by
  intro b N M T hyp
  obtain ⟨s,S,sub,bd,hh⟩ := bounded hyp
  let σ := N+1+(b*M.factorial+s)
  refine ⟨fun d => ack 23 (max σ d + 1), ?_⟩
  intro K _ _ d E r
  let e := Constants.closure K
  let C := united (K := K) (T := fun i => transfer e (S i)) M
      (fun i => Constants.degree e (bd i)) (fun i => hyperbolic e (hh i))
  let J := Model.larger C (show σ ≤ max σ d by exact le_max_left _ _)
  have rd : Module.rank (IntermediateField.adjoin ℚ (∅ : Set (AlgebraicClosure K))) E ≤
      (max σ d : ℕ) := r.trans (by exact_mod_cast le_max_right σ d)
  have count := h (AlgebraicClosure K) (max σ d) (N+1) J.size ∅
    algebraicIndependent_empty_type E rd J.X J.equations J.general
  apply le_trans _ count
  apply Set.encard_mono
  rintro x ⟨hx,rat⟩
  refine ⟨?_,rat⟩
  rintro g (hg|⟨i,f,hf,eq⟩)
  · exact hx g (.inl hg)
  · exact hx g (.inr ⟨i,f,Set.image_mono (sub _) hf,eq⟩)

#print axioms FixedCount.ofCount
end Coleman.Charts
end
