import frey_mazur.formal.Weil
import frey_mazur.formal.Perp
import frey_mazur.formal.Eighth

set_option autoImplicit false
noncomputable section
namespace Coleman.Polarization
open AV AV.Change AV.Power AV.Power.Zarhin Module Isotropic Poincare KernelForm Eighth
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [NumberField K] {A B : AV K} {n : ℕ}
    {D : Poincare.System K} {C : Cone D} (P : Diagonal.Closed C)

def betti (D : Poincare.System K) (X : AV K) := Uniformization.betti (D.obj X)

omit [NumberField K] in
theorem start {l : A.Hom (D.obj A)} (p : C.good l) (h : Cover l) :
    ∃ n, Nonempty (Polar C A n) := by
  have hfin : Finite (pts l).ker := h.1.isIsogeny.2
  let _ := Fintype.ofFinite (pts l).ker
  let k := Fintype.card (pts l).ker
  have ann (x : A.Points) (hx : pts l x = 0) : k • x = 0 :=
    congrArg (fun t : (pts l).ker => t.val) (card_nsmul_eq_zero (x := (⟨x,hx⟩ : (pts l).ker)))
  obtain ⟨w,r⟩ := Isotropic.reverse h ann
  exact ⟨k,⟨⟨Fintype.card_pos,l,w,p,r⟩⟩⟩

theorem quotient (a : Polar C A n) (q : A.Hom B) (hq : Cover q)
    (k : trivialOn q a.l) (i : ∀ x ∈ a.sub q, ∀ y ∈ a.sub q, a.form x y = 0)
    (s : Nat.card (pts q).ker ^ 2 = Nat.card a.H) : Nonempty (Poincare.Principal C B) := by
  let _ := a.finite
  exact a.descend (betti D) q hq k (Perp.self a.pos a.form a.nonzero _ i
    (by rw [a.card q k,s]))

def zarhin (a : Polar C A n) (P : Diagonal.Closed C) :
    Polarizable C.family.adjoint A := by
  let _ := a.finite
  refine ⟨a.H,Fintype.ofFinite _,a.stable,ZMod n,a.form,?_⟩
  intro Y q hq kernel iso card
  let E := betti D
  let b := eighth E P a
  have ker : trivialOn q b.l := by
    intro z hz
    obtain ⟨t,rfl⟩ := kernel z hz
    rw [← block_eq E P a]
    exact (block E P a t).property
  apply quotient b q hq ker
  · intro x hx y hy
    obtain ⟨t,rfl⟩ := (bij E P a).2 x
    obtain ⟨u,rfl⟩ := (bij E P a).2 y
    rw [block_form]
    apply iso t u
    · rw [← block_eq E P a]
      exact hx
    · rw [← block_eq E P a]
      exact hy
  exact card.trans (size E P a).symm

def principal (a : Poincare.Principal C A) (P : Diagonal.Closed C)
    (t : Weil.PositiveTrace a.data) (m : ℕ) : Weil.Principal C.family A m :=
  ⟨a,Diagonal.four (betti D) P a,Diagonal.product (betti D) P a,
    a.admits,t,(Diagonal.four (betti D) P a).descend (betti D) m⟩

#print axioms start
#print axioms quotient
#print axioms zarhin
#print axioms principal

open Tables Constants UniformBombieriLang.UniformPoints.PointBounds

/-- Arithmetic point counting will only be used after producing these
fixed moduli equations. The positive homomorphisms need no descent law
for subgroups. -/
def Inputs (g : ℕ) : Prop :=
  ∃ (m b N : ℕ) (T : Fin b → Set (Poly (AlgebraicClosure ℚ) N)),
    2 < m ∧ (∀ i, Forms.Hyperbolic (T i)) ∧
    ∀ (K : Type) [Field K] [NumberField K], ∃ (D : Poincare.System K) (C : Cone D),
      (∀ n, n ≤ (m ^ (16*g))^4 →
        Nonempty (Selected C.family.adjoint
          (fun i => Constants.transfer (Constants.closure K) (T i)) g m n)) ∧
      Diagonal.Closed C ∧
      (∀ A : AV K, ∃ l : A.Hom (D.obj A), C.good l ∧ Cover l) ∧
      (∀ A : AV K, ∀ a : Poincare.Principal C A, Weil.PositiveTrace a.data)

theorem Inputs.weil {g : ℕ} (h : Inputs g) : Weil.Inputs g := by
  obtain ⟨m,b,N,T,hm,hyp,all⟩ := h
  refine ⟨m,b,N,T,hm,hyp,?_⟩
  intro K _ _
  obtain ⟨D,C,sel,cl,pol,trace⟩ := all K
  refine ⟨C.family,sel,?_,?_⟩
  · intro A
    obtain ⟨l,p,k⟩ := pol A
    obtain ⟨n,⟨a⟩⟩ := start p k
    exact ⟨zarhin a cl⟩
  intro A hA
  exact ⟨principal hA.some cl (trace A hA.some) m⟩

#print axioms Inputs.weil

theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Weil.coleman input h.weil deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Weil.tate input h.weil deg

#print axioms coleman
#print axioms tate
end Coleman.Polarization
end
