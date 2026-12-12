import frey_mazur.formal.Generated
import frey_mazur.formal.InvariantMap
import frey_mazur.formal.Perfect
import frey_mazur.formal.Polarization

set_option autoImplicit false
noncomputable section
namespace Coleman.Construction
open AV AV.Power AV.Change Radical Poincare
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [NumberField K] {A B : AV K}

/-- Skew forms on individual varieties with compatible values under
Galois action and rational adjoints for geometric homomorphisms. -/
structure Data (K : Type) [Field K] where
  form : ∀ A : AV K, Radical.Form A
  gal : ∀ A B, InvariantMap.Common (form A) (form B)
  rational : ∀ {A B : AV K} (q : A.geometric.Hom B.geometric),
    ∃ (r : B.geometric.Hom A.geometric) (d : ℕ), 0 < d ∧
      Transpose.Scaled (form A) (form B) (ev q) (ev r) d

namespace Data
variable (E : Data K)

def quotient (A : AV K) := (E.form A).quotient

theorem op (q : A.Hom B) :
    ∃ v : (E.quotient B).obj.Hom (E.quotient A).obj, ∀ n hn x z,
      Character.pair (E.quotient B) (n := n) hn (AV.restrict n q x) z =
      Character.pair (E.quotient A) hn x (AV.restrict n v z) := by
  obtain ⟨r,d,hd,h⟩ := E.rational (geometric_map q)
  have g : ev (geometric_map q) = pts q := AddMonoidHom.ext (ev_ground q)
  rw [g] at h
  obtain ⟨t,k⟩ := InvariantMap.descent (E.gal A B) q r h
  exact Transpose.ground (E.quotient A) (E.quotient B) q t hd k

def system : Poincare.System K where
  obj A := (E.quotient A).obj
  op q := (E.op q).choose
  pair A _ := Character.pair (E.quotient A)
  nd A _ := Character.nd (E.quotient A)
  left A _ := Perfect.perfect (E.quotient A)
  natural q := (E.op q).choose_spec
  geometric A u := by
    obtain ⟨v,d,hd,h⟩ := E.rational u
    obtain ⟨w,k⟩ := Transpose.geometric (E.quotient A) (E.quotient A) u v hd h
    exact ⟨w,fun p hp => k p hp.pos⟩
  gal A _ hp := Character.galois (E.quotient A) hp.pos

theorem compatible : Coherence.Compatible E.system :=
  fun A _ _ hn hm => Character.compatible (E.quotient A) hn hm

def initial (A : AV K) : A.Hom (E.system.obj A) := (E.quotient A).q

theorem recover (A : AV K) {n : ℕ} (hn : 0 < n) (x y : A.torsion n) :
    Values.embed hn (E.system.form (E.initial A) hn x y) = (E.form A).e n x.val y.val :=
  Character.recover (E.quotient A) hn x y

theorem skew (A : AV K) : Coherence.Skew E.system (E.initial A) := by
  intro n hn x y
  apply Values.inj hn
  rw [map_neg,E.recover,E.recover,(E.form A).skew n hn _ _ x.property y.property]

#print axioms op
#print axioms system
#print axioms compatible
#print axioms recover
#print axioms skew

/-- Positivity is tested on the initial form on each variety before
forming any quotient. -/
def Trace (E : Data K) : Prop :=
  ∀ (A : AV K), ∃ T : A.geometric.EndRing →+ ℤ, ∀ u v : A.geometric.EndRing,
    (∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → ∀ x y : A.torsion p,
      (E.form A).e p (ev u x.val) y.val = (E.form A).e p x.val (ev v y.val)) →
    u ≠ 0 → 0 < T (u*v)

def seed (h : E.Trace) : Generated.Seed E.system where
  initial := E.initial
  cover A := (E.quotient A).cover
  skew := E.skew
  trace A := by
    obtain ⟨T,ht⟩ := h A
    refine ⟨T,fun u v e => ht u v ?_⟩
    obtain ⟨N,hN⟩ := e
    refine ⟨N,fun p hp gt x y => ?_⟩
    have eq := congrArg (Values.embed hp.pos) (hN p hp gt x y)
    unfold Generated.forms at eq
    rw [E.recover,E.recover] at eq
    exact eq

def cone (h : E.Trace) : Cone E.system := Generated.cone (E.seed h) E.compatible

#print axioms seed
#print axioms cone
end Data

open Tables Constants UniformBombieriLang.UniformPoints.PointBounds Module

def Inputs (g : ℕ) : Prop :=
  ∃ (m b N : ℕ) (T : Fin b → Set (Poly (AlgebraicClosure ℚ) N)),
    2 < m ∧ (∀ i, Forms.Hyperbolic (T i)) ∧
    ∀ (K : Type) [Field K] [NumberField K], ∃ (E : Data K) (h : E.Trace),
      ∀ n, n ≤ (m ^ (16*g))^4 →
        Nonempty (Selected (E.cone h).family.adjoint
          (fun i => Constants.transfer (Constants.closure K) (T i)) g m n)

theorem Inputs.polarization {g : ℕ} (h : Inputs g) : Polarization.Inputs g := by
  obtain ⟨m,b,N,T,hm,hyp,all⟩ := h
  refine ⟨m,b,N,T,hm,hyp,?_⟩
  intro K _ _
  obtain ⟨E,t,sel⟩ := all K
  refine ⟨E.system,E.cone t,sel,Generated.closed (E.seed t) E.compatible,?_,?_⟩
  · intro A
    exact ⟨E.initial A,Generated.Good.base (S := E.seed t) A,(E.quotient A).cover⟩
  exact fun A a => Generated.principal (E.seed t) E.compatible a

theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Polarization.coleman input h.polarization deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Polarization.tate input h.polarization deg

#print axioms Inputs.polarization
#print axioms coleman
#print axioms tate
end Coleman.Construction
end
