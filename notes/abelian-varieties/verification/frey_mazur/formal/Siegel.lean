import frey_mazur.formal.Ordering
import frey_mazur.formal.Hermitian

set_option autoImplicit false
noncomputable section
namespace Coleman.Siegel
open AV AV.Power AV.Change AV.ExtensionPoints Model Period IntegralForm Harmony Expression
  Hermitian Riemann Constants MvPolynomial
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
variable {K : Type} [Field K] [NumberField K] [Algebra (AlgebraicClosure K) ℂ]
    (S : Hodge.System K) {A B : AV K} {m g b N : ℕ}

structure Principal (S : Hodge.System K) (A : AV K) where
  M : Rect (d A) (d A)
  skew : Mᵀ = -M
  unit : M.det.natAbs = 1
  ok : Nice S A M

structure Match (P : Principal S A) (Q : Principal S B) where
  F : RealSpace (d A) ≃ₗ[ℝ] RealSpace (d B)
  forward : ∀ z, ∃ w, vec w = F (vec z)
  backward : ∀ z, ∃ w, vec w = F.symm (vec z)
  complex : ∀ x, F ((S.H A).J x) = (S.H B).J (F x)
  isometry : ∀ x y, real Q.M (F x) (F y) = real P.M x y

theorem inverse {f : A.geometric.Hom B.geometric} {r : B.geometric.Hom A.geometric}
    (e : ∀ x, Cross.action r (Cross.action f x) = x) (x : A.Points) : ev r (ev f x) = x := by
  apply ExtensionPoints.inj ℂ A
  rw [← Cross.natural,← Cross.natural]
  obtain ⟨y,hy⟩ := (Cross.T A).onto (includePt ℂ A x)
  rw [← hy,← Cross.commutes,← Cross.commutes,e]

theorem lifts {P : Principal S A} {Q : Principal S B} (i : Match S P Q) :
    ∃ (f : A.geometric.Hom B.geometric) (r : B.geometric.Hom A.geometric),
      (∀ x, ev r (ev f x) = x) ∧ (∀ y, ev f (ev r y) = y) ∧
      ∀ x y, form Q.M (Cross.act f x) y = form P.M x (Cross.act r y) := by
  obtain ⟨f,hf⟩ := S.algebraic (A := A) (B := B) i.F.toLinearMap i.forward i.complex
  have lin (x) : i.F.symm ((S.H B).J x) = (S.H A).J (i.F.symm x) := by
    apply i.F.injective
    rw [i.F.apply_symm_apply,i.complex,i.F.apply_symm_apply]
  obtain ⟨r,hr⟩ := S.algebraic (A := B) (B := A) i.F.symm.toLinearMap i.backward lin
  refine ⟨f,r,inverse (fun x => by rw [hf,hr]; exact i.F.symm_apply_apply _),
    inverse (fun y => by rw [hf,hr]; exact i.F.apply_symm_apply _),?_⟩
  intro x y
  apply Int.cast_injective (α := ℝ)
  rw [← real_vec,← real_vec,Cross.act_eq,Cross.act_eq,hf,hr]
  have e := i.isometry (vec x) (i.F.symm (vec y))
  rw [i.F.apply_symm_apply] at e
  exact e

abbrev Label (A : AV K) := Poincare.Principal (cone S) A

def pol (u : Label S A) : Principal S A := by
  let e := Hermitian.principal S u
  exact ⟨e.choose,e.choose_spec.2.2.1,e.choose_spec.2.2.2,e.choose_spec.2.1⟩

theorem pol_eq (u : Label S A) : Represents S u.l (pol S u).M :=
  (Hermitian.principal S u).choose_spec.1

theorem compare (u : Label S A) (v : Label S B) (i : Match S (pol S u) (pol S v)) :
    Nonempty (Ordering.Iso (cone S).family.adjoint u v) := by
  obtain ⟨f,r,l,t,h⟩ := lifts S i
  refine ⟨f,r,?_,l,t⟩
  change Dual.Rel u.data v.data f r
  refine ⟨0,?_⟩
  intro p hp _ x y
  obtain ⟨x,rfl⟩ := Expression.onto hp.pos x
  obtain ⟨y,rfl⟩ := Expression.onto hp.pos y
  have e (a b : AV K) (q : a.geometric.Hom b.geometric) (z : Λ (d a)) :
      Dual.atTor p q (pt a hp.pos z) = pt b hp.pos (Cross.act q z) :=
    Subtype.ext (Cross.eval q hp.pos z)
  rw [e,e]
  apply Values.inj hp.pos
  change Expression.b S v.l hp.pos (Cross.act f x) y = Expression.b S u.l hp.pos x (Cross.act r y)
  rw [pol_eq S v p hp.pos,pol_eq S u p hp.pos,h]

#print axioms inverse
#print axioms lifts
#print axioms compare

/-- Coordinates on high level charts. Equality need only imply a complex
linear isometry preserving the period lattices. -/
structure Charts (S : Hodge.System K) (T : Fin b → Set (Poly (AlgebraicClosure K) N))
    (g m : ℕ) where
  loc : ∀ (A : AV K), A.dim ≤ 32*g → Principal S A → Fin b × (Fin N → AlgebraicClosure K)
  mem : ∀ A d x, ∀ f ∈ T (loc A d x).1, eval (loc A d x).2 f = 0
  fixed : ∀ A d x, ∀ σ : Gal K, (∀ y : A.torsion m, act σ y = y) →
    ∀ j, σ ((loc A d x).2 j) = (loc A d x).2 j
  iso : ∀ A d x B e y, loc A d x = loc B e y → Nonempty (Match S x y)

def convert {T : Fin b → Set (Poly (AlgebraicClosure K) N)} (L : Charts S T g m) :
    Ordering.Atlas (cone S).family.adjoint T g m where
  loc A d u := L.loc A d (pol S u)
  mem A d u := L.mem A d (pol S u)
  fixed A d u := L.fixed A d (pol S u)
  iso A d x B e y eq := compare S x y (Classical.choice (L.iso A d _ B e _ eq))

open UniformBombieriLang.UniformPoints.PointBounds Module

def Inputs (g : ℕ) : Prop :=
  ∃ (m t N : ℕ) (T : Fin t → Set (Poly (AlgebraicClosure ℚ) N)),
    2 < m ∧ (∀ i, Forms.Hyperbolic (T i)) ∧
    ∀ (K : Type) [Field K] [NumberField K], ∃ (_ : Algebra (AlgebraicClosure K) ℂ)
      (S : Hodge.System K), Nonempty
        (Charts S (fun i => Constants.transfer (Constants.closure K) (T i)) g m)

theorem Inputs.harmony {g : ℕ} (h : Inputs g) : Harmony.Inputs g := by
  obtain ⟨m,t,N,T,hm,hyp,all⟩ := h
  refine ⟨m,t,N,T,hm,hyp,?_⟩
  intro K _ _
  obtain ⟨alg,U,⟨L⟩⟩ := all K
  exact ⟨alg,U,fun n _ => ⟨(convert U L).select n⟩⟩

#print axioms convert
theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Harmony.coleman input h.harmony deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Harmony.tate input h.harmony deg

#print axioms Inputs.harmony
#print axioms coleman
#print axioms tate
end Coleman.Siegel
end

namespace Coleman.Siegel
open AV Module UniformBombieriLang.UniformPoints.PointBounds

/-- Specialization to the quantitative point count of Appendix A. -/
theorem colemanOfCount {g : ℕ} (input : Count) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  coleman (Charts.FixedCount.ofCount input) h deg

theorem tateOfCount {g : ℕ} (input : Count) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  tate (Charts.FixedCount.ofCount input) h deg

#print axioms colemanOfCount
#print axioms tateOfCount
end Coleman.Siegel
