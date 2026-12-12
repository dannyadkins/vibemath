import frey_mazur.formal.Tables
import frey_mazur.formal.Dual
import frey_mazur.formal.Constants

set_option autoImplicit false
noncomputable section
namespace Coleman.Ordering
open AV AV.Power Tables MvPolynomial Constants
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {D : Adjoint K} {A B C : AV K} {m n g b N : ℕ}

structure Iso (D : Adjoint K) {A B : AV K} (x : D.Pol A) (y : D.Pol B) where
  f : A.geometric.Hom B.geometric
  r : B.geometric.Hom A.geometric
  adj : D.rel x y f r
  left : ∀ u, ev r (ev f u) = u
  right : ∀ v, ev f (ev r v) = v

namespace Iso
variable {x : D.Pol A} {y : D.Pol B} {z : D.Pol C}

def symm (s : Iso D x y) : Iso D y x :=
  ⟨s.r,s.f,D.symm s.adj,s.right,s.left⟩

def trans (s : Iso D x y) (t : Iso D y z) : Iso D x z where
  f := comp t.f s.f
  r := comp s.r t.r
  adj := D.compose t.adj s.adj
  left u := by rw [ev_comp,ev_comp,t.left,s.left]
  right u := by rw [ev_comp,ev_comp,s.right,t.right]

def perm (s : Iso D x y) (m : ℕ) : A.torsion m ≃ B.torsion m where
  toFun := Dual.atTor m s.f
  invFun := Dual.atTor m s.r
  left_inv u := Subtype.ext (s.left u.val)
  right_inv v := Subtype.ext (s.right v.val)

#print axioms trans
#print axioms perm
end Iso

structure Record (D : Adjoint K) (g m n : ℕ) where
  Y : AV K
  bound : Y.dim ≤ 32*g
  u : D.Pol Y
  ord : Nonempty (Fin n ≃ Y.torsion m)

structure Atlas (D : Adjoint K) (T : Fin b → Set (Poly (AlgebraicClosure K) N)) (g m : ℕ) where
  loc : ∀ (A : AV K), A.dim ≤ 32*g → D.Pol A → Fin b × (Fin N → AlgebraicClosure K)
  mem : ∀ A d x, ∀ f ∈ T (loc A d x).1, eval (loc A d x).2 f = 0
  fixed : ∀ A d x, ∀ σ : Gal K, (∀ y : A.torsion m, act σ y = y) →
    ∀ j, σ ((loc A d x).2 j) = (loc A d x).2 j
  iso : ∀ A d x B e y, loc A d x = loc B e y → Nonempty (Iso D x y)

variable {T : Fin b → Set (Poly (AlgebraicClosure K) N)} (L : Atlas D T g m)
namespace Atlas

def name (a : Record D g m n) := L.loc a.Y a.bound a.u

def rep (p : Set.range (L.name (n := n))) : Record D g m n := p.property.choose

def target (a : Record D g m n) : Set.range (L.name (n := n)) := ⟨L.name a,a,rfl⟩

def fromRep (a : Record D g m n) : Iso D (L.rep (L.target a)).u a.u :=
  Classical.choice (L.iso _ _ _ _ _ _ (L.target a).property.choose_spec)

def ordering (a : Record D g m n) : Fin n ≃ a.Y.torsion m :=
  (Classical.choice (L.rep (L.target a)).ord).trans ((L.fromRep a).perm m)

theorem compare (a c : Record D g m n) (h : L.name a = L.name c) :
    ∃ s : Iso D a.u c.u, ∀ i, ev s.f (L.ordering a i).val = (L.ordering c i).val := by
  have e : L.target a = L.target c := Subtype.ext h
  have transport (p : Set.range (L.name (n := n))) (eq : p = L.target c) :
      ∃ t : Iso D (L.rep p).u c.u, L.ordering c =
        (Classical.choice (L.rep p).ord).trans (t.perm m) := by
    subst p
    exact ⟨L.fromRep c,rfl⟩
  obtain ⟨t,eq⟩ := transport (L.target a) e
  refine ⟨(L.fromRep a).symm.trans t,fun i => ?_⟩
  rw [eq]
  let v := Classical.choice (L.rep (L.target a)).ord i
  change ev (comp t.f (L.fromRep a).r) (ev (L.fromRep a).f v.val) = ev t.f v.val
  rw [ev_comp,(L.fromRep a).left]

#print axioms compare
end Atlas

namespace Atlas

def select (n : ℕ) : Selected D T g m n where
  index A d x _ := (L.loc A d x).1
  basis A d x e := L.ordering ⟨A,d,x,e⟩
  coord A d x _ := (L.loc A d x).2
  mem A d x _ := L.mem A d x
  fixed A d x _ := L.fixed A d x
  iso A d x e B k y r h l := by
    obtain ⟨s,hs⟩ := L.compare (n := n) ⟨A,d,x,e⟩ ⟨B,k,y,r⟩ (Prod.ext h l)
    exact ⟨s.f,s.r,s.adj,s.left,s.right,hs⟩

#print axioms select
end Atlas
end Coleman.Ordering
end
