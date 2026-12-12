import frey_mazur.formal.Smooth
import frey_mazur.formal.Compact
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
noncomputable section
namespace Coleman.Isotropic
open AV AV.Power
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [CharZero K] {A B D E : AV K} {n : ℕ}

theorem divide (A : AV K) (hn : 0 < n) (x : A.Points) : ∃ y, n • y = x := by
  obtain ⟨y,hy⟩ := (mult_cover A n hn).1.isIsogeny.1 x
  rw [pts_nsmul,pts_ident] at hy
  exact ⟨y,hy⟩

theorem cancel (hn : 0 < n) (f g : A.Points →+ B.Points)
    (h : ∀ x, n • f x = n • g x) (x : A.Points) : f x = g x := by
  obtain ⟨y,rfl⟩ := divide A hn x
  rw [map_nsmul,map_nsmul,h]

omit [CharZero K] in
theorem hom_ext {f g : A.Hom B} (h : ∀ x, pts f x = pts g x) : f = g := by
  apply raw_inj
  apply CategoryTheory.Grp.hom_ext
  apply point_ext
  exact fun t => congrArg Additive.toMul (h (Additive.ofMul t))

omit [CharZero K] in
def trivialOn (q : A.Hom B) (f : A.Hom D) := ∀ x, pts q x = 0 → pts f x = 0

/-- Duality on geometric torsion, with zero represented by orthogonality. -/
structure Test (A D : AV K) (n : ℕ) where
  orth : A.Points → D.Points → Prop
  zero : ∀ z, n • z = 0 → orth 0 z
  nd : ∀ z, n • z = 0 → (∀ y, n • y = 0 → orth y z) → z = 0

omit [CharZero K] in
def Transpose (P : Test A D n) (S : Test B E n) (q : A.Hom B) (t : E.Hom D) : Prop :=
  ∀ x z, n • x = 0 → n • z = 0 → (S.orth (pts q x) z ↔ P.orth x (pts t z))

/-- A reverse map between two isogenous objects. -/
structure Reverse (n : ℕ) (q : A.Hom B) (r : B.Hom A) : Prop where
  left : ∀ x, pts r (pts q x) = n • x
  right : ∀ y, pts q (pts r y) = n • y

omit [CharZero K] in
theorem reverse {q : A.Hom B} (hq : Cover q) (h : ∀ x, pts q x = 0 → n • x = 0) :
    ∃ r, Reverse n q r := by
  obtain ⟨r,e⟩ := hq.factor (n • ident A) (by
    intro x hx
    rw [pts_nsmul,pts_ident]
    exact h x hx)
  have l (x) : pts r (pts q x) = n • x := by rw [← pts_comp,e,pts_nsmul,pts_ident]
  refine ⟨r,l,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := hq.1.isIsogeny.1 y
  rw [l,map_nsmul]

/-- Write q for a quotient and t for its dual. The condition on the kernel
is self-perpendicularity expressed using the reverse of the polarization. -/
structure Diagram (A B D E : AV K) (n : ℕ) where
  pos : 0 < n
  P : Test A D n
  S : Test B E n
  l : A.Hom D
  w : D.Hom A
  pol : Reverse n l w
  q : A.Hom B
  cover : Cover q
  r : B.Hom A
  fwd : Reverse n q r
  t : E.Hom D
  u : D.Hom E
  bwd : Reverse n t u
  adj : Transpose P S q t
  back : Transpose S P r u
  incl : trivialOn q l
  lag : ∀ z, n • z = 0 → (pts q (pts w z) = 0 ↔ ∀ y, pts q y = 0 → P.orth y z)

namespace Diagram
variable (G : Diagram A B D E n)

theorem forward : ∃ polar : B.Hom E, ∀ x, n • pts polar (pts G.q x) = pts G.u (pts G.l x) := by
  obtain ⟨d,hd⟩ := G.cover.factor G.l G.incl
  have k (x) : pts d (pts G.q x) = pts G.l x := by rw [← pts_comp,hd]
  have van (x : B.torsion n) : pts (comp G.u d) x.val = 0 := by
    have hx : n • x.val = 0 := x.property
    have e : n • pts d x.val = 0 := by rw [← map_nsmul,hx,map_zero]
    have ez : pts G.q (pts G.w (pts d x.val)) = 0 := by
      obtain ⟨z,hz⟩ := G.cover.1.isIsogeny.1 x.val
      rw [← hz,k,G.pol.left,map_nsmul,hz,hx]
    rw [pts_comp]
    apply G.S.nd _ (by rw [← map_nsmul,e,map_zero])
    intro y hy
    apply (G.back y _ hy e).mp
    exact (G.lag _ e).mp ez _ (by rw [G.fwd.right,hy])
  obtain ⟨polar,e⟩ := factors_of_cover (mult_cover B) n G.pos _ van
  refine ⟨polar,fun x => ?_⟩
  rw [← pts_nsmul,← e,pts_comp,k]

theorem backward : ∃ v : E.Hom B, ∀ z, n • pts v z = pts G.q (pts G.w (pts G.t z)) := by
  have van (x : E.torsion n) : pts (comp G.q (comp G.w G.t)) x.val = 0 := by
    have hx : n • x.val = 0 := x.property
    rw [pts_comp,pts_comp]
    apply (G.lag _ (by rw [← map_nsmul,hx,map_zero])).mpr
    intro y hy
    have kill : n • y = 0 := by rw [← G.fwd.left,hy,map_zero]
    apply (G.adj y _ kill hx).mp
    rw [hy]
    exact G.S.zero _ hx
  obtain ⟨v,e⟩ := factors_of_cover (mult_cover E) n G.pos _ van
  refine ⟨v,fun z => ?_⟩
  rw [← pts_nsmul,← e,pts_comp,pts_comp]

#print axioms forward
#print axioms backward

theorem descend :
    ∃ (polar : B.Hom E) (v : E.Hom B), comp G.t (comp polar G.q) = G.l ∧
      comp v polar = ident B ∧ comp polar v = ident E := by
  obtain ⟨polar,h⟩ := G.forward
  obtain ⟨v,k⟩ := G.backward
  have eq (x) : pts G.t (pts polar (pts G.q x)) = pts G.l x := by
    refine cancel G.pos ((pts G.t).comp ((pts polar).comp (pts G.q))) (pts G.l) ?_ x
    intro z
    change n • pts G.t (pts polar (pts G.q z)) = n • pts G.l z
    rw [← map_nsmul,h,G.bwd.right]
  have vv (z) : pts G.t (pts polar (pts v z)) = pts G.t z := by
    refine cancel G.pos ((pts G.t).comp ((pts polar).comp (pts v))) (pts G.t) ?_ z
    intro y
    change n • pts G.t (pts polar (pts v y)) = n • pts G.t y
    rw [← map_nsmul,← map_nsmul,k,eq,G.pol.right]
  refine ⟨polar,v,hom_ext (fun x => by rw [pts_comp,pts_comp,eq]),hom_ext ?_,hom_ext ?_⟩
  · apply cancel G.pos
    intro y
    obtain ⟨x,rfl⟩ := G.cover.1.isIsogeny.1 y
    rw [pts_comp,k,eq,G.pol.left,map_nsmul,pts_ident]
  · apply cancel G.pos
    intro z
    rw [pts_comp,pts_ident,← G.bwd.left,vv,G.bwd.left]

#print axioms descend
end Diagram
end Coleman.Isotropic
end
