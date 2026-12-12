import frey_mazur.formal.Poincare

set_option autoImplicit false
noncomputable section
namespace Coleman.KernelForm
open AV AV.Power Model Isotropic Poincare
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {A B : AV K} {n : ℕ}
    {D : Poincare.System K} {C : Cone D}

/-- A polarization together with a reverse morphism for a positive integer n. -/
structure Polar (C : Cone D) (A : AV K) (n : ℕ) where
  pos : 0 < n
  l : A.Hom (D.obj A)
  w : (D.obj A).Hom A
  pol : C.good l
  rev : Reverse n l w

variable (a : Polar C A n)

abbrev Polar.H := (pts a.l).ker

theorem Polar.stable : AV.Stable a.H := by
  intro σ x hx
  change pts a.l x = 0 at hx
  change pts a.l (action A σ x) = 0
  rw [← action_pts,hx,map_zero]

theorem Polar.ann (x : a.H) : n • x.val = 0 := by
  rw [← a.rev.left,show pts a.l x.val = 0 from x.property,map_zero]

def Polar.into : a.H →+ A.torsion n :=
  (a.H.subtype).codRestrict _ a.ann

def Polar.out : (D.obj A).torsion n →+ a.H :=
  ((pts a.w).comp ((D.obj A).torsion n).subtype).codRestrict _ fun z => by
    change pts a.l (pts a.w z.val) = 0
    rw [a.rev.right]
    exact z.property

variable [CharZero K]

theorem Polar.finite : Finite a.H := by
  have k : Finite (A.torsion n) := by
    have h := (mult_cover A n a.pos).1.isIsogeny.2
    have e : {x | pts (n • ident A) x = 0} = (A.torsion n : Set A.Points) := by
      ext x
      rw [Set.mem_ofPred,pts_nsmul,pts_ident]
      rfl
    rw [e] at h
    exact h
  exact Finite.of_injective a.into (fun _ _ h => Subtype.ext (congrArg (fun u : A.torsion n => u.val) h))

theorem Polar.surj : Function.Surjective a.out := by
  intro y
  obtain ⟨t,ht⟩ := divide A a.pos y.val
  have hz : n • pts a.l t = 0 := by rw [← map_nsmul,ht]; exact y.property
  exact ⟨⟨pts a.l t,hz⟩,Subtype.ext ((a.rev.left t).trans ht)⟩

theorem Polar.orth (x : a.H) (z : (D.obj A).torsion n) (hz : a.out z = 0) :
    D.pair A n a.pos (a.into x) z = 0 := by
  obtain ⟨u,hu⟩ := divide (D.obj A) a.pos z.val
  have k : n • pts a.w u = 0 := by rw [← map_nsmul,hu]; exact congrArg Subtype.val hz
  let t : A.torsion n := ⟨_,k⟩
  have ht : AV.restrict n a.l t = z := Subtype.ext ((a.rev.right u).trans hu)
  have hx : AV.restrict n a.l (a.into x) = 0 := Subtype.ext x.property
  rw [← ht,← D.value,C.skew _ a.pol,D.value,hx,map_zero,neg_zero]

/-- On the kernel of l, descend the right slot of the pairing through w. -/
def Polar.pick (y : a.H) : (D.obj A).torsion n := (a.surj y).choose

theorem Polar.indep (x : a.H) (z : (D.obj A).torsion n) :
    D.pair A n a.pos (a.into x) (a.pick (a.out z)) = D.pair A n a.pos (a.into x) z := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply a.orth
  rw [map_sub,show a.out (a.pick (a.out z)) = a.out z from (a.surj _).choose_spec,sub_self]

def Polar.form : a.H →+ a.H →+ ZMod n where
  toFun x := {
    toFun y := D.pair A n a.pos (a.into x) (a.pick y)
    map_zero' := by
      simpa only [map_zero] using a.indep x 0
    map_add' := by
      intro y z
      obtain ⟨y,rfl⟩ := a.surj y
      obtain ⟨z,rfl⟩ := a.surj z
      rw [← map_add,a.indep,a.indep,a.indep,map_add] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    change D.pair A n a.pos (a.into 0) (a.pick y) = 0
    rw [map_zero,map_zero]
    rfl
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro t
    change D.pair A n a.pos (a.into (x+y)) (a.pick t) =
      D.pair A n a.pos (a.into x) (a.pick t) + D.pair A n a.pos (a.into y) (a.pick t)
    rw [map_add,map_add,AddMonoidHom.add_apply]

theorem Polar.eval (x : a.H) (z : (D.obj A).torsion n) :
    a.form x (a.out z) = D.pair A n a.pos (a.into x) z := a.indep x z

theorem Polar.nonzero (x : a.H) (h : ∀ y, a.form x y = 0) : x = 0 := by
  have k := D.left A n a.pos (a.into x) (by intro z; rw [← a.eval,h])
  exact Subtype.ext (congrArg (fun u : A.torsion n => u.val) k)

#print axioms Polar.stable
#print axioms Polar.finite
#print axioms Polar.eval
#print axioms Polar.nonzero

/-- Compute the kernel pairing with any division point in its second slot. -/
theorem Polar.lift_eval (x y : a.H) (t : A.Points) (h : n • t = y.val) :
    ∃ z : (D.obj A).torsion n, z.val = pts a.l t ∧
      a.form x y = D.pair A n a.pos (a.into x) z := by
  have hz : n • pts a.l t = 0 := by rw [← map_nsmul,h]; exact y.property
  let z : (D.obj A).torsion n := ⟨_,hz⟩
  have e : a.out z = y := Subtype.ext ((a.rev.left t).trans h)
  exact ⟨z,rfl,e ▸ a.eval x z⟩

def Polar.sub (q : A.Hom B) : AddSubgroup a.H := ((pts q).comp a.H.subtype).ker

omit [CharZero K] in
theorem Polar.card (q : A.Hom B) (incl : trivialOn q a.l) :
    Nat.card (a.sub q) = Nat.card (pts q).ker :=
  Nat.card_congr {
    toFun x := ⟨x.val.val,x.property⟩
    invFun y := ⟨⟨y.val,incl y.val y.property⟩,y.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

theorem Polar.descend (E : ∀ X, Betti (D.obj X)) (q : A.Hom B) (hq : Cover q)
    (incl : trivialOn q a.l)
    (maxi : ∀ x : a.H, x ∈ a.sub q ↔ ∀ y ∈ a.sub q, a.form y x = 0) :
    Nonempty (Poincare.Principal C B) := by
  have rev : Reverse n (1 • a.l) a.w := by rw [one_smul]; exact a.rev
  have ker : trivialOn q (1 • a.l) := by rw [one_smul]; exact incl
  refine ⟨(C.descend E a.pos a.l a.w a.pol 1 one_pos rev q hq ker ?_).choose⟩
  intro z hz
  let v : (D.obj A).torsion n := ⟨z,hz⟩
  change a.out v ∈ a.sub q ↔ _
  rw [maxi]
  constructor
  · intro h y hy _ _
    let x : a.H := ⟨y,incl _ hy⟩
    exact (a.eval x v).symm.trans (h x hy)
  intro h y hy
  rw [a.eval]
  exact h y.val hy (a.ann y) hz

#print axioms Polar.lift_eval
#print axioms Polar.card
#print axioms Polar.descend
end Coleman.KernelForm
end
