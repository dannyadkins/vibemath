import frey_mazur.formal.Poincare

set_option autoImplicit false
noncomputable section
namespace Coleman.Coherence
open AV AV.Power Poincare Isotropic
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {A B : AV K} {m n s : ℕ} {D : Poincare.System K}

def reduce (n m : ℕ) : ZMod (m*n) →+* ZMod n := ZMod.castHom (dvd_mul_left n m) _

theorem zero (hn : 0 < n) (hm : 0 < m) {x : ZMod (m*n)} (h : m • x = 0) :
    reduce n m x = 0 := by
  let _ := NeZero.of_gt (Nat.mul_pos hm hn)
  rw [← ZMod.natCast_zmod_val x,nsmul_eq_mul,← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left hm h

/-- Compatibility of the chosen pairings across levels. -/
def Compatible (D : Poincare.System K) : Prop :=
  ∀ (A : AV K) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (x : A.torsion (m*n)) (z : (D.obj A).torsion (m*n))
    (y : A.torsion n) (w : (D.obj A).torsion n),
    m • x.val = y.val → m • z.val = w.val →
    reduce n m (D.pair A (m*n) (Nat.mul_pos hm hn) x z) = D.pair A n hn y w

def Skew (D : Poincare.System K) (l : A.Hom (D.obj A)) : Prop :=
  ∀ n hn x y, D.form l (n := n) hn x y = -D.form l hn y x

theorem Compatible.form (h : Compatible D) (a : A.Hom (D.obj A)) (hn : 0 < n) (hm : 0 < m)
    (x y : A.torsion (m*n)) (z w : A.torsion n)
    (hx : m • x.val = z.val) (hy : m • y.val = w.val) :
    reduce n m (D.form a (Nat.mul_pos hm hn) x y) = D.form a hn z w := by
  rw [D.value,D.value]
  apply h _ _ _ hn hm _ _ _ _ hx
  exact ((map_nsmul (pts a) m y.val).symm.trans (congrArg (pts a) hy))

theorem reverse_cover {q : A.Hom B} (hq : Cover q) :
    ∃ m, 0 < m ∧ ∃ r, Reverse m q r := by
  have hfin : Finite (pts q).ker := hq.1.isIsogeny.2
  let _ := Fintype.ofFinite (pts q).ker
  refine ⟨Fintype.card (pts q).ker,Fintype.card_pos,Isotropic.reverse hq ?_⟩
  intro x hx
  exact congrArg (fun t : (pts q).ker => t.val)
    (card_nsmul_eq_zero (x := (⟨x,hx⟩ : (pts q).ker)))

theorem lift [CharZero K] (hm : 0 < m) (x : A.torsion n) :
    ∃ y : A.torsion (m*n), m • y.val = x.val := by
  obtain ⟨y,h⟩ := divide A hm x.val
  have k : (m*n) • y = 0 := by rw [mul_comm,mul_smul,h]; exact x.property
  exact ⟨⟨y,k⟩,h⟩

theorem pull_skew {q : A.Hom B} {r : B.Hom A} (h : Reverse m q r)
    {a : A.Hom (D.obj A)} {b : B.Hom (D.obj B)} (e : comp (D.op q) (comp b q) = s • a)
    (sk : Skew D a) (hn : 0 < n) (x y : B.torsion n) :
    (m*m) • (D.form b hn x y + D.form b hn y x) = 0 := by
  have eq (x : B.torsion n) : AV.restrict n q (AV.restrict n r x) = m • x :=
    Subtype.ext (h.right x.val)
  have t := D.pull q a b s e hn (AV.restrict n r x) (AV.restrict n r y)
  have u := D.pull q a b s e hn (AV.restrict n r y) (AV.restrict n r x)
  rw [eq,eq,map_nsmul,map_nsmul,AddMonoidHom.smul_apply,sk n hn,smul_neg] at t
  rw [eq,eq,map_nsmul,map_nsmul,AddMonoidHom.smul_apply] at u
  rw [smul_add,mul_smul,mul_smul,t,u,neg_add_cancel]

theorem reflect [CharZero K] (c : Compatible D) {q : A.Hom B} (hq : Cover q)
    {a : A.Hom (D.obj A)} {b : B.Hom (D.obj B)} (e : comp (D.op q) (comp b q) = s • a)
    (sk : Skew D a) : Skew D b := by
  obtain ⟨m,hm,r,h⟩ := reverse_cover hq
  have hm2 := Nat.mul_pos hm hm
  intro n hn x y
  obtain ⟨u,hu⟩ := lift hm2 x
  obtain ⟨v,hv⟩ := lift hm2 y
  have eq := zero hn hm2 (pull_skew h e sk (Nat.mul_pos hm2 hn) u v)
  rw [map_add,c.form b hn hm2 u v x y hu hv,c.form b hn hm2 v u y x hv hu] at eq
  exact eq_neg_of_add_eq_zero_left eq

#print axioms zero
#print axioms reverse_cover
#print axioms reflect
end Coleman.Coherence
end
