import frey_mazur.formal.Isotropic
import frey_mazur.formal.Dual

set_option autoImplicit false
noncomputable section
namespace Coleman.Poincare
open AV AV.Change AV.Power Model Isotropic
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {A B C : AV K} {n : ℕ}

/-- Pairing on a variety and its dual, written with additive values.
No involutivity or composition law for the dual morphisms is required. -/
structure System (K : Type) [Field K] where
  obj : AV K → AV K
  op : ∀ {A B : AV K}, A.Hom B → (obj B).Hom (obj A)
  pair : ∀ (A : AV K) (n : ℕ), 0 < n → A.torsion n →+ (obj A).torsion n →+ ZMod n
  nd : ∀ A n hn z, (∀ x, pair A n hn x z = 0) → z = 0
  left : ∀ A n hn x, (∀ z, pair A n hn x z = 0) → x = 0
  natural : ∀ {A B : AV K} (q : A.Hom B) n hn x z,
    pair B n hn (AV.restrict n q x) z = pair A n hn x (AV.restrict n (op q) z)
  geometric : ∀ (A : AV K) (u : A.geometric.EndRing), ∃ v : (obj A).geometric.EndRing,
    ∀ p : ℕ, ∀ hp : p.Prime, ∀ x z, pair A p hp.pos (Dual.atTor p u x) z =
      pair A p hp.pos x (Dual.atTor p v z)
  gal : ∀ (A : AV K) p, ∀ hp : Nat.Prime p, ∀ σ : Gal K, ∃ c : ZMod p → ZMod p,
    ∀ x z, pair A p hp.pos (act σ x) (act σ z) = c (pair A p hp.pos x z)

theorem tor_comp (f : A.Hom B) (g : B.Hom C) (x : A.torsion n) :
    AV.restrict n (comp g f) x = AV.restrict n g (AV.restrict n f x) :=
  Subtype.ext (pts_comp g f x.val)

theorem tor_mul (m : ℕ) (f : A.Hom B) (x : A.torsion n) :
    AV.restrict n (m • f) x = m • AV.restrict n f x :=
  Subtype.ext (pts_nsmul m f x.val)

theorem tor_id (x : A.torsion n) : AV.restrict n (ident A) x = x :=
  Subtype.ext (pts_ident x.val)

theorem tor_zero (f : A.Hom B) (x : A.torsion n) :
    AV.restrict n f x = 0 ↔ pts f x.val = 0 :=
  ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩

theorem ground_ext [CharZero K] (E : Betti A) (f g : A.EndRing)
    (h : ∀ p : ℕ, p.Prime → ∀ x : A.torsion p, AV.restrict p f x = AV.restrict p g x) :
    f = g := by
  apply (extension A).inj
  rw [Pairing.inclusion_eq,Pairing.inclusion_eq]
  apply Dual.separates E _ _ 0
  intro p hp _ x
  rw [Dual.ground,Dual.ground]
  exact h p hp x

variable (D : System K)

def System.test (A : AV K) (hn : 0 < n) : Test A (D.obj A) n where
  orth x z := ∀ hx : n • x = 0, ∀ hz : n • z = 0, D.pair A n hn ⟨x,hx⟩ ⟨z,hz⟩ = 0
  zero z _ hx hz := by
    rw [show (⟨0,hx⟩ : A.torsion n) = 0 from rfl,map_zero]
    rfl
  nd z hz h := congrArg Subtype.val (D.nd A n hn ⟨z,hz⟩
    fun x => h x.val x.property x.property hz)

theorem System.transp (q : A.Hom B) (hn : 0 < n) :
    Transpose (D.test A hn) (D.test B hn) q (D.op q) := by
  intro x z hx hz
  have eq := D.natural q n hn ⟨x,hx⟩ ⟨z,hz⟩
  constructor
  · intro h _ _
    exact eq.symm.trans (h (AV.restrict n q ⟨x,hx⟩).property hz)
  intro h _ _
  exact eq.trans (h hx (AV.restrict n (D.op q) ⟨z,hz⟩).property)

theorem System.dual_comp [CharZero K] (E : Betti (D.obj A)) (q : A.Hom B) (r : B.Hom A)
    (h : ∀ x, pts r (pts q x) = n • x) :
    ∀ z, pts (D.op q) (pts (D.op r) z) = n • z := by
  have eq : comp (D.op q) (D.op r) = n • ident (D.obj A) := by
    apply ground_ext E
    intro p hp z
    apply sub_eq_zero.mp
    apply D.nd A p hp.pos
    intro x
    have k : AV.restrict p r (AV.restrict p q x) = n • x := Subtype.ext (h x.val)
    rw [map_sub,tor_comp,← D.natural,← D.natural,k,tor_mul,tor_id,
      map_nsmul,AddMonoidHom.smul_apply,map_nsmul,sub_self]
  intro z
  rw [← pts_comp,eq,pts_nsmul,pts_ident]

theorem System.dual_reverse [CharZero K] (E : ∀ X, Betti (D.obj X))
    {q : A.Hom B} {r : B.Hom A} (h : Reverse n q r) : Reverse n (D.op q) (D.op r) :=
  ⟨D.dual_comp (E B) r q h.right,D.dual_comp (E A) q r h.left⟩

#print axioms ground_ext
#print axioms System.transp
#print axioms System.dual_reverse

def System.form (l : A.Hom (D.obj A)) (hn : 0 < n) :
    A.torsion n →+ A.torsion n →+ ZMod n where
  toFun x := (D.pair A n hn x).comp (AV.restrict n l)
  map_zero' := by ext z; simp
  map_add' x y := by ext z; simp

theorem System.value (l : A.Hom (D.obj A)) (hn : 0 < n) (x y : A.torsion n) :
    D.form l hn x y = D.pair A n hn x (AV.restrict n l y) := rfl

theorem System.pull (q : A.Hom B) (l : A.Hom (D.obj A)) (b : B.Hom (D.obj B))
    (m : ℕ) (h : comp (D.op q) (comp b q) = m • l)
    (hn : 0 < n) (x y : A.torsion n) :
    D.form b hn (AV.restrict n q x) (AV.restrict n q y) = m • D.form l hn x y := by
  rw [D.value,D.value,D.natural,← tor_comp q b,← tor_comp,h,tor_mul,map_nsmul]

/-- Positivity can be tested after pullback by an isogeny. -/
structure Cone (D : System K) where
  good : ∀ {A : AV K}, A.Hom (D.obj A) → Prop
  skew : ∀ {A : AV K} (l : A.Hom (D.obj A)), good l →
    ∀ n hn x y, D.form l (n := n) hn x y = -D.form l hn y x
  reflect : ∀ {A B : AV K} (q : A.Hom B), Cover q →
    ∀ (l : A.Hom (D.obj A)) (b : B.Hom (D.obj B)) (n : ℕ), 0 < n →
      good l → comp (D.op q) (comp b q) = n • l → good b

variable {D} (C : Cone D)

structure Principal (C : Cone D) (A : AV K) where
  l : A.Hom (D.obj A)
  w : (D.obj A).Hom A
  pol : C.good l
  inv : Reverse 1 l w

variable {C} (a : Principal C A)

theorem Principal.inv_l (x : A.torsion n) :
    AV.restrict n a.w (AV.restrict n a.l x) = x :=
  Subtype.ext ((a.inv.left x.val).trans (one_smul _ _))

theorem Principal.inv_r (z : (D.obj A).torsion n) :
    AV.restrict n a.l (AV.restrict n a.w z) = z :=
  Subtype.ext ((a.inv.right z.val).trans (one_smul _ _))

def Principal.data : Dual.Data A where
  e p hp := D.form a.l hp.pos
  skew p hp := C.skew _ a.pol _ hp.pos
  faithful p hp x h := by
    apply D.left A p hp.pos x
    intro z
    exact (congrArg (D.pair A p hp.pos x) (a.inv_r z).symm).trans (h (AV.restrict p a.w z))
  gal p hp σ := by
    obtain ⟨c,hc⟩ := D.gal A p hp σ
    refine ⟨c,fun x y => ?_⟩
    rw [D.value,D.value,AV.restrict_equivariant p a.l σ,hc]

theorem Principal.admits : Dual.Admits a.data := by
  intro u
  obtain ⟨v,hv⟩ := D.geometric A u
  refine ⟨comp (geometric_map a.w) (comp v (geometric_map a.l)),fun p hp x y => ?_⟩
  change D.form _ hp.pos _ _ = D.form _ hp.pos _ _
  rw [D.value,D.value,hv p hp,Dual.compose,Dual.compose,Dual.ground,Dual.ground,a.inv_r]

#print axioms System.pull
#print axioms Principal.admits

def Cone.family (C : Cone D) : Dual.Family K where
  label := Principal C
  data := Principal.data

theorem Cone.descend [CharZero K] (C : Cone D) (E : ∀ X, Betti (D.obj X))
    (hn : 0 < n) (l : A.Hom (D.obj A)) (w : (D.obj A).Hom A) (pol : C.good l)
    (scale : ℕ) (hs : 0 < scale) (rev : Reverse n (scale • l) w)
    (q : A.Hom B) (hq : Cover q)
    (incl : trivialOn q (scale • l))
    (lag : ∀ z, n • z = 0 → (pts q (pts w z) = 0 ↔
      ∀ y, pts q y = 0 → (D.test A hn).orth y z)) :
    ∃ b : Principal C B, comp (D.op q) (comp b.l q) = scale • l := by
  obtain ⟨r,e⟩ := reverse hq (n := n) (by
    intro x hx
    rw [← rev.left,incl x hx,map_zero])
  let G : Diagram A B (D.obj A) (D.obj B) n :=
    ⟨hn,D.test A hn,D.test B hn,scale • l,w,rev,q,hq,r,e,D.op q,D.op r,
      D.dual_reverse E e,D.transp q hn,D.transp r hn,incl,lag⟩
  obtain ⟨b,v,pull,vl,vr⟩ := G.descend
  have eq : comp (D.op q) (comp b q) = scale • l := pull
  have k : Reverse 1 b v := by
    constructor
    · intro x
      rw [← pts_comp,vl,pts_ident,one_smul]
    · intro x
      rw [← pts_comp,vr,pts_ident,one_smul]
  exact ⟨⟨b,v,C.reflect q hq l b scale hs pol eq,k⟩,eq⟩

theorem Principal.lag (q : A.Hom B) (hp : n.Prime)
    (ann : ∀ y, pts q y = 0 → n • y = 0) (lag : Dual.selfOrth a.data hp q)
    (z : (D.obj A).Points) (hz : n • z = 0) :
    pts q (pts a.w z) = 0 ↔ ∀ y, pts q y = 0 → (D.test A hp.pos).orth y z := by
  let s : (D.obj A).torsion n := ⟨z,hz⟩
  let x := AV.restrict n a.w s
  have eq (y : A.torsion n) : a.data.e n hp x y = -D.pair A n hp.pos y s := by
    rw [a.data.skew]
    change -D.pair A n hp.pos y (AV.restrict n a.l x) = _
    rw [show AV.restrict n a.l x = s from a.inv_r _]
  change pts q x.val = 0 ↔ _
  rw [← tor_zero,lag x]
  constructor
  · intro h y hy hy' _
    have e := h ⟨y,hy'⟩ ((tor_zero _ _).mpr hy)
    rwa [eq,neg_eq_zero] at e
  intro h y hy
  have k := (tor_zero _ _).mp hy
  rw [eq,neg_eq_zero]
  exact h _ k (ann _ k) hz

theorem Principal.descend [CharZero K] (E : ∀ X, Betti (D.obj X)) (m : ℕ) :
    Dual.Descend C.family A m a := by
  intro p hp _ B q hq ann lag
  have r : Reverse p (p • a.l) a.w := by
    constructor
    · intro x
      rw [pts_nsmul,map_nsmul,a.inv.left,one_smul]
    · intro z
      rw [pts_nsmul,a.inv.right,one_smul]
  have incl : trivialOn q (p • a.l) := by
    intro y hy
    rw [pts_nsmul,← map_nsmul,ann y hy,map_zero]
  obtain ⟨b,e⟩ := C.descend E hp.pos a.l a.w a.pol p hp.pos r q hq incl (a.lag q hp ann lag)
  exact ⟨b,fun l hl _ x y => D.pull q a.l b.l p e hl.pos x y⟩

#print axioms Cone.descend
#print axioms Principal.lag
#print axioms Principal.descend
end Coleman.Poincare
end
