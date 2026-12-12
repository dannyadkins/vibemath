import frey_mazur.formal.Smooth
import frey_mazur.formal.Compact
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
noncomputable section
namespace Coleman.Dual
open AV AV.Change AV.Power Model Blocks
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {A B C : AV K} {p : ℕ}

/-- Restriction of a geometric homomorphism to torsion of the original variety. -/
def atTor (p : ℕ) (f : A.geometric.Hom B.geometric) : A.torsion p →+ B.torsion p :=
  ((ev f).comp (A.torsion p).subtype).codRestrict _ fun x =>
    show p • ev f x.val = 0 from (map_nsmul (ev f) p x.val).symm.trans
      ((congrArg (ev f) (show p • x.val = 0 from x.property)).trans (map_zero _))

theorem compose (f : A.geometric.Hom B.geometric) (g : B.geometric.Hom C.geometric)
    (x : A.torsion p) : atTor p (comp g f) x = atTor p g (atTor p f x) :=
  Subtype.ext (ev_comp g f x.val)

theorem ground (f : A.Hom B) (x : A.torsion p) :
    atTor p (geometric_map f) x = AV.restrict p f x := Subtype.ext (ev_ground f x.val)

theorem add (f g : A.geometric.EndRing) (x : A.torsion p) :
    atTor p (f+g) x = atTor p f x + atTor p g x := by
  apply Subtype.ext
  change geoRep A (f+g) x.val = geoRep A f x.val + geoRep A g x.val
  rw [map_add]
  rfl

theorem zero (x : A.torsion p) : atTor p (0 : A.geometric.EndRing) x = 0 := by
  apply Subtype.ext
  change geoRep A 0 x.val = 0
  rw [map_zero]
  rfl

theorem conjugate [CharZero K] (σ : Gal K) (f : A.geometric.EndRing) (x : A.torsion p) :
    atTor p ((extension A).gal σ f) (act σ x) = act σ (atTor p f x) :=
  Subtype.ext ((extension A).equiv σ f x.val)

theorem separates [CharZero K] (E : Betti A) (f g : A.geometric.EndRing) (N : ℕ)
    (h : ∀ p : ℕ, p.Prime → N < p → ∀ x : A.torsion p, atTor p f x = atTor p g x) : f = g := by
  apply E.faithful
  ext i j
  let z : ℤ := E.t f i j - E.t g i j
  by_contra ne
  have nz : z ≠ 0 := sub_ne_zero.mpr ne
  obtain ⟨p,gt,hp⟩ := Nat.exists_infinite_primes (max N z.natAbs + 1)
  have eq : Reduction.act p E.t f = Reduction.act p E.t g := by
    apply LinearMap.ext
    intro v
    have k := (E.tor.image p hp.pos (E.tor.atLevel p v)).mpr ⟨v,rfl⟩
    apply E.tor.inj p hp.pos
    rw [E.tor.comp p hp.pos,E.tor.comp p hp.pos]
    exact congrArg Subtype.val (h p hp (by omega) ⟨_,k⟩)
  have a := Matrix.toLinAlgEquiv'.injective (show Matrix.toLinAlgEquiv'
    ((Int.castRingHom (ZMod p)).mapMatrix (E.t f)) =
    Matrix.toLinAlgEquiv' ((Int.castRingHom (ZMod p)).mapMatrix (E.t g)) from eq)
  have e : (z : ZMod p) = 0 := by
    dsimp [z]
    rw [Int.cast_sub,sub_eq_zero]
    exact congrArg (fun M => M i j) a
  have d : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have l := Int.natAbs_le_of_dvd_ne_zero d nz
  rw [Int.natAbs_natCast] at l
  omega

#print axioms separates

/-- The alternating pairings at primes. The Galois action on the value group
need only respect equality, as happens for a cyclotomic multiplier. -/
structure Data (A : AV K) where
  e : ∀ p : ℕ, p.Prime → A.torsion p →+ A.torsion p →+ ZMod p
  skew : ∀ p hp x y, e p hp x y = -e p hp y x
  faithful : ∀ p hp x, (∀ y, e p hp x y = 0) → x = 0
  gal : ∀ p hp (σ : Gal K), ∃ c : ZMod p → ZMod p,
    ∀ x y, e p hp (act σ x) (act σ y) = c (e p hp x y)

variable {a : Data A} {b : Data B} {c : Data C}

def At (a : Data A) (b : Data B) (f : A.geometric.Hom B.geometric)
    (g : B.geometric.Hom A.geometric) (p : ℕ) (hp : p.Prime) : Prop :=
  ∀ x y, b.e p hp (atTor p f x) y = a.e p hp x (atTor p g y)

def Rel (a : Data A) (b : Data B) (f : A.geometric.Hom B.geometric)
    (g : B.geometric.Hom A.geometric) : Prop :=
  ∃ N : ℕ, ∀ p, ∀ hp : Nat.Prime p, N < p → At a b f g p hp

theorem Rel.symm {f : A.geometric.Hom B.geometric} {g : B.geometric.Hom A.geometric}
    (h : Rel a b f g) : Rel b a g f := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,fun p hp e x y => ?_⟩
  rw [a.skew,b.skew _ _ x,h p hp e]

theorem Rel.comp {f : B.geometric.Hom C.geometric} {g : C.geometric.Hom B.geometric}
    {u : A.geometric.Hom B.geometric} {v : B.geometric.Hom A.geometric}
    (h : Rel b c f g) (k : Rel a b u v) : Rel a c (AV.comp f u) (AV.comp v g) := by
  obtain ⟨N,h⟩ := h
  obtain ⟨M,k⟩ := k
  refine ⟨max N M,fun p hp e x y => ?_⟩
  rw [compose,compose,h p hp (by omega),k p hp (by omega)]

theorem Rel.galois [CharZero K] {u v : A.geometric.EndRing} (h : Rel a a u v) (σ : Gal K) :
    Rel a a ((extension A).gal σ u) ((extension A).gal σ v) := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,fun p hp e x y => ?_⟩
  have onto : Function.Surjective (act (A := A) (n := p) σ) := (Level.perm A p σ).surjective
  obtain ⟨x,rfl⟩ := onto x
  obtain ⟨y,rfl⟩ := onto y
  obtain ⟨t,k⟩ := a.gal p hp σ
  rw [conjugate,conjugate,k,k,h p hp e]

#print axioms Rel.symm
#print axioms Rel.comp
#print axioms Rel.galois

variable {u v w z : A.geometric.EndRing}

theorem Rel.add (h : Rel a a u v) (k : Rel a a w z) : Rel a a (u+w) (v+z) := by
  obtain ⟨N,h⟩ := h
  obtain ⟨M,k⟩ := k
  refine ⟨max N M,fun p hp e x y => ?_⟩
  rw [Dual.add,Dual.add,map_add,AddMonoidHom.add_apply,map_add,h p hp (by omega),k p hp (by omega)]

theorem Rel.zero (a : Data A) : Rel a a 0 0 := by
  refine ⟨0,fun p hp _ x y => ?_⟩
  rw [Dual.zero,Dual.zero,map_zero,map_zero]
  rfl

theorem Rel.unique [CharZero K] (E : Betti A) (h : Rel a a u v) (k : Rel a a u w) : v = w := by
  obtain ⟨N,h⟩ := h.symm
  obtain ⟨M,k⟩ := k.symm
  apply separates E v w (max N M)
  intro p hp e x
  apply sub_eq_zero.mp
  apply a.faithful p hp
  intro y
  rw [map_sub,AddMonoidHom.sub_apply,h p hp (by omega),k p hp (by omega),sub_self]

/-- For each geometric endomorphism a dual exists, compatible with the
pairing at all primes. -/
def Admits (a : Data A) : Prop :=
  ∀ u : A.geometric.EndRing, ∃ v, ∀ p hp, At a a u v p hp

theorem Admits.exists_rel (e : Admits a) (u : A.geometric.EndRing) : ∃ v, Rel a a u v :=
  ⟨(e u).choose,0,fun p hp _ => (e u).choose_spec p hp⟩

theorem Admits.at_all [CharZero K] (e : Admits a) (E : Betti A)
    (h : Rel a a u v) (p : ℕ) (hp : p.Prime) : At a a u v p hp := by
  obtain ⟨w,hw⟩ := e u
  rw [Rel.unique E h (show Rel a a u w from ⟨0,fun l hl _ => hw l hl⟩)]
  exact hw p hp

def Admits.dagger [CharZero K] (e : Admits a) (E : Betti A) :
    A.geometric.EndRing →+ A.geometric.EndRing where
  toFun x := (e.exists_rel x).choose
  map_zero' := Rel.unique E (e.exists_rel 0).choose_spec (Rel.zero a)
  map_add' x y := Rel.unique E (e.exists_rel (x+y)).choose_spec
    ((e.exists_rel x).choose_spec.add (e.exists_rel y).choose_spec)

theorem Admits.iff_dagger [CharZero K] (e : Admits a) (E : Betti A) (u v : A.geometric.EndRing) :
    Rel a a u v ↔ e.dagger E u = v := by
  constructor
  · exact Rel.unique E (e.exists_rel u).choose_spec
  intro h
  rw [← h]
  exact (e.exists_rel u).choose_spec

#print axioms Rel.unique
#print axioms Admits.at_all
#print axioms Admits.iff_dagger

structure Family (K : Type) [Field K] where
  label : AV K → Type
  data : ∀ {A}, label A → Data A

def Family.adjoint (H : Family K) : Adjoint K where
  Pol := H.label
  rel x y := Rel (H.data x) (H.data y)
  symm e := Rel.symm e
  compose e f := Rel.comp e f

#print axioms Family.adjoint

def decompose (x : (X A).torsion p) (i : Axis) := AV.restrict p (pr A i) x

def IsProduct (a : Data A) (b : Data (X A)) : Prop :=
  ∀ (p : ℕ) hp (x y : (X A).torsion p), b.e p hp x y =
    ∑ i, a.e p hp (decompose x i) (decompose y i)

theorem entry (x : A.torsion p) (i j : Axis) :
    decompose (AV.restrict p (inc A i) x) j = if j = i then x else 0 := by
  apply Subtype.ext
  change pts (pr A j) (pts (inc A i) x.val) = _
  let z : Axis → A.Points := fun j => if j = i then x.val else 0
  have e : toX z = pts (inc A i) x.val := by
    unfold toX
    rw [sum_at,Finset.sum_eq_single i]
    · simp [z]
    · intro j _ hj
      simp [z,hj]
    · simp
  rw [← e,show pts (pr A j) (toX z) = z j from congrFun (of_to z) j]
  dsimp [z]
  split <;> rfl

theorem IsProduct.axes {b : Data (X A)} (h : IsProduct a b) (i : Axis) :
    Rel a b (geometric_map (inc A i)) (geometric_map (pr A i)) := by
  refine ⟨0,fun p hp _ x y => ?_⟩
  rw [ground,ground,h p hp,Finset.sum_eq_single i]
  · rw [entry,ite_eq_left rfl]
    rfl
  · intro j _ ne
    rw [entry,ite_eq_right ne,map_zero]
    rfl
  · simp

def selfOrth (a : Data A) {p : ℕ} (hp : p.Prime) {Q : AV K} (q : A.Hom Q) : Prop :=
  ∀ x : A.torsion p, AV.restrict p q x = 0 ↔
    ∀ y, AV.restrict p q y = 0 → a.e p hp x y = 0

theorem kernel (s : Span (X A) p) (x : (X A).torsion p) :
    Pairing.killed s (decompose x) ↔ AV.restrict p s.q x = 0 := by
  change pts s.q (toX (ofX x.val)) = 0 ↔ _
  rw [to_of]
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

theorem onto (y : Axis → A.torsion p) :
    ∃ x : (X A).torsion p, decompose x = y := by
  let z := fun i => (y i).val
  have h : p • z = 0 := funext fun i => (y i).property
  refine ⟨⟨toX z,show p • toX z = 0 by rw [← map_nsmul,h,map_zero]⟩,?_⟩
  exact funext fun i => Subtype.ext (congrFun (of_to z) i)

theorem IsProduct.kernel {b : Data (X A)} (h : IsProduct a b) (hp : p.Prime)
    (s : Span (X A) p)
    (k : ∀ x, Pairing.killed s x ↔ ∀ y, Pairing.killed s y →
      ∑ i, a.e p hp (x i) (y i) = 0) : selfOrth b hp s.q := by
  intro x
  rw [← Dual.kernel,k]
  constructor
  · intro g y hy
    rw [h p hp]
    exact g _ ((Dual.kernel s y).mpr hy)
  intro g y hy
  obtain ⟨z,rfl⟩ := onto y
  rw [← h p hp]
  exact g _ ((Dual.kernel s z).mp hy)

/-- The restriction of pullback to auxiliary primes larger than p. -/
def Pull (a : Data A) (b : Data B) (q : A.Hom B) (p : ℕ) : Prop :=
  ∀ l, ∀ hl : Nat.Prime l, p < l → ∀ x y,
    b.e l hl (AV.restrict l q x) (AV.restrict l q y) = p • a.e l hl x y

theorem Pull.rel (s : Span A p) (hp : p.Prime) {b : Data s.Q}
    (h : Pull a b s.q p) : Rel a b (geometric_map s.q) (geometric_map s.r) := by
  refine ⟨p,fun l hl gt x y => ?_⟩
  have co := (Nat.coprime_primes hp hl).mpr gt.ne
  obtain ⟨z,hz,ez⟩ := s.lift co y.val y.property
  let w : A.torsion l := ⟨z,hz⟩
  have e : AV.restrict l s.q w = y := Subtype.ext ez
  have k : AV.restrict l s.r (AV.restrict l s.q w) = p • w := Subtype.ext (s.left z)
  rw [ground,ground,← e,k,h l hl gt,map_nsmul]

#print axioms IsProduct.axes
#print axioms IsProduct.kernel
#print axioms Pull.rel

variable {H : Family K} {m : ℕ}

def Descend (H : Family K) (A : AV K) (m : ℕ) (b : H.label A) : Prop :=
  ∀ p : ℕ, ∀ hp : Nat.Prime p, m < p → ∀ (Q : AV K) (q : A.Hom Q),
    Cover q → (∀ x, pts q x = 0 → p • x = 0) → selfOrth (H.data b) hp q →
    ∃ c : H.label Q, Pull (H.data b) (H.data c) q p

def weil [CharZero K] (E : Betti A) {x : H.label A} {y : H.label (X A)}
    (pr : IsProduct (H.data x) (H.data y)) (adm : Admits (H.data x))
    (desc : Descend H (X A) m y) (p : ℕ) [Fact p.Prime] (lt : m < p) :
    Pairing.Weil (D := H.adjoint) (A := A) x y p where
  form := (H.data x).e p Fact.out
  skew := (H.data x).skew p Fact.out
  faithful := (H.data x).faithful p Fact.out
  adj := by
    intro u v e z t
    have k := adm.at_all E e p Fact.out z t
    rwa [ground,ground] at k
  desc := by
    intro s k
    have ann (z) (hz : pts s.q z = 0) : p • z = 0 := by rw [← s.left,hz,map_zero]
    obtain ⟨c,h⟩ := desc p Fact.out lt s.Q s.q s.cover ann (pr.kernel Fact.out s k)
    exact ⟨c,Pull.rel s Fact.out h⟩

#print axioms weil
end Coleman.Dual
end
