import frey_mazur.formal.Outcome
import Mathlib.NumberTheory.SumFourSquares

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Coleman.AV.Power
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj GrpObj AV.Change
open Coleman.Blocks
variable {K : Type} [Field K] {A B C : AV K}
local notation "Ω" => AlgebraicClosure K

/-- Geometric homomorphisms acting on points of two different varieties. -/
def ev (f : A.geometric.Hom B.geometric) : A.Points →+ B.Points where
  toFun x := down Ω (up Ω x ≫ (raw f).hom.hom)
  map_add' x y := by rw [up_add,MonObj.mul_comp,down_mul]
  map_zero' := by
    have h := up_add Ω (0 : A.Points) 0
    rw [zero_add] at h
    have h' := up_add Ω (0 : B.Points) 0
    rw [zero_add] at h'
    have eq : up Ω (0 : A.Points) ≫ (raw f).hom.hom = up Ω (0 : B.Points) := by
      rw [show up Ω (0 : A.Points) = 1 from (mul_left_cancel
        (h.symm.trans (_root_.mul_one _).symm)),MonObj.one_comp]
      exact (mul_left_cancel (h'.symm.trans (_root_.mul_one _).symm)).symm
    rw [eq,down_up]

theorem ev_comp (f : B.geometric.Hom C.geometric) (g : A.geometric.Hom B.geometric)
    (x : A.Points) : ev (comp f g) x = ev f (ev g x) := by
  change down Ω (up Ω x ≫ (raw g).hom.hom ≫ (raw f).hom.hom) =
    down Ω (up Ω (down Ω (up Ω x ≫ (raw g).hom.hom)) ≫ (raw f).hom.hom)
  rw [up_down,Category.assoc]

theorem ev_ground (f : A.Hom B) (x : A.Points) :
    ev (geometric_map f) x = pts f x := by
  apply Aff.pt_inj
  have hf : (raw (geometric_map f)).hom.hom.left ≫ π B = π A ≫ (raw f).hom.hom.left :=
    pullback.lift_fst ..
  change ((up Ω x).left ≫ (raw (geometric_map f)).hom.hom.left) ≫ π B =
    (Additive.toMul x).left ≫ (raw f).hom.hom.left
  rw [Category.assoc,hf,← Category.assoc]
  exact congrArg (fun z => z ≫ (raw f).hom.hom.left) (up_fst Ω x)

theorem ev_end (f : A.geometric.EndRing) (x : A.Points) : ev f x = geoRep A f x := rfl

#print axioms ev_ground
#print axioms ev_comp

theorem sum_at {U V : Type} [AddCommGroup U] [AddCommGroup V]
    (f : Axis → U →+ V) (x : U) : (∑ i, f i) x = ∑ i, f i x := by
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  rfl


abbrev X (A : AV K) := product (product A A) (product A A)

variable (A) in
def inc : Axis → A.Hom (X A) :=
  ![comp (i₁ _ _) (i₁ _ _), comp (i₁ _ _) (i₂ _ _),
    comp (i₂ _ _) (i₁ _ _), comp (i₂ _ _) (i₂ _ _)]

variable (A) in
def pr : Axis → (X A).Hom A :=
  ![comp (π₁ _ _) (π₁ _ _), comp (π₂ _ _) (π₁ _ _),
    comp (π₁ _ _) (π₂ _ _), comp (π₂ _ _) (π₂ _ _)]

def toX : (Axis → A.Points) →+ (X A).Points :=
  ∑ i : Axis, (pts (inc A i)).comp (Pi.evalAddMonoidHom _ i)

def ofX : (X A).Points →+ (Axis → A.Points) :=
  AddMonoidHom.pi (fun j => pts (pr A j))

theorem toX_eq (x : Axis → A.Points) :
    toX x = pair (pair (x 0) (x 1)) (pair (x 2) (x 3)) := by
  change (∑ i : Axis, (pts (inc A i)).comp (Pi.evalAddMonoidHom _ i)) x = _
  rw [sum_at,Fin.sum_univ_four]
  change pts (comp (i₁ _ _) (i₁ A A)) (x 0) + pts (comp (i₁ _ _) (i₂ A A)) (x 1) +
    pts (comp (i₂ _ _) (i₁ A A)) (x 2) + pts (comp (i₂ _ _) (i₂ A A)) (x 3) = _
  simp only [pts_comp,pair,map_add,add_assoc]

theorem of_to (x : Axis → A.Points) : ofX (toX x) = x := by
  rw [toX_eq]
  funext i
  change pts (pr A i) _ = _
  fin_cases i <;> simp [pr,fst_pair,snd_pair]

theorem to_of (x : (X A).Points) : toX (ofX x) = x := by
  rw [toX_eq]
  change pair (pair (pts (comp (π₁ _ _) (π₁ _ _)) x) (pts (comp (π₂ _ _) (π₁ _ _)) x))
    (pair (pts (comp (π₁ _ _) (π₂ _ _)) x) (pts (comp (π₂ _ _) (π₂ _ _)) x)) = _
  simp only [pts_comp,pair_proj]

theorem to_act (s : Gal K) (x : Axis → A.Points) :
    action (X A) s (toX x) = toX (action A s ∘ x) := by
  simp only [toX_eq,action_pair,Function.comp_apply]

theorem dim_le (A : AV K) : (X A).dim ≤ 4*A.dim := by
  have h := product_dim_le A A
  have k := product_dim_le (product A A) (product A A)
  unfold X
  omega

#print axioms of_to
#print axioms to_of
#print axioms dim_le

open Coleman.Transport
section
variable {R V : Type} [Ring R] [AddCommGroup V] (ρ : R →+* AddMonoid.End V)

theorem eval_inj (inj : Function.Injective ρ) : Function.Injective (Transport.evaluate ρ) := by
  intro Z Y h
  apply Matrix.ext
  intro a b
  apply inj
  apply AddMonoidHom.ext
  intro x
  have atb (U : Four R) :
      Transport.evaluate ρ U (Pi.single b x) a = ρ (U a b) x := by
    unfold Transport.evaluate
    rw [Finset.sum_eq_single b]
    · rw [Pi.single_eq_same]
    · intro c _ hc
      rw [Pi.single_eq_of_ne hc,map_zero]
    · simp
  rw [← atb,h,atb]

theorem eval_mul (Z Y : Four R) (x : Axis → V) :
    Transport.evaluate ρ (Z*Y) x = Transport.evaluate ρ Z (Transport.evaluate ρ Y x) := by
  funext a
  simp only [Transport.evaluate,Matrix.mul_apply,map_sum,map_mul]
  rw [Finset.sum_comm]
  rfl

theorem eval_scalar (p : ℕ) (x : Axis → V) :
    Transport.evaluate ρ (p : Four R) x = p • x := by
  funext a
  unfold Transport.evaluate
  rw [Finset.sum_eq_single a]
  · rw [Matrix.natCast_apply,ite_eq_left rfl,map_natCast,← nsmul_one,AddMonoidHom.smul_apply]
    rfl
  · intro b _ h
    rw [Matrix.natCast_apply,ite_eq_right (Ne.symm h),Nat.cast_zero,map_zero]
    rfl
  · simp
end

def blocks (f : (X A).geometric.EndRing) : Four A.geometric.EndRing :=
  Matrix.of fun a b =>
    comp (geometric_map (pr A a)) (comp f (geometric_map (inc A b)))

theorem eval_blocks (f : (X A).geometric.EndRing) (x : Axis → A.Points) :
    Transport.evaluate (geoRep A) (blocks f) x = ofX (ev f (toX x)) := by
  funext a
  change (∑ b, geoRep A (blocks f a b) (x b)) = pts (pr A a) (ev f (toX x))
  rw [toX,sum_at,map_sum,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← ev_end]
  change ev (comp (geometric_map (pr A a)) (comp f (geometric_map (inc A b)))) (x b) = _
  rw [ev_comp,ev_comp,ev_ground,ev_ground]
  rfl

theorem blocks_mul {p : ℕ} (f g : (X A).geometric.EndRing)
    (h : ∀ x, ev f (ev g x) = p • p • x) : blocks f * blocks g = (p : Four A.geometric.EndRing)^2 := by
  apply eval_inj (geoRep A) (geo_inj A)
  funext x
  rw [sq,eval_mul,eval_mul,eval_scalar,eval_scalar,eval_blocks,eval_blocks,to_of,h,
    map_nsmul,map_nsmul,of_to]

#print axioms eval_blocks
#print axioms blocks_mul
end Coleman.AV.Power
end

set_option autoImplicit false
noncomputable section
namespace Coleman.AV.Power
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
open Coleman.Blocks Coleman.Transport AV.Change
variable {K : Type} [Field K] {A B C : AV K} {p m n : ℕ}

/-- Quotient and the dual direction, constructed using finite flat descent. -/
structure Span (A : AV K) (p : ℕ) where
  Q : AV K
  q : A.Hom Q
  r : Q.Hom A
  cover : Cover q
  left : ∀ x, pts r (pts q x) = p • x
  right : ∀ x, pts q (pts r x) = p • x

theorem span_exists [CharZero K] (H : AddSubgroup A.Points) (fin : Set.Finite (H : Set A.Points))
    (st : Stable H) (ann : ∀ x ∈ H, p • x = 0) :
    ∃ s : Span A p, ∀ x, pts s.q x = 0 ↔ x ∈ H := by
  let _ : Fintype H := fin.fintype
  obtain ⟨T⟩ := Aff.space_of_stable H st
  obtain ⟨Q,q,hq,_,eq⟩ := Aff.quotient_of_space T
  have ker (x) : pts q x = 0 ↔ x ∈ H := by
    simpa only [map_zero,sub_zero,eq_comm (a := (0 : Q.Points))] using eq 0 x
  obtain ⟨r,e⟩ := hq.factor (p • ident A) (by
    intro x h
    rw [pts_nsmul,pts_ident]
    exact ann x ((ker x).mp h))
  have l (x) : pts r (pts q x) = p • x := by rw [← pts_comp,e,pts_nsmul,pts_ident]
  have d (y) : pts q (pts r y) = p • y := by
    obtain ⟨x,rfl⟩ := hq.1.isIsogeny.1 y
    rw [l,map_nsmul]
  exact ⟨⟨Q,q,r,hq,l,d⟩,ker⟩

theorem Span.dim (s : Span A p) : s.Q.dim = A.dim := by
  obtain ⟨a,b⟩ := s.cover.1
  exact congrArg (fun v : WithBot ℕ∞ => (v.unbotD 0).toNat)
    (dimension_finite_surjective (raw s.q).hom.hom.left).symm

#print axioms span_exists
#print axioms Span.dim

namespace Span

variable (s t : Span A p)

def across (f : s.Q.geometric.Hom t.Q.geometric) : A.geometric.EndRing :=
  comp (geometric_map t.r) (comp f (geometric_map s.q))

theorem across_eval (f : s.Q.geometric.Hom t.Q.geometric) (x) :
    ev (s.across t f) x = pts t.r (ev f (pts s.q x)) := by
  rw [across,ev_comp,ev_comp,ev_ground,ev_ground]

theorem across_inv (f : s.Q.geometric.Hom t.Q.geometric) (g : t.Q.geometric.Hom s.Q.geometric)
    (e : ∀ x, ev g (ev f x) = x) (x) :
    ev (t.across s g) (ev (s.across t f) x) = p • p • x := by
  rw [across_eval,across_eval,t.right,map_nsmul,e,map_nsmul,s.left]

theorem across_ker (f : s.Q.geometric.Hom t.Q.geometric) (x : A.Points)
    (h : pts s.q (p • x) = 0) : pts t.q (ev (s.across t f) x) = 0 := by
  rw [across_eval,t.right,← map_nsmul,← map_nsmul,h,map_zero]

theorem across_mark (f : s.Q.geometric.Hom t.Q.geometric) (x : A.Points)
    (h : ev f (pts s.q x) = pts t.q x) : ev (s.across t f) x = p • x := by
  rw [across_eval,h,t.left]

end Span

variable {H J : Set (Axis → A.Points)} {s t : Span (X A) p}

theorem carries_of_span (hs : ∀ x, pts s.q (toX x) = 0 ↔ x ∈ H)
    (ht : ∀ x, pts t.q (toX x) = 0 ↔ x ∈ J) (f : s.Q.geometric.Hom t.Q.geometric) :
    Carries (geoRep A) p (blocks (s.across t f)) H J := by
  intro x h
  apply (ht _).mp
  rw [eval_blocks,to_of]
  apply s.across_ker t
  rw [← map_nsmul]
  exact (hs _).mpr h

/-- An abstract adjunction on principally polarized varieties. The two laws
used here are symmetry and reversal of composition. -/
structure Adjoint (K : Type) [Field K] where
  Pol : AV K → Type
  rel : {A B : AV K} → Pol A → Pol B → A.geometric.Hom B.geometric →
    B.geometric.Hom A.geometric → Prop
  symm : ∀ {A B : AV K} {a : Pol A} {b : Pol B} {f g}, rel a b f g → rel b a g f
  compose : ∀ {A B C : AV K} {a : Pol A} {b : Pol B} {c : Pol C} {f g u v},
    rel b c f g → rel a b u v → rel a c (comp f u) (comp v g)

variable {D : Adjoint K} {a : D.Pol A} {b : D.Pol (X A)} {u : D.Pol s.Q} {v : D.Pol t.Q}

theorem block_adj (axes : ∀ i, D.rel a b (geometric_map (inc A i)) (geometric_map (pr A i)))
    {Z Y : (X A).geometric.EndRing} (adj : D.rel b b Z Y) (i j : Axis) :
    D.rel a a (blocks Z i j) (blocks Y j i) := by
  have eq := D.compose (D.symm (axes i)) (D.compose adj (axes j))
  rw [reassociate (geometric_map (pr A j))] at eq
  exact eq

theorem across_adj (adjS : D.rel b u (geometric_map s.q) (geometric_map s.r))
    (adjT : D.rel b v (geometric_map t.q) (geometric_map t.r))
    {f : s.Q.geometric.Hom t.Q.geometric} {g : t.Q.geometric.Hom s.Q.geometric}
    (adj : D.rel u v f g) : D.rel b b (s.across t f) (t.across s g) := by
  have eq := D.compose (D.symm adjT) (D.compose adj adjS)
  rw [reassociate (geometric_map s.r)] at eq
  exact eq

/-- The marked isomorphism between the polarized targets gives all six
properties of an integral transport on the original fourth power. -/
theorem of_iso (w : A.geometric.EndRing →+* Metric.Sq n)
    (ros : ∀ x y, D.rel a a x y → w y = (w x)ᵀ)
    (axes : ∀ i, D.rel a b (geometric_map (inc A i)) (geometric_map (pr A i)))
    (hs : ∀ x, pts s.q (toX x) = 0 ↔ x ∈ H)
    (ht : ∀ x, pts t.q (toX x) = 0 ↔ x ∈ J)
    (adjS : D.rel b u (geometric_map s.q) (geometric_map s.r))
    (adjT : D.rel b v (geometric_map t.q) (geometric_map t.r))
    (f : s.Q.geometric.Hom t.Q.geometric) (g : t.Q.geometric.Hom s.Q.geometric)
    (adj : D.rel u v f g) (left : ∀ x, ev g (ev f x) = x) (right : ∀ y, ev f (ev g y) = y)
    (mark : ∀ x, m • x = 0 → ev f (pts s.q x) = pts t.q x) :
    ∃ Z Y, Transport.Arrow (geoRep A) w p m Z Y H J := by
  refine ⟨blocks (s.across t f),blocks (t.across s g),blocks_mul _ _ (t.across_inv s g f right),
    blocks_mul _ _ (s.across_inv t f g left),fun i j =>
      ros _ _ (block_adj axes (across_adj adjS adjT adj) i j),
    carries_of_span hs ht f,carries_of_span ht hs g,?_⟩
  intro x hx
  rw [eval_blocks,s.across_mark t f _ (mark _ (by rw [← map_nsmul,hx,map_zero])),
    map_nsmul,of_to]

#print axioms carries_of_span
#print axioms block_adj
#print axioms of_iso
end Coleman.AV.Power
end

set_option autoImplicit false
noncomputable section
namespace Coleman.AV.Power
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
open Coleman.Blocks Coleman.Transport AV.Change
variable {K : Type} [Field K] {A B : AV K} {p m n : ℕ}

theorem Span.lift (s : Span A p) (co : p.Coprime m) (y : s.Q.Points) (hy : m • y = 0) :
    ∃ x : A.Points, m • x = 0 ∧ pts s.q x = y := by
  obtain ⟨a,b,e⟩ : IsCoprime (p : ℤ) (m : ℤ) := co.isCoprime
  refine ⟨a • pts s.r y,?_,?_⟩
  · rw [smul_comm,← map_nsmul,hy,map_zero,smul_zero]
  · rw [map_zsmul,s.right]
    have h := congrArg (fun z : ℤ => z • y) e
    simpa only [add_smul,mul_smul,natCast_zsmul,hy,smul_zero,add_zero,one_smul] using h

theorem Span.torsion_inj (s : Span A p) (co : p.Coprime m) (x : A.Points) (hx : m • x = 0)
    (h : pts s.q x = 0) : x = 0 := by
  obtain ⟨a,b,e⟩ : IsCoprime (p : ℤ) (m : ℤ) := co.isCoprime
  have hp : p • x = 0 := by rw [← s.left,h,map_zero]
  have t := congrArg (fun z : ℤ => z • x) e.symm
  simpa only [add_smul,mul_smul,natCast_zsmul,hp,hx,smul_zero,add_zero,one_smul] using t

variable [CharZero K] {g N σ : ℕ}

theorem labels (D : Model.Betti A) (hm : 0 < m) (hd : A.dim ≤ 8*g) :
    ∃ n : ℕ, n ≤ (m ^ (16*g))^4 ∧ Nonempty (Fin n ≃ (X A).torsion m) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : Fintype (A.torsion m) := Fintype.ofInjective (D.compare hm).point.symm
    (D.compare hm).point.symm.injective
  let h : (X A).torsion m → Axis → A.torsion m := fun x a =>
    ⟨pts (pr A a) x.val,by
      change m • pts (pr A a) x.val = 0
      rw [← map_nsmul,show m • x.val = 0 from x.property,map_zero]⟩
  have inj : Function.Injective h := by
    intro x y e
    have z : ofX x.val = ofX y.val := funext fun a => congrArg Subtype.val (congrFun e a)
    apply Subtype.ext
    rw [← to_of x.val,← to_of y.val,z]
  let _ := Fintype.ofInjective h inj
  refine ⟨_,(Fintype.card_le_of_injective h inj).trans ?_,⟨(Fintype.equivFin _).symm⟩⟩
  rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,D.degreeT]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hm (by unfold Model.d; omega)) 4

omit [CharZero K] in
theorem Span.equiv (s : Span A p) (co : p.Coprime m) :
    Function.Bijective (restrict m s.q) := by
  constructor
  · intro x y h
    have d : pts s.q x.val = pts s.q y.val := congrArg Subtype.val h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply s.torsion_inj co
    · rw [smul_sub,show m • x.val = 0 from x.property,show m • y.val = 0 from y.property,sub_zero]
    rw [map_sub,d,sub_self]
  · intro y
    obtain ⟨x,hx,e⟩ := s.lift co y.val y.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩

omit [CharZero K] in
theorem torsion_fixed (s : Span (X A) p) (co : p.Coprime m) (z : Gal K)
    (hz : ∀ x : A.torsion m, act z x = x) (y : s.Q.torsion m) : act z y = y := by
  obtain ⟨x,rfl⟩ := (s.equiv co).2 y
  apply Subtype.ext
  change action s.Q z (pts s.q x.val) = pts s.q x.val
  rw [action_pts]
  suffices h : action (X A) z x.val = x.val by rw [h]
  rw [← to_of x.val,to_act]
  apply congrArg toX
  funext i
  exact congrArg Subtype.val (hz ⟨pts (pr A i) x.val,by
    change m • pts (pr A i) x.val = 0
    rw [← map_nsmul,show m • x.val = 0 from x.property,map_zero]⟩)

#print axioms Span.equiv
#print axioms labels
#print axioms torsion_fixed

variable (D : Adjoint K) (C : Coleman.Level.Chart (AlgebraicClosure K) N σ)

/-- Moduli points of arbitrary principally polarized varieties with an
ordering of the entire m-torsion. The ordering need not preserve a chosen
Weil pairing. The underlying polarization is defined over the ground field. -/
structure Fine (g m n : ℕ) where
  point : ∀ (Y : AV K), Y.dim ≤ 32*g → D.Pol Y →
    (Fin n ≃ Y.torsion m) → Fin N → AlgebraicClosure K
  mem : ∀ Y d u e, point Y d u e ∈ C.X
  fixed : ∀ Y d u e, ∀ z : Gal K, (∀ y : Y.torsion m, act z y = y) →
    ∀ j, z (point Y d u e j) = point Y d u e j
  iso : ∀ Y d u e Z b v l, point Y d u e = point Z b v l →
    ∃ (f : Y.geometric.Hom Z.geometric) (r : Z.geometric.Hom Y.geometric),
      D.rel u v f r ∧ (∀ x, ev r (ev f x) = x) ∧ (∀ y, ev f (ev r y) = y) ∧
      ∀ i, ev f (e i).val = (l i).val

variable {D C}

def label (s : Span A p) (co : p.Coprime m) (e : Fin n ≃ A.torsion m) :
    Fin n ≃ s.Q.torsion m :=
  e.trans (Equiv.ofBijective _ (s.equiv co))

omit [CharZero K] in
theorem same_label {s t : Span A p} (co : p.Coprime m) (e : Fin n ≃ A.torsion m)
    (f : s.Q.geometric.Hom t.Q.geometric)
    (h : ∀ i, ev f ((label s co e) i).val = ((label t co e) i).val)
    (x : A.Points) (hx : m • x = 0) : ev f (pts s.q x) = pts t.q x := by
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  have k := h i
  change ev f (pts s.q (e i).val) = pts t.q (e i).val at k
  rw [hi] at k
  exact k

#print axioms same_label

open Model
variable [Fact p.Prime] {U : Set (Tuples A p)}
  {b : LinearMap.BilinForm (ZMod p) (Model.Mod A p)}

omit [CharZero K] in
theorem sub (T : Betti A) (h : ProductEligible T b U) :
    ∃ H : AddSubgroup (X A).Points, (∀ x, toX x ∈ H ↔ x ∈ Model.image T U) ∧
      Set.Finite (H : Set (X A).Points) ∧ AV.Stable H ∧ ∀ x ∈ H, p • x = 0 := by
  let L : AddSubgroup (Tuples A p) :=
    { carrier := U
      zero_mem' := (h.2 0).mpr (by intro v _; simp)
      add_mem' := by
        intro x y hx hy
        apply (h.2 _).mpr
        intro v hv
        simp only [Pi.add_apply,map_add,LinearMap.add_apply]
        have hx' := (h.2 x).mp hx v hv
        have hy' := (h.2 y).mp hy v hv
        refine Eq.trans ?_ ((congrArg₂ (· + ·) hx' hy').trans (add_zero _))
        abel
      neg_mem' := by
        intro x hx
        apply (h.2 _).mpr
        intro v hv
        have e := congrArg Neg.neg ((h.2 x).mp hx v hv)
        simpa only [Pi.neg_apply,map_neg,LinearMap.neg_apply,neg_add,neg_zero] using e }
  let map : Tuples A p →+ (Axis → A.Points) :=
    { toFun := fun x => T.tor.atLevel p ∘ x
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  let H := (L.map map).map toX
  have eq (x) : toX x ∈ H ↔ x ∈ Model.image T U := by
    constructor
    · rintro ⟨y,hy,e⟩
      have he : y = x := by simpa only [of_to] using congrArg ofX e
      exact he ▸ hy
    · exact fun hx => ⟨x,hx,rfl⟩
  refine ⟨H,eq,?_,?_,?_⟩
  · exact ((Set.toFinite U).image map).image (toX (A := A))
  · intro z x hx
    rw [← to_of x] at hx ⊢
    rw [to_act,eq,h.1]
    exact (eq _).mp hx
  · intro x hx
    rw [← to_of x] at hx ⊢
    rw [← map_nsmul,Model.ann T (Fact.out : p.Prime).pos U _ ((eq _).mp hx),map_zero]

theorem eligible_span (T : Betti A) (h : ProductEligible T b U) :
    ∃ s : Span (X A) p, ∀ x, pts s.q (toX x) = 0 ↔ x ∈ Model.image T U := by
  obtain ⟨H,eq,fin,st,ann⟩ := sub T h
  obtain ⟨s,e⟩ := span_exists H fin st ann
  exact ⟨s,fun x => (e _).trans (eq _)⟩

#print axioms sub
#print axioms eligible_span

/-- The principal polarization on the fourth power is the product.
At a maximal isotropic quotient its adjunction reverses the isogeny. -/
structure Polarized (D : Adjoint K) (T : Model.Polar A) (p : ℕ) [Fact p.Prime] where
  a : D.Pol A
  prod : D.Pol (X A)
  ros : ∀ x y, D.rel a a x y → Coordinates.realAction T.P T.t y = (Coordinates.realAction T.P T.t x)ᵀ
  axes : ∀ i, D.rel a prod (geometric_map (inc A i)) (geometric_map (pr A i))
  weil : LinearMap.BilinForm (ZMod p) (Model.Mod A p)
  alt : ∀ x y, weil x y = -weil y x
  nd : ∀ x, (∀ y, weil x y = 0) → x = 0
  adj : ∀ u x y, weil (Reduction.act p T.toBetti.matrix u x) y =
    weil x (Reduction.act p T.toBetti.matrix (T.dag u) y)
  desc : ∀ U, ProductEligible T.toBetti weil U → ∀ s : Span (X A) p,
    (∀ x, pts s.q (toX x) = 0 ↔ x ∈ Model.image T.toBetti U) →
    ∃ v : D.Pol s.Q, D.rel prod v (geometric_map s.q) (geometric_map s.r)

theorem marking {T : Model.Polar A} (F : Fine D C g m n) (L : Polarized D T p)
    (e : Fin n ≃ (X A).torsion m) (hd : A.dim ≤ 8*g) (co : p.Coprime m) :
    Marking T m p C := by
  classical
  let good := ProductEligible T.toBetti L.weil
  have spe (u : Subtype good) := eligible_span T.toBetti u.property
  choose s ker using spe
  choose v adj using fun u => L.desc u.val u.property (s u) (ker u)
  have dim (i) : (s i).Q.dim ≤ 32*g := by
    rw [(s i).dim]
    exact (dim_le A).trans (by omega)
  let value (i) := F.point (s i).Q (dim i) (v i) (label (s i) co e)
  let point := fun U => if h : good U then value ⟨U,h⟩ else 0
  have eq (U) (h : good U) : point U = value ⟨U,h⟩ := dite_eq_left h
  refine Marking.mk L.weil L.alt L.nd L.adj point ?_ ?_ ?_
  · intro U h
    rw [eq U h]
    exact F.mem _ _ _ _
  · intro U h z hz
    rw [eq U h]
    exact F.fixed _ _ _ _ z (torsion_fixed (s ⟨U,h⟩) co z hz)
  · intro U J h k a
    rw [eq U h,eq J k] at a
    let i : Subtype good := ⟨U,h⟩
    let j : Subtype good := ⟨J,k⟩
    obtain ⟨f,r,ar,l,r',mk⟩ := F.iso _ (dim i) (v i) (label (s i) co e)
      _ (dim j) (v j) (label (s j) co e) a
    exact of_iso _ L.ros L.axes (ker i) (ker j) (adj i) (adj j) f r ar l r'
      (same_label (s := s i) (t := s j) co e f mk)

#print axioms marking

/-- Classical inputs stated independently for products, principal objects,
and moduli with full markings. -/
def Geometry (g : ℕ) : Prop :=
  ∃ (m N σ : ℕ) (Bnd : ℕ → ℕ), 2 < m ∧ ∀ (K : Type) [Field K] [NumberField K],
    ∃ (D : Adjoint K) (C : Coleman.Level.Chart (AlgebraicClosure K) N σ),
      Coleman.Level.Capped Bnd C.X ∧
      (∀ n, n ≤ (m ^ (16*g))^4 → Nonempty (Fine D C g m n)) ∧
      (∀ A : AV K, ∃ (Z : AV K) (l : Z.Hom A) (j : A.Hom Z),
        comp l j = ident A ∧ Z.dim ≤ 8*A.dim ∧ Nonempty (D.Pol Z)) ∧
      (∀ Z : AV K, Nonempty (D.Pol Z) → ∃ T : Model.Polar Z,
        ∀ p : ℕ, ∀ [Fact p.Prime], m < p → Nonempty (Polarized D T p))

theorem Geometry.system (hyp : Geometry g) : Model.System g := by
  obtain ⟨m,N,σ,Bnd,hm,alg⟩ := hyp
  refine ⟨m,N,σ,Bnd,hm,?_⟩
  intro F _ _
  obtain ⟨D,C,cap,fine,zar,principal⟩ := alg F
  refine ⟨C,cap,?_⟩
  intro A hd
  obtain ⟨Z,l,j,id,hZ,pp⟩ := zar A
  have dim : Z.dim ≤ 8*g := hZ.trans (Nat.mul_le_mul_left _ hd)
  obtain ⟨T,pol⟩ := principal Z pp
  obtain ⟨n,hn,⟨e⟩⟩ := labels T.toBetti (by omega : 0 < m) dim
  obtain ⟨M⟩ := fine n hn
  refine ⟨Z,l,j,T,id,dim,?_⟩
  intro p hp h
  obtain ⟨L⟩ := pol p h
  exact marking M L e dim ((hp.out.coprime_iff_not_dvd).mpr
    (fun dv => h.not_ge (Nat.le_of_dvd (by omega) dv)))

#print axioms Geometry.system
end Coleman.AV.Power
end

set_option autoImplicit false
noncomputable section
namespace Coleman.AV.Power.Zarhin
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
open Coleman.Blocks Coleman.Transport
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

/-- Norm identity over the integers, before reducing on the kernel. -/
def quaternion (a b c d : ℤ) : Four ℤ :=
  !![a,-b,-c,-d; b,a,-d,c; c,d,a,-b; d,-c,b,a]

theorem norm (a b c d : ℤ) :
    (quaternion a b c d)ᵀ * quaternion a b c d =
      (a^2+b^2+c^2+d^2) • (1 : Four ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternion,Matrix.mul_apply,Fin.sum_univ_four] <;> ring

def act (M : Four ℤ) : (Axis → V) →+ (Axis → V) where
  toFun x i := ∑ j, M i j • x j
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [smul_add,Finset.sum_add_distrib]

def ortho (e : V →+ V →+ W) (x y : Axis → V) : W := ∑ i, e (x i) (y i)

theorem bilinear (e : V →+ V →+ W) (M : Four ℤ) (x y : Axis → V) :
    ortho e (act M x) y = ortho e x (act Mᵀ y) := by
  change (∑ i, e (∑ j, M i j • x j) (y i)) = ∑ j, e (x j) (∑ i, M i j • y i)
  simp only [map_sum,map_zsmul,sum_at,AddMonoidHom.smul_apply]
  exact Finset.sum_comm

theorem mult (M N : Four ℤ) (x : Axis → V) : act M (act N x) = act (M*N) x := by
  funext i
  change (∑ j, M i j • ∑ k, N j k • x k) = ∑ k, (M*N) i k • x k
  simp only [Matrix.mul_apply,Finset.smul_sum,Finset.sum_smul,mul_smul]
  exact Finset.sum_comm

theorem square (n : ℤ) (x : Axis → V) :
    act (n • (1 : Four ℤ)) x = n • x := by
  funext i
  change (∑ j, (n • (1 : Four ℤ)) i j • x j) = n • x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem negative [Fintype V] (M : Four ℤ)
    (h : Mᵀ * M = ((Fintype.card V : ℤ) - 1) • (1 : Four ℤ)) (x : Axis → V) :
    act Mᵀ (act M x) = -x := by
  rw [mult,h,square,sub_smul,one_smul,natCast_zsmul]
  have ann : Fintype.card V • x = 0 := by
    funext i
    exact card_nsmul_eq_zero (x := x i)
  rw [ann,zero_sub]

theorem isotropic [Fintype V] (M : Four ℤ)
    (h : Mᵀ * M = ((Fintype.card V : ℤ) - 1) • (1 : Four ℤ))
    (e : V →+ V →+ W) (x y : Axis → V) :
    ortho e x y + ortho e (act M x) (act M y) = 0 := by
  rw [bilinear,negative M h]
  simp [ortho]

#print axioms norm
#print axioms isotropic

variable {K : Type} [Field K] {A : AV K}

abbrev Eight (A : AV K) := product (X A) (X A)

def op (A : AV K) (M : Four ℤ) : (X A).EndRing :=
  ∑ i : Axis, comp (inc A i) (∑ j : Axis, M i j • pr A j)

theorem sum_pts {B C : AV K} (f : Axis → B.Hom C) (x : B.Points) :
    pts (∑ i, f i) x = ∑ i, pts (f i) x := map_sum (AV.evaluate x) f _

theorem op_eval (M : Four ℤ) (x : Axis → A.Points) :
    pts (op A M) (toX x) = toX (act M x) := by
  rw [op,sum_pts]
  conv => rhs; unfold toX
  rw [sum_at]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pts_comp,sum_pts]
  have h (j) : pts (pr A j) (toX x) = x j := congrFun (of_to x) j
  simp only [pts_zsmul,h]
  rfl

variable (H : AddSubgroup A.Points)

def embed : (Axis → H) →+ (X A).Points where
  toFun x := toX (H.subtype ∘ x)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

theorem embed_inj : Function.Injective (embed H) := by
  intro x y h
  have e : toX (H.subtype ∘ x) = toX (H.subtype ∘ y) := h
  have d := congrArg ofX e
  rw [of_to,of_to] at d
  exact funext fun i => Subtype.ext (congrFun d i)

theorem on_kernel (M : Four ℤ) (x : Axis → H) :
    pts (op A M) (embed H x) = embed H (act M x) := by
  change pts (op A M) (toX (H.subtype ∘ x)) = toX _
  rw [op_eval]
  apply congrArg toX
  funext i
  change (∑ j, M i j • H.subtype (x j)) = H.subtype (∑ j, M i j • x j)
  simp only [map_sum,map_zsmul]

def duo : (Axis → H) × (Axis → H) →+ (Eight A).Points where
  toFun t := pair (embed H t.1) (embed H t.2)
  map_zero' := by simp [pair]
  map_add' u v := by simp only [Prod.fst_add,Prod.snd_add,map_add,pair]; abel

theorem duo_inj : Function.Injective (duo H) := by
  intro x y h
  have e : pair (embed H x.1) (embed H x.2) = pair (embed H y.1) (embed H y.2) := h
  exact Prod.ext (embed_inj H (pair_inj.mp e).1) (embed_inj H (pair_inj.mp e).2)

def graph (M : Four ℤ) : (Axis → H) →+ (Eight A).Points :=
  (duo H).comp ((AddMonoidHom.id _).prod (act M))

theorem graph_inj (M : Four ℤ) : Function.Injective (graph H M) := fun _ _ e =>
  congrArg Prod.fst (duo_inj H e)

theorem graph_eq (M : Four ℤ) (x : Axis → H) :
    graph H M x = pair (embed H x) (pts (op A M) (embed H x)) := by
  rw [on_kernel]
  rfl

theorem stable (M : Four ℤ) (h : AV.Stable H) : AV.Stable (graph H M).range := by
  rintro z _ ⟨x,rfl⟩
  let y : Axis → H := fun i => ⟨action A z (x i).val,h z _ (x i).property⟩
  have eq : action (X A) z (embed H x) = embed H y := to_act z (H.subtype ∘ x)
  exact ⟨y,by rw [graph_eq,graph_eq,action_pair,action_pts,eq]⟩

#print axioms op_eval
#print axioms graph_inj
#print axioms stable

variable {H} {Q : AV K} {q : (Eight A).Hom Q} {M : Four ℤ}

def difference (f : (X A).EndRing) : (Eight A).Hom (X A) :=
  π₂ _ _ - comp f (π₁ _ _)

theorem diff_pair (f : (X A).EndRing) (x y : (X A).Points) :
    pts (difference f) (pair x y) = y - pts f x := by
  have e := map_sub (AV.evaluate (pair x y)) (π₂ _ _) (comp f (π₁ _ _))
  change pts (difference f) _ = pts (π₂ _ _) _ - pts (comp f (π₁ _ _)) _ at e
  rw [e,pts_comp,fst_pair,snd_pair]

theorem retraction (hq : Cover q)
    (ker : ∀ x, pts q x = 0 ↔ x ∈ (graph H M).range) :
    ∃ (l : Q.Hom A) (j : A.Hom Q), comp l j = ident A := by
  let f := op A M
  obtain ⟨r,e⟩ := hq.factor (difference f) (by
    intro t ht
    obtain ⟨x,rfl⟩ := (ker t).mp ht
    rw [graph_eq,diff_pair,sub_self])
  have id : comp r (comp q (i₂ _ _)) = ident (X A) := by
    rw [← reassociate,e]
    apply Change.ground_inj (X A)
    apply AddMonoidHom.ext
    intro x
    change pts (comp (difference f) (i₂ _ _)) x = pts (ident _) x
    have p : pts (i₂ (X A) (X A)) x = pair 0 x := by simp [pair]
    rw [pts_comp,p,diff_pair,map_zero,sub_zero,pts_ident]
  refine ⟨comp (pr A 0) r,comp (comp q (i₂ _ _)) (inc A 0),?_⟩
  rw [reassociate,← reassociate r,id,ident_comp]
  change comp (comp (π₁ A A) (π₁ _ _)) (comp (i₁ _ _) (i₁ A A)) = _
  rw [reassociate,← reassociate (π₁ _ _) (i₁ _ _),left_left,ident_comp,left_left]

#print axioms retraction

/-- A polarization with finite stable kernel H and the classical isotropic
descent theorem on its eighth power. The kernel of the quotient has
square order equal to the order of the product polarization kernel. -/
structure Polarizable (D : Adjoint K) (A : AV K) where
  H : AddSubgroup A.Points
  fin : Fintype H
  stable : AV.Stable H
  W : Type
  [group : AddCommGroup W]
  e : H →+ H →+ W
  desc : ∀ (Y : AV K) (f : (Eight A).Hom Y), Cover f →
    (∀ z, pts f z = 0 → ∃ t, duo H t = z) →
    (∀ t u, pts f (duo H t) = 0 → pts f (duo H u) = 0 →
      ortho e t.1 u.1 + ortho e t.2 u.2 = 0) →
    Nat.card (pts f).ker ^ 2 = Nat.card H ^ 8 → Nonempty (D.Pol Y)

attribute [instance] Polarizable.group

theorem exact_card [Fintype H] (ker : ∀ x, pts q x = 0 ↔ x ∈ (graph H M).range) :
    Nat.card (pts q).ker ^ 2 = Nat.card H ^ 8 := by
  have eq : (pts q).ker = (graph H M).range := AddSubgroup.ext ker
  have card : Nat.card (graph H M).range = Nat.card (Axis → H) :=
    Nat.card_congr (Equiv.ofInjective _ (graph_inj H M)).symm
  rw [eq,card,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,← pow_mul]

theorem kernel_eq (ker : ∀ x, pts q x = 0 ↔ x ∈ (graph H M).range)
    {z : (Axis → H) × (Axis → H)} (hz : pts q (duo H z) = 0) :
    z.2 = act M z.1 := by
  obtain ⟨x,hx⟩ := (ker _).mp hz
  have e : (x,act M x) = z := duo_inj H hx
  rw [← e]

theorem construct [CharZero K] {D : Adjoint K} (a : Polarizable D A)
    (M : Four ℤ) (h : Mᵀ * M = ((Nat.card a.H : ℤ) - 1) • (1 : Four ℤ)) :
    ∃ (Z : AV K) (l : Z.Hom A) (j : A.Hom Z),
      comp l j = ident A ∧ Z.dim ≤ 8*A.dim ∧ Nonempty (D.Pol Z) := by
  let _ := a.fin
  rw [Nat.card_eq_fintype_card] at h
  let L := (graph a.H M).range
  let _ : Fintype L := (Set.finite_range (graph a.H M)).fintype
  obtain ⟨T⟩ := Aff.space_of_stable L (stable a.H M a.stable)
  obtain ⟨Z,q,hq,_,eq⟩ := Aff.quotient_of_space T
  have ker (x) : pts q x = 0 ↔ x ∈ (graph a.H M).range := by
    simpa only [map_zero,sub_zero,eq_comm (a := (0 : Z.Points))] using eq 0 x
  obtain ⟨l,j,id⟩ := retraction hq ker
  refine ⟨Z,l,j,id,?_,a.desc Z q hq ?_ ?_ (exact_card ker)⟩
  · obtain ⟨fin,sur⟩ := hq.1
    have e : Z.dim = (Eight A).dim := congrArg (fun v : WithBot ℕ∞ => (v.unbotD 0).toNat)
      (dimension_finite_surjective (raw q).hom.hom.left).symm
    rw [e]
    apply (product_dim_le _ _).trans
    have := dim_le A
    omega
  · intro z hz
    obtain ⟨x,e⟩ := (ker _).mp hz
    exact ⟨(x,act M x),e⟩
  · intro z w hz hw
    rw [kernel_eq ker hz,kernel_eq ker hw]
    exact isotropic M h a.e z.1 w.1

#print axioms exact_card
#print axioms construct

/-- An integer quaternion with norm congruent to minus one. -/
theorem quaternion_exists (four : ∀ n : ℕ, ∃ a b c d : ℕ, a^2+b^2+c^2+d^2 = n)
    (H : AddSubgroup A.Points) [Fintype H] :
    ∃ M : Four ℤ, Mᵀ * M = ((Nat.card H : ℤ) - 1) • (1 : Four ℤ) := by
  obtain ⟨a,b,c,d,e⟩ := four (Nat.card H - 1)
  have pos : 1 ≤ Nat.card H := Nat.card_pos
  refine ⟨quaternion a b c d,?_⟩
  have k := congrArg (Nat.cast : ℕ → ℤ) e
  simp only [Nat.cast_sub pos,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at k
  rw [norm,k]

/-- The external ingredients involve polarizations and their adjunctions,
periods and moduli. No retractions or transports are supplied. -/
def ClassicalGeometry (g : ℕ) : Prop :=
  ∃ (m N σ : ℕ) (Bnd : ℕ → ℕ), 2 < m ∧ ∀ (K : Type) [Field K] [NumberField K],
    ∃ (D : Adjoint K) (C : Coleman.Level.Chart (AlgebraicClosure K) N σ),
      Coleman.Level.Capped Bnd C.X ∧
      (∀ n, n ≤ (m ^ (16*g))^4 → Nonempty (Fine D C g m n)) ∧
      (∀ A : AV K, Nonempty (Polarizable D A)) ∧
      (∀ Z : AV K, Nonempty (D.Pol Z) → ∃ T : Model.Polar Z,
        ∀ p : ℕ, ∀ [Fact p.Prime], m < p → Nonempty (Polarized D T p))

theorem ClassicalGeometry.reduce {g : ℕ} (c : ClassicalGeometry g)
    (four : ∀ n : ℕ, ∃ a b c d : ℕ, a^2+b^2+c^2+d^2 = n) :
    Model.System g := by
  apply Geometry.system
  obtain ⟨m,N,σ,Bnd,hm,data⟩ := c
  refine ⟨m,N,σ,Bnd,hm,?_⟩
  intro F _ _
  obtain ⟨D,C,cap,fine,z,pol⟩ := data F
  refine ⟨D,C,cap,fine,?_,pol⟩
  intro A
  obtain ⟨a⟩ := z A
  let _ := a.fin
  obtain ⟨M,h⟩ := quaternion_exists four a.H
  exact construct a M h

#print axioms quaternion_exists
#print axioms ClassicalGeometry.reduce

open Module UniformBombieriLang.UniformPoints.PointBounds

theorem ClassicalGeometry.system {g : ℕ} (c : ClassicalGeometry g) :
    Model.System g := c.reduce Nat.sum_four_squares

theorem coleman {g : ℕ} (c : ClassicalGeometry g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Model.coleman c.system deg

theorem tate {g : ℕ} (c : ClassicalGeometry (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Model.tate c.system deg

#print axioms ClassicalGeometry.system
#print axioms coleman
#print axioms tate
end Coleman.AV.Power.Zarhin
end
