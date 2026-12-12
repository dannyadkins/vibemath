import frey_mazur.formal.Analytic

set_option autoImplicit false
noncomputable section
namespace Coleman.Pairing
open AV AV.Change AV.Power Blocks Model Analytic Period Module
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
variable {K : Type} [Field K] {A : AV K} {D : Adjoint K} {a : D.Pol A}
    {prod : D.Pol (X A)} {p : ℕ} [Fact p.Prime]

def killed (s : Span (X A) p) (x : Axis → A.torsion p) : Prop :=
  pts s.q (toX fun i => (x i).val) = 0

/-- The polarization laws on the torsion of the variety itself. -/
structure Weil (a : D.Pol A) (prod : D.Pol (X A)) (p : ℕ) where
  form : A.torsion p →+ A.torsion p →+ ZMod p
  skew : ∀ x y, form x y = -form y x
  faithful : ∀ x, (∀ y, form x y = 0) → x = 0
  adj : ∀ u v, D.rel a a (geometric_map u) (geometric_map v) →
    ∀ x y, form (AV.restrict p u x) y = form x (AV.restrict p v y)
  desc : ∀ s : Span (X A) p, (∀ x, killed s x ↔ ∀ y, killed s y →
      ∑ i, form (x i) (y i) = 0) →
    ∃ v : D.Pol s.Q, D.rel prod v (geometric_map s.q) (geometric_map s.r)

variable [CharZero K] (C : Betti A) (W : Weil a prod p)

def identTor : Model.Mod A p ≃+ A.torsion p :=
  (C.compare (Fact.out : p.Prime).pos).point

def linear (e : Model.Mod A p ≃+ A.torsion p)
    (b : A.torsion p →+ A.torsion p →+ ZMod p) : LinearMap.BilinForm (ZMod p) (Model.Mod A p) :=
  AddMonoidHom.toZModLinearMap p {
    toFun x := AddMonoidHom.toZModLinearMap p ((b (e x)).comp e.toAddMonoidHom)
    map_zero' := by ext y; simp
    map_add' x y := by ext z; simp }

def pull : LinearMap.BilinForm (ZMod p) (Model.Mod A p) :=
  linear (identTor C) W.form

theorem nd (x : Model.Mod A p) (hx : ∀ y, pull C W x y = 0) : x = 0 := by
  apply (identTor C).injective
  rw [map_zero]
  apply W.faithful
  intro y
  obtain ⟨z,rfl⟩ := (identTor C).surjective y
  exact hx z

theorem coordinates (x : Axis → A.torsion p) :
    ∃ z : Tuples A p, identTor C ∘ z = x :=
  ⟨(identTor C).symm ∘ x,funext fun i => (identTor C).apply_symm_apply (x i)⟩

theorem test {U : Set (Tuples A p)} (s : Span (X A) p)
    (ker : ∀ x, pts s.q (toX x) = 0 ↔ x ∈ Model.image C U)
    (x : Tuples A p) : killed s (identTor C ∘ x) ↔ x ∈ U := by
  rw [killed,ker]
  constructor
  · rintro ⟨y,hy,e⟩
    have hyx : y = x := funext fun i => (identTor C).injective (Subtype.ext (congrFun e i))
    exact hyx ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem isotropic {U : Set (Tuples A p)} (s : Span (X A) p)
    (ker : ∀ x, pts s.q (toX x) = 0 ↔ x ∈ Model.image C U)
    (h : ProductEligible C (pull C W) U) (x : Axis → A.torsion p) :
    killed s x ↔ ∀ y, killed s y → ∑ i, W.form (x i) (y i) = 0 := by
  obtain ⟨z,rfl⟩ := coordinates C x
  rw [test C s ker,h.2]
  constructor
  · intro e y hy
    obtain ⟨v,rfl⟩ := coordinates C y
    rw [test C s ker] at hy
    rw [Fin.sum_univ_four]
    exact e v hy
  · intro e v hv
    have he := e _ ((test C s ker v).mpr hv)
    rw [Fin.sum_univ_four] at he
    exact he

#print axioms nd
#print axioms isotropic

theorem inclusion_eq (u : A.EndRing) : (extension A).inclusion u = geometric_map u := by
  apply geo_inj A
  rw [(extension A).acts]
  exact AddMonoidHom.ext fun x => (ev_ground u x).symm

variable {C : Betti A} {P : Coord (d A)} (R : Rosati a C P)

theorem pairing_adj (u : A.EndRing) (x y : Model.Mod A p) :
    pull C W (Reduction.act p C.matrix u x) y =
    pull C W x (Reduction.act p C.matrix (R.dag u) y) := by
  have e : D.rel a a (geometric_map u) (geometric_map (R.dag u)) := by
    rw [← inclusion_eq,← inclusion_eq]
    exact (R.ground_adj u).choose_spec
  let I := C.compare (Fact.out : p.Prime).pos
  change W.form (I.point (Reduction.act p C.matrix u x)) (I.point y) =
    W.form (I.point x) (I.point (Reduction.act p C.matrix (R.dag u) y))
  rw [I.intertwine,I.intertwine]
  exact W.adj _ _ e _ _

def product (axes : ∀ i, D.rel a prod (geometric_map (inc A i)) (geometric_map (pr A i))) :
    Polarized D R.polar p where
  a := a
  prod := prod
  ros := R.ros
  axes := axes
  weil := pull C W
  alt _ _ := W.skew _ _
  nd := nd C W
  adj := pairing_adj W R
  desc _ h s ker := W.desc s (isotropic C W s ker h)

#print axioms inclusion_eq
#print axioms pairing_adj
#print axioms product

structure Principal (D : Adjoint K) (A : AV K) (m : ℕ) where
  a : D.Pol A
  prod : D.Pol (X A)
  axes : ∀ i, D.rel a prod (geometric_map (inc A i)) (geometric_map (pr A i))
  adj : ∀ x, ∃ y, D.rel a a x y
  gal : ∀ g : Gal K, ∀ x y, D.rel a a x y →
    D.rel a a ((extension A).gal g x) ((extension A).gal g y)
  uniform : ∃ (L : Type) (_ : Field L) (_ : Algebra (AlgebraicClosure K) L)
    (T : Atlas A L), Compatible a T
  weil : ∀ p : ℕ, ∀ [Fact p.Prime], m < p → Nonempty (Weil a prod p)

theorem Principal.realization {m : ℕ} (B : Principal D A m) :
    ∃ T : Model.Polar A, ∀ p : ℕ, ∀ [Fact p.Prime], m < p → Nonempty (Polarized D T p) := by
  obtain ⟨L,field,alg,T,h⟩ := B.uniform
  obtain ⟨C,P,R⟩ := realize T h B.adj B.gal
  refine ⟨R.polar,?_⟩
  intro p _ hp
  obtain ⟨W⟩ := B.weil p hp
  exact ⟨product W R B.axes⟩

#print axioms Principal.realization

open AV.Power.Zarhin UniformBombieriLang.UniformPoints.PointBounds MvPolynomial

def Inputs (g : ℕ) : Prop :=
  ∃ (m N σ : ℕ) (Bnd : ℕ → ℕ), 2 < m ∧ ∀ (K : Type) [Field K] [NumberField K],
    ∃ (D : Adjoint K) (T : Set (MvPolynomial (Fin N) (AlgebraicClosure K)))
      (bound : N ≤ σ) (degree : ∀ f ∈ T, f.totalDegree ≤ σ) (h : Forms.Hyperbolic T),
      Coleman.Level.Capped Bnd {x | ∀ f ∈ T, eval x f = 0} ∧
      (∀ n, n ≤ (m ^ (16*g))^4 → Nonempty (Fine D (Forms.chart T bound degree h) g m n)) ∧
      (∀ A : AV K, Nonempty (Polarizable D A)) ∧
      (∀ Z : AV K, Nonempty (D.Pol Z) → Nonempty (Principal D Z m))

theorem Inputs.forms {g : ℕ} (h : Inputs g) : Forms.Inputs g := by
  obtain ⟨m,N,σ,Bnd,hm,all⟩ := h
  refine ⟨m,N,σ,Bnd,hm,?_⟩
  intro K _ _
  obtain ⟨D,T,b,d,c,cap,f,pol,pp⟩ := all K
  exact ⟨D,T,b,d,c,cap,f,pol,fun Z hZ => (pp Z hZ).some.realization⟩

theorem coleman {g : ℕ} (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Forms.coleman h.forms deg

theorem tate {g : ℕ} (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Forms.tate h.forms deg

#print axioms Inputs.forms
#print axioms coleman
#print axioms tate
end Coleman.Pairing
end
