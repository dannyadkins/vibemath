import frey_mazur.formal.Charts
import frey_mazur.formal.Tangent

set_option autoImplicit false
noncomputable section
namespace Coleman.Smooth
open AV AV.Change AV.ExtensionPoints AV.Power Model Period Module Filter Topology
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
variable {K : Type} [Field K] [CharZero K] {A : AV K}
    {L : Type} [Field L] [Algebra (AlgebraicClosure K) L] [IsAlgClosed L]

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
theorem divide (A : AV K) (n : ℕ) (hn : 0 < n) (x : Values A L) :
    ∃ y, n • y = x := by
  let f := (raw (n • ident A.geometric)).hom.hom
  have fin : IsFinite f.left := (mult_cover A.geometric n hn).1.1
  have sur : Surjective f.left := (mult_cover A.geometric n hn).1.2
  let b : Spec (.of L) ⟶ A.geometric.G.X.left := (Additive.toMul x).left
  obtain ⟨v,hv⟩ := (finite_sections (pullback.snd f.left b)).2.some
  let z := v ≫ pullback.fst f.left b
  have hz : z ≫ f.left = b := by
    rw [show z = v ≫ pullback.fst f.left b from rfl,Category.assoc,pullback.condition,
      ← Category.assoc,hv,Category.id_comp]
  have hw : z ≫ A.geometric.G.X.hom = (domain K L).hom := by
    have a : f.left ≫ A.geometric.G.X.hom = A.geometric.G.X.hom := Over.w f
    rw [← a,← Category.assoc,hz]
    exact Over.w _
  let y : Values A L := Additive.ofMul (Over.homMk z hw)
  have hμ : atPt L y (ident A.geometric) = y :=
    congrArg Additive.ofMul (Category.comp_id (Additive.toMul y))
  have eq : atPt L y (n • ident A.geometric) = x :=
    Additive.toMul.injective (Over.OverMorphism.ext hz)
  exact ⟨y,by rwa [map_nsmul,hμ] at eq⟩
end

theorem connected {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [CompactSpace Y] {n : ℕ} (e : OpenPartialHomeomorph (RealSpace n) Y)
    (src : 0 ∈ e.source) (zero : e 0 = 0)
    (div : ∀ k : ℕ, 0 < k → ∀ x : Y, ∃ y, k • y = x) : PreconnectedSpace Y := by
  let H := AddSubgroup.connectedComponentOfZero Y
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds src)
  have eq := e.map_nhds_eq src
  rw [zero] at eq
  have nb : (H : Set Y) ∈ 𝓝 (0 : Y) := by
    rw [← eq]
    refine mem_of_superset (image_mem_map (Metric.ball_mem_nhds (0 : RealSpace n) hr)) ?_
    exact ((convex_ball (0 : RealSpace n) r).isPreconnected.image e
      (e.continuousOn.mono h)).subset_connectedComponent ⟨0,Metric.mem_ball_self hr,zero⟩
  have : Finite (Y ⧸ H) := H.quotient_finite_of_isOpen (H.isOpen_of_mem_nhds nb)
  have all : connectedComponent (0 : Y) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y,rfl⟩ := div (Nat.card (Y ⧸ H)) Nat.card_pos x
    change _ ∈ H
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [QuotientAddGroup.mk_nsmul,card_nsmul_eq_zero']
  exact ⟨all ▸ isPreconnected_connectedComponent (x := (0 : Y))⟩

#print axioms divide
#print axioms connected

/-- Ordinary smooth coordinates on extension points, with no chosen covering,
periods, Lie exponential or connectedness hypothesis. -/
structure Manifold (A : AV K) (L : Type) [Field L] [Algebra (AlgebraicClosure K) L] where
  top : TopologicalSpace (Values A L)
  group : @IsTopologicalAddGroup (Values A L) top _
  compact : @CompactSpace (Values A L) top
  U : @Lie.Chart (RealSpace (d A)) (Values A L) _ _ _ top
  cont : ∀ u, @Continuous _ _ top top (applyEnd L (A := A) u)
  twice : ∀ u, ContDiffAt ℝ 2 (@Tangent.localAction _ _ _ _ top U.e (applyEnd L (A := A) u)) 0

variable (T : Manifold A L) {D : Adjoint K} {a : D.Pol A}

def tangent (u : A.geometric.EndRing) : RealSpace (d A) →L[ℝ] RealSpace (d A) :=
  let := T.top
  fderiv ℝ (Tangent.localAction T.U.e (applyEnd L (A := A) u)) 0

def Adjunction (a : D.Pol A) (T : Manifold A L) : Prop :=
  ∃ P : Coord (d A), ∀ u v, D.rel a a u v →
    ∀ x y, P (tangent T u x) ⬝ᵥ P y = P x ⬝ᵥ P (tangent T v y)

theorem conn : @PreconnectedSpace (Values A L) T.top := by
  let := T.top
  let := T.group
  let := T.compact
  exact connected T.U.e T.U.o T.U.zero (divide A)

def atlas : Analytic.Atlas A L := by
  let := T.top
  let := T.group
  let := T.compact
  let := conn T
  exact ⟨T.top,T.group,T.compact,conn T,(Tangent.logarithm T.U).some,T.cont⟩

theorem compatible (h : Adjunction a T) : Analytic.Compatible a (atlas T) := by
  let := T.top
  let := T.group
  let := T.compact
  let := conn T
  intro p hp _
  obtain ⟨P,adj⟩ := h
  obtain ⟨B,hB⟩ := Tangent.conjugate (Tangent.realize T.U) (p := p) hp
  refine ⟨B.trans P,?_⟩
  intro u v r f g hf hg x y
  change P (B (f x)) ⬝ᵥ P (B y) = P (B x) ⬝ᵥ P (B (g y))
  rw [hB _ (T.cont u) (T.twice u) _ hf,hB _ (T.cont v) (T.twice v) _ hg]
  exact adj _ _ r _ _

#print axioms conn
#print axioms compatible

open AV.Power.Zarhin Tables Constants UniformBombieriLang.UniformPoints.PointBounds

structure Principal (D : Adjoint K) (A : AV K) (m : ℕ) where
  a : D.Pol A
  prod : D.Pol (X A)
  axes : ∀ i, D.rel a prod (geometric_map (inc A i)) (geometric_map (pr A i))
  adj : ∀ x, ∃ y, D.rel a a x y
  gal : ∀ g : Gal K, ∀ x y, D.rel a a x y →
    D.rel a a ((extension A).gal g x) ((extension A).gal g y)
  uniform : ∃ (L : Type) (_ : Field L) (_ : Algebra (AlgebraicClosure K) L)
    (_ : IsAlgClosed L) (T : Manifold A L), Adjunction a T
  weil : ∀ p : ℕ, ∀ [Fact p.Prime], m < p → Nonempty (Pairing.Weil a prod p)


def Principal.pairing {m : ℕ} (B : Principal D A m) : Pairing.Principal D A m := by
  refine ⟨B.a,B.prod,B.axes,B.adj,B.gal,?_,B.weil⟩
  obtain ⟨F,field,alg,closed,T,h⟩ := B.uniform
  exact ⟨F,field,alg,atlas T,compatible T h⟩

/-- The same affine charts over the algebraic numbers are used for every K.
There is no degree or finite generation requirement on the sets of equations. -/
def Inputs (g : ℕ) : Prop :=
  ∃ (m b N : ℕ) (T : Fin b → Set (Poly (AlgebraicClosure ℚ) N)),
    2 < m ∧ (∀ i, Forms.Hyperbolic (T i)) ∧
    ∀ (K : Type) [Field K] [NumberField K], ∃ (D : Adjoint K),
      (∀ n, n ≤ (m ^ (16*g))^4 →
        Nonempty (Selected D (fun i => Constants.transfer (Constants.closure K) (T i)) g m n)) ∧
      (∀ A : AV K, Nonempty (Polarizable D A)) ∧
      (∀ Z : AV K, Nonempty (D.Pol Z) → Nonempty (Principal D Z m))

theorem Inputs.charts {g : ℕ} (h : Inputs g) : Charts.Inputs g := by
  obtain ⟨m,b,N,T,hm,hyp,all⟩ := h
  refine ⟨m,b,N,T,hm,hyp,?_⟩
  intro K _ _
  obtain ⟨D,sel,pol,pp⟩ := all K
  exact ⟨D,sel,pol,fun Z hZ => ⟨(pp Z hZ).some.pairing⟩⟩

#print axioms Principal.pairing
#print axioms Inputs.charts
theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Charts.coleman input h.charts deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Charts.tate input h.charts deg

#print axioms coleman
#print axioms tate
end Coleman.Smooth
end
