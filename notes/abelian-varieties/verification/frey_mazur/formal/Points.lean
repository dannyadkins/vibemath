import frey_mazur.formal.Smooth
import frey_mazur.formal.Compact
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
noncomputable section
namespace Coleman.Points
open CategoryTheory AlgebraicGeometry Topology AV.ExtensionPoints
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Strong.space
variable {K F : Type} [Field K] [NormedField F] [Algebra (AlgebraicClosure K) F] {A : AV K}

def forget (A : AV K) (F : Type) [NormedField F] [Algebra (AlgebraicClosure K) F]
    (x : Values A F) : Strong.Points F A.geometric.G.X.left := (Additive.toMul x).left

@[instance_reducible] def top (A : AV K) (F : Type) [NormedField F] [Algebra (AlgebraicClosure K) F] :
    TopologicalSpace (Values A F) := TopologicalSpace.induced (forget A F) inferInstance

attribute [local instance] top

theorem faithful : IsEmbedding (forget A F) :=
  ⟨⟨rfl⟩,fun _ _ e => Additive.toMul.injective (Over.OverMorphism.ext e)⟩

theorem compact [ProperSpace F] : CompactSpace (Values A F) := by
  have : CompactSpace A.geometric.G.X.left :=
    QuasiCompact.compactSpace_of_compactSpace A.geometric.G.X.hom
  have e : Set.range (forget A F) =
      {p : Strong.Points F A.geometric.G.X.left | p ≫ A.geometric.G.X.hom = (domain K F).hom} := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact Over.w _
    · intro h
      exact ⟨Additive.ofMul (Over.homMk p h),rfl⟩
  constructor
  rw [faithful.isInducing.isCompact_iff,Set.image_univ,e]
  exact Compact.proper _ _

theorem endomorphism (u : A.geometric.EndRing) :
    Continuous (applyEnd F (A := A) u) := by
  apply faithful.isInducing.continuous_iff.mpr
  exact (Strong.morphism (AV.raw u).hom.hom.left).comp faithful.continuous

theorem inversion : Continuous (fun x : Values A F => -x) := by
  apply faithful.isInducing.continuous_iff.mpr
  exact (Strong.morphism ι[A.geometric.G.X].left).comp faithful.continuous

variable {S : Type} [TopologicalSpace S]
section
local notation "B" => domain K F

theorem over (p : S → Values A F)
    (a : Spec (.of C(S,F)) ⟶ A.geometric.G.X.left)
    (h : ∀ s, Strong.family a s = forget A F (p s))
    (b : Spec (.of C(S,F)) ⟶ A.geometric.G.X.left)
    (q : S → Values A F) (k : ∀ s, Strong.family b s = forget A F (q s)) :
    ∃ c : Spec (.of C(S,F)) ⟶ A.geometric.G.X.left,
      ∀ s, Strong.family c s = forget A F (p s + q s) := by
  let f := A.geometric.G.X.hom
  have l (s) : Strong.pt F s ≫ a ≫ f = (B).hom := by
    rw [← Category.assoc,← Strong.family,h]
    exact Over.w _
  have r (s) : Strong.pt F s ≫ b ≫ f = (B).hom := by
    rw [← Category.assoc,← Strong.family,k]
    exact Over.w _
  let D := Over.mk (a ≫ f)
  let x : D ⟶ A.geometric.G.X := Over.homMk a rfl
  let y : D ⟶ A.geometric.G.X := Over.homMk b (Plots.ext _ _ fun s => (r s).trans (l s).symm)
  refine ⟨(x*y).left,?_⟩
  intro s
  let i : (B) ⟶ D := Over.homMk (Strong.pt F s) (l s)
  have ex : i ≫ x = Additive.toMul (p s) := Over.OverMorphism.ext (h s)
  have ey : i ≫ y = Additive.toMul (q s) := Over.OverMorphism.ext (k s)
  change (i ≫ (x*y)).left = (Additive.toMul (p s) * Additive.toMul (q s)).left
  rw [MonObj.comp_mul,ex,ey]
end

theorem sum (p q : S → Values A F) (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun s => p s + q s) := by
  apply faithful.isInducing.continuous_iff.mpr
  apply Plots.continuous_of_local
  intro s
  obtain ⟨W,op,mem,a,b,h,k⟩ := Plots.both _ _
    (faithful.continuous.comp hp) (faithful.continuous.comp hq) s
  exact ⟨W,op,mem,over (fun t : W => p t) a h b (fun t => q t) k⟩

theorem group : IsTopologicalAddGroup (Values A F) where
  continuous_add := sum _ _ continuous_fst continuous_snd
  continuous_neg := inversion

#print axioms compact
#print axioms endomorphism
#print axioms group

open AV AV.Change AV.Power AV.Power.Zarhin Model Period Module Tables Constants
open UniformBombieriLang.UniformPoints.PointBounds
variable [CharZero K] {D : Adjoint K}

/-- Only the local differentiable coordinates. The topology is fixed by
the algebraic model, as is the action of each geometric endomorphism. -/
structure Local (A : AV K) [Algebra (AlgebraicClosure K) ℂ] where
  U : Lie.Chart (RealSpace (d A)) (Values A ℂ)
  twice : ∀ u, ContDiffAt ℝ 2 (Tangent.localAction U.e (applyEnd ℂ (A := A) u)) 0

def manifold [Algebra (AlgebraicClosure K) ℂ] (C : Local A) : Smooth.Manifold A ℂ :=
  ⟨top A ℂ,group,compact,C.U,endomorphism,C.twice⟩

structure Principal (D : Adjoint K) (A : AV K) (m : ℕ) where
  a : D.Pol A
  prod : D.Pol (X A)
  axes : ∀ i, D.rel a prod (geometric_map (inc A i)) (geometric_map (pr A i))
  adj : ∀ x, ∃ y, D.rel a a x y
  gal : ∀ g : Gal K, ∀ x y, D.rel a a x y →
    D.rel a a ((extension A).gal g x) ((extension A).gal g y)
  local_chart : ∃ (_ : Algebra (AlgebraicClosure K) ℂ) (C : Local A),
    Smooth.Adjunction a (manifold C)
  weil : ∀ p : ℕ, ∀ [Fact p.Prime], m < p → Nonempty (Pairing.Weil a prod p)


def Principal.smooth {m : ℕ} (B : Principal D A m) : Smooth.Principal D A m := by
  refine ⟨B.a,B.prod,B.axes,B.adj,B.gal,?_,B.weil⟩
  obtain ⟨alg,C,h⟩ := B.local_chart
  exact ⟨ℂ,inferInstance,alg,inferInstance,manifold C,h⟩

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

theorem Inputs.smooth {g : ℕ} (h : Inputs g) : Smooth.Inputs g := by
  obtain ⟨m,b,N,T,hm,hyp,all⟩ := h
  refine ⟨m,b,N,T,hm,hyp,?_⟩
  intro K _ _
  obtain ⟨D,sel,pol,pp⟩ := all K
  exact ⟨D,sel,pol,fun Z hZ => ⟨(pp Z hZ).some.smooth⟩⟩

#print axioms Principal.smooth
#print axioms Inputs.smooth
theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Smooth.coleman input h.smooth deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Smooth.tate input h.smooth deg

#print axioms coleman
#print axioms tate
end Coleman.Points
end
