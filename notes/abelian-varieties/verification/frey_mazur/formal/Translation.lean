import frey_mazur.formal.Holomorphic

set_option autoImplicit false
noncomputable section
namespace Coleman.Translation
open AlgebraicGeometry CategoryTheory Filter Topology AV.ExtensionPoints Holomorphic ComplexJet
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Strong.space Points.top
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {K : Type} [Field K] [Algebra (AlgebraicClosure K) ℂ] {A : AV K}
local notation "Y" => Values A ℂ
local notation "B" => domain K ℂ

theorem separate {R : CommRingCat.{0}} (a b : Spec (.of (ring x)) ⟶ Spec R) (h : ∀ s, family a s = family b s) :
    a = b := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective a
  obtain ⟨b,rfl⟩ := Spec.map_surjective b
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply Subtype.ext
  funext s
  specialize h s
  rw [family,family,point,← Spec.map_comp,← Spec.map_comp] at h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) r

theorem addition {p q : E → Y} (hp : Plot x p) (hq : Plot x q) :
    Plot x (fun t => p t + q t) := by
  obtain ⟨a,h⟩ := hp
  obtain ⟨b,k⟩ := hq
  let f := A.geometric.G.X.hom
  have l (s) : ComplexJet.point x s ≫ a ≫ f = (B).hom := by
    rw [← Category.assoc,← ComplexJet.family,h]
    exact Over.w _
  have r (s) : ComplexJet.point x s ≫ b ≫ f = (B).hom := by
    rw [← Category.assoc,← ComplexJet.family,k]
    exact Over.w _
  let D := Over.mk (a ≫ f)
  let u : D ⟶ A.geometric.G.X := Over.homMk a rfl
  let v : D ⟶ A.geometric.G.X := Over.homMk b (separate _ _ fun s => (r s).trans (l s).symm)
  refine ⟨(u*v).left,?_⟩
  intro s
  let i : (B) ⟶ D := Over.homMk (ComplexJet.point x s) (l s)
  have ex : i ≫ u = Additive.toMul (p s) := Over.OverMorphism.ext (h s)
  have ey : i ≫ v = Additive.toMul (q s) := Over.OverMorphism.ext (k s)
  change (i ≫ (u*v)).left = (Additive.toMul (p s) * Additive.toMul (q s)).left
  rw [MonObj.comp_mul,ex,ey]

def constant (x : E) : ℂ →+* ComplexJet.ring x where
  toFun c := ⟨fun _ => c,show ContDiffAt ℂ 2 (fun _ => c) x from contDiffAt_const⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem translate (a : Y) {p : E → Y} (h : Plot x p) : Plot x (fun z => a + p z) := by
  apply addition _ h
  let j := Spec.map (CommRingCat.ofHom (constant x))
  refine ⟨j ≫ Points.forget A ℂ a,fun t => ?_⟩
  have e : ComplexJet.point x t ≫ j = 𝟙 _ := by
    unfold j
    rw [ComplexJet.point,← Spec.map_comp,← Spec.map_id]
    rfl
  rw [ComplexJet.family,← Category.assoc,e,Category.id_comp]

variable {R : CommRingCat.{0}} (v : Spec R ⟶ A.geometric.G.X.left) [IsOpenImmersion v]

def Reads (r : R) (b : Values A ℂ → ℂ) : Prop :=
  ∀ y w, w ≫ v = Points.forget A ℂ y → b y = Strong.value ℂ r w

theorem test (r : R) (b : Values A ℂ → ℂ) (h : Reads v r b)
    {p : E → Y} (hp : Plot x p)
    (w : Strong.Points ℂ (Spec R)) (hw : w ≫ v = Points.forget A ℂ (p x)) :
    ContDiffAt ℂ 2 (b ∘ p) x := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨l,hl⟩ := ComplexJet.coordinates v a w (hw.trans (ha x).symm)
  apply (ComplexJet.regular l r).congr_of_eventuallyEq
  filter_upwards [hl] with t ht
  exact h (p t) _ (ht.trans (ha t))

#print axioms addition
#print axioms translate
#print axioms test
end Coleman.Translation
end
