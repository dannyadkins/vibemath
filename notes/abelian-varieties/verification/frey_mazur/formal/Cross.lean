import frey_mazur.formal.Origin

set_option autoImplicit false
noncomputable section
namespace Coleman.Cross
open AV AV.Change AV.ExtensionPoints AV.Power Model Period Reduction Torus
open CategoryTheory AlgebraicGeometry Topology MonObj GrpObj
attribute [local instance] Strong.space Points.top
variable {K : Type} [Field K] {A B : AV K} {n m : ℕ}
local notation "Ω" => AlgebraicClosure K
section
variable [Algebra (AlgebraicClosure K) ℂ]

def map (f : A.geometric.Hom B.geometric) : Values A ℂ →+ Values B ℂ where
  toFun x := Additive.ofMul (Additive.toMul x ≫ (raw f).hom.hom)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp (raw f).hom.hom)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp
    (Additive.toMul x) (Additive.toMul y) (raw f).hom.hom)

theorem cont (f : A.geometric.Hom B.geometric) : Continuous (map f) := by
  apply Points.faithful.isInducing.continuous_iff.mpr
  exact (Strong.morphism (AV.raw f).hom.hom.left).comp Points.faithful.continuous

theorem natural (f : A.geometric.Hom B.geometric) (x : A.Points) :
    map f (includePt ℂ A x) = includePt ℂ B (ev f x) := by
  apply Additive.toMul.injective
  change ((extMap K ℂ) ≫ up Ω x) ≫ (raw f).hom.hom =
    extMap K ℂ ≫ up Ω (down Ω (up Ω x ≫ (raw f).hom.hom))
  rw [up_down]
  exact Category.assoc _ _ _

variable [CharZero K]

theorem uniform (A : AV K) : ∃ U : Analytic.TorusData A ℂ,
    IsCoveringMap U.exp ∧ U.j = includePt ℂ A ∧ U.map = (fun u => applyEnd ℂ u) := by
  let C := Smooth.atlas (Uniformization.manifold A)
  let := C.group
  let := C.compact
  let := C.conn
  obtain ⟨q,hq,sur,h⟩ := Covering.normalized C.localExp.exp C.localExp.cover C.localExp.onto
  obtain ⟨F,hF⟩ := Covering.linear_action q hq (repL ℂ A) C.cont
  exact ⟨⟨q,sur,h,includePt ℂ A,ExtensionPoints.inj ℂ A,ExtensionPoints.torsion ℂ A,F,
    fun u => applyEnd ℂ u,hF,ExtensionPoints.natural ℂ⟩,hq,rfl,rfl⟩

def T (A : AV K) : Analytic.TorusData A ℂ := (uniform A).choose

theorem cover (A : AV K) : IsCoveringMap (T A).exp := (uniform A).choose_spec.1

theorem j (A : AV K) : (T A).j = includePt ℂ A := (uniform A).choose_spec.2.1

theorem linear (f : A.geometric.Hom B.geometric) :
    ∃ F : RealSpace (d A) →ₗ[ℝ] RealSpace (d B),
      ∀ x, (T B).exp (F x) = map f ((T A).exp x) := by
  let l : C(RealSpace (d A), Values B ℂ) :=
    ⟨map f ∘ (T A).exp,(cont f).comp (cover A).continuous⟩
  obtain ⟨F,⟨hz,he⟩,_⟩ := (cover B).existsUnique_continuousMap_lifts l 0 0 (by
    change (T B).exp 0 = map f ((T A).exp 0)
    simp)
  have e (x) : (T B).exp (F x) = map f ((T A).exp x) := congrFun he x
  have hadd (x y : RealSpace (d A)) : F (x+y) = F x + F y := by
    have same : (fun z => F (x+z)) = (fun z => F x + F z) := by
      apply (cover B).eq_of_comp_eq (F.continuous.comp (continuous_const.add continuous_id))
        (continuous_const.add F.continuous) _ 0 (by simp [hz])
      funext z
      simp [e]
    exact congrFun same y
  let a : RealSpace (d A) →+ RealSpace (d B) := ⟨⟨F,hz⟩,hadd⟩
  exact ⟨(a.toRealLinearMap F.continuous).toLinearMap,e⟩

def action (f : A.geometric.Hom B.geometric) := (linear f).choose

theorem commutes (f : A.geometric.Hom B.geometric) (x : RealSpace (d A)) :
    (T B).exp (action f x) = map f ((T A).exp x) := (linear f).choose_spec x

theorem preserves (f : A.geometric.Hom B.geometric) (v : Λ (d A)) :
    ∃ w : Λ (d B), vec w = action f (vec v) := by
  rw [← (T B).period,commutes,((T A).period _).mpr ⟨v,rfl⟩,map_zero]

def act (f : A.geometric.Hom B.geometric) : Λ (d A) →+ Λ (d B) where
  toFun x := (preserves f x).choose
  map_zero' := vec_inj (by rw [(preserves f 0).choose_spec,map_zero,map_zero,map_zero])
  map_add' x y := vec_inj (by
    rw [(preserves f (x+y)).choose_spec,map_add,map_add,map_add,
      (preserves f x).choose_spec,(preserves f y).choose_spec])

theorem act_eq (f : A.geometric.Hom B.geometric) (v : Λ (d A)) :
    vec (act f v) = action f (vec v) := (preserves f v).choose_spec

#print axioms linear
#print axioms act_eq

theorem same (u : A.geometric.EndRing) : action u = (T A).F u := by
  apply LinearMap.ext
  apply congrFun
  refine (cover A).eq_of_comp_eq (action u).continuous_of_finiteDimensional
    ((T A).F u).continuous_of_finiteDimensional ?_ 0 (by simp)
  funext x
  simp only [Function.comp_apply,commutes,(T A).exp_F,show (T A).map =
    (fun v => applyEnd ℂ v) from (uniform A).choose_spec.2.2]
  rfl

theorem on_endo (u : A.geometric.EndRing) (z : Λ (d A)) :
    act u z = lattice (T A).t u z := by
  apply vec_inj
  rw [act_eq,same,(T A).t_eq]

def point (A : AV K) (n : ℕ) : Λ (d A) →+ A.Points := ((T A).atLevel n).comp (reduce n)

theorem formula (hn : 0 < n) (z : Λ (d A)) :
    includePt ℂ A (point A n z) = (T A).exp ((n : ℝ)⁻¹ • vec z) := by
  rw [← j]
  exact (T A).atLevel_eq hn z

theorem killed (hn : 0 < n) (z : Λ (d A)) : n • point A n z = 0 :=
  ((T A).image_at hn _).mpr ⟨reduce n z,rfl⟩

theorem onto (hn : 0 < n) {x : A.Points} (hx : n • x = 0) :
    ∃ z, point A n z = x := by
  obtain ⟨v,rfl⟩ := ((T A).image_at hn x).mp hx
  obtain ⟨z,rfl⟩ := Reduction.onto n v
  exact ⟨z,rfl⟩

theorem eq_iff (hn : 0 < n) (z w : Λ (d A)) :
    point A n z = point A n w ↔ reduce n z = reduce n w :=
  ((T A).inj_at hn).eq_iff

theorem mul (hm : 0 < m) (hn : 0 < n) (z : Λ (d A)) :
    m • point A (m*n) z = point A n z := by
  apply ExtensionPoints.inj ℂ A
  rw [map_nsmul,formula (Nat.mul_pos hm hn),formula hn,← map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_mul,_root_.mul_inv,mul_smul,
    smul_inv_smul₀ (by positivity : (m : ℝ) ≠ 0)]

theorem eval (f : A.geometric.Hom B.geometric) (hn : 0 < n) (z : Λ (d A)) :
    ev f (point A n z) = point B n (act f z) := by
  apply ExtensionPoints.inj ℂ B
  rw [← natural,formula hn,formula hn,act_eq,← map_smul (action f),commutes]

#print axioms on_endo
#print axioms formula
#print axioms onto
#print axioms eq_iff
#print axioms mul
#print axioms eval
end
end Coleman.Cross
end
