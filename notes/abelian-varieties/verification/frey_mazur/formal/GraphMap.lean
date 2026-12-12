import frey_mazur.formal.Universal

set_option autoImplicit false
noncomputable section
namespace Coleman.GraphMap
open AV AV.Power AV.Change AV.ExtensionPoints Model Period Holomorphic Differentiation
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Points.top
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B C : AV K} {n : ℕ}

structure Map (A B : AV K) where
  F : RealSpace (d A) →ₗ[ℝ] RealSpace (d B)
  period : ∀ z, ∃ w, vec w = F (vec z)
  linear : ∀ x, F (J A x) = J B (F x)

namespace Map
variable (Q : Map A B)

def real := (L B).toLinearEquiv.toLinearMap.comp
  (Q.F.comp (L A).symm.toLinearEquiv.toLinearMap)

theorem real_eq (x) : Q.real (L A x) = L B (Q.F x) := by
  change L B (Q.F ((L A).symm (L A x))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem imaginary (x) : Q.real (Complex.I • x) = Complex.I • Q.real x := by
  obtain ⟨y,rfl⟩ := (L A).surjective x
  rw [← apply_J,Q.real_eq,Q.real_eq,Q.linear,apply_J]

theorem scalars (c : ℂ) (x) : Q.real (c • x) = c • Q.real x := by
  have eq (r : ℝ) (y : V A) : Q.real ((r : ℂ) • y) = (r : ℂ) • Q.real y := by
    have e (v : V A) : r • v = (r : ℂ) • v := RCLike.real_smul_eq_coe_smul (K := ℂ) r v
    have k (v : V B) : r • v = (r : ℂ) • v := RCLike.real_smul_eq_coe_smul (K := ℂ) r v
    rw [← e,← k,map_smul]
  rw [← Complex.re_add_im c,add_smul,add_smul,mul_smul,mul_smul,map_add,eq,eq,Q.imaginary]

def complex : V A →ₗ[ℂ] V B where
  toFun := Q.real
  map_add' := map_add Q.real
  map_smul' := Q.scalars

def lattice : Λ (d A) →+ Λ (d B) where
  toFun x := (Q.period x).choose
  map_zero' := Torus.vec_inj (by rw [(Q.period 0).choose_spec,map_zero,map_zero,map_zero])
  map_add' x y := Torus.vec_inj (by
    rw [(Q.period (x+y)).choose_spec,map_add,map_add,map_add,
      (Q.period x).choose_spec,(Q.period y).choose_spec])

theorem integral (x) : vec (Q.lattice x) = Q.F (vec x) := (Q.period x).choose_spec

def push (q : B.Hom C) : Map A C where
  F := (Cross.action (geometric_map q)).comp Q.F
  period x := ⟨Cross.act (geometric_map q) (Q.lattice x),by
    rw [Cross.act_eq,Q.integral];rfl⟩
  linear x := by rw [LinearMap.comp_apply,LinearMap.comp_apply,Q.linear,intertwine]

def diagonal : Map A A where
  F := LinearMap.id
  period z := ⟨z,rfl⟩
  linear _ := rfl

def plus (P : Map A B) : Map A B where
  F := Q.F + P.F
  period x := ⟨Q.lattice x + P.lattice x,by rw [map_add,Q.integral,P.integral];rfl⟩
  linear x := by rw [LinearMap.add_apply,LinearMap.add_apply,Q.linear,P.linear,map_add]

def graph : Map A (product A B) :=
  (diagonal.push (i₁ A B)).plus (Q.push (i₂ A B))

#print axioms complex
#print axioms graph

theorem graph_lattice (x) : Q.graph.lattice x =
    Cross.act (geometric_map (i₁ A B)) x + Cross.act (geometric_map (i₂ A B)) (Q.lattice x) := by
  apply Torus.vec_inj
  rw [map_add,Q.graph.integral,Cross.act_eq,Cross.act_eq,Q.integral]
  rfl

theorem graph_point (hn : 0 < n) (x : Λ (d A)) :
    Cross.point (product A B) n (Q.graph.lattice x) =
    pair (Cross.point A n x) (Cross.point B n (Q.lattice x)) := by
  rw [graph_lattice,map_add,← Cross.eval _ hn,← Cross.eval _ hn,ev_ground,ev_ground,pair]

def parametrization : V A →+ Values B ℂ :=
  (Universal.cover B).comp Q.complex.toAddMonoidHom

theorem param (x) : Q.parametrization (L A x) = (Cross.T B).exp (Q.F x) := by
  change Universal.cover B (Q.real (L A x)) = _
  rw [Q.real_eq,Universal.evaluate]

theorem torsion (hn : 0 < n) (x : Λ (d A)) :
    includePt ℂ B (Cross.point B n (Q.lattice x)) =
      Q.parametrization (L A ((n : ℝ)⁻¹ • vec x)) := by
  rw [Cross.formula hn,Q.param,map_smul Q.F,Q.integral]

theorem periodic (x : V A) (h : Universal.cover A x = 0) :
    Q.parametrization x = 0 := by
  obtain ⟨u,rfl⟩ := (L A).surjective x
  rw [Universal.evaluate,(Cross.T A).period] at h
  obtain ⟨z,rfl⟩ := h
  rw [Q.param,(Cross.T B).period]
  exact ⟨_,Q.integral _⟩

theorem continuous : Continuous Q.parametrization :=
  (Universal.covering B).continuous.comp Q.complex.continuous_of_finiteDimensional

theorem compact : IsCompact (Set.range Q.parametrization) := by
  let _ := Points.compact (A := A) (F := ℂ)
  have imp (x y) (h : Universal.cover A x = Universal.cover A y) :
      Q.parametrization x = Q.parametrization y :=
    sub_eq_zero.mp ((map_sub Q.parametrization x y).symm.trans
      (Q.periodic _ (by rw [map_sub,h,sub_self])))
  have factor : Function.FactorsThrough (⇑Q.parametrization) (⇑(Universal.cover A)) := fun _ _ e => imp _ _ e
  obtain ⟨f,hf⟩ := (Function.factorsThrough_iff _).mp factor
  have c : Continuous f := ((Universal.covering A).isOpenMap.isQuotientMap
    (Universal.covering A).continuous (Universal.onto A)).continuous_iff.mpr
      (by rw [← hf];exact Q.continuous)
  rw [hf,Set.range_comp,(Universal.onto A).range_eq]
  exact isCompact_univ.image c

#print axioms graph_point
#print axioms torsion
#print axioms periodic
#print axioms compact
end Map
end Coleman.GraphMap
end
