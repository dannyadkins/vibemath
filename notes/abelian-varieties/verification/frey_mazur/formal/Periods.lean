import frey_mazur.formal.Transport
import frey_mazur.formal.Fixed

set_option autoImplicit false
noncomputable section
namespace Coleman.Torus
open Module AV Period Reduction Transport
variable {n k : ℕ} {R V Y : Type} [Ring R] [AddCommGroup V] [AddCommGroup Y]

/-- The real covering space in period coordinates. The comparison with
geometric points requires only that torsion on Y come from V. -/
structure Uniform (n : ℕ) (ρ : R →+* AddMonoid.End V) (Y : Type) [AddCommGroup Y] where
  exp : RealSpace n →+ Y
  onto : Function.Surjective exp
  period : ∀ x, exp x = 0 ↔ ∃ z : Λ n, vec z = x
  j : V →+ Y
  inj : Function.Injective j
  torsion : ∀ k : ℕ, 0 < k → ∀ y, k • y = 0 → ∃ x, j x = y
  F : R →+* Module.End ℝ (RealSpace n)
  map : R → Y →+ Y
  exp_F : ∀ u x, exp (F u x) = map u (exp x)
  map_j : ∀ u v, map u (j v) = j (ρ u v)

theorem vec_inj : Function.Injective (vec (n := n)) := by
  intro x y h
  exact funext fun i => Int.cast_injective (α := ℝ) (congrFun h i)

theorem eq_on_vec {f g : Module.End ℝ (RealSpace n)}
    (h : ∀ z, f (vec z) = g (vec z)) : f = g := by
  apply LinearMap.ext
  intro x
  have e : x = ∑ i, x i • vec (Pi.single i 1 : Λ n) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [vec]
    · intro i _ hi
      simp [vec,Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  rw [e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,map_smul,h]

namespace Uniform
variable {ρ : R →+* AddMonoid.End V} (T : Uniform n ρ Y)

theorem maps (u : R) (z : Λ n) : ∃ w : Λ n, vec w = T.F u (vec z) := by
  rw [← T.period,T.exp_F,(T.period _).mpr ⟨z,rfl⟩,map_zero]

def integral (u : R) : Λ n →+ Λ n where
  toFun z := (T.maps u z).choose
  map_zero' := vec_inj (by rw [(T.maps _ _).choose_spec,map_zero,map_zero])
  map_add' x y := vec_inj (by
    rw [(T.maps _ _).choose_spec,map_add,map_add,map_add,(T.maps _ _).choose_spec,
      (T.maps _ _).choose_spec])

theorem integral_eq (u : R) (z : Λ n) : vec (T.integral u z) = T.F u (vec z) :=
  (T.maps u z).choose_spec

def rep : R →+* Module.End ℤ (Λ n) where
  toFun u := (T.integral u).toIntLinearMap
  map_zero' := by
    apply LinearMap.ext; intro z
    apply vec_inj
    change vec (T.integral 0 z) = vec (0 : Λ n)
    rw [integral_eq,map_zero,map_zero]
    rfl
  map_add' u v := by
    apply LinearMap.ext; intro z
    apply vec_inj
    change vec (T.integral (u+v) z) = vec (T.integral u z + T.integral v z)
    rw [integral_eq,map_add,map_add,integral_eq,integral_eq]
    rfl
  map_one' := by
    apply LinearMap.ext; intro z
    apply vec_inj
    change vec (T.integral 1 z) = vec z
    rw [integral_eq,map_one]
    rfl
  map_mul' u v := by
    apply LinearMap.ext; intro z
    apply vec_inj
    change vec (T.integral (u*v) z) = vec (T.integral u (T.integral v z))
    rw [integral_eq,map_mul,integral_eq,integral_eq]
    rfl

def t : R →+* Rect n n := Matrix.toLinAlgEquiv'.symm.toRingEquiv.toRingHom.comp T.rep

theorem t_eq (u : R) (z : Λ n) :
    vec (lattice T.t u z) = T.F u (vec z) := by
  have e : lattice T.t u = T.rep u := Matrix.toLinAlgEquiv'.apply_symm_apply _
  rw [e]
  exact T.integral_eq u z

theorem faithful (inj : Function.Injective ρ) : Function.Injective T.t := by
  intro u v e
  have h : T.F u = T.F v := eq_on_vec fun z => by
    rw [← t_eq,← t_eq]
    change vec (Matrix.toLin' (T.t u) z) = vec (Matrix.toLin' (T.t v) z)
    rw [e]
  apply inj
  apply AddMonoidHom.ext
  intro x
  apply T.inj
  obtain ⟨w,hw⟩ := T.onto (T.j x)
  refine (T.map_j u x).symm.trans (Eq.trans ?_ (T.map_j v x))
  rw [← hw,← T.exp_F,← T.exp_F,h]

#print axioms rep
#print axioms t_eq
#print axioms faithful

def point (k : ℕ) : Λ n →+ Y where
  toFun z := T.exp ((k : ℝ)⁻¹ • vec z)
  map_zero' := by simp
  map_add' x y := by simp [smul_add]

theorem point_eq (k : ℕ) (z : Λ n) :
    T.point k z = T.exp ((k : ℝ)⁻¹ • vec z) := rfl

theorem killed (hk : 0 < k) (z : Λ n) : k • T.point k z = 0 := by
  rw [point_eq,← map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,
    smul_inv_smul₀ (by positivity : (k : ℝ) ≠ 0), T.period]
  exact ⟨z,rfl⟩

theorem kernel (hk : 0 < k) (z : Λ n) : T.point k z = 0 ↔ reduce k z = 0 := by
  have nz : (k : ℝ) ≠ 0 := by positivity
  rw [point_eq,T.period]
  constructor
  · rintro ⟨w,hw⟩
    have e : k • w = z := vec_inj (by
      rw [map_nsmul,hw,← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ nz])
    rw [← e]
    funext j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    rw [Pi.smul_apply,nsmul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    have d (i : Fin n) : (k : ℤ) ∣ z i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    choose w hw using d
    have e : z = k • w := by
      funext i
      rw [Pi.smul_apply,nsmul_eq_mul]
      exact hw i
    refine ⟨w,?_⟩
    rw [e,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ nz]

theorem eq_iff (hk : 0 < k) (x y : Λ n) :
    T.point k x = T.point k y ↔ reduce k x = reduce k y := by
  rw [← sub_eq_zero,← map_sub,kernel T hk,map_sub,sub_eq_zero]

theorem lift (hk : 0 < k) (a : Space n k) :
    ∃ v, ∀ z, reduce k z = a → T.j v = T.point k z := by
  obtain ⟨x,rfl⟩ := Reduction.onto k a
  obtain ⟨v,hv⟩ := T.torsion k hk _ (T.killed hk x)
  exact ⟨v,fun z hz => hv.trans ((T.eq_iff hk x z).mpr hz.symm)⟩

def pick (hk : 0 < k) (a : Space n k) := (T.lift hk a).choose

theorem pick_eq (hk : 0 < k) (z : Λ n) :
    T.j (T.pick hk (reduce k z)) = T.point k z :=
  (T.lift hk (reduce k z)).choose_spec z rfl

def positive (hk : 0 < k) : Space n k →+ V where
  toFun := T.pick hk
  map_zero' := T.inj (by
    rw [← map_zero (reduce (n := n) k),pick_eq,map_zero,map_zero])
  map_add' x y := by
    obtain ⟨u,rfl⟩ := Reduction.onto k x
    obtain ⟨v,rfl⟩ := Reduction.onto k y
    apply T.inj
    rw [← map_add,pick_eq,map_add,map_add,pick_eq,pick_eq]

def atLevel (k : ℕ) : Space n k →+ V := if h : 0 < k then T.positive h else 0

theorem atLevel_eq (hk : 0 < k) (z : Λ n) :
    T.j (T.atLevel k (reduce k z)) = T.point k z := by
  rw [atLevel,dite_eq_left hk]
  exact T.pick_eq hk z

theorem inj_at (hk : 0 < k) : Function.Injective (T.atLevel k) := by
  intro a b h
  obtain ⟨x,rfl⟩ := Reduction.onto k a
  obtain ⟨y,rfl⟩ := Reduction.onto k b
  apply (T.eq_iff hk x y).mp
  rw [← T.atLevel_eq hk,← T.atLevel_eq hk,h]

theorem image_at (hk : 0 < k) (x : V) :
    k • x = 0 ↔ ∃ y, T.atLevel k y = x := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := T.onto (T.j x)
    have e : T.exp (k • v) = 0 := by rw [map_nsmul,hv,← map_nsmul,h,map_zero]
    obtain ⟨z,hz⟩ := (T.period _).mp e
    refine ⟨reduce k z,T.inj ?_⟩
    rw [atLevel_eq T hk,point_eq,hz,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (by positivity : (k : ℝ) ≠ 0),hv]
  · rintro ⟨a,rfl⟩
    obtain ⟨z,rfl⟩ := Reduction.onto k a
    apply T.inj
    rw [map_nsmul,T.atLevel_eq hk,T.killed hk,map_zero]

theorem mult_at (hk : 0 < k) (z : Λ n) :
    k • T.atLevel (k*k) (reduce (k*k) z) = T.atLevel k (reduce k z) := by
  apply T.inj
  rw [map_nsmul,T.atLevel_eq (Nat.mul_pos hk hk),T.atLevel_eq hk,
    point_eq,point_eq,← map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_mul,
    mul_inv_rev,mul_smul,smul_inv_smul₀ (by positivity : (k : ℝ) ≠ 0)]

theorem action_at (hk : 0 < k) (u : R) (z : Space n k) :
    T.atLevel k (act k T.t u z) = ρ u (T.atLevel k z) := by
  obtain ⟨v,rfl⟩ := Reduction.onto k z
  apply T.inj
  rw [← act_reduce,T.atLevel_eq hk,← T.map_j,T.atLevel_eq hk,point_eq,point_eq,
    t_eq,← map_smul,T.exp_F]

def comparison : Torsion T.t ρ where
  atLevel := T.atLevel
  inj _ := T.inj_at
  image _ := T.image_at
  mult _ := T.mult_at
  comp _ := T.action_at

#print axioms kernel
#print axioms image_at
#print axioms mult_at
#print axioms action_at
#print axioms comparison
end Uniform
end Coleman.Torus
end
