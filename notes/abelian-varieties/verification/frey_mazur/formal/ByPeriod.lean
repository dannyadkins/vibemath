import frey_mazur.formal.Multiplier
import frey_mazur.formal.Gauge

set_option autoImplicit false
noncomputable section
namespace Coleman.ByPeriod
open Multiplier Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type} [AddCommGroup Y] {p : E →+ Y} {b : Y → Y → ℂ}
    (D : Seed p b) {n : ℕ} (L : (Fin n → ℝ) ≃ₗ[ℝ] E)

def v (x : Fin n → ℤ) : Fin n → ℝ := fun i => x i

section
variable {M : Type} [AddCommGroup M] [Module ℝ M]

def ext (g : (Fin n → ℤ) →+ M) : E →ₗ[ℝ] M where
  toFun x := ∑ i, L.symm x i • g (Pi.single i 1)
  map_add' := by intro x y;simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro c x;simp [Finset.smul_sum,mul_smul]

theorem extend (g : (Fin n → ℤ) →+ M) (x : Fin n → ℤ) :
    ext L g (L (v x)) = g x := by
  have e : ∑ i, x i • (Pi.single i 1 : Fin n → ℤ) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  refine Eq.trans ?_ (congrArg g e)
  simp only [ext,LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.symm_apply_apply,v,map_sum,map_zsmul,
    Int.cast_smul_eq_zsmul]

end

theorem symm (g : (Fin n → ℤ) →+ E →L[ℂ] ℂ)
    (h : ∀ x y, (g x (L (v y))).re = (g y (L (v x))).re) (x y : E) :
    (ext L g x y).re = (ext L g y x).re := by
  let F (x : E) := fun i => L.symm x i
  let e (i : Fin n) := L (v (Pi.single i 1))
  have r (z : E) : (∑ i, F z i • e i) = z := by
    unfold e
    simp only [← map_smul,← map_sum]
    apply (L.eq_symm_apply).mp
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [v,F]
    · intro i _ hi
      simp [v,Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  have f (u w : E) : (ext L g u w).re =
      ∑ i, ∑ j, F u i * (F w j * (g (Pi.single i 1) (e j)).re) := by
    have t (i : Fin n) : (g (Pi.single i 1) w).re =
        ∑ j, F w j * (g (Pi.single i 1) (e j)).re := by
      conv_lhs => rw [← r w]
      simp [map_sum,Complex.re_sum,← Complex.coe_smul]
    simp [ext,Complex.re_sum,t,Finset.mul_sum,F]
  rw [f,f,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold e
  rw [h]
  ring

#print axioms extend
#print axioms symm

theorem result (per : ∀ z, p z = 0 ↔ ∃ w, L (v w) = z) :
    ∃ P : Split E, ∀ x, p x = 0 → P.b x = D.log x := by
  have hz (x : Fin n → ℤ) : p (L (v x)) = 0 := (per _).mpr ⟨x,rfl⟩
  let g : (Fin n → ℤ) →+ E →L[ℂ] ℂ :=
    AddMonoidHom.mk' (fun x => D.log (L (v x))) (by
      intro x y
      have sum : v (x+y) = v x + v y := by ext;simp [v]
      rw [sum,map_add,D.sum _ _ (hz x) (hz y)])
  refine ⟨⟨ext L g,symm L g (fun x y => D.real _ _ (hz x) (hz y))⟩,?_⟩
  intro x hx
  obtain ⟨u,rfl⟩ := (per x).mp hx
  exact extend L g u

#print axioms result
end Coleman.ByPeriod
end
