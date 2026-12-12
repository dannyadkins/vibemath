import frey_mazur.formal.Cube

set_option autoImplicit false
noncomputable section
namespace Coleman.Phase
open scoped ComplexConjugate Real
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Kernel (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  B : E →ₗ[ℂ] E → ℂ
  symm : ∀ x y, B x y = conj (B y x)

namespace Kernel
variable (H : Kernel E)

theorem add (x y z : E) : H.B (x+y) z = H.B x z + H.B y z := by rw [map_add];rfl
theorem mul (c : ℂ) (x y : E) : H.B (c • x) y = c * H.B x y := by rw [map_smul];rfl
theorem add_right (x y z : E) : H.B x (y+z) = H.B x y + H.B x z := by
  rw [H.symm x (y+z),H.add,map_add,← H.symm,← H.symm]
theorem mul_right (c : ℂ) (x y : E) : H.B x (c • y) = conj c * H.B x y := by
  rw [H.symm x (c • y),H.mul,map_mul,← H.symm]
theorem real (c : ℝ) (x y : E) : H.B (c • x) y = c * H.B x y := by
  rw [← Complex.coe_smul,H.mul]
theorem real_right (c : ℝ) (x y : E) : H.B x (c • y) = c * H.B x y := by
  rw [← Complex.coe_smul,H.mul_right,Complex.conj_ofReal]

def alt (x y : E) := (H.B y x).im

theorem skew (x y : E) : H.alt x y = - H.alt y x := by
  unfold alt
  rw [H.symm y x,Complex.conj_im]

theorem metric (x y : E) : H.alt x (Complex.I • y) = (H.B x y).re := by
  rw [alt,H.mul,Complex.I_mul_im,H.symm y x,Complex.conj_re]

def Twist (r : E → ℂ) (x : E) : Prop :=
  ∀ z, r (z+x) = r z * (r x / r 0) * Complex.exp (π * H.B z x)

theorem commutator (r : E → ℂ) (nr : ∀ x, r x ≠ 0) {x y : E} {n : ℕ} (hn : 0 < n)
    (hx : H.Twist r x) (hy : H.Twist r y) :
    Cube.quotient r ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y) n =
      Complex.exp ((H.alt x y / n : ℝ) * (2 * π * Complex.I)) := by
  have e (v : E) : n • ((n : ℝ)⁻¹ • v) = v := by
    rw [← Nat.cast_smul_eq_nsmul ℝ n,smul_inv_smul₀ (by positivity : (n : ℝ) ≠ 0)]
  rw [Cube.quotient,e,e,add_comm x,add_comm y,hx,hy,H.real,H.real]
  have h : (π : ℂ) * (↑(n : ℝ)⁻¹ * H.B y x) - π * (↑(n : ℝ)⁻¹ * H.B x y) =
      ((H.alt x y / n : ℝ) : ℂ) * (2 * π * Complex.I) := by
    rw [H.symm x y,← mul_sub,← mul_sub,Complex.sub_conj,alt,Complex.ofReal_div,Complex.ofReal_natCast]
    push_cast
    ring
  rw [← h,Complex.exp_sub]
  field_simp [nr,Complex.exp_ne_zero]

#print axioms skew
#print axioms metric
#print axioms commutator

theorem integral (r : E → ℂ) (nr : ∀ x, r x ≠ 0) {x y : E}
    (hx : H.Twist r x) (hy : H.Twist r y) : ∃ m : ℤ, H.alt x y = (m : ℝ) := by
  have e := H.commutator r nr Nat.one_pos hx hy
  simp only [Nat.cast_one,inv_one,one_smul,div_one] at e
  have one : Cube.quotient r x y 1 = 1 := by
    rw [Cube.quotient,one_smul,one_smul,add_comm x y]
    field_simp [nr]
  obtain ⟨m,he⟩ := Complex.exp_eq_one_iff.mp (e.symm.trans one)
  refine ⟨m,Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_intCast]
  exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) he

theorem norm_factor (r : E → ℂ) (nr : ∀ x, r x ≠ 0) {x : E}
    (hx : H.Twist r x) (hs : r (-x) = r x) :
    ‖r x / r 0‖ = Real.exp (π * (H.B x x).re / 2) := by
  have k := hx (-x)
  rw [neg_add_cancel,hs,map_neg,Pi.neg_apply,mul_neg,Complex.exp_neg] at k
  have e : (r x / r 0)^2 = Complex.exp (π * H.B x x) := by
    field_simp [nr,Complex.exp_ne_zero] at k ⊢
    exact k.symm
  have u := congrArg norm e
  rw [norm_pow,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at u
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [u, sq,← Real.exp_add,add_halves]

#print axioms integral
#print axioms norm_factor
end Kernel
end Coleman.Phase
end
