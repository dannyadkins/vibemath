import frey_mazur.formal.Phase

set_option autoImplicit false
noncomputable section
namespace Coleman.Gauge
open Phase
open scoped ComplexConjugate Real
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Split (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  b : E →ₗ[ℝ] E →L[ℂ] ℂ
  real : ∀ x y, (b x y).re = (b y x).re

namespace Split
variable (P : Split E)

def S (x y : E) : ℂ := (P.b y x - Complex.I * P.b (Complex.I • y) x) / 2
def T (x y : E) : ℂ := (P.b y x + Complex.I * P.b (Complex.I • y) x) / 2

theorem im (x y : E) : (P.b x y).im = - (P.b (Complex.I • y) x).re := by
  rw [P.real _ x,map_smul,smul_eq_mul,Complex.I_mul_re,neg_neg]

theorem symm (x y : E) : P.S x y = P.S y x := by
  apply Complex.ext
  · simp only [S,Complex.div_ofNat_re,Complex.sub_re,Complex.I_mul_re]
    rw [P.im (Complex.I • y),P.im (Complex.I • x),P.real y x,P.real (Complex.I • x)]
  · simp only [S,Complex.div_ofNat_im,Complex.sub_im,Complex.I_mul_im]
    rw [P.im y x,P.im x y]
    ring

theorem hermitian (x y : E) : P.T x y = conj (P.T y x) := by
  apply Complex.ext
  · simp only [T,Complex.div_ofNat_re,Complex.add_re,Complex.I_mul_re,Complex.conj_re]
    rw [P.im (Complex.I • y),P.im (Complex.I • x),P.real y x,P.real (Complex.I • x)]
  · simp only [T,Complex.div_ofNat_im,Complex.add_im,Complex.I_mul_im,Complex.conj_im]
    rw [P.im y x,P.im x y]
    ring

def H : Kernel E where
  B :=
    { toFun := fun x y => P.T x y / π
      map_add' := by
        intro x y
        funext z
        simp only [T,map_add,Pi.add_apply]
        ring
      map_smul' := by
        intro c x
        funext z
        simp only [T,map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
        ring }
  symm x y := by
    change P.T x y / (π : ℂ) = conj (P.T y x / (π : ℂ))
    rw [P.hermitian x y,map_div₀,Complex.conj_ofReal]

theorem formula (x y : E) : π * P.H.B x y = P.b y x - P.S x y := by
  change (π : ℂ) * (P.T x y / (π : ℂ)) = _
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  unfold S T
  ring

#print axioms symm
#print axioms hermitian
#print axioms formula

theorem add (x y z : E) : P.S (x+y) z = P.S x z + P.S y z := by
  simp only [S,map_add]
  ring

theorem smul (c : ℂ) (x y : E) : P.S (c • x) y = c * P.S x y := by
  simp only [S,map_smul,smul_eq_mul]
  ring

theorem right (x y z : E) : P.S x (y+z) = P.S x y + P.S x z := by
  rw [P.symm,P.add,P.symm y,P.symm z]

theorem bi [FiniteDimensional ℂ E] : Differentiable ℂ (fun x => P.S x x) := by
  let Q (x : E) : E →ₗ[ℂ] ℂ :=
    { toFun := fun y => P.S y x
      map_add' := fun y z => P.add y z x
      map_smul' := fun c y => P.smul c y x }
  let R : E →ₗ[ℂ] E →L[ℂ] ℂ :=
    { toFun := fun x => (Q x).toContinuousLinearMap
      map_add' := by
        intro x y
        ext1 z
        exact P.right z x y
      map_smul' := by
        intro c x
        ext1 y
        change P.S y (c • x) = c * P.S y x
        rw [P.symm,P.smul,P.symm x] }
  exact R.toContinuousLinearMap.differentiable.clm_apply differentiable_id

def q (x : E) := -P.S x x / 2

theorem zero : P.q 0 = 0 := by simp [q,S]

theorem cross (x y : E) : P.q (x+y) = P.q x + P.q y - P.S x y := by
  rw [q,P.add,P.right,P.right,P.symm y x,q,q]
  ring

theorem square (x y : E) : P.q (x+y) + P.q (x-y) = 2 * P.q x + 2 * P.q y := by
  have neg (x y : E) : P.S (-x) y = -P.S x y := by simp [S];ring
  have rightNeg (x y : E) : P.S x (-y) = -P.S x y := by rw [P.symm,neg,P.symm y x]
  have qneg : P.q (-y) = P.q y := by rw [q,neg,rightNeg,neg_neg];rfl
  rw [sub_eq_add_neg,P.cross,P.cross,qneg,rightNeg]
  ring

#print axioms bi
#print axioms square
end Split
end Coleman.Gauge
end
