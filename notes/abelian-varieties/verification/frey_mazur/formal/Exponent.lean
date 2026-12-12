import Mathlib.Analysis.SpecialFunctions.Complex.Circle


set_option autoImplicit false
noncomputable section
namespace Coleman.Exponent
open scoped Real

def value (x : UnitAddCircle) : ℂ := AddCircle.toCircle x

theorem injective : Function.Injective value := by
  intro x y h
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

theorem exp (x : ℝ) : value (↑x : UnitAddCircle) =
    Complex.exp ((x : ℂ) * (2 * π * Complex.I)) := by
  rw [value,AddCircle.toCircle_apply_mk,Circle.coe_exp]
  congr 1
  push_cast
  ring

variable {F : Type} [Field F] [Algebra F ℂ]

def transport (σ : F →+* F) (x : UnitAddCircle) : UnitAddCircle :=
  Function.invFun value (algebraMap F ℂ (σ (Function.invFun (algebraMap F ℂ) (value x))))

theorem action (σ : F →+* F) {x y : UnitAddCircle} {z : F}
    (hx : value x = algebraMap F ℂ z) (hy : value y = algebraMap F ℂ (σ z)) :
    y = transport σ x := by
  rw [transport,hx,Function.leftInverse_invFun (algebraMap F ℂ).injective,← hy,
    Function.leftInverse_invFun injective]

#print axioms injective
#print axioms exp
#print axioms action
end Coleman.Exponent
end
