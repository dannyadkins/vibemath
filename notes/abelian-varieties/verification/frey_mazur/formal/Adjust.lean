import frey_mazur.formal.Theta
import frey_mazur.formal.Multiplier
import frey_mazur.formal.Gauge

set_option autoImplicit false
noncomputable section
namespace Coleman.Adjust
open Multiplier Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type} [AddCommGroup Y] {p : E →+ Y} {b : Y → Y → ℂ}
    (D : Seed p b) (P : Split E) (extend : ∀ x, p x = 0 → P.b x = D.log x)

def r (z : E) := D.r z * Complex.exp (P.q z)

theorem nz (z : E) : r D P z ≠ 0 := mul_ne_zero (D.nz z) (Complex.exp_ne_zero _)

theorem law (x y : E) :
    r D P (x+y) * r D P (x-y) = b (p x) (p y) * r D P x ^ 2 * r D P y ^ 2 := by
  unfold r
  rw [mul_mul_mul_comm,← Complex.exp_add,P.square,D.law,Complex.exp_add,two_mul,two_mul,
    Complex.exp_add,Complex.exp_add]
  ring

include extend in
theorem twist (x : E) (hx : p x = 0) : P.H.Twist (r D P) x := by
  intro z
  have e := D.exp x hx z
  rw [Seed.j,div_eq_iff (mul_ne_zero (D.nz x) (D.nz z))] at e
  unfold r
  rw [P.cross,P.zero,Complex.exp_zero,P.formula,extend x hx,Complex.exp_sub,Complex.exp_add,
    Complex.exp_sub]
  field_simp [D.nz,Complex.exp_ne_zero]
  rw [e]
  ring

variable [FiniteDimensional ℂ E] {G : Type} [AddCommGroup G] {F : Type} [Field F] [Algebra F ℂ]

def lift (i : G →+ Y) (β : G → G → F)
    (e : ∀ x y, b (i x) (i y) = algebraMap F ℂ (β x y))
    (ext : ∀ x, p x = 0 → P.b x = D.log x) : Theta.Lift p i β where
  H := P.H
  r := r D P
  nz := nz D P
  twist := twist D P ext
  law x y a b u v := by rw [law,u,v,e]
  detect x hx := by
    obtain ⟨a,t,h,h0,ht⟩ := D.separate x hx
    refine ⟨a,t,?_,?_⟩
    · have q : Differentiable ℂ P.q := by
        unfold Split.q
        simp only [div_eq_mul_inv]
        exact P.bi.neg.mul_const _
      simp only [r,mul_right_comm (D.r _) (Complex.exp _)]
      exact h.mul q.cexp
    · rw [map_zero,h0,mul_zero]
      exact mul_ne_zero (nz D P _) ht

#print axioms law
#print axioms twist
#print axioms lift
end Coleman.Adjust
end
