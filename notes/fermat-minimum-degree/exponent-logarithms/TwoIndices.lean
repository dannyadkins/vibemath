import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FermatTwoIndices
variable {K : Type*} [Field K]

/-- The even step gives a linear recurrence over the three inputs. -/
theorem recurrence (n x c d A B C h r e : K)
    (unit : n ≠ 0) (u v w : K)
    (one : n*u=(2-2*x)*h+A)
    (two : n*v= -r+B)
    (three : n*w=e+C) :
    u+c*v+d*w=((2-2*x)*h-c*r+d*e + (A+c*B+d*C))/n := by
  rw [eq_div_iff unit]
  linear_combination one + c*two + d*three

/-- Product rows after linearization. -/
theorem product (a b f u v w c d : K) :
    (a+c*b+d*f)*(u+c*v+d*w) =
      a*u+c*(a*v+b*u)+d*(a*w+f*u)+c^2*(b*v)+c*d*(b*w+f*v)+d^2*(f*w) := by
  ring

/-- A normalized vector in the span of the two candidate vectors at a
collision comes from one of the candidates. -/
theorem collision (a b c : K) (coord : c = a*0+b*(-1))
    (square : c^2 = a*0+b*1) : c=0 ∨ c= -1 := by
  have eq : c*(c+1)=0 := by linear_combination coord + square
  rcases mul_eq_zero.mp eq with h|h
  · exact Or.inl h
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- The first repeated character cannot give a third root of the cubic. -/
theorem separate (x : K) (first : x=1) (second : 2*x=1) : False := by
  apply one_ne_zero (α := K)
  linear_combination second - 2*first

/-- For a long interval of roots, every nonzero residue is a quotient.
Here the intersection of the interval and its dilation is given. -/
theorem quotient (x a b : K) (e : ℕ) (rep : a=x*b) (ha : a^e=1)
    (hb : b^e=1) : x^e=1 := by
  simpa only [rep,mul_pow,hb,mul_one] using ha

/-- The coefficient of the first missing column can be read at a composite. -/
theorem composite (d z f g u v r s : K) (hz : z ≠ 0)
    (lf : f=u*v) (lg : g=r*s) (hu : u=r) (hv : v=s)
    (scale : f-g=d*z) : d=0 := by
  rw [lf,lg,hu,hv,sub_self] at scale
  exact (mul_eq_zero.mp scale.symm).resolve_right hz

theorem endpoints (p g a b L : ℤ) (hp : 2^31 ≤ p) (eq : p=2*g+1)
    (lo : 37 ≤ a) (hi : a ≤ 511) (loss : L < g)
    (far : a+12 < b) :
    a+11 ≤ min b (p-1-L) ∧ a+11 < 2*a ∧
    (b ≤ p-1-L ∨ g+1 ≤ p-1-L) ∧ 3*523*524 ≤ g := by omega

#print axioms recurrence
#print axioms product
#print axioms collision
#print axioms separate
#print axioms quotient
#print axioms composite
#print axioms endpoints
end FermatTwoIndices
