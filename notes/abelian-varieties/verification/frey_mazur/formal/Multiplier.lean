import frey_mazur.formal.Nodes
import Mathlib.Analysis.Complex.Liouville


set_option autoImplicit false
noncomputable section
namespace Coleman.Multiplier
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type} [AddCommGroup Y]

theorem exponential (f : E → ℂ) (fo : f 0 = 1)
    (prod : ∀ x y, f (x+y) = f x * f y) (h : DifferentiableAt ℂ f 0) (z : E) :
    f z = Complex.exp (fderiv ℂ f 0 z) := by
  let L := fderiv ℂ f 0
  have d (x : E) : HasFDerivAt f (f x • L) x := by
    have k : HasFDerivAt (fun y => f (x+y)) (f x • L) 0 := by
      simp only [prod]
      exact h.hasFDerivAt.const_mul (f x)
    simpa only [add_zero] using (hasFDerivAt_comp_add_left x).mp k
  let g := fun x => f x * Complex.exp (-(L x))
  have u (x : E) : HasFDerivAt g (0 : E →L[ℂ] ℂ) x := by
    have e := (d x).mul (L.hasFDerivAt.neg.cexp)
    convert e using 1
    ext y
    simp
    ring
  have r := is_const_of_fderiv_eq_zero (fun x => (u x).differentiableAt)
    (fun x => (u x).fderiv) z 0
  simp only [g,fo,map_zero,inv_one,Complex.exp_zero,one_mul,Complex.exp_neg] at r
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp r

structure Seed (p : E →+ Y) (b : Y → Y → ℂ) where
  r : E → ℂ
  nz : ∀ x, r x ≠ 0
  law : ∀ x y, r (x+y) * r (x-y) = b (p x) (p y) * r x ^ 2 * r y ^ 2
  origin : ∃ a : Y → ℂ, a 0 ≠ 0 ∧ Differentiable ℂ (fun z => r z * a (p z))
  separate : ∀ x : E, x ≠ 0 → ∃ (a : Y → ℂ) (t : ℂ),
    Differentiable ℂ (fun z => r z * a (p z)) ∧ a 0 = 0 ∧ a (p (t • x)) ≠ 0

namespace Seed
variable {p : E →+ Y} {b : Y → Y → ℂ} (D : Seed p b)

def j (x z : E) := D.r (z+x) * D.r 0 / (D.r x * D.r z)

theorem zero (x : E) : D.j x 0 = 1 := by
  rw [j,zero_add]
  field_simp [D.nz]

theorem double (x : E) (hx : p x = 0) (u v : E) :
    D.j x (u+v) * D.j x (u-v) = D.j x u ^ 2 := by
  have e := D.law (u+x) v
  rw [map_add,hx,add_zero,show u+x+v = u+v+x by abel,show u+x-v = u-v+x by abel] at e
  have k : D.r (u+v+x) * D.r (u-v+x) * D.r u ^ 2 =
      D.r (u+v) * D.r (u-v) * D.r (u+x)^2 := by
    rw [e,D.law]
    ring
  unfold j
  field_simp [D.nz]
  exact k

theorem product (x : E) (hx : p x = 0) (u v : E) :
    D.j x (u+v) = D.j x u * D.j x v := by
  let y := (2 : ℂ)⁻¹ • (u+v)
  have hy : y+y = u+v := by
    rw [← two_smul ℂ,show y = (2 : ℂ)⁻¹ • (u+v) from rfl,smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have d := D.double x hx y y
  rw [hy,sub_self,D.zero,mul_one] at d
  have k := D.double x hx y (u-y)
  rw [show y + (u-y) = u by abel,show y - (u-y) = v by rw [show y - (u-y) = y+y-u by abel,hy];abel] at k
  exact d.trans k.symm

#print axioms double
#print axioms product

theorem smooth (x : E) (hx : p x = 0) : DifferentiableAt ℂ (D.j x) 0 := by
  obtain ⟨a,ha,hd⟩ := D.origin
  let t := fun z => D.r z * a (p z)
  have d : Differentiable ℂ t := hd
  have n : t 0 ≠ 0 := by unfold t;rw [map_zero];exact mul_ne_zero (D.nz _) ha
  let f := fun z => t (z+x) * D.r 0 / (D.r x * t z)
  have h : DifferentiableAt ℂ f 0 := by
    unfold f
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.mul
    · exact ((d.comp (differentiable_id.add_const x)) 0).mul_const (D.r 0)
    · exact ((d 0).const_mul (D.r x)).inv (mul_ne_zero (D.nz x) n)
  apply h.congr_of_eventuallyEq
  filter_upwards [d.continuous.continuousAt.eventually_ne n] with z hz
  have az := right_ne_zero_of_mul hz
  change a (p z) ≠ 0 at az
  simp only [j,f,t,map_add,hx,add_zero]
  field_simp [D.nz,az]

def log (x : E) := fderiv ℂ (D.j x) 0

theorem exp (x : E) (hx : p x = 0) (z : E) :
    D.j x z = Complex.exp (D.log x z) :=
  exponential _ (D.zero x) (D.product x hx) (D.smooth x hx) z

theorem plus (x y : E) (hx : p x = 0) : D.j (x+y) = fun z => D.j x z * D.j y z := by
  funext z
  have e := D.product x hx z y
  have n : D.j x y ≠ 0 := by rw [D.exp x hx];exact Complex.exp_ne_zero _
  rw [(eq_div_iff n).mpr e.symm]
  unfold j
  rw [add_assoc z y x,add_comm y x]
  field_simp [D.nz]

theorem sum (x y : E) (hx : p x = 0) (hy : p y = 0) : D.log (x+y) = D.log x + D.log y := by
  have e := ((D.smooth x hx).hasFDerivAt.mul (D.smooth y hy).hasFDerivAt).fderiv
  rw [log,D.plus x y hx]
  simp only [D.zero,one_smul] at e
  exact e.trans (add_comm _ _)

theorem symmetry (x y : E) : D.j x y = D.j y x := by
  rw [j,j,add_comm y x,mul_comm (D.r x)]

theorem real (x y : E) (hx : p x = 0) (hy : p y = 0) :
    (D.log x y).re = (D.log y x).re := by
  apply Real.exp_injective
  rw [← Complex.norm_exp,← Complex.norm_exp,← D.exp x hx,← D.exp y hy,D.symmetry]

#print axioms smooth
#print axioms exp
#print axioms sum
#print axioms real
end Seed
#print axioms exponential
end Coleman.Multiplier
end
