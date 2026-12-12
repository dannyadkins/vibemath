import frey_mazur.formal.Constancy
import frey_mazur.formal.SquareLaw

set_option autoImplicit false
noncomputable section
namespace Coleman.Balance
open Constancy Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type} [AddCommGroup Y] {p : E →+ Y} {b : Y → Y → ℂ}

def ratio (b : Y → Y → ℂ) (x y : Y) : ℂ :=
  (b (x+x) (y+y) * b x x ^ 2 * b y y ^ 2) /
    (b (x+y) (x+y) * b (x-y) (x-y) * b x y ^ 4)

variable (T : Trivialization p b) (hb : ∀ x y, b x y ≠ 0)

set_option maxHeartbeats 1600000 in
include hb in
theorem cancel (x y z t : E) :
    ratio b (p z) (p t) =
    T.w (x+x) (y+y) (z+z) (t+t) * T.w x x z z ^ 2 * T.w y y t t ^ 2 *
     (T.w (x+y) (x+y) (z+t) (z+t) * T.w (x-y) (x-y) (z-t) (z-t) * T.w x y z t ^ 4)⁻¹ := by
  have l (u v : E) : (u+u)+(v+v) = (u+v)+(u+v) := by abel
  have r (u v : E) : (u+u)-(v+v) = (u-v)+(u-v) := by abel
  simp only [ratio,Trivialization.w,corrected,map_add,map_sub,sub_self,l x y,l z t,r x y,r z t,T.norm,mul_one]
  field_simp [T.nz,hb]

set_option maxHeartbeats 800000 in
include T hb in
theorem diff : Differentiable ℂ (fun z : E × E => ratio b (p z.1) (p z.2)) := by
  intro z
  have X : DifferentiableAt ℂ (@Prod.fst E E) z := by fun_prop
  have Y' : DifferentiableAt ℂ (@Prod.snd E E) z := by fun_prop
  have a := ((T.eval (X.add X) (Y'.add Y')).mul ((T.eval X X).pow 2)).mul ((T.eval Y' Y').pow 2)
  have c := ((T.eval (X.add Y') (X.add Y')).mul (T.eval (X.sub Y') (X.sub Y'))).mul
    ((T.eval X Y').pow 4)
  apply (a.mul (c.inv (mul_ne_zero (mul_ne_zero (T.nonzero hb _ _ _ _) (T.nonzero hb _ _ _ _))
    (pow_ne_zero _ (T.nonzero hb _ _ _ _))))).congr_of_eventuallyEq
  exact Eventually.of_forall fun u => cancel T hb z.1 z.2 u.1 u.2

#print axioms cancel
#print axioms diff
variable [TopologicalSpace Y] [CompactSpace Y]
include T hb

theorem compat (hp : IsOpenQuotientMap p) (h0 : b 0 0 = 1) (x y : Y) :
    b (x+x) (y+y) * b x x ^ 2 * b y y ^ 2 =
    b (x+y) (x+y) * b (x-y) (x-y) * b x y ^ 4 := by
  have e := onPair hp (ratio b) (diff T hb) x y
  rw [show ratio b 0 0 = 1 by simp [ratio,h0]] at e
  exact (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (hb _ _) (hb _ _))
    (pow_ne_zero _ (hb _ _)))).mp e

theorem law (hp : IsOpenQuotientMap p) (h0 : b 0 0 = 1)
    (near : ∀ᶠ x in 𝓝 0, ∀ y, T.G x y = 1) : SquareLaw.Law p b := by
  refine ⟨hb,h0,compat T hb hp h0,?_⟩
  have l {f : E × E → E} (cf : Continuous f) (ef : f 0 = 0) :
      ∀ᶠ u in 𝓝 0, ∀ y, T.G (f u) y = 1 := cf.continuousAt.eventually (ef.symm ▸ near)
  filter_upwards [l (f := Prod.fst) continuous_fst rfl,l (f := Prod.snd) continuous_snd rfl,
    l (f := fun x => x.1+x.2) (by fun_prop) (by simp),
    l (f := fun x => x.1-x.2) (by fun_prop) (by simp)] with z hz hw ha hd
  refine ⟨?_,(T.base hp h0 _).1,(T.base hp h0 _).2,T.parity hb hp _ _⟩
  simpa only [corrected,hz,hw,ha,hd,one_pow,mul_one,div_one] using! T.dif z.1 z.2

#print axioms compat
#print axioms law
end Coleman.Balance
end
