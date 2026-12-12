import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Maps.OpenQuotient


set_option autoImplicit false
noncomputable section
namespace Coleman.Constancy
open Filter Topology Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type} [AddCommGroup Y] {p : E →+ Y} {b : Y → Y → ℂ}

def corrected (b : Y → Y → ℂ) (p : E →+ Y) (G : E → E → ℂ) (x y z w : E) : ℂ :=
  b (p z) (p w) * G x z ^ 2 * G y w ^ 2 / (G (x+y) (z+w) * G (x-y) (z-w))

structure Trivialization (p : E →+ Y) (b : Y → Y → ℂ) where
  G : E → E → ℂ
  nz : ∀ x y, G x y ≠ 0
  norm : ∀ y, G 0 y = 1
  neg : ∀ x y, G (-x) (-y) = G x y
  dif : ∀ x y, DifferentiableAt ℂ
    (fun z : E × E => corrected b p G x y z.1 z.2) (x,y)

theorem onCompact [TopologicalSpace Y] [CompactSpace Y] (hp : IsOpenQuotientMap p)
    (f : Y → ℂ) (h : Differentiable ℂ (fun x => f (p x))) (y : Y) :
    f y = f 0 := by
  have c : Continuous f := hp.isQuotientMap.continuous_iff.mpr h.continuous
  obtain ⟨x,rfl⟩ := hp.surjective y
  have k := h.apply_eq_apply_of_bounded
    ((isCompact_range c).isBounded.subset (range_comp_subset_range (g := f) (f := p))) x 0
  simpa only [map_zero] using k

theorem onPair [TopologicalSpace Y] [CompactSpace Y] (hp : IsOpenQuotientMap p)
    (f : Y → Y → ℂ) (h : Differentiable ℂ (fun z : E × E => f (p z.1) (p z.2)))
    (x y : Y) : f x y = f 0 0 := by
  obtain ⟨v,rfl⟩ := hp.surjective y
  exact (onCompact hp (fun t => f t (p v)) (h.comp
    (show Differentiable ℂ (fun u : E => (u,v)) by fun_prop)) x).trans
      (by simpa only [map_zero] using onCompact hp (f (p 0)) (h.comp
        (show Differentiable ℂ (fun u : E => ((0 : E),u)) by fun_prop)) (p v))

namespace Trivialization
variable (T : Trivialization p b) (hb : ∀ x y, b x y ≠ 0)

def w (x y z t : E) := corrected b p T.G x y z t

include T in
theorem normalized :
    DifferentiableAt ℂ (fun z : E × E => b (p z.1) (p z.2)) 0 := by
  simpa only [corrected,zero_add,sub_zero,T.norm,one_pow,mul_one,div_one] using! T.dif 0 0

include T in
theorem axis (x y : E) : T.w x 0 y 0 = b (p y) 0 ∧ T.w 0 x 0 y = b 0 (p y) := by
  simp only [w,corrected,T.norm,add_zero,zero_add,zero_sub,sub_zero,T.neg,map_zero]
  constructor <;> field_simp [T.nz]

set_option maxHeartbeats 800000 in
theorem eval {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {f g : D → E} {x : D} (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    DifferentiableAt ℂ (fun z => T.w (f x) (g x) (f z) (g z)) x :=
  (T.dif (f x) (g x)).comp (f := fun z => (f z, g z)) (g := fun z : E × E => corrected b p T.G (f x) (g x) z.1 z.2) x (hf.prodMk hg)

include hb in
theorem nonzero (x y z t : E) : T.w x y z t ≠ 0 := by
  unfold w corrected
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (hb _ _) (pow_ne_zero _ (T.nz _ _)))
    (pow_ne_zero _ (T.nz _ _))) (mul_ne_zero (T.nz _ _) (T.nz _ _))

variable [TopologicalSpace Y] [CompactSpace Y]

include T in
theorem base (hp : IsOpenQuotientMap p) (h0 : b 0 0 = 1) (y : Y) :
    b y 0 = 1 ∧ b 0 y = 1 := by
  constructor
  · apply Eq.trans _ h0
    apply onCompact hp (fun x => b x 0) _ y
    intro x
    exact (T.eval (f := id) (g := fun _ => 0) (x := x) differentiableAt_id
      (differentiableAt_const _)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (T.axis x z).1.symm)
  · apply Eq.trans _ h0
    apply onCompact hp (b 0) _ y
    intro x
    exact (T.eval (g := id) (f := fun _ => 0) (x := x) (differentiableAt_const _)
      differentiableAt_id).congr_of_eventuallyEq (Eventually.of_forall fun z => (T.axis x z).2.symm)

#print axioms normalized
#print axioms base


include T hb

omit [TopologicalSpace Y] [CompactSpace Y] in
theorem swap (x y z t : E) :
    T.w x (-y) z (-t) / T.w x y z t = b (p z) (-p t) / b (p z) (p t) := by
  simp only [w,corrected,T.neg,map_neg,← sub_eq_add_neg,sub_neg_eq_add]
  field_simp [hb,T.nz]

theorem parity (hp : IsOpenQuotientMap p) (x y : Y) : b x (-y) = b x y := by
  let f := fun u v => b u (-v) / b u v
  have d : Differentiable ℂ (fun z : E × E => f (p z.1) (p z.2)) := by
    intro z
    have l := T.eval (x := z) (f := Prod.fst) (g := fun v => -v.2)
      (by fun_prop) (by fun_prop)
    have r := T.eval (x := z) (f := Prod.fst) (g := Prod.snd)
      (by fun_prop) (by fun_prop)
    exact (l.mul (r.inv (T.nonzero hb _ _ _ _))).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by
        change f (p u.1) (p u.2) = T.w z.1 (-z.2) u.1 (-u.2) * (T.w z.1 z.2 u.1 u.2)⁻¹
        rw [← div_eq_mul_inv,T.swap hb])
  have e := onPair hp f d x y
  rw [show f 0 0 = 1 by simp [f,hb]] at e
  exact (div_eq_one_iff_eq (hb _ _)).mp e

#print axioms parity
end Trivialization
end Coleman.Constancy
end
