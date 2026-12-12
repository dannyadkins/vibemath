import frey_mazur.formal.Balance

set_option autoImplicit false
noncomputable section
namespace Coleman.Frames
open Constancy Filter Topology LiftCoords
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type} [AddCommGroup Y] {p : E →+ Y} {b : Y → Y → ℂ}

def sectionAt (p : E →+ Y) (G : E → E → ℂ) (a : Y → ℂ) :=
  ∀ x, DifferentiableAt ℂ (fun z => G x z * a (p z)) x

structure Bundle (p : E →+ Y) (b : Y → Y → ℂ) extends Trivialization p b where
  nzb : ∀ x y, b x y ≠ 0
  h0 : b 0 0 = 1
  near : ∀ᶠ x in 𝓝 0, ∀ y, G x y = 1
  base : ∃ a : Y → ℂ, a 0 ≠ 0 ∧ sectionAt p G a
  separates : ∀ y : Y, y ≠ 0 → ∃ a, sectionAt p G a ∧ a 0 = 0 ∧ a y ≠ 0

variable (T : Bundle p b) {r : E → ℂ}

def localize (r : E → ℂ) (x z : E) := r z / T.G x z

set_option maxHeartbeats 600000 in
theorem step (hr : ∀ z, r (z+z) = b (p z) (p z) * r z ^ 2 * r z ^ 2) (x : E)
    (d : DifferentiableAt ℂ (localize T r x) x) :
    DifferentiableAt ℂ (localize T r (x+x)) (x+x) := by
  have e : DifferentiableAt ℂ (fun z => localize T r (x+x) (z+z)) x := by
    have h := T.toTrivialization.eval (f := id) (g := id) (x := x)
      differentiableAt_id differentiableAt_id
    apply (h.mul (d.pow 4)).congr_of_eventuallyEq
    refine Eventually.of_forall fun z => ?_
    simp only [Pi.mul_apply,Pi.pow_apply,localize,Trivialization.w,corrected,hr,id_eq,sub_self,T.norm,mul_one]
    field_simp [T.nz]
  have h : ∀ z : E, Coleman.Dyadic.s 1 z + Coleman.Dyadic.s 1 z = z := by
    intro z
    rw [Coleman.Dyadic.twice 0]
    simp [Coleman.Dyadic.s]
  have he : Coleman.Dyadic.s 1 (x+x) = x := by
    rw [Coleman.Dyadic.s,smul_add]
    exact h _
  have e' : DifferentiableAt ℂ (fun z => localize T r (x+x) (z+z)) (Coleman.Dyadic.s 1 (x+x)) := by rw [he]; exact e
  simpa only [he,h,Function.comp_def] using!
    e'.comp (x+x) (Coleman.Dyadic.diff 1 (x+x))

theorem regular (hr : ∀ z, r (z+z) = b (p z) (p z) * r z ^ 2 * r z ^ 2)
    (hd : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ r z) (x : E) :
    DifferentiableAt ℂ (localize T r x) x := by
  obtain ⟨k,hk⟩ := ((Coleman.Dyadic.tendsto x).eventually (hd.and T.near)).exists
  have d : DifferentiableAt ℂ (localize T r (Coleman.Dyadic.s k x)) (Coleman.Dyadic.s k x) := by
    unfold localize
    simpa only [hk.2,div_one] using! hk.1
  clear hk
  induction k with
  | zero => simpa [Coleman.Dyadic.s] using d
  | succ k ih =>
    apply ih
    simpa only [Coleman.Dyadic.twice] using! step T hr _ d

#print axioms step
#print axioms regular
include T in
theorem seed [TopologicalSpace Y] [CompactSpace Y] (hp : IsCoveringMap p)
    (onto : Function.Surjective p) : Nonempty (Multiplier.Seed p b) := by
  let D := SquareLaw.system
    (Balance.law T.toTrivialization T.nzb ⟨onto,hp.continuous,hp.isOpenMap⟩ T.h0 T.near)
  let l := Duplication.lift (pull p b)
  have h0 : l 0 = 1 := Duplication.zero D (by rw [pull,map_zero,T.h0])
  have e (z : E) : l (z+z) = b (p z) (p z) * l z ^ 2 * l z ^ 2 := by
    have m := Duplication.law D z z
    change l (z+z) * l (z-z) = _ at m
    rw [sub_self,h0,mul_one] at m
    exact m
  have hol (a : Y → ℂ) (ha : sectionAt p T.G a) :
      Differentiable ℂ (fun z => l z * a (p z)) := by
    intro x
    apply ((regular T e (Duplication.near D) x).mul (ha x)).congr_of_eventuallyEq
    refine Eventually.of_forall fun z => ?_
    simp only [Pi.mul_apply,localize]
    field_simp [T.nz]
  obtain ⟨a,ha,u⟩ := T.base
  refine ⟨⟨l,Duplication.nonzero,Duplication.law D,⟨a,ha,hol a u⟩,?_⟩⟩
  intro x hx
  obtain ⟨t,ht⟩ := move p hp x hx
  obtain ⟨c,dc,hc,hv⟩ := T.separates _ ht
  exact ⟨c,t,hol c dc,hc,hv⟩

#print axioms seed
end Coleman.Frames
end
