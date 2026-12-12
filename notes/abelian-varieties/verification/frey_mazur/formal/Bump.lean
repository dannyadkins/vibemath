import frey_mazur.formal.Taylor
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
namespace Coleman.Bump

variable {Y : Type} [AddCommGroup Y]

structure Peak (Y : Type) [AddCommGroup Y] where
  f : Y → ℝ
  nonneg : ∀ x, 0 ≤ f x
  peak : ∀ x, f x ≤ f 0
  unique : ∀ x, f x = f 0 → x = 0

namespace Peak
variable (P : Peak Y)

def size (x : Y) : ℝ := ⨆ z : Y, |P.f z - P.f (z+x)|

theorem bound (x z : Y) : |P.f z - P.f (z+x)| ≤ P.size x := by
  refine le_ciSup (f := fun a => |P.f a - P.f (a+x)|) ?_ z
  refine ⟨P.f 0,?_⟩
  rintro _ ⟨w,rfl⟩
  exact abs_le.mpr ⟨by linarith [P.nonneg w,P.peak (w+x)],
    by linarith [P.peak w,P.nonneg (w+x)]⟩

theorem symmetric (x : Y) : P.size (-x) ≤ P.size x := by
  apply ciSup_le
  intro z
  have e := P.bound x (z + -x)
  rw [neg_add_cancel_right,abs_sub_comm] at e
  exact e

theorem triangle (x y : Y) : P.size (x+y) ≤ P.size x + P.size y := by
  apply ciSup_le
  intro z
  rw [← add_assoc]
  exact (abs_sub_le _ (P.f (z+x)) _).trans (add_le_add (P.bound x z) (P.bound y (z+x)))

def gauge : AddGroupNorm Y where
  toFun := P.size
  map_zero' := by simp [size]
  neg' x := le_antisymm (P.symmetric x) (by simpa using P.symmetric (-x))
  add_le' := P.triangle
  eq_zero_of_map_eq_zero' x h := by
    apply P.unique
    have e := P.bound x 0
    rw [zero_add,h] at e
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp e)).symm

theorem lower (x : Y) : P.f 0 - P.f x ≤ P.gauge x := by
  have e := P.bound x 0
  rw [zero_add] at e
  exact (le_abs_self _).trans e

theorem upper {x : Y} {r : ℝ} (h : ∀ z, P.f z - P.f (z+x) ≤ r)
    (g : ∀ z, P.f z - P.f (z+ -x) ≤ r) : P.gauge x ≤ r := by
  apply ciSup_le
  intro z
  refine abs_le.mpr ⟨?_,h z⟩
  have l := g (z+x)
  rw [add_neg_cancel_right] at l
  linarith

#print axioms gauge
#print axioms upper
end Peak

variable {E : Type} [NormedAddCommGroup E] [TopologicalSpace Y]

structure Patch (E Y : Type) [NormedAddCommGroup E] [AddCommGroup Y] [TopologicalSpace Y] where
  e : OpenPartialHomeomorph E Y
  o : 0 ∈ e.source
  zero : e 0 = 0
  r : ℝ
  pos : 0 < r

namespace Patch
variable (T : Patch E Y)
open scoped Classical

def bump (y : Y) : ℝ := if y ∈ T.e.target then max 0 (T.r - ‖T.e.symm y‖) else 0

theorem nonneg (y : Y) : 0 ≤ T.bump y := by
  unfold bump
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem value {x : E} (h : x ∈ T.e.source) :
    T.bump (T.e x) = max 0 (T.r - ‖x‖) := by
  rw [bump,ite_eq_left (T.e.map_source h),T.e.left_inv h]

theorem origin : T.bump 0 = T.r := by
  rw [← T.zero,T.value T.o,norm_zero,sub_zero,max_eq_right T.pos.le]

theorem high {y : Y} (h : 0 < T.bump y) :
    y ∈ T.e.target ∧ ‖T.e.symm y‖ < T.r ∧ T.bump y = T.r - ‖T.e.symm y‖ := by
  unfold bump at *
  split at h
  next hy =>
    have g := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
    exact ⟨hy,sub_pos.mp g,by rw [ite_eq_left hy,max_eq_right g.le]⟩
  next => exact (lt_irrefl _ h).elim

def peak : Peak Y where
  f := T.bump
  nonneg := T.nonneg
  peak y := by
    rw [T.origin]
    rcases le_or_gt (T.bump y) 0 with h | h
    · exact h.trans T.pos.le
    · rw [(T.high h).2.2]
      exact sub_le_self _ (norm_nonneg _)
  unique y h := by
    rw [T.origin] at h
    obtain ⟨hy,_,eq⟩ := T.high (h.symm ▸ T.pos)
    have e : T.e.symm y = 0 := norm_eq_zero.mp (by linarith)
    exact (T.e.right_inv hy).symm.trans ((congrArg T.e e).trans T.zero)

theorem lower {x : E} (hx : x ∈ T.e.source) (h : ‖x‖ ≤ T.r) :
    ‖x‖ ≤ T.peak.gauge (T.e x) := by
  have w : T.bump 0 - T.bump (T.e x) ≤ _ := T.peak.lower (T.e x)
  rwa [T.origin,T.value hx,max_eq_right (sub_nonneg.mpr h),sub_sub_cancel] at w

#print axioms peak
#print axioms lower
end Patch

namespace Patch
variable (T : Patch E Y) {K : ℝ}

def diff (x : E × E) : E := T.e.symm (T.e x.1 - T.e x.2)

structure Bounds (T : Patch E Y) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  source : ∀ x, ‖x‖ < T.r → x ∈ T.e.source
  target : ∀ x y, ‖x‖ < T.r → ‖y‖ < T.r → T.e x - T.e y ∈ T.e.target
  lip : ∀ x y z, ‖x‖ < T.r → ‖y‖ < T.r → ‖z‖ < T.r →
    dist (T.diff (x,y)) (T.diff (x,z)) ≤ K * dist y z

variable {T} (d : Bounds T K)
include d

theorem Bounds.control {x : E} (hx : ‖x‖ < T.r) (z : Y) :
    T.bump z - T.bump (z + -T.e x) ≤ K * ‖x‖ := by
  by_cases h : 0 < T.bump z
  · obtain ⟨hz,hz',val⟩ := T.high h
    let w := T.e.symm z
    have hw : T.e w = z := T.e.right_inv hz
    have e := d.lip w x 0 hz' hx (by rw [norm_zero];exact T.pos)
    rw [dist_zero_right,show T.diff (w,0) = T.e.symm z by simp [diff,T.zero,hw]] at e
    have target : z + -T.e x ∈ T.e.target := by
      rw [← sub_eq_add_neg,← hw]
      exact d.target w x hz' hx
    have eq : T.diff (w,x) = T.e.symm (z + -T.e x) := by simp [diff,hw,sub_eq_add_neg]
    have lb : T.r - ‖T.diff (w,x)‖ ≤ T.bump (z + -T.e x) := by
      rw [eq,bump,ite_eq_left target]
      exact le_max_right _ _
    rw [val]
    linarith [norm_sub_norm_le (T.diff (w,x)) (T.e.symm z),dist_eq_norm (T.diff (w,x)) (T.e.symm z)]
  · exact (sub_nonpos.mpr ((le_of_not_gt h).trans (T.nonneg _))).trans
      (mul_nonneg d.nonneg (norm_nonneg _))

theorem Bounds.input {x y : E} (hx : ‖x‖ < T.r) (hy : ‖y‖ < T.r) :
    ‖T.diff (x,y)‖ ≤ K * dist x y := by
  have h := d.lip x y x hx hy hx
  have zero : T.diff (x,x) = 0 := by
    simp only [diff,sub_self]
    exact (congrArg T.e.symm T.zero).symm.trans (T.e.left_inv T.o)
  rwa [zero,dist_zero_right,dist_comm y x] at h

theorem Bounds.upper {x y : E} (hx : ‖x‖ < T.r) (hy : ‖y‖ < T.r) (s : K * dist x y < T.r) :
    T.peak.gauge (T.e x - T.e y) ≤ K^2 * dist x y := by
  have w {u v : E} (a : ‖u‖ < T.r) (b : ‖v‖ < T.r) (c : dist u v = dist x y) (z : Y) :
      T.bump z - T.bump (z + -(T.e u - T.e v)) ≤ K^2 * dist x y := by
    have l := d.input a b
    rw [c] at l
    have h := d.control (l.trans_lt s) z
    rw [show T.e (T.diff (u,v)) = T.e u - T.e v from T.e.right_inv (d.target u v a b)] at h
    rw [sq,mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left l d.nonneg)
  refine T.peak.upper (fun z => ?_) (w hx hy rfl)
  simpa only [peak,neg_sub] using w hy hx (dist_comm y x) z

#print axioms Bounds.upper
end Patch

open Topology Filter
namespace Patch
variable {T : Patch E Y} {K : ℝ} (d : Bounds T K)
include d

theorem Bounds.backward {x y : E} (hx : ‖x‖ < T.r) (hy : ‖y‖ < T.r)
    (s : K * dist x y < T.r) :
    dist x y ≤ K * T.peak.gauge (T.e x - T.e y) := by
  have l := (d.input hx hy).trans_lt s
  have eq : T.e (T.diff (x,y)) = T.e x - T.e y := T.e.right_inv (d.target x y hx hy)
  have lower := T.lower (d.source _ l) l.le
  rw [eq] at lower
  have w := d.lip x 0 (T.diff (x,y)) hx (by rw [norm_zero]; exact T.pos) l
  have e₁ : T.diff (x,0) = x := by simp [diff,T.zero,T.e.left_inv (d.source _ hx)]
  have e₂ : T.diff (x,T.diff (x,y)) = y := by
    change T.e.symm (T.e x - T.e (T.diff (x,y))) = y
    rw [eq,sub_sub_cancel,T.e.left_inv (d.source _ hy)]
  rw [e₁,e₂,dist_zero_left] at w
  exact w.trans (mul_le_mul_of_nonneg_left lower d.nonneg)

theorem Bounds.both : ∃ S ∈ 𝓝 (0 : E), S ⊆ T.e.source ∧ ∀ x ∈ S, ∀ y ∈ S,
    T.peak.gauge (T.e x - T.e y) ≤ K^2 * dist x y ∧
    dist x y ≤ K * T.peak.gauge (T.e x - T.e y) := by
  have t : Continuous (fun x : E => 2*K*‖x‖) := by fun_prop
  let S := {x : E | ‖x‖ < T.r ∧ 2*K*‖x‖ < T.r}
  have hs : S ∈ 𝓝 (0 : E) := by
    have h : ∀ᶠ x in 𝓝 (0 : E), ‖x‖ < T.r :=
      (continuous_norm.tendsto _).eventually (gt_mem_nhds (by simpa using T.pos))
    exact h.and ((t.tendsto 0).eventually (gt_mem_nhds (by simpa using T.pos)))
  refine ⟨S,hs,
    fun x hx => d.source x hx.1,?_⟩
  intro x hx y hy
  have s : K * dist x y < T.r := by
    rw [dist_eq_norm]
    nlinarith only [hx.2,hy.2,mul_le_mul_of_nonneg_left (norm_sub_le x y) d.nonneg]
  exact ⟨d.upper hx.1 hy.1 s,d.backward hx.1 hy.1 s⟩

#print axioms Bounds.both
end Patch

theorem compatible {Y : Type} [AddCommGroup Y] [t : TopologicalSpace Y] [ha : IsTopologicalAddGroup Y]
    [hc : CompactSpace Y] (G : AddGroupNorm Y) (h : Tendsto G (𝓝 0) (𝓝 0)) :
    G.toNormedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace = t := by
  let _ := G.toNormedAddCommGroup
  let u := G.toNormedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
  have c : @ContinuousAt _ _ t u (AddMonoidHom.id Y) 0 := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have l := h.eventually (gt_mem_nhds he)
    filter_upwards [l] with y hy
    change dist y (0 : Y) < ε
    rw [dist_zero_right]
    exact hy
  have cont : Continuous[t,u] (Equiv.refl Y) :=
    @continuous_of_continuousAt_zero Y t _ ha Y _ _ u _ _ _ (AddMonoidHom.id Y) c
  let H := @Continuous.homeoOfEquivCompactToT2 Y Y t u hc _ (Equiv.refl Y) cont
  have eq : t = TopologicalSpace.induced id u :=
    @Topology.IsInducing.eq_induced Y Y t u id (@Homeomorph.isInducing Y Y t u H)
  exact (eq.trans (@induced_id Y u)).symm

namespace Patch
variable {T : Patch E Y} {K : ℝ}

theorem Bounds.cont (d : Bounds T K) : Tendsto T.peak.gauge (𝓝 0) (𝓝 0) := by
  obtain ⟨S,hs,_,h⟩ := d.both
  have eq := T.e.map_nhds_eq T.o
  rw [T.zero] at eq
  rw [← eq,tendsto_map'_iff]
  have b : Tendsto (fun x : E => K^2 * ‖x‖) (𝓝 0) (𝓝 0) := by
    have q : Continuous (fun x : E => K^2 * ‖x‖) := by fun_prop
    simpa using q.tendsto 0
  apply squeeze_zero' _ _ b
  · exact Eventually.of_forall fun x => apply_nonneg _ _
  · filter_upwards [hs] with x hx
    have u := (h x hx 0 (mem_of_mem_nhds hs)).1
    rwa [T.zero,sub_zero,dist_zero_right] at u

#print axioms compatible
#print axioms Bounds.cont
end Patch
end Coleman.Bump
end
