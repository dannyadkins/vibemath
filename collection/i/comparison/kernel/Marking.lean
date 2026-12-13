import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/- Finite algebra of the short marking argument, in any integral domain in
   which 2 is prime (e.g. the 2-adic integers). Membership in an arrow
   subgroup below means membership after reduction on the chosen band.
   No arithmetic estimates or Hodge statements are axioms of this file. -/

namespace HodgeMark
variable {R I : Type*} [CommRing R]

def Depth (d : ℕ) (z : I → R) : Prop :=
  ∃ w : I → R, z = (2 : R)^d • w ∧ ∃ i, ¬ (2 : R) ∣ w i

def Level (g : Module.End R (I → R)) : Prop :=
  ∀ x, ∃ y, g x = x + (4 : R) • y

theorem level_square {g : Module.End R (I → R)} (hg : Level g) :
    Level (g * g) := by
  intro x
  obtain ⟨y, hy⟩ := hg x
  obtain ⟨z, hz⟩ := hg (g x)
  refine ⟨y + z, ?_⟩
  change g (g x) = _
  rw [hz, hy, smul_add, add_assoc]

theorem lift_depth {g : Module.End R (I → R)} {v : I → R} {a : ℕ}
    (hg : Level g) (ha : Depth a (g v - v)) :
    Depth (a + 1) ((g * g) v - v) := by
  obtain ⟨w, hw, i, hi⟩ := ha
  obtain ⟨y, hy⟩ := hg w
  refine ⟨w + (2 : R) • y, ?_, i, ?_⟩
  · calc
      (g * g) v - v = g (g v - v) + (g v - v) := by
        rw [map_sub, mul_apply_eq_comp, sub_add_sub_cancel]
      _ = _ := by rw [hw, map_smul, hy, pow_succ]; module
  · intro h
    apply hi
    have hd : (2 : R) ∣ w i + 2 * y i := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    simpa only [add_sub_cancel_right] using dvd_sub hd (dvd_mul_right (2:R) (y i))

theorem reach_depth (G : Set (Module.End R (I → R))) (v : I → R)
    (sq : ∀ g ∈ G, g * g ∈ G)
    {a l : ℕ} (le : a ≤ l)
    (start : ∃ g ∈ G, Level g ∧ Depth a (g v - v)) :
    ∃ g ∈ G, Level g ∧ Depth l (g v - v) := by
  induction l, le using Nat.le_induction with
  | base => exact start
  | succ j hj ih =>
    obtain ⟨g,hg,hlevel,hdep⟩ := ih
    exact ⟨g*g, sq g hg, level_square hlevel, lift_depth hlevel hdep⟩


/-- Either the displacement is divisible through the requested depth,
    or it has exact depth at a smaller index. -/
theorem depth_or_dvd (z : I → R) (l : ℕ) :
    (∃ a < l, Depth a z) ∨ ∀ i, (2:R)^l ∣ z i := by
  classical
  induction l with
  | zero => exact Or.inr (fun i => by rw [pow_zero]; exact one_dvd _)
  | succ l ih =>
    rcases ih with ⟨a,ha,he⟩ | hd
    · exact Or.inl ⟨a, Nat.lt_succ_of_lt ha, he⟩
    · choose w hw using hd
      by_cases h : ∃ i, ¬ (2:R) ∣ w i
      · exact Or.inl ⟨l, Nat.lt_succ_self _, w, funext hw, h⟩
      · right
        intro i
        have hv : (2:R) ∣ w i := by
          by_contra hn
          exact h ⟨i,hn⟩
        rw [hw i, pow_succ]
        exact mul_dvd_mul_left _ hv

variable [IsDomain R]

/-- A primitive element in the saturation whose multiple t belongs to the
    displacement module. In the application t is the power of two given by
    the index. Only the strict inequality on its order enters here. -/
def Witness (G : Set (Module.End R (I → R))) (v : I → R) (l : ℕ) : Prop :=
  ∃ (t : R) (w : I → R), (¬ (2:R)^l ∣ t) ∧ (∃ i, ¬ (2:R) ∣ w i) ∧
    t • w ∈ Submodule.span R ((fun g : Module.End R (I → R) => g v - v) '' G)

theorem affordable (p : Prime (2:R)) {G : Set (Module.End R (I → R))}
    {v : I → R} {l : ℕ} (h : Witness G v l) :
    ∃ a ≤ l, ∃ g ∈ G, Depth a (g v - v) := by
  classical
  obtain ⟨t,w,ht,⟨i,hi⟩,hw⟩ := h
  by_contra hno
  let L : Submodule R (I → R) :=
    { carrier := {z | (2:R)^l ∣ z i}
      zero_mem' := dvd_zero _
      add_mem' := fun ha hb => dvd_add ha hb
      smul_mem' := fun r _ ha => dvd_mul_of_dvd_right ha r }
  have sub : Submodule.span R ((fun g : Module.End R (I → R) => g v - v) '' G) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    rcases depth_or_dvd (g v - v) l with ⟨a,ha,he⟩ | hd
    · exact (hno ⟨a,ha.le,g,hg,he⟩).elim
    · exact hd i
  have he : (2:R)^l ∣ t * w i := sub hw
  exact ht (p.pow_dvd_of_dvd_mul_right l hi he)

/-- The column lands in the lower subgroup. It kills exactly that subgroup
    on the band of length 2*l, so it injects the upper quotient. -/
def Crosses (l : ℕ) (z : I → R) : Prop :=
  (∀ i, (2 : R)^l ∣ z i) ∧
  ∀ t : R, (∀ i, (2:R)^(2*l) ∣ t * z i) ↔ (2:R)^l ∣ t

theorem upper_to_lower (p : Prime (2 : R)) {l : ℕ} {z : I → R}
    (h : Depth l z) : Crosses l z := by
  obtain ⟨w,rfl,i,hi⟩ := h
  simp only [Crosses, Pi.smul_apply, smul_eq_mul, two_mul, pow_add]
  refine ⟨fun j => dvd_mul_right _ _, fun t => ⟨fun ht => ?_, fun ht j => ?_⟩⟩
  · have he := ht i
    rw [mul_left_comm t, mul_dvd_mul_iff_left (pow_ne_zero l p.ne_zero)] at he
    exact p.pow_dvd_of_dvd_mul_right l hi he
  · rw [mul_left_comm t]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left ht _)

/-- In the paper, the index bound supplies start for a non-fixed vector.
    The two subgroups collect arrow columns on the selected measurements.
    The last condition is the no-hot-to-cold-injection rule. -/
theorem persistence (p : Prime (2 : R))
    (G : Set (Module.End R (I → R))) (v : I → R) (l : ℕ)
    (sq : ∀ g ∈ G, g * g ∈ G)
    (level : ∀ g ∈ G, Level g)
    (start : (∃ g ∈ G, g v ≠ v) → Witness G v l)
    (test : ∀ g ∈ G, Depth l (g v - v) →
      ∃ A B : AddSubgroup (I → R),
        v ∈ A ∧ v ∈ B ∧ (v ∈ A → g v ∈ B) ∧ (∀ z ∈ B, ¬ Crosses l z)) :
    ∀ g ∈ G, g v = v := by
  intro g hg
  by_contra h
  obtain ⟨a,le,b,hb,hdepth⟩ := affordable p (start ⟨g,hg,h⟩)
  obtain ⟨u,hu,_,hd⟩ := reach_depth G v sq le ⟨b,hb,level b hb,hdepth⟩
  obtain ⟨_,B,ha,hb,transfer,ban⟩ := test u hu hd
  exact ban _ (B.sub_mem (transfer ha) hb) (upper_to_lower p hd)

#print axioms level_square
#print axioms lift_depth
#print axioms reach_depth
#print axioms depth_or_dvd
#print axioms affordable
#print axioms upper_to_lower
#print axioms persistence
end HodgeMark
