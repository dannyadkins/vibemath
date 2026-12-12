import Mathlib.Analysis.Complex.AbsMax
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases


set_option autoImplicit false
noncomputable section
namespace Coleman.Nodes
open Matrix Metric
open scoped Matrix
variable {n : ℕ}

def row (n : ℕ) (z : ℂ) : Fin n → ℂ := fun j => z ^ j.val

def Good (v : Fin n → ℂ) : Prop :=
  (∀ i, ‖v i‖ ≤ 1) ∧ (vandermonde v).det ≠ 0 ∧
    ∀ w : Fin n → ℂ, (∀ i, ‖w i‖ ≤ 1) → ‖(vandermonde w).det‖ ≤ ‖(vandermonde v).det‖

theorem exists_good (n : ℕ) : ∃ v : Fin n → ℂ, Good v := by
  let T := closedBall (0 : Fin n → ℂ) 1
  have iff (x : Fin n → ℂ) : x ∈ T ↔ ∀ i, ‖x i‖ ≤ 1 := by
    unfold T
    rw [Metric.mem_closedBall,dist_zero_right,
      pi_norm_le_iff_of_nonneg zero_le_one]
  have cv : Continuous (fun x : Fin n → ℂ => (vandermonde x).det) :=
    Continuous.matrix_det (continuous_matrix fun i j =>
      (continuous_apply i).pow j.val)
  let a : Fin n → ℂ := fun i => (i.val : ℂ) / (n + 1 : ℂ)
  have nz : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have b : a ∈ T := by
    apply (iff _).mpr
    intro i
    have k : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [← Nat.cast_add_one,Complex.norm_natCast,Nat.cast_add_one]
    unfold a
    rw [norm_div,k,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show i.val ≤ n + 1 by omega)
  have inj : Function.Injective a := by
    intro i j h
    exact Fin.ext (Nat.cast_injective (R := ℂ) ((div_left_inj₀ nz).mp h))
  obtain ⟨v,hv,hm⟩ := (isCompact_closedBall (0 : Fin n → ℂ) 1).exists_isMaxOn ⟨a,b⟩ cv.norm.continuousOn
  have gt := (norm_pos_iff.mpr (det_vandermonde_ne_zero_iff.mpr inj)).trans_le (hm b)
  exact ⟨v,(iff _).mp hv,norm_pos_iff.mp gt,fun w hw => hm ((iff w).mpr hw)⟩

theorem represent {v : Fin n → ℂ} (hv : Good v) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ c : Fin n → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧ c ᵥ* vandermonde v = row n z := by
  have unit : IsUnit (vandermonde v) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hv.2.1)
  obtain ⟨c,e⟩ := vecMul_surjective_iff_isUnit.mpr unit (row n z)
  refine ⟨c,fun i => ?_,e⟩
  have h := hv.2.2 (Function.update v i z) (fun j => by
    by_cases hj : j = i
    · subst j;simpa using hz
    · rw [Function.update_of_ne hj]
      exact hv.1 j)
  have eq : vandermonde (Function.update v i z) =
      (vandermonde v).updateRow i (row n z) := by
    ext a b
    by_cases ha : a = i
    · subst a;simp [row]
    · rw [updateRow_ne ha,vandermonde_apply,Function.update_of_ne ha,vandermonde_apply]
  change c ᵥ* vandermonde v = row n z at e
  rw [eq,← e,vecMul_eq_sum,det_updateRow_sum,smul_eq_mul,norm_mul] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv.2.1)).mp (by rwa [one_mul])

#print axioms exists_good
#print axioms represent

def series (a : Fin n → ℂ) (z : ℂ) := row n z ⬝ᵥ a

theorem bound {v : Fin n → ℂ} (hv : Good v) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {a : Fin n → ℂ} {B : ℝ} (h : ∀ i, ‖series a (v i)‖ ≤ B) :
    ‖series a z‖ ≤ n * B := by
  obtain ⟨c,hc,eq⟩ := represent hv hz
  unfold series
  rw [← eq,← dotProduct_mulVec,dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, B := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (h i)
    _ = n * B := by simp

theorem interpolate {v : Fin n → ℂ} (hv : Good v) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {f : ℂ → ℂ} {a : Fin n → ℂ} {B e : ℝ}
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖f w - series a w‖ ≤ e)
    (small : ∀ i, ‖f (v i)‖ ≤ B) : ‖f z‖ ≤ e + n * (B + e) := by
  have w (i : Fin n) : ‖series a (v i)‖ ≤ B + e := by
    have y := h (v i) (hv.1 i)
    exact (norm_le_norm_add_norm_sub' _ (f (v i))).trans
      (add_le_add (small i) (by rwa [norm_sub_rev]))
  exact (norm_le_norm_sub_add _ (series a z)).trans (add_le_add (h z hz) (bound hv hz w))

#print axioms bound
#print axioms interpolate

end Coleman.Nodes
end
