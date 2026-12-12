import frey_mazur.formal.Approx

set_option autoImplicit false
noncomputable section
namespace Coleman.Grid
open Metric
variable {g n : ℕ} {v : Fin n → ℂ} {M : ℝ}
abbrev V (g : ℕ) := Fin g → ℂ

def regular (f : V g → ℂ) (M : ℝ) : Prop :=
  ∀ x : V g, ‖x‖ ≤ 4 → DifferentiableAt ℂ f x ∧ ‖f x‖ ≤ M

theorem line {f : V g → ℂ} (h : regular f M) {x : V g} (hx : ‖x‖ ≤ 1) (i : Fin g)
    {B : ℝ} (hv : Nodes.Good v) (small : ∀ j, ‖f (Function.update x i (v j))‖ ≤ B) :
    ‖f x‖ ≤ 2 * M * (4 : ℝ)⁻¹ ^ n + n * (B + 2 * M * (4 : ℝ)⁻¹ ^ n) := by
  let l := fun z : ℂ => Function.update x i z
  have d : Differentiable ℂ l := by
    apply differentiable_pi.mpr
    intro j
    by_cases e : j = i
    · subst j
      simp [l]
    · simp only [l,Function.update_of_ne e]
      exact differentiable_const _
  have a (z : ℂ) (hz : ‖z‖ ≤ 4) := h (l z) (by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    intro j
    by_cases e : j = i
    · simpa [e,l] using hz
    · unfold l
      rw [Function.update_of_ne e]
      exact ((pi_norm_le_iff_of_nonneg zero_le_one).mp hx j).trans (by norm_num))
  have b : DifferentiableOn ℂ (f ∘ l) (closedBall 0 4) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact ((a z hz).1.comp z (d z)).differentiableWithinAt
  obtain ⟨p,hp⟩ := Approx.approx (fun z hz => (a z hz).2) b n
  have w := Nodes.interpolate hv ((pi_norm_le_iff_of_nonneg zero_le_one).mp hx i) hp small
  simpa only [Function.comp_apply,l,Function.update_eq_self] using w

theorem grid {f : V g → ℂ} (h : regular f M) (hv : Nodes.Good v)
    (vanish : ∀ α : Fin g → Fin n, f (v ∘ α) = 0) (x : V g) (hx : ‖x‖ ≤ 1) :
    ‖f x‖ ≤ ((n : ℝ) + 1) ^ (g+1) * (2 * M * (4 : ℝ)⁻¹ ^ n) := by
  have m : 0 ≤ M := (norm_nonneg _).trans (h 0 (by simp)).2
  let e := 2 * M * (4 : ℝ)⁻¹ ^ n
  have ep : 0 ≤ e := by unfold e;positivity
  let B := fun s : Finset (Fin g) => ((n : ℝ) + 1) ^ (s.card+1) * e
  have aux (s : Finset (Fin g)) (y : V g) (hy : ‖y‖ ≤ 1)
      (fix : ∀ j ∉ s, y j ∈ Set.range v) : ‖f y‖ ≤ B s := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      choose α hα using fun j => fix j (Finset.notMem_empty _)
      rw [show y = v ∘ α from (funext hα).symm,vanish,norm_zero]
      unfold B
      exact mul_nonneg (by positivity) ep
    | @insert i s hi ih =>
      apply (line h hy i hv (B := B s) ?_).trans
      · have be : ((n : ℝ) + 1) * e ≤ B s :=
          mul_le_mul_of_nonneg_right
            (le_self_pow₀ (by simp : 1 ≤ (n : ℝ) + 1) (Nat.succ_ne_zero _)) ep
        change e + n * (B s + e) ≤ B _
        have eq : B (insert i s) = ((n : ℝ)+1) * B s := by
          unfold B
          rw [Finset.card_insert_of_notMem hi,pow_succ' _ (s.card+1),mul_assoc]
        rw [eq]
        linarith
      intro k
      apply ih
      · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro j
        by_cases hj : j = i
        · simpa [hj] using hv.1 k
        · rw [Function.update_of_ne hj]
          exact (pi_norm_le_iff_of_nonneg zero_le_one).mp hy j
      intro j hj
      by_cases e : j = i
      · subst j
        exact ⟨k,by simp⟩
      rw [Function.update_of_ne e]
      exact fix j (by simp [e,hj])
  simpa only [B,e,Finset.card_univ,Fintype.card_fin] using
    aux Finset.univ x hx (fun j hj => (hj (Finset.mem_univ _)).elim)

#print axioms line
#print axioms grid

end Coleman.Grid
end
