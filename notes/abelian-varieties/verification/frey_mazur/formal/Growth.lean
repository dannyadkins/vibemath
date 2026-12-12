import frey_mazur.formal.Nodes

set_option autoImplicit false
noncomputable section
namespace Coleman.Growth
open Filter Topology

def ratio (g n d : ℕ) (C : ℝ) :=
  ((n : ℝ) + 1) ^ (g+1) * (2 * C ^ d * (4 : ℝ)⁻¹ ^ n)

theorem choose (g b : ℕ) {C : ℝ} (c : 1 ≤ C) :
    ∃ n d : ℕ, 0 < d ∧ b * n ^ g < d ^ (g+1) ∧ ratio g n d C < 1 := by
  have pos : 0 < C := zero_lt_one.trans_le c
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr pos)
    (by norm_num : (4 : ℝ)⁻¹ < 1)
  have lt : C * (4 : ℝ)⁻¹ ^ k < 1 := by
    rw [mul_comm,← lt_div_iff₀ pos,one_div]
    exact hk
  have t := tendsto_pow_const_mul_const_pow_of_lt_one (g+1)
    (by positivity : 0 ≤ C * (4 : ℝ)⁻¹ ^ k) lt
  have lim := t.const_mul (2 * ((k : ℝ)+1) ^ (g+1))
  rw [mul_zero] at lim
  obtain ⟨d,hd,sm⟩ := ((eventually_gt_atTop (b*k^g)).and
    (lim.eventually (gt_mem_nhds zero_lt_one))).exists
  have dp : 0 < d := Nat.zero_le _ |>.trans_lt hd
  refine ⟨k*d,d,dp,?_,?_⟩
  · rw [mul_pow,← mul_assoc,pow_succ' d g]
    exact Nat.mul_lt_mul_of_pos_right hd (pow_pos dp _)
  have bound : (↑(k*d) : ℝ) + 1 ≤ ((k : ℝ)+1) * d := by
    rw [Nat.cast_mul,add_mul,one_mul]
    exact add_le_add_right (by exact_mod_cast dp) _
  unfold ratio
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) bound (g+1)) (by positivity)) ?_
  rw [pow_mul]
  rw [mul_pow C] at sm
  rw [mul_pow]
  convert sm using 1
  ring

#print axioms choose
end Coleman.Growth
end
