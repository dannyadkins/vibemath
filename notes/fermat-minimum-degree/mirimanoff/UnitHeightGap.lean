import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic

namespace FermatUnitHeightGap

/-- Express the sixth cyclotomic polynomial using the two squared moduli. -/
theorem cyclotomic_identity (z : ℂ) :
    z^2-z+1 =
      z*((‖z‖^2-‖1-z‖^2 : ℝ) : ℂ) + ((1-‖z‖^2 : ℝ) : ℂ) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  apply Complex.ext <;>
    simp [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- The local estimate used in the product formula for the two units.
M bounds both absolute values and both inverse absolute values. -/
theorem local_bound (z : ℂ) (M : ℝ) (hm : 1 ≤ M) (hz : ‖z‖ ≤ M)
    (hy : ‖1-z‖ ≤ M) (hzi : 1 ≤ M*‖z‖) (hyi : 1 ≤ M*‖1-z‖) :
    ‖z^2-z+1‖ ≤ (2/3 : ℝ)*M^18 := by
  by_cases h : M ≤ 11/10
  · have bound (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ M) (hl : 1 ≤ M*t) :
        100/121 ≤ t^2 ∧ t^2 ≤ 121/100 := by
      have ht' : 10/11 ≤ t := by nlinarith only [hl, mul_le_mul_of_nonneg_right h ht]
      constructor
      · nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 10/11) ht']
      · nlinarith only [mul_self_le_mul_self ht (hu.trans h)]
    obtain ⟨hx₁,hx₂⟩ := bound _ (norm_nonneg _) hz hzi
    obtain ⟨hy₁,hy₂⟩ := bound _ (norm_nonneg _) hy hyi
    have hd : |‖z‖^2-‖1-z‖^2| ≤ 121/100-100/121 := abs_le.mpr ⟨by linarith, by linarith⟩
    have he : |1-‖z‖^2| ≤ 21/100 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      _ ≤ ‖z‖*|‖z‖^2-‖1-z‖^2| + |1-‖z‖^2| := by
        rw [cyclotomic_identity z]
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
          (norm_add_le (z*((‖z‖^2-‖1-z‖^2 : ℝ) : ℂ)) (((1-‖z‖^2 : ℝ) : ℂ)))
      _ ≤ (11/10)*(121/100-100/121)+21/100 :=
        add_le_add (mul_le_mul (hz.trans h) hd (abs_nonneg _) (by norm_num)) he
      _ ≤ (2/3 : ℝ)*M^18 := by nlinarith only [one_le_pow₀ hm (n := 18)]
  · have hpow : (9/2 : ℝ) ≤ M^16 := by
      calc
        _ ≤ (11/10 : ℝ)^16 := by norm_num
        _ ≤ M^16 := pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) _
    calc
      _ ≤ ‖z‖^2+‖z‖+1 := by
        have h₁ := norm_add_le (z^2-z) (1:ℂ)
        have h₂ := norm_sub_le (z^2) z
        rw [norm_one] at h₁
        rw [norm_pow] at h₂
        linarith
      _ ≤ 3*M^2 := by
        nlinarith only [pow_le_pow_left₀ (norm_nonneg z) hz 2, hz, hm,
          mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ M)]
      _ ≤ (2/3 : ℝ)*M^18 := by
        rw [show (18:ℕ)=16+2 by decide, pow_add]
        nlinarith only [mul_le_mul_of_nonneg_right hpow (sq_nonneg M)]

open NumberField Height

private noncomputable def box (a : ℝ) : ℝ := max a 1 * max a⁻¹ 1

private theorem box_one (a : ℝ) : 1 ≤ box a :=
  one_le_mul_of_one_le_of_one_le (le_max_right ..) (le_max_right ..)

private theorem box_bounds {a : ℝ} (ha : 0 < a) : a ≤ box a ∧ a⁻¹ ≤ box a := by
  unfold box
  exact ⟨(le_max_left ..).trans (le_mul_of_one_le_right (by positivity) (le_max_right ..)),
    (le_max_left ..).trans (le_mul_of_one_le_left (by positivity) (le_max_right ..))⟩

private noncomputable def arch {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult

private theorem arch_pos {K : Type*} [Field K] [NumberField K] (x : K) : 0 < arch x :=
  Finset.prod_pos fun _ _ ↦ pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right ..)) _

private theorem arch_le_height {K : Type*} [Field K] [NumberField K] (x : K) :
    arch x ≤ mulHeight₁ x := by
  rw [NumberField.mulHeight₁_eq]
  exact le_mul_of_one_le_right (arch_pos x).le (one_le_finprod fun _ ↦ le_max_right ..)

/-- An integral point away from 0, 1 and the sixth roots has a fixed
positive absolute height on the line, uniformly in its number field. -/
theorem height_gap {K : Type*} [Field K] [NumberField K] (x : 𝓞 K)
    (h₀ : (x : K) ≠ 0) (h₁ : 1-(x : K) ≠ 0) (hQ : x^2-x+1 ≠ 0) :
    (3/2 : ℝ)^(Module.finrank ℚ K) ≤ (mulHeight₁ (x : K)*mulHeight₁ (1-(x : K)))^36 := by
  classical
  let y : K := 1-x
  let q : 𝓞 K := x^2-x+1
  let M (v : InfinitePlace K) := box (v x)*box (v y)
  have point (v : InfinitePlace K) : (3/2 : ℝ)*v (q : K) ≤ M v ^18 := by
    have hx := (v.pos_iff.mpr h₀)
    have hy := (v.pos_iff.mpr h₁)
    have hbx : box (v x) ≤ M v := le_mul_of_one_le_right ((box_one _).trans' zero_le_one) (box_one _)
    have hby : box (v y) ≤ M v := le_mul_of_one_le_left ((box_one _).trans' zero_le_one) (box_one _)
    have hm := (box_one _).trans hbx
    have inv_bound (a : ℝ) (ha : 0 < a) (hb : box a ≤ M v) : 1 ≤ M v * a := by
      calc
        1 = a⁻¹*a := (inv_mul_cancel₀ ha.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right ((box_bounds ha).2.trans hb) ha.le
    have h := local_bound (v.embedding x) (M v) hm
    have hq : (v.embedding x)^2-v.embedding x+1 = v.embedding (q : K) := by simp [q]
    have he : 1-v.embedding x = v.embedding y := by simp [y]
    rw [hq, he, v.norm_embedding_eq, v.norm_embedding_eq, v.norm_embedding_eq] at h
    linarith only [h ((box_bounds hx).1.trans hbx) ((box_bounds hy).1.trans hby)
      (inv_bound _ hx hbx) (inv_bound _ hy hby)]
  have hn : (1 : ℝ) ≤ |Algebra.norm ℚ (q : K)| := by
    rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hQ)
  have hp : (∏ v : InfinitePlace K, ((3/2 : ℝ)*v (q:K))^v.mult) ≤
      ∏ v : InfinitePlace K, (M v^18)^v.mult := Finset.prod_le_prod₀
    (fun v _ ↦ pow_nonneg (mul_nonneg (by norm_num) (v.val.nonneg (q:K))) v.mult)
    (fun v _ ↦ pow_le_pow_left₀ (mul_nonneg (by norm_num) (v.val.nonneg (q:K))) (point v) v.mult)
  have hprod : (∏ v : InfinitePlace K, (M v^18)^v.mult) =
      ((arch (x:K)*arch (x:K)⁻¹)*(arch y*arch y⁻¹))^18 := by
    simp_rw [show ∀ v : InfinitePlace K, (M v^18)^v.mult = (M v^v.mult)^18 from
      fun v ↦ by rw [← pow_mul, Nat.mul_comm, pow_mul]]
    rw [Finset.prod_pow]
    simp only [M, box, arch, mul_pow, Finset.prod_mul_distrib, map_inv₀]
  have hleft : (∏ v : InfinitePlace K, ((3/2 : ℝ)*v (q:K))^v.mult) =
      (3/2 : ℝ)^Module.finrank ℚ K * |Algebra.norm ℚ (q:K)| := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, InfinitePlace.prod_eq_abs_norm]
  rw [hprod, hleft] at hp
  have hheight (a : K) : arch a*arch a⁻¹ ≤ mulHeight₁ a * mulHeight₁ a := by
    simpa only [mulHeight₁_inv] using mul_le_mul (arch_le_height a) (arch_le_height a⁻¹)
      (arch_pos _).le (one_le_mulHeight₁ _ |>.trans' zero_le_one)
  calc
    _ ≤ (3/2 : ℝ)^Module.finrank ℚ K * |Algebra.norm ℚ (q:K)| :=
      le_mul_of_one_le_right (by positivity) hn
    _ ≤ _ := hp
    _ ≤ ((mulHeight₁ (x:K)*mulHeight₁ (x:K))*(mulHeight₁ y*mulHeight₁ y))^18 :=
      pow_le_pow_left₀
        (mul_nonneg (mul_pos (arch_pos _) (arch_pos _)).le (mul_pos (arch_pos _) (arch_pos _)).le)
        (mul_le_mul (hheight _) (hheight _) (mul_nonneg (arch_pos _).le (arch_pos _).le)
          (mul_pos (mulHeight₁_pos _) (mulHeight₁_pos _)).le) _
    _ = _ := by dsimp [y]; ring

/-- Taking logarithms gives the field-degree normalization used in the supplied inequality. -/
theorem log_height_gap {K : Type*} [Field K] [NumberField K] (x : 𝓞 K)
    (h₀ : (x : K) ≠ 0) (h₁ : 1-(x : K) ≠ 0) (hQ : x^2-x+1 ≠ 0) :
    (Module.finrank ℚ K : ℝ)*Real.log (3/2) ≤
      36*(logHeight₁ (x : K)+logHeight₁ (1-(x : K))) := by
  have h := Real.log_le_log (pow_pos (by norm_num : (0:ℝ) < 3/2) _)
    (height_gap x h₀ h₁ hQ)
  simpa only [Real.log_pow, Real.log_mul (mulHeight₁_pos _).ne' (mulHeight₁_pos _).ne',
    logHeight₁_eq_log_mulHeight₁, Nat.cast_ofNat] using h

#print axioms log_height_gap
#print axioms local_bound
#print axioms height_gap
end FermatUnitHeightGap
