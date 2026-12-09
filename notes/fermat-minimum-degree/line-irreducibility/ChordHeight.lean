import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FermatChordHeight
open NumberField Height

theorem arch_gap {z : ℝ} (hz : 0 ≤ z) :
    (27 / 4 : ℝ) * (z * (1-z)^2) ≤ (max z 1)^4 := by
  rcases le_total z 1 with h | h
  · rw [max_eq_right h]
    nlinarith only [mul_nonneg (sq_nonneg (1-3*z)) (by linarith : 0 ≤ 4-3*z)]
  · rw [max_eq_left h]
    nlinarith only [mul_nonneg (mul_nonneg hz (sq_nonneg (z-3))) (by linarith : 0 ≤ 4*z-3)]

/-- Height is unnormalized in mathlib. The factor of the degree on the left
comes from multiplying all real and complex embeddings with multiplicity. -/
theorem totally_positive_gap {K : Type*} [Field K] [NumberField K]
    {t : K} (ht : t ≠ 0) (h1 : t ≠ 1)
    (positive : ∀ v : InfinitePlace K, ∃ z : ℝ, 0 ≤ z ∧ v.embedding t = (z : ℂ)) :
    (27 / 4 : ℝ) ^ (Module.finrank ℚ K) ≤ (mulHeight₁ t)^4 := by
  classical
  let u := t*(1-t)^2
  have hu : u ≠ 0 := mul_ne_zero ht (pow_ne_zero _ (sub_ne_zero.mpr h1.symm))
  have ai (v : InfinitePlace K) : (27/4 : ℝ) * v u ≤ (max (v t) 1)^4 := by
    obtain ⟨z,hz,he⟩ := positive v
    have vu : v u = ‖(z : ℂ)*(1-(z : ℂ))^2‖ := by
      rw [← v.norm_embedding_eq]; simp only [u,map_mul,map_pow,map_sub,map_one,he]
    have vt : v t = z := by rw [← v.norm_embedding_eq,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
    rw [vu,vt,show (z : ℂ)*(1-(z : ℂ))^2 = ((z*(1-z)^2 : ℝ) : ℂ) by
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one],
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz (sq_nonneg _))]
    exact arch_gap hz
  have fi (v : FinitePlace K) : v u ≤ (max (v t) 1)^4 := by
    let b := max (v t) 1
    have hb : 1 ≤ b := le_max_right _ _
    have hs : v (1-t) ≤ b := by
      simpa [b,sub_eq_add_neg,max_comm] using (FinitePlace.add_le v 1 (-t))
    rw [show u=t*(1-t)^2 from rfl,map_mul,map_pow]
    calc
      _ ≤ b*b^2 := mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (v.val.nonneg _) hs _) (sq_nonneg _) (by linarith)
      _ ≤ b^4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (pow_nonneg (by linarith : 0 ≤ b) 3)]
  let su := (FinitePlace.hasFiniteMulSupport hu).toFinset
  let st := (FinitePlace.hasFiniteMulSupport ht).toFinset
  let S := su ∪ st
  have pu : (∏ᶠ v : FinitePlace K, v u) = ∏ v ∈ S, v u :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
      Finset.mem_union_left _ ((FinitePlace.hasFiniteMulSupport hu).mem_toFinset.mpr hv)
  have pt : (∏ᶠ v : FinitePlace K, max (v t) 1) = ∏ v ∈ S, max (v t) 1 :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
      Finset.mem_union_right _ ((FinitePlace.hasFiniteMulSupport ht).mem_toFinset.mpr
        (fun h => hv (show max (v t) 1 = 1 by change v t = 1 at h; rw [h, max_self])))
  have ap := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun (v : InfinitePlace K) _ => pow_nonneg (mul_nonneg (by norm_num : 0 ≤ (27/4:ℝ)) (show 0 ≤ v u from v.val.nonneg _)) v.mult)
    (fun v _ => pow_le_pow_left₀ (mul_nonneg (by norm_num : 0 ≤ (27/4:ℝ)) (show 0 ≤ v u from v.val.nonneg _)) (ai v) v.mult)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq] at ap
  have fp := Finset.prod_le_prod₀ (s := S) (fun (v : FinitePlace K) _ => (show 0 ≤ v u from v.val.nonneg u)) (fun v _ => fi v)
  rw [Finset.prod_pow] at fp
  have all := mul_le_mul ap fp (Finset.prod_nonneg fun (v : FinitePlace K) _ => (show 0 ≤ v u from v.val.nonneg u))
    (Finset.prod_nonneg fun v _ => pow_nonneg (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) 4) _)
  have pf := NumberField.prod_abs_eq_one hu
  rw [pu] at pf
  have fourth : (∏ v : InfinitePlace K, ((max (v t) 1)^4)^v.mult) =
      (∏ v : InfinitePlace K, (max (v t) 1)^v.mult)^4 := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro v _
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [mul_assoc, pf, mul_one, fourth] at all
  simpa only [NumberField.mulHeight₁_eq, pt, mul_pow] using all

end FermatChordHeight
#print axioms FermatChordHeight.totally_positive_gap
