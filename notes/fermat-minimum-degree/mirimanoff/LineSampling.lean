import LargePointField
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

namespace FermatLineSampling

open Polynomial FermatCriticalPrimeWeight FermatCriticalSpecialization

/-- At least one of d+1 even integers stays a unit distance from d real values. -/
private theorem separated_level {d : ℕ} (h : Fin d → ℝ) :
    ∃ j : Fin (d+1), ∀ i, 1 ≤ |2*((j.val:ℝ)+1)-h i| := by
  by_contra! fail
  choose k near using fail
  have inj : Function.Injective k := by
    intro j l he
    apply Fin.ext
    by_contra ne
    have hj := abs_lt.mp (near j)
    have hl := abs_lt.mp (near l)
    rw [he] at hj
    rcases lt_or_gt_of_ne ne with h|h
    · have step : (j.val:ℝ)+1 ≤ l.val := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · have step : (l.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
  simpa using Fintype.card_le_of_injective k inj

private theorem circle_product {n : ℕ} (hn : 0 < n) (s z : ℂ) (hs : s ≠ 0) :
    z^n - s^n = ∏ ξ ∈ nthRootsFinset n (1:ℂ), (z-s*ξ) := by
  classical
  let root := Complex.isPrimitiveRoot_exp n hn.ne'
  have eqn := congrArg (Polynomial.eval (z/s)) (X_pow_sub_one_eq_prod hn root)
  simp only [eval_sub,eval_pow,eval_X,eval_one,eval_prod,eval_C] at eqn
  calc
    z^n-s^n = s^n*((z/s)^n-1) := by rw [div_pow]; field_simp
    _ = ∏ ξ ∈ nthRootsFinset n (1:ℂ), (s*((z/s)-ξ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, root.card_nthRootsFinset,eqn]
    _ = _ := Finset.prod_congr rfl fun ξ _ => by field_simp

/-- The two sides use the same finite circle of n-th roots. This estimate
does not require the circle mean to converge or invoke Jensen's formula.
The input is the full complex root list, with multiplicities. -/
theorem line_height_budget {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ)
    (section_eq : ∀ z : ℂ, ((n:ℂ)+1)*(∏ i, (z-a i)) = z^(n+1)+(1-z)^(n+1)-1) :
    n*(∑ i, Real.log (max 1 ‖a i‖)) ≤
      (n+1)*circleSum n + (2*n+1)*Real.log (2*(n:ℝ)+3) + n*Real.log 3 := by
  classical
  let V := nthRootsFinset n (1:ℂ)
  have card : V.card = n := (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset
  obtain ⟨j,separated⟩ := separated_level (fun i => ‖a i‖^n)
  let t : ℝ := 2*((j.val:ℝ)+1)
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have hT : t+1 ≤ 2*(n:ℝ)+3 := by
    have hj : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    dsimp [t]
    linarith
  let r := t^(1/(n:ℝ))
  have hr : 1 ≤ r := Real.one_le_rpow ht (by positivity)
  have rt : r^n = t := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ t)]
    rw [one_div_mul_cancel (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0),Real.rpow_one]
  let s : ℂ := -(r:ℂ)
  have sn : ‖s‖ = r := by simp [s,Complex.norm_real,abs_of_nonneg (by linarith : 0 ≤ r)]
  have snz : s ≠ 0 := norm_ne_zero_iff.mp (sn.trans_ne (by linarith))
  have lower (i : Fin n) : (max 1 ‖a i‖)^n ≤
      (t+1)*∏ ξ ∈ V, ‖a i-s*ξ‖ := by
    have one : 1 ≤ ‖a i^n-s^n‖ := by
      have h := abs_norm_sub_norm_le (s^n) (a i^n)
      rw [norm_sub_rev] at h
      simp only [norm_pow,sn,rt] at h
      exact (separated i).trans h
    have normle := norm_add_le (a i^n-s^n) (s^n)
    rw [sub_add_cancel, norm_pow (a i),norm_pow s,sn,rt] at normle
    rw [← norm_prod,← circle_product hn s (a i) snz, max_pow_of_nonneg (by norm_num) (norm_nonneg _) ,one_pow]
    exact max_le (by nlinarith only [one,mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ ‖a i^n-s^n‖)]) (by
      nlinarith only [normle,mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr one)])
  have upper (ξ : ℂ) (hξ : ξ ∈ V) : (∏ i, ‖a i-s*ξ‖) ≤
      3*r^(n+1)*(max 1 ‖1+ξ‖)^(n+1) := by
    have hu := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn _).mp hξ) hn.ne'
    let M := max 1 ‖1+ξ‖
    have hM : 1 ≤ M := le_max_left ..
    have hξ' : ‖1-s*ξ‖ ≤ r*M := by
      have triangle := norm_add_le (1+ξ) (((r-1:ℝ):ℂ)*ξ)
      rw [show (1+ξ)+((r-1:ℝ):ℂ)*ξ = 1-s*ξ by dsimp [s]; push_cast; ring,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr),hu,mul_one] at triangle
      nlinarith only [triangle,le_max_right 1 ‖1+ξ‖,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hM)]
    have hm : 1 ≤ M^(n+1) := one_le_pow₀ hM
    have hR : 1 ≤ r^(n+1) := one_le_pow₀ hr
    have power := pow_le_pow_left₀ (norm_nonneg _) hξ' (n+1)
    rw [mul_pow] at power
    have tr := norm_sub_le ((s*ξ)^(n+1)+(1-s*ξ)^(n+1)) (1:ℂ)
    have ad := norm_add_le ((s*ξ)^(n+1)) ((1-s*ξ)^(n+1))
    rw [← section_eq, norm_mul, ← Nat.cast_succ,Complex.norm_natCast, Nat.cast_succ,
      norm_prod] at tr
    simp only [norm_one] at tr
    simp only [norm_pow,norm_mul,sn,hu,mul_one] at ad
    simp_rw [norm_sub_rev (a _) (s*ξ)]
    change _ ≤ 3*r^(n+1)*M^(n+1)
    nlinarith only [tr,ad,power,mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (Finset.prod_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (s*ξ-a i))),
      mul_nonneg (by linarith : 0 ≤ r^(n+1)) (sub_nonneg.mpr hm),
      one_le_mul_of_one_le_of_one_le hR hm]
  have hlow := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => pow_nonneg
    ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left 1 ‖a i‖)) n) (fun i _ => lower i)
  have hup := Finset.prod_le_prod₀ (s := V) (fun ξ _ => Finset.prod_nonneg
    fun i _ => norm_nonneg (a i-s*ξ)) upper
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_comm] at hlow
  rw [Finset.prod_mul_distrib,Finset.prod_const,card] at hup
  have big := hlow.trans (mul_le_mul_of_nonneg_left hup (pow_nonneg (by linarith) n))
  have pos (i : Fin n) : 0 < max 1 ‖a i‖ := lt_max_of_lt_left (by norm_num)
  have pos' (ξ : ℂ) : 0 < max 1 ‖1+ξ‖ := lt_max_of_lt_left (by norm_num)
  have logb := Real.log_le_log (Finset.prod_pos (fun i (_ : i ∈ Finset.univ) => pow_pos (pos i) n)) big
  have rn : n*Real.log r = Real.log t := by rw [← Real.log_pow,rt]
  have lt₁ : Real.log t ≤ Real.log (2*(n:ℝ)+3) := Real.log_le_log (by linarith) (by linarith)
  have lt₂ : Real.log (t+1) ≤ Real.log (2*(n:ℝ)+3) := Real.log_le_log (by linarith) hT
  have peq (ξ : ℂ) : Real.log (max 1 ‖1+ξ‖) = Real.posLog ‖1+ξ‖ := by
    exact (Real.posLog_eq_log_max_one (norm_nonneg _)).symm
  have hr₀ : 0 < r := by linarith
  have hA := (pow_pos (by linarith : 0 < t+1) n).ne'
  have hB := (pow_pos (by positivity : 0 < 3*r^(n+1)) n).ne'
  have hC := (Finset.prod_pos (s := V) (fun ξ _ => pow_pos (pos' ξ) (n+1))).ne'
  rw [Real.log_mul hA (mul_ne_zero hB hC), Real.log_mul hB hC,
    Real.log_prod (fun ξ (_ : ξ ∈ V) => (pow_pos (pos' ξ) (n+1)).ne'),
    Real.log_prod (fun i (_ : i ∈ Finset.univ) => (pow_pos (pos i) n).ne')] at logb
  simp only [Real.log_pow,Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (pow_pos hr₀ (n+1)).ne',
    ← Finset.mul_sum,peq,Nat.cast_succ] at logb
  change _ ≤ (n+1)*(∑ ξ ∈ V, Real.posLog ‖1+ξ‖) + _ + _
  nlinarith only [logb,mul_le_mul_of_nonneg_left lt₂ (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left lt₁ (by positivity : (0:ℝ) ≤ n+1),
    congrArg (fun x : ℝ => ((n:ℝ)+1)*x) rn]

/-- The cost of including the complementary coordinate at one complex
embedding of a Fermat point. -/
theorem coordinate_log_bound (n : ℕ) (x : ℂ) (eqn : x^(n+1)+(1-x)^(n+1)=1) :
    ((n:ℝ)+1)*Real.log (max 1 (max ‖x‖ ‖1-x‖)) ≤
      Real.log 2 + ((n:ℝ)+1)*Real.log (max 1 ‖x‖) := by
  have root : (1-x)^(n+1) = 1-x^(n+1) := by linear_combination eqn
  have h := norm_sub_le (1:ℂ) ((x)^(n+1))
  rw [← root,norm_pow,norm_one,norm_pow] at h
  have m₁ : 1 ≤ (max 1 ‖x‖)^(n+1) := one_le_pow₀ (le_max_left ..)
  have m₂ := pow_le_pow_left₀ (norm_nonneg (x)) (le_max_right 1 ‖x‖) (n+1)
  have hpow : (max 1 (max ‖x‖ ‖1-x‖))^(n+1) ≤ 2*(max 1 ‖x‖)^(n+1) := by
    rw [max_pow_of_nonneg (by norm_num) ((norm_nonneg _).trans (le_max_left ..)),
      max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _),one_pow]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hbase : 0 < max 1 (max ‖x‖ ‖1-x‖) := lt_max_of_lt_left (by norm_num)
  have hbase' : 0 < max 1 ‖x‖ := lt_max_of_lt_left (by norm_num)
  have hlog := Real.log_le_log (pow_pos hbase _) hpow
  rw [Real.log_mul (by norm_num) (pow_pos hbase' _).ne',Real.log_pow,Real.log_pow,
    Nat.cast_succ] at hlog
  exact hlog

/-- A budget for both coordinates of every actual root. The error is
O(n log n), uniformly in all possible factorizations of the section. -/
theorem line_box_budget {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ)
    (section_eq : ∀ z : ℂ, ((n:ℂ)+1)*(∏ i, (z-a i)) = z^(n+1)+(1-z)^(n+1)-1) :
    n*(∑ i, Real.log (max 1 (max ‖a i‖ ‖1-a i‖))) ≤
      (n+1)*circleSum n + (2*n+1)*Real.log (2*(n:ℝ)+3) + n*Real.log 6 := by
  classical
  have coord (i : Fin n) :
      ((n:ℝ)+1)*Real.log (max 1 (max ‖a i‖ ‖1-a i‖)) ≤
      Real.log 2 + ((n:ℝ)+1)*Real.log (max 1 ‖a i‖) := by
    have z := section_eq (a i)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _),mul_zero] at z
    exact coordinate_log_bound n (a i) (by linear_combination -z)
  have total := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => coord i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum] at total
  let X := ∑ i, Real.log (max 1 ‖a i‖)
  let B := ∑ i, Real.log (max 1 (max ‖a i‖ ‖1-a i‖))
  change ((n:ℝ)+1)*B ≤ n*Real.log 2+((n:ℝ)+1)*X at total
  have difference : X ≤ B := Finset.sum_le_sum fun i _ =>
    Real.log_le_log (lt_max_of_lt_left (by norm_num)) (max_le_max_left 1 (le_max_left ..))
  have height := line_height_budget hn a section_eq
  change (n:ℝ)*X ≤ _ at height
  change (n:ℝ)*B ≤ _
  rw [show (6:ℝ)=3*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  nlinarith only [difference,total,height]

/-- Antipodal pairs on the even grid give a pointwise upper bound for
the critical circle sum. -/
theorem even_circle_upper {n : ℕ} (hn : 0 < n) (even : Even n) :
    2*circleSum n ≤ n*Real.log 2 := by
  classical
  let V := nthRootsFinset n (1:ℂ)
  have card : V.card = n := (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset
  let f (z : ℂ) := Real.posLog ‖1+z‖
  have neg_closed (z : ℂ) (hz : z ∈ V) : -z ∈ V := by
    apply (mem_nthRootsFinset hn _).mpr
    rw [even.neg_pow]
    exact (mem_nthRootsFinset hn _).mp hz
  have perm : ∑ z ∈ V, f (-z) = ∑ z ∈ V, f z := by
    apply Finset.sum_nbij (fun z => -z)
    · exact neg_closed
    · exact neg_injective.injOn
    · intro z hz
      exact ⟨-z,neg_closed _ hz,neg_neg z⟩
    · intros; rfl
  have pair (z : ℂ) (hz : z ∈ V) : f z + f (-z) ≤ Real.log 2 := by
    have norm1 := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn _).mp hz) hn.ne'
    have hlen := parallelogram_law_with_norm ℝ (1:ℂ) z
    rw [norm_one,norm1] at hlen
    have hu : ‖1+z‖ ≤ 2 := by simpa [norm1,one_add_one_eq_two] using norm_add_le (1:ℂ) z
    have hv : ‖1-z‖ ≤ 2 := by simpa [norm1,one_add_one_eq_two] using norm_sub_le (1:ℂ) z
    have xy : max 1 ‖1+z‖ * max 1 ‖1-z‖ ≤ 2 := by
      rcases le_total 1 ‖1+z‖ with h|h <;> rcases le_total 1 ‖1-z‖ with h'|h' <;>
        simp only [max_eq_left h,max_eq_right h,max_eq_left h',max_eq_right h',one_mul,mul_one] <;>
        nlinarith only [hlen,sq_nonneg (‖1+z‖-‖1-z‖),hu,hv]
    simp only [f,← sub_eq_add_neg,Real.posLog_eq_log_max_one (norm_nonneg _)]
    rw [← Real.log_mul (ne_of_gt (lt_max_of_lt_left (by norm_num)))
      (ne_of_gt (lt_max_of_lt_left (by norm_num)))]
    exact Real.log_le_log (mul_pos (lt_max_of_lt_left (by norm_num))
      (lt_max_of_lt_left (by norm_num))) xy
  have total := Finset.sum_le_sum pair
  rw [Finset.sum_add_distrib,perm,Finset.sum_const,card,nsmul_eq_mul] at total
  change 2*(∑ z ∈ V, f z) ≤ _
  linarith only [total]

private theorem enumerate {n : ℕ} (M : Multiset ℂ) (size : M.card = n) :
    ∃ a : Fin n → ℂ, Finset.univ.val.map a = M := by
  have h : M.toList.length = n := by simpa using size
  rw [← h]
  exact ⟨M.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩

/-- Two-coordinate height budget for the entire Fermat section at each odd
prime, expressed directly in terms of its multiset of complex roots. -/
theorem actual_section_budget {n : ℕ} (hn : 1 < n) (hp : (n+1).Prime) :
    n*(((sectionPoly (R := ℂ) n).roots.map
      (fun x => Real.log (max 1 (max ‖x‖ ‖1-x‖)))).sum) ≤
      (n+1)*circleSum n + (2*n+1)*Real.log (2*(n:ℝ)+3) + n*Real.log 6 := by
  classical
  obtain ⟨F,hm,deg,fac⟩ := FermatLargePointField.normalized_section n hn hp
  let f := F.map (Int.castRingHom ℂ)
  have mon := hm.map (Int.castRingHom ℂ)
  have eqn : sectionPoly (R := ℂ) n = C ((n:ℂ)+1)*f := by
    simpa [sectionPoly,f] using congrArg (Polynomial.map (Int.castRingHom ℂ)) fac
  have size : f.roots.card = n := by
    rw [← (IsAlgClosed.splits f).natDegree_eq_card_roots,hm.natDegree_map,deg]
  obtain ⟨a,list⟩ := enumerate f.roots size
  have split (z : ℂ) : f.eval z = ∏ i, (z-a i) := by
    rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic mon,← list,Multiset.map_map]
    rfl
  have actual (z : ℂ) := congrArg (Polynomial.eval z) eqn
  have line (z : ℂ) : ((n:ℂ)+1)*(∏ i, (z-a i)) = z^(n+1)+(1-z)^(n+1)-1 := by
    simpa only [sectionPoly,eval_sub,eval_add,eval_pow,eval_X,eval_one,eval_mul,eval_C,split]
      using (actual z).symm
  rw [eqn, roots_C_mul _ (by exact_mod_cast (Nat.succ_ne_zero n) : (n:ℂ)+1 ≠ 0),
    ← list,Multiset.map_map]
  exact line_box_budget (by omega) a line

#print axioms actual_section_budget
#print axioms even_circle_upper
#print axioms line_box_budget
#print axioms line_height_budget
end FermatLineSampling
