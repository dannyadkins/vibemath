import LineIndex
import UnitHeightGap
import Mathlib.Data.Nat.Choose.Dvd

namespace FermatLineUnitDegree

open NumberField Module Polynomial AbcInequalityRelative.AbcStatement
open AbcInequalityRelative.Arithmetic.ConstantSlope

variable {K : Type} [Field K] [NumberField K]

theorem unit_power_height (A B : ℝ) (C E p : ℕ) (abc : AllFieldsAt A B C E)
    (u v : (𝓞 K)ˣ) (heq : ((u : 𝓞 K) : K)^p + ((v : 𝓞 K) : K)^p = 1) :
    p * absoluteLogHeight ((u : 𝓞 K) : K) ≤
      B * (Real.log |(discr K : ℝ)| / finrank ℚ K) + C * (1+Real.log (finrank ℚ K))^E := by
  have nonzero (z : (𝓞 K)ˣ) : ((z : 𝓞 K) : K) ≠ 0 :=
    (z.isUnit.map (algebraMap (𝓞 K) K)).ne_zero
  have h₁ : ((u : 𝓞 K) : K)^p ≠ 1 := fun h ↦
    pow_ne_zero p (nonzero v) (by linear_combination heq - h)
  have step := abc K (((u : 𝓞 K) : K)^p) (pow_ne_zero p (nonzero u)) h₁
  have rad := FermatLineIndex.power_radical_eq_zero u v p heq
  change logarithmicRadical (((u : 𝓞 K) : K)^p) = 0 at rad
  simpa only [rad, mul_zero, zero_add, absoluteLogHeight, Height.logHeight₁_pow,
    mul_div_assoc] using step

/-- For an integral generator on the Fermat line, the degree estimate has no
height hypothesis on the point. Its sole arithmetic input is the stated
all-fields inequality at one slope. -/
theorem degree_bound (A B : ℝ) (C E p : ℕ) (hB : 0 ≤ B)
    (abc : AllFieldsAt A B C E) (b : PowerBasis ℚ K) (x : 𝓞 K)
    (hx : b.gen = (x : K)) (u : IsUnit x) (v : IsUnit (1-x)) (hQ : x^2-x+1 ≠ 0)
    (heq : (x : K)^p+(1-(x : K))^p = 1) :
    ((p:ℝ)-2*B*((finrank ℚ K : ℝ)-1))*Real.log (3/2) ≤
      72*(2*B*Real.log (finrank ℚ K)+C*(1+Real.log (finrank ℚ K))^E) := by
  let d : ℝ := finrank ℚ K
  let H := max (absoluteLogHeight (x:K)) (absoluteLogHeight (1-(x:K)))
  have hd : (0:ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hd₁ : 1 ≤ d := by
    change (1:ℝ) ≤ finrank ℚ K
    exact_mod_cast (Nat.succ_le_of_lt (finrank_pos : 0 < finrank ℚ K))
  have xu : ((u.unit : 𝓞 K) : K) = (x:K) := congrArg (algebraMap (𝓞 K) K) u.unit_spec
  have yv : ((v.unit : 𝓞 K) : K) = 1-(x:K) := by
    simpa only [map_sub, map_one] using congrArg (algebraMap (𝓞 K) K) v.unit_spec
  have eq' : ((u.unit : 𝓞 K) : K)^p+((v.unit : 𝓞 K) : K)^p = 1 := by rwa [xu,yv]
  have hu := unit_power_height A B C E p abc u.unit v.unit eq'
  have hv := unit_power_height A B C E p abc v.unit u.unit ((add_comm ..).trans eq')
  rw [xu] at hu
  rw [yv] at hv
  have hx₀ := (u.map (algebraMap (𝓞 K) K)).ne_zero
  have hy₀ : 1-(x:K) ≠ 0 := by simpa using (v.map (algebraMap (𝓞 K) K)).ne_zero
  have gap : Real.log (3/2) ≤ 36*(absoluteLogHeight (x:K)+absoluteLogHeight (1-(x:K))) := by
    simp only [absoluteLogHeight, ← add_div, ← mul_div_assoc, le_div_iff₀ hd]
    simpa only [mul_comm (Real.log _) _] using FermatUnitHeightGap.log_height_gap x hx₀ hy₀ hQ
  have gapH : Real.log (3/2) ≤ 72*H := by
    linarith only [gap, le_max_left (absoluteLogHeight (x:K)) (absoluteLogHeight (1-(x:K))),
      le_max_right (absoluteLogHeight (x:K)) (absoluteLogHeight (1-(x:K)))]
  have powH : p*H ≤ B*(Real.log |(discr K:ℝ)|/d) + C*(1+Real.log d)^E := by
    rcases le_total (absoluteLogHeight (x:K)) (absoluteLogHeight (1-(x:K))) with h|h
    · simpa only [H, max_eq_right h, d] using hv
    · simpa only [H, max_eq_left h, d] using hu
  have integral : IsIntegral ℤ b.gen := hx ▸ x.property
  have disc := FermatLineIndex.log_root_disc_le b integral
  rw [hx] at disc
  have bound : Real.log |(discr K:ℝ)|/d ≤ 2*(d-1)*H+2*Real.log d :=
    disc.trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left ..)
      (by linarith : 0 ≤ 2*(d-1))) _)
  have budget : ((p:ℝ)-2*B*(d-1))*H ≤ 2*B*Real.log d+C*(1+Real.log d)^E := by
    nlinarith only [powH, mul_le_mul_of_nonneg_left bound hB]
  change ((p:ℝ)-2*B*(d-1))*Real.log (3/2) ≤ 72*(2*B*Real.log d+C*(1+Real.log d)^E)
  by_cases h : 0 ≤ (p:ℝ)-2*B*(d-1)
  · linarith only [mul_le_mul_of_nonneg_left gapH h, mul_le_mul_of_nonneg_left budget
      (by norm_num : (0:ℝ) ≤ 72)]
  · have hlog := Real.log_nonneg hd₁
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (Real.log_nonneg (by norm_num))).trans
      (by positivity)

open Filter

private theorem eventually_small_error (B : ℝ) (C E : ℕ) (hB : 0 ≤ B)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, 72*(2*B*Real.log t + C*(1+Real.log t)^E) ≤ δ*t := by
  let K : ℝ := 72*(2*B+C*2^E)+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hη := div_pos hδ hK
  filter_upwards [Real.isLittleO_log_id_atTop.bound hη,
      (Real.isLittleO_pow_log_id_atTop (n := E)).bound hη, eventually_ge_atTop (Real.exp 1)]
      with t h₁ h₂ ht
  have hpos := (Real.exp_pos 1).trans_le ht
  have hlog : 1 ≤ Real.log t := by simpa using Real.log_le_log (Real.exp_pos 1) ht
  have hl : 0 ≤ Real.log t := by linarith
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hl, abs_of_nonneg (pow_nonneg hl E),
    abs_of_nonneg hpos.le] at h₁ h₂
  have hp : (1+Real.log t)^E ≤ (2:ℝ)^E * (Real.log t)^E := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  calc
    _ ≤ 72*(2*B*(δ/K*t) + C*(2^E*(δ/K*t))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
          (Nat.cast_nonneg C))) (by norm_num)
    _ ≤ K*(δ/K*t) := by
      have hle : 72*(2*B+C*2^E) ≤ K := by dsimp [K]; linarith
      convert mul_le_mul_of_nonneg_right hle (mul_nonneg hη.le hpos.le) using 1
      ring
    _ = δ*t := by field_simp

/-- Uniform over actual number fields and integral primitive generators, with
one fixed instance of the supplied inequality. In the range d ≤ p each
residual factor has degree at least (1-δ)p/(2B)+1 for large p when B > 0. -/
theorem eventually_linear_degree (A B : ℝ) (C E : ℕ) (hB : 0 ≤ B)
    (abc : AllFieldsAt A B C E) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ (K : Type) [Field K] [NumberField K] (b : PowerBasis ℚ K)
      (x : 𝓞 K), b.gen = (x:K) → IsUnit x → IsUnit (1-x) → x^2-x+1 ≠ 0 →
      (x:K)^p+(1-(x:K))^p = 1 → finrank ℚ K ≤ p →
      (1-δ)*p ≤ 2*B*((finrank ℚ K:ℝ)-1) := by
  have hl : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have small := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_small_error B C E hB _ (mul_pos hδ hl))
  filter_upwards [small] with p hp
  intro K _ _ b x hx u v hQ heq hdp
  have hd : (0:ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hd₁ : (1:ℝ) ≤ finrank ℚ K := by
    exact_mod_cast (Nat.succ_le_of_lt (finrank_pos : 0 < finrank ℚ K))
  have hlog := Real.log_le_log hd (show (finrank ℚ K:ℝ) ≤ p by exact_mod_cast hdp)
  have hdlog := Real.log_nonneg hd₁
  have bound := degree_bound A B C E p hB abc b x hx u v hQ heq
  have mono : 72*(2*B*Real.log (finrank ℚ K) + C*(1+Real.log (finrank ℚ K))^E) ≤
      72*(2*B*Real.log p+C*(1+Real.log p)^E) := by
    gcongr
  change 72*(2*B*Real.log p+C*(1+Real.log p)^E) ≤ δ*Real.log (3/2)*p at hp
  apply le_of_mul_le_mul_right (a := Real.log (3/2)) _ hl
  nlinarith only [bound.trans (mono.trans hp)]

/-- The supplied slope-two assertion gives every coefficient below a quarter.
The exponent threshold is uniform over the fields and the generators. -/
theorem quarter_degree (C : ℕ → ℕ) (E : ℕ) (abc : SlopeTwoWith C E)
    (c : ℝ) (hc : c < 1/4) :
    ∀ᶠ p : ℕ in atTop, ∀ (K : Type) [Field K] [NumberField K] (b : PowerBasis ℚ K)
      (x : 𝓞 K), b.gen = (x:K) → IsUnit x → IsUnit (1-x) → x^2-x+1 ≠ 0 →
      (x:K)^p+(1-(x:K))^p = 1 → finrank ℚ K ≤ p →
      c*p ≤ (finrank ℚ K:ℝ)-1 := by
  obtain ⟨t,ht⟩ := exists_nat_one_div_lt (show 0 < 1-4*c by linarith)
  let B : ℝ := 2+1/(t+1)
  let δ := (1-4*c)/2
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have coeff : (2*B)*c ≤ 1-δ := by
    have h := mul_le_mul (show 2*c ≤ (1/2:ℝ) by linarith) ht.le
      (by positivity : (0:ℝ) ≤ 1/(t+1)) (by norm_num)
    dsimp [B,δ]
    nlinarith only [h]
  filter_upwards [eventually_linear_degree B B (C t) E hB.le (abc t) δ hδ] with p hp
  intro K _ _ b x hx u v hQ heq hdp
  have h := hp K b x hx u v hQ heq hdp
  apply le_of_mul_le_mul_left (a := 2*B) _ (by positivity)
  nlinarith only [h, mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg (α := ℝ) p)]

/-- The divided binomial polynomial for exponent n+2, after removing the zero root. -/
private noncomputable def sectionPoly (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (n+1), monomial i (((n+2).choose (i+1) / (n+2) : ℕ) : ℤ)

private theorem section_coeff (n i : ℕ) (hi : i ≤ n) :
    (sectionPoly n).coeff i = ((n+2).choose (i+1) / (n+2) : ℕ) := by
  rw [sectionPoly, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [coeff_monomial, hji]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem section_monic (n : ℕ) : (sectionPoly n).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one n
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_monomial_le _).trans
      (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi)
  · simp only [section_coeff n n le_rfl, Nat.choose_succ_self_right,
      Nat.div_self (by omega : 0 < n+2), Nat.cast_one]

private theorem section_value {S : Type*} [CommRing S] (t : S) (n : ℕ)
    (hp : (n+2).Prime) :
    (1+t)^(n+2) = 1+t^(n+2) + ((n+2 : ℕ):S)*t*(sectionPoly n).eval₂ (Int.castRingHom S) t := by
  have h := add_pow t 1 (n+2)
  rw [Finset.sum_range_succ] at h
  rw [Finset.sum_range_succ'] at h
  simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_zero_right, pow_zero,
    Nat.cast_one] at h
  rw [add_comm 1 t, h, sectionPoly, eval₂_finsetSum, Finset.mul_sum]
  simp only [eval₂_monomial, map_natCast]
  have inside : ∀ i ∈ Finset.range (n+1), t^(i+1)*((n+2).choose (i+1):S) =
      (((n+2:ℕ):S)*t)*((((n+2).choose (i+1)/(n+2):ℕ):S)*t^i) := by
    intro i hi
    have div := hp.dvd_choose_self (k := i+1) (by omega) (by simpa using hi)
    have cancel : (((n+2).choose (i+1)/(n+2):ℕ):S)*((n+2:ℕ):S) = ((n+2).choose (i+1):S) :=
      by rw [← Nat.cast_mul, Nat.div_mul_cancel div]
    rw [← cancel, pow_succ]
    ring
  rw [Finset.sum_congr rfl inside]
  ring

private theorem section_root {S : Type*} [CommRing S] [IsDomain S] [CharZero S]
    (x : S) (n : ℕ) (hp : (n+2).Prime) (ho : Odd (n+2)) (hx : x ≠ 0)
    (heq : x^(n+2)+(1-x)^(n+2) = 1) :
    (sectionPoly n).eval₂ (Int.castRingHom S) (-x) = 0 := by
  have h := section_value (-x) n hp
  rw [ho.neg_pow, ← sub_eq_add_neg] at h
  have hprod : ((n+2 : ℕ):S)*(-x)*(sectionPoly n).eval₂ (Int.castRingHom S) (-x) = 0 := by
    linear_combination heq - h
  exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero
    (Nat.cast_ne_zero.mpr hp.ne_zero) (neg_ne_zero.mpr hx))

private theorem section_unit {S : Type*} [CommRing S] [IsDomain S] [CharZero S]
    (x : S) (n : ℕ) (hp : (n+2).Prime) (ho : Odd (n+2)) (hx : x ≠ 0)
    (heq : x^(n+2)+(1-x)^(n+2) = 1) : IsUnit x := by
  let f := (sectionPoly n).map (Int.castRingHom S)
  have root : f.eval (-x) = 0 := by
    rw [show f = _ from rfl, eval_map]
    exact section_root x n hp ho hx heq
  have c₀ : f.eval 0 = 1 := by
    simp only [f, ← coeff_zero_eq_eval_zero, coeff_map, section_coeff n 0 (Nat.zero_le n),
      Nat.zero_add, Nat.choose_one_right, Nat.div_self (by omega : 0 < n+2),
      Nat.cast_one, map_one]
  apply isUnit_of_dvd_unit _ (isUnit_one : IsUnit (1:S))
  simpa only [zero_sub, neg_neg, c₀, root, sub_zero] using sub_dvd_eval_sub 0 (-x) f

/-- Every nonzero integral coordinate of an odd-prime Fermat point on the
distinguished line is a unit. -/
theorem unit_of_line {S : Type*} [CommRing S] [IsDomain S] [CharZero S]
    {p : ℕ} (hp : p.Prime) (hp₃ : 3 ≤ p) (x : S) (hx : x ≠ 0)
    (heq : x^p+(1-x)^p = 1) : IsUnit x := by
  obtain ⟨n,rfl⟩ : ∃ n, p = n+2 := ⟨p-2,by omega⟩
  exact section_unit x n hp (hp.odd_of_ne_two (by omega)) hx heq

/-- The quarter bound on the actual Fermat line: the affine equation now
supplies integrality and both units, and no degree cutoff is assumed. -/
theorem fermat_line_quarter (C : ℕ → ℕ) (E : ℕ) (abc : SlopeTwoWith C E)
    (c : ℝ) (hc : c < 1/4) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (K : Type) [Field K] [NumberField K] (b : PowerBasis ℚ K),
      b.gen ≠ 0 → 1-b.gen ≠ 0 → b.gen^2-b.gen+1 ≠ 0 → b.gen^p+(1-b.gen)^p = 1 →
      c*p ≤ (finrank ℚ K:ℝ)-1 := by
  filter_upwards [quarter_degree C E abc c hc, eventually_ge_atTop 3] with p bound hp₃
  intro hp K _ _ b hx hy hQ heq
  by_cases dim : finrank ℚ K ≤ p
  · obtain ⟨n,rfl⟩ : ∃ n, p = n+2 := ⟨p-2, by omega⟩
    have ho := hp.odd_of_ne_two (by omega)
    have hI : IsIntegral ℤ (-b.gen) := ⟨sectionPoly n, section_monic n, section_root b.gen n hp ho hx heq⟩
    let x : 𝓞 K := ⟨b.gen, by change IsIntegral ℤ b.gen; simpa using hI.neg⟩
    have lift_x : algebraMap (𝓞 K) K x = b.gen := rfl
    have hx' : x ≠ 0 := fun h ↦ hx (congrArg (algebraMap (𝓞 K) K) h)
    have hy' : 1-x ≠ 0 := fun h ↦ hy (by
      simpa only [map_sub, map_one, map_zero, lift_x] using congrArg (algebraMap (𝓞 K) K) h)
    have hQ' : x^2-x+1 ≠ 0 := fun h ↦ hQ (by
      simpa only [map_add, map_sub, map_pow, map_one, map_zero, lift_x] using congrArg (algebraMap (𝓞 K) K) h)
    have eq' : x^(n+2)+(1-x)^(n+2) = 1 := by
      apply RingOfIntegers.coe_injective
      simpa only [map_add, map_pow, map_sub, map_one, lift_x] using heq
    apply bound K b x rfl (section_unit x n hp ho hx' eq') _ hQ' heq dim
    apply section_unit (1-x) n hp ho hy'
    simpa only [sub_sub_cancel] using (add_comm ..).trans eq'
  · have hd : (p:ℝ)+1 ≤ finrank ℚ K := by exact_mod_cast (show p+1 ≤ finrank ℚ K by omega)
    nlinarith only [hd, mul_le_mul_of_nonneg_right (show c ≤ 1 by linarith) (Nat.cast_nonneg (α := ℝ) p)]

/-- Low-degree points over arbitrary number fields on the distinguished line.
The only conjectural argument is the supplied uniform slope-two proposition. -/
theorem number_field_line_quarter (C : ℕ → ℕ) (E : ℕ) (abc : SlopeTwoWith C E)
    (c : ℝ) (hc : c < 1/4) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (K : Type) [Field K] [NumberField K] (x : K),
      x ≠ 0 → 1-x ≠ 0 → x^2-x+1 ≠ 0 → x^p+(1-x)^p = 1 →
      c*p ≤ (finrank ℚ K:ℝ)-1 := by
  filter_upwards [fermat_line_quarter C E abc c hc] with p bound
  intro hp K _ _ x hx hy hQ heq
  let L := IntermediateField.adjoin ℚ ({x} : Set K)
  let b : PowerBasis ℚ L := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral x)
  have gen : L.val b.gen = x := rfl
  have b₀ : b.gen ≠ 0 := fun h ↦ hx (by simpa only [gen, map_zero] using congrArg L.val h)
  have b₁ : 1-b.gen ≠ 0 := fun h ↦ hy (by simpa only [map_sub, map_one, gen, map_zero] using congrArg L.val h)
  have bQ : b.gen^2-b.gen+1 ≠ 0 := fun h ↦ hQ (by
    simpa only [map_add, map_pow, map_sub, map_one, gen, map_zero] using congrArg L.val h)
  have beq : b.gen^p+(1-b.gen)^p = 1 := by
    apply Subtype.ext
    change L.val (b.gen^p+(1-b.gen)^p) = L.val 1
    simpa only [map_add, map_pow, map_sub, map_one, gen] using heq
  apply (bound hp L b b₀ b₁ bQ beq).trans
  gcongr
  exact LinearMap.finrank_le_finrank_of_injective (f := L.val.toLinearMap) Subtype.val_injective

/-- Specialization to the proposition from the supplied statement file. -/
theorem line_quarter_of_relative_abc (abc : AbcInequalityRelative.Statement)
    (c : ℝ) (hc : c < 1/4) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (K : Type) [Field K] [NumberField K] (x : K),
      x ≠ 0 → 1-x ≠ 0 → x^2-x+1 ≠ 0 → x^p+(1-x)^p = 1 →
      c*p ≤ (finrank ℚ K:ℝ)-1 :=
  number_field_line_quarter _ _ abc.2.1 c hc

#print axioms line_quarter_of_relative_abc
#print axioms number_field_line_quarter
#print axioms fermat_line_quarter
#print axioms quarter_degree
#print axioms degree_bound
#print axioms eventually_linear_degree
end FermatLineUnitDegree
