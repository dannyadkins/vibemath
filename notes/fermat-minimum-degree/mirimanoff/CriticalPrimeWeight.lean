import UniformFermat.Input
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic

namespace FermatCriticalPrimeWeight

open NumberField IsDedekindDomain Module Height AbcInequalityRelative.AbcStatement
open AbcInequalityRelative.Arithmetic.ConstantSlope

variable {K : Type} [Field K] [NumberField K]

abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

omit [NumberField K] in
private theorem span_ne_zero {x : 𝓞 K} (hx : x ≠ 0) :
    Ideal.span ({x} : Set (𝓞 K)) ≠ 0 := by simpa using hx

noncomputable def primes (x : 𝓞 K) (hx : x ≠ 0) : Finset (Place K) :=
  (Ideal.finite_factors (span_ne_zero hx)).toFinset

@[simp] theorem mem_primes {x : 𝓞 K} (hx : x ≠ 0) (v : Place K) :
    v ∈ primes x hx ↔ x ∈ v.asIdeal := by
  simp [primes, Ideal.dvd_span_singleton]

noncomputable def weight (v : Place K) : ℝ := Real.log (Ideal.absNorm v.asIdeal)

private theorem weight_nonneg (v : Place K) : 0 ≤ weight v := by
  apply Real.log_nonneg
  exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot))

noncomputable def mass (s : Finset (Place K)) : ℝ := ∑ v ∈ s, weight v

noncomputable def order (x : 𝓞 K) (v : Place K) : ℕ := by
  classical
  exact (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors

theorem order_eq_multiplicity {x : 𝓞 K} (hx : x ≠ 0) (v : Place K) :
    order x v = multiplicity v.asIdeal (Ideal.span {x}) := by
  have h := (v.intValuation_if_neg hx).symm.trans (v.intValuation_eq_exp_neg_multiplicity hx)
  simpa only [order, WithZero.exp_inj, neg_inj, Int.natCast_inj] using h

theorem mem_pow_iff_le_order {x : 𝓞 K} (hx : x ≠ 0) (v : Place K) (r : ℕ) :
    x ∈ v.asIdeal^r ↔ r ≤ order x v := by
  classical
  rw [← Ideal.dvd_span_singleton, ← Associates.mk_le_mk_iff_dvd, Associates.mk_pow]
  exact Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr (span_ne_zero hx))
    v.associates_irreducible

private theorem order_ne_zero {x : 𝓞 K} (hx : x ≠ 0) (v : Place K) :
    order x v ≠ 0 ↔ v ∈ primes x hx := by
  classical
  rw [mem_primes, ← Ideal.dvd_span_singleton]
  exact Associates.count_ne_zero_iff_dvd (span_ne_zero hx) v.irreducible

noncomputable def logNorm (x : 𝓞 K) : ℝ := Real.log (Ideal.absNorm (Ideal.span {x}))

theorem sum_order_weight {x : 𝓞 K} (hx : x ≠ 0) :
    ∑ v ∈ primes x hx, (order x v : ℝ) * weight v = logNorm x := by
  classical
  have h := Ideal.finprod_heightOneSpectrum_factorization (span_ne_zero hx)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := primes x hx) (by
    intro v hv
    by_contra hn
    have hz := not_not.mp (mt (order_ne_zero hx v).mp hn)
    exact hv (by change v.asIdeal ^ order x v = 1; rw [hz, pow_zero]))] at h
  have hn := congrArg (fun J : Ideal (𝓞 K) => (Ideal.absNorm J : ℝ)) h
  simp only [map_prod, Nat.cast_prod, HeightOneSpectrum.maxPowDividing, map_pow,
    Nat.cast_pow] at hn
  change ∏ v ∈ primes x hx, (Ideal.absNorm v.asIdeal : ℝ) ^ order x v = _ at hn
  unfold logNorm
  rw [← hn, Real.log_prod (fun v _ => pow_ne_zero _ (by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot))]
  simp [Real.log_pow, weight]

private theorem mass_le_norm {x : 𝓞 K} (hx : x ≠ 0) :
    mass (primes x hx) ≤ logNorm x := by
  rw [← sum_order_weight hx]
  apply Finset.sum_le_sum
  intro v hv
  exact le_mul_of_one_le_left (weight_nonneg v)
    (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero ((order_ne_zero hx v).mpr hv)))

private theorem logNorm_le_height {x : 𝓞 K} (hx : x ≠ 0) :
    logNorm x ≤ logHeight₁ (x : K) := by
  have harch : (Ideal.absNorm (Ideal.span {x}) : ℝ) =
      ∏ v : InfinitePlace K, v (x:K) ^ v.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
    simp
  rw [logNorm, logHeight₁_eq_log_mulHeight₁, harch]
  apply Real.log_le_log (Finset.prod_pos (fun v _ => pow_pos (v.pos_iff.mpr (by exact_mod_cast hx)) _))
  rw [NumberField.mulHeight₁_eq]
  apply le_trans (Finset.prod_le_prod₀ (fun (v : InfinitePlace K) _ => pow_nonneg (AbsoluteValue.nonneg v.val _) _) (fun v _ =>
    pow_le_pow_left₀ (AbsoluteValue.nonneg v.val _) (le_max_left ..) _))
  apply le_mul_of_one_le_right (Finset.prod_nonneg fun v _ => by positivity)
  exact one_le_finprod fun _ => le_max_right ..

/-- Primes outside S at which the principal ideal of x has exponent one. -/
noncomputable def simplePrimes (x : 𝓞 K) (hx : x ≠ 0) (S : Finset (Place K)) :
    Finset (Place K) := by
  classical
  exact (primes x hx).filter fun v => v ∉ S ∧ order x v = 1

theorem double_mass_le {x : 𝓞 K} (hx : x ≠ 0) (S : Finset (Place K)) :
    2 * mass (primes x hx) ≤ logNorm x + mass (simplePrimes x hx S) + mass S := by
  classical
  let T := primes x hx
  have point (v : Place K) (hv : v ∈ T) : 2 * weight v ≤
      order x v * weight v + (if v ∉ S ∧ order x v = 1 then weight v else 0) +
        (if v ∈ S then weight v else 0) := by
    have hp := Nat.pos_of_ne_zero ((order_ne_zero hx v).mpr hv)
    have hn := weight_nonneg v
    by_cases h : order x v = 1
    · by_cases hs : v ∈ S <;> simp [h, hs] <;> linarith
    · have htwo : (2:ℝ) ≤ order x v := by exact_mod_cast (show 2 ≤ order x v by omega)
      have hle := mul_le_mul_of_nonneg_right htwo hn
      by_cases hs : v ∈ S <;> simp [h, hs] <;> linarith
  have total := Finset.sum_le_sum point
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter] at total
  have subset : T.filter (· ∈ S) ⊆ S := fun v hv => (Finset.mem_filter.mp hv).2
  have upper := Finset.sum_le_sum_of_subset_of_nonneg subset (fun v _ _ => weight_nonneg v)
  rw [← sum_order_weight hx]
  exact total.trans (add_le_add_right upper _)

open scoped Classical in
private theorem mass_union_le (s t : Finset (Place K)) :
    mass (s ∪ t) ≤ mass s + mass t := by
  classical
  unfold mass
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := weight)
  linarith only [h, Finset.sum_nonneg (s := s ∩ t) (fun i _ => weight_nonneg i)]

theorem power_radical_le (z : 𝓞 K) (n : ℕ) (hz : z ≠ 0) (hy : z^n-1 ≠ 0) :
    logarithmicRadical ((z:K)^n) * finrank ℚ K ≤
      mass (primes z hz) + mass (primes (z^n-1) hy) := by
  classical
  let s := primes z hz ∪ primes (z^n-1) hy
  have hy' : (z:K)^n-1 = ((z^n-1 : 𝓞 K) : K) := by norm_cast
  have cond (v : Place K) (hv : v ∉ s) :
      ¬(v.valuation K ((z:K)^n) ≠ 1 ∨ v.valuation K ((z:K)^n-1) ≠ 1) := by
    have h := not_or.mp (fun h => hv (Finset.mem_union.mpr h))
    have a := HeightOneSpectrum.intValuation_eq_one_iff.mpr (mt (mem_primes hz v).mpr h.1)
    have b := HeightOneSpectrum.intValuation_eq_one_iff.mpr (mt (mem_primes hy v).mpr h.2)
    rw [hy', map_pow, v.valuation_of_algebraMap, v.valuation_of_algebraMap, a, b, one_pow]
    simp
  let f (v : Place K) := ∑ᶠ (_ : v.valuation K ((z:K)^n) ≠ 1 ∨
      v.valuation K ((z:K)^n-1) ≠ 1), weight v
  have hd : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K).ne'
  change (∑ᶠ v, f v) / _ * _ ≤ _
  rw [div_mul_cancel₀ _ hd, finsum_eq_sum_of_support_subset _ (s := s) (by
    intro v hv
    by_contra hn
    exact hv (by simp only [f, cond v hn, finsum_false]))]
  apply le_trans _ (mass_union_le _ _)
  apply Finset.sum_le_sum
  intro v _
  by_cases h : v.valuation K ((z:K)^n) ≠ 1 ∨ v.valuation K ((z:K)^n-1) ≠ 1
  · simp only [f, h, finsum_true, le_refl]
  · simpa only [f, h, finsum_false] using weight_nonneg v

/-- The normalized weight of the retained exponent-one prime ideal divisors. -/
noncomputable def simpleWeight (x : 𝓞 K) (hx : x ≠ 0) (S : Finset (Place K)) : ℝ :=
  mass (simplePrimes x hx S) / finrank ℚ K

/-- A finite squarefree-part bound for powers in the ring of integers of a number field.
The only height assumption is one instance of the supplied all-fields inequality.
The norm of the base z, unlike its power, is charged only once before doubling. -/
theorem power_simple_weight (A B : ℝ) (C E n : ℕ) (hA : 0 ≤ A) (abc : AllFieldsAt A B C E)
    (z : 𝓞 K) (hz : z ≠ 0) (hy : z^n-1 ≠ 0) (S : Finset (Place K)) :
    (2-A) * (n * absoluteLogHeight (z:K)) ≤
      A * (simpleWeight (z^n-1) hy S + mass S / finrank ℚ K +
        2 * logNorm z / finrank ℚ K + Real.log 2) +
      2 * (B * (Real.log |(discr K:ℝ)| / finrank ℚ K) + C * (1+Real.log (finrank ℚ K))^E) := by
  let d : ℝ := finrank ℚ K
  have hd : 0 < d := by dsimp only [d]; exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have z₀ : (z:K) ≠ 0 := by exact_mod_cast hz
  have z₁ : (z:K)^n ≠ 1 := fun h => hy (sub_eq_zero.mpr (by exact_mod_cast h))
  have height_pow : absoluteLogHeight ((z:K)^n) = n * absoluteLogHeight (z:K) := by
    simp only [absoluteLogHeight, logHeight₁_pow, mul_div_assoc]
  have inp := abc K ((z:K)^n) (pow_ne_zero _ z₀) z₁
  rw [height_pow] at inp
  have norm_diff : logNorm (z^n-1) ≤ d * (Real.log 2 + n * absoluteLogHeight (z:K)) := by
    have hn := logNorm_le_height hy
    have hs := logHeight₁_sub_le ((z:K)^n) 1
    simp only [logHeight₁_one, add_zero, NumberField.totalWeight_eq_finrank, logHeight₁_pow] at hs
    have heq : ((z^n-1 : 𝓞 K) : K) = (z:K)^n-1 := by norm_cast
    rw [heq] at hn
    apply (hn.trans hs).trans
    change d * Real.log 2 + n * logHeight₁ (z:K) ≤ d*(Real.log 2 + n*(logHeight₁ (z:K)/d))
    field_simp
    linarith
  have hr := power_radical_le z n hz hy
  have hm := double_mass_le hy S
  have hz' := mass_le_norm hz
  have raw : 2 * logarithmicRadical ((z:K)^n) * d ≤
      mass (simplePrimes (z^n-1) hy S) + mass S + 2 * logNorm z +
        d * (Real.log 2 + n * absoluteLogHeight (z:K)) := by
    dsimp only [d] at *
    linarith
  have normalized : 2 * logarithmicRadical ((z:K)^n) ≤
      simpleWeight (z^n-1) hy S + mass S / d + 2 * logNorm z / d +
      Real.log 2 + n * absoluteLogHeight (z:K) := by
    apply (le_div_iff₀ hd).mpr raw |>.trans
    unfold simpleWeight
    change (_ + _ + _ + d * _) / d ≤ _ / d + _ / d + _ / d + _ + _
    rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hd.ne']
    linarith
  have scaled := mul_le_mul_of_nonneg_left normalized hA
  dsimp only [d] at scaled
  linarith only [scaled, inp]

private theorem cyclotomic_root_discr (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K] :
    Real.log |(discr K : ℝ)| / finrank ℚ K ≤ Real.log n := by
  have hd : (0:ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have nh : (discr K).natAbs ≤ n ^ finrank ℚ K := by
    rw [IsCyclotomicExtension.Rat.natAbs_discr n K, IsCyclotomicExtension.Rat.finrank n K]
    exact Nat.div_le_self _ _
  have pos : (0:ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hreal : |(discr K : ℝ)| ≤ (n:ℝ) ^ finrank ℚ K := by
    simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow] using
      (Nat.cast_le (α := ℝ)).mpr nh
  have h := Real.log_le_log pos hreal
  rw [Real.log_pow] at h
  exact (div_le_iff₀ hd).mpr (by linarith)

private theorem mass_integer (M : ℕ) (hM : M ≠ 0) :
    mass (primes (M : 𝓞 K) (by exact_mod_cast hM)) / finrank ℚ K ≤ Real.log M := by
  have hd : (0:ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  apply (div_le_iff₀ hd).mpr
  apply (mass_le_norm (K := K) (x := (M:𝓞 K)) (by exact_mod_cast hM)).trans
  rw [logNorm, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow, Real.log_pow, mul_comm]

/-- A zero critical difference is omitted. At zeta=-1 the difference is a unit. -/
noncomputable def criticalWeight (n M : ℕ) (hM : M ≠ 0) (ζ : 𝓞 K) : ℝ := by
  classical
  let y := (1+ζ)^n-1
  exact if hy : y = 0 then 0 else simpleWeight y hy (primes (M:𝓞 K) (by exact_mod_cast hM))

private theorem criticalWeight_nonneg (n M : ℕ) (hM : M ≠ 0) (ζ : 𝓞 K) :
    0 ≤ criticalWeight n M hM ζ := by
  dsimp only [criticalWeight]
  split
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun v _ => weight_nonneg v) (Nat.cast_nonneg _)

/-- The pointwise estimate for the actual cyclotomic critical values. All errors are explicit
and no height, discriminant, or prime-counting estimates are assumed separately. -/
theorem cyclotomic_weight (n M : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    (hM : M ≠ 0) (ζ : 𝓞 K) (hζ : ζ^n = 1)
    (A B : ℝ) (C E : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) (abc : AllFieldsAt A B C E) :
    (2-A) * (n * absoluteLogHeight (1+(ζ:K))) ≤
      A * (criticalWeight n M hM ζ + Real.log M + 3 * Real.log 2) +
      2 * (B * Real.log n + C * (1+Real.log n)^E) := by
  let z : 𝓞 K := 1+ζ
  let S := primes (M : 𝓞 K) (by exact_mod_cast hM)
  have hd : (0:ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hcast : (z:K) = 1+(ζ:K) := by simp [z]
  have hp (x : K) (h : x^n=1) : logHeight₁ x = 0 := by
    have hpow := logHeight₁_pow x n
    rw [h, logHeight₁_one] at hpow
    exact (mul_eq_zero.mp hpow.symm).resolve_left hn.ne'
  have logn := Real.log_nonneg (by exact_mod_cast NeZero.one_le (n := n) : (1:ℝ) ≤ n)
  have rhs : 0 ≤ A * (criticalWeight n M hM ζ + Real.log M + 3 * Real.log 2) +
      2 * (B * Real.log n + C * (1+Real.log n)^E) := by
    have := criticalWeight_nonneg n M hM ζ
    have := Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hM) : (1:ℝ) ≤ M)
    positivity
  rw [← hcast]
  by_cases hz : z = 0
  · simpa [hz, absoluteLogHeight] using rhs
  by_cases hy : z^n-1 = 0
  · have hh := hp (z:K) (by exact_mod_cast sub_eq_zero.mp hy)
    simpa only [absoluteLogHeight, hh, zero_div, mul_zero] using rhs
  have hc : criticalWeight n M hM ζ = simpleWeight (z^n-1) hy S := dite_eq_right hy
  have base : logNorm z ≤ finrank ℚ K * Real.log 2 := by
    have hi := logHeight₁_add_le (1:K) (ζ:K)
    rw [NumberField.totalWeight_eq_finrank, logHeight₁_one, hp (ζ:K) (by exact_mod_cast hζ),
      add_zero, add_zero] at hi
    apply (logNorm_le_height hz).trans
    rwa [hcast]
  have base' : 2 * logNorm z / finrank ℚ K ≤ 2 * Real.log 2 :=
    (div_le_iff₀ hd).mpr (by linarith)
  have h := power_simple_weight A B C E n hA abc z hz hy S
  rw [← hc] at h
  apply h.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hA
    have hm := mass_integer (K := K) M hM
    dsimp only [S]
    linarith
  · have dim : (finrank ℚ K : ℝ) ≤ n := by
      rw [IsCyclotomicExtension.Rat.finrank n K]
      exact_mod_cast Nat.totient_le n
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hd₁ : (1:ℝ) ≤ finrank ℚ K := by
      exact_mod_cast Nat.succ_le_of_lt (finrank_pos : 0 < finrank ℚ K)
    have lb : 0 ≤ 1+Real.log (finrank ℚ K) := by linarith only [Real.log_nonneg hd₁]
    have ub : 1+Real.log (finrank ℚ K) ≤ 1+Real.log n := by linarith only [Real.log_le_log hd dim]
    exact add_le_add (mul_le_mul_of_nonneg_left (cyclotomic_root_discr (K := K) n) hB)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lb ub E) (Nat.cast_nonneg _))

open Polynomial
open scoped Classical

private theorem integral_arch_sum (x : 𝓞 K) :
    logHeight₁ (x:K) = ∑ v : InfinitePlace K, v.mult * Real.posLog (v x) := by
  have hfinite (u : FinitePlace K) : Real.posLog (u x) = 0 := by
    obtain ⟨v, rfl⟩ := FinitePlace.equivHeightOneSpectrum.symm.surjective u
    apply (Real.posLog_eq_zero_iff _).2
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, abs_of_nonneg (norm_nonneg _)]
    exact FinitePlace.norm_le_one K v x
  rw [NumberField.logHeight₁_eq]
  simp only [hfinite, finsum_zero, add_zero]

set_option maxHeartbeats 700000 in
/-- The sum of the absolute heights at every critical parameter has a single complex
circle sum, independent of the field degree and of the choice of complex embedding. -/
theorem height_sum (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K] :
    ∑ ζ ∈ nthRootsFinset n (1:𝓞 K), absoluteLogHeight (1+(ζ:K)) =
      ∑ ξ ∈ nthRootsFinset n (1:ℂ), Real.posLog ‖1+ξ‖ := by
  let U := nthRootsFinset n (1:𝓞 K)
  let V := nthRootsFinset n (1:ℂ)
  let g (x : ℂ) := Real.posLog ‖1+x‖
  have hp := (IsCyclotomicExtension.zeta_spec n ℚ K).toInteger_isPrimitiveRoot
  have eval (v : InfinitePlace K) :
      ∑ ζ ∈ U, Real.posLog (v (1+(ζ:K))) = ∑ ξ ∈ V, g ξ := by
    let σ := v.embedding.comp (algebraMap (𝓞 K) K)
    have inj : Function.Injective σ := v.embedding.injective.comp RingOfIntegers.coe_injective
    have maps : Set.MapsTo σ (U : Set (𝓞 K)) (V : Set ℂ) := fun _ hx => map_mem_nthRootsFinset_one hx σ
    have hc : V.card = U.card := (hp.map_of_injective inj).card_nthRootsFinset.trans hp.card_nthRootsFinset.symm
    apply Finset.sum_nbij σ (fun _ hx => maps hx) (fun _ _ _ _ h => inj h)
    · intro ξ hξ
      obtain ⟨x, hx, he⟩ := Set.surj_on_of_inj_on_of_ncard_le
        (s := (U : Set (𝓞 K))) (t := (V : Set ℂ)) (fun x _ => σ x)
        (fun _ hx => maps hx) (fun _ _ _ _ h => inj h) (by simpa using hc.le) V.finite_toSet ξ hξ
      exact ⟨x, hx, he.symm⟩
    · intro ζ _
      rw [← v.norm_embedding_eq, map_add, map_one]
      rfl
  have hd : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K).ne'
  have ha (ζ : 𝓞 K) : logHeight₁ (1+(ζ:K)) =
      ∑ v : InfinitePlace K, v.mult * Real.posLog (v (1+(ζ:K))) := by
    have he : ((1+ζ : 𝓞 K) : K) = 1+(ζ:K) := by norm_cast
    rw [← he]
    exact integral_arch_sum (1+ζ)
  change ∑ ζ ∈ U, absoluteLogHeight (1+(ζ:K)) = ∑ ξ ∈ V, g ξ
  simp only [absoluteLogHeight, ← Finset.sum_div, ha]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, eval]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_div_cancel_left₀ _ hd]

/-- Total first-order prime weight in the cyclotomic field, including all its embeddings
of the critical parameters with the normalization used by the supplied height bound. -/
noncomputable def totalWeightAt (K : Type) [Field K] [NumberField K]
    (n M : ℕ) (hM : M ≠ 0) : ℝ :=
  ∑ ζ ∈ nthRootsFinset n (1:𝓞 K), criticalWeight n M hM ζ


/-- Retained primes for a given critical parameter. The set is empty at a zero
critical difference. -/
noncomputable def criticalPlaces (n M : ℕ) (hM : M ≠ 0) (ζ : 𝓞 K) : Finset (Place K) := by
  classical
  let y := (1+ζ)^n-1
  exact if hy : y = 0 then ∅ else simplePrimes y hy (primes (M:𝓞 K) (by exact_mod_cast hM))

private theorem criticalWeight_eq (n M : ℕ) (hM : M ≠ 0) (ζ : 𝓞 K) :
    criticalWeight n M hM ζ = mass (criticalPlaces n M hM ζ) / finrank ℚ K := by
  classical
  dsimp only [criticalWeight, criticalPlaces]
  split <;> simp [simpleWeight, mass]

/-- Sum a prime-by-prime bound against the normalized logarithmic ideal norms. -/
theorem totalWeightAt_le_logNorm_of_local_count (n M : ℕ) (hM : M ≠ 0) (D : 𝓞 K) (hD : D ≠ 0)
    (counts : ∀ v : Place K, ((nthRootsFinset n (1:𝓞 K)).filter
      (fun ζ => v ∈ criticalPlaces n M hM ζ)).card ≤ order D v) :
    totalWeightAt K n M hM ≤ logNorm D / finrank ℚ K := by
  classical
  let U := nthRootsFinset n (1:𝓞 K)
  let S := criticalPlaces (K := K) n M hM
  let T := primes D hD
  have incl (ζ : 𝓞 K) (hζ : ζ ∈ U) : S ζ ⊆ T := by
    intro v hv
    apply (order_ne_zero hD v).mp
    exact Nat.ne_of_gt ((Finset.card_pos.mpr
      ⟨ζ, Finset.mem_filter.mpr ⟨hζ,hv⟩⟩).trans_le (counts v))
  have extend (ζ : 𝓞 K) (hζ : ζ ∈ U) :
      mass (S ζ) = ∑ v ∈ T, if v ∈ S ζ then weight v else 0 := by
    rw [← Finset.sum_filter]
    change ∑ v ∈ S ζ, weight v = _
    congr 1
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨incl ζ hζ h, h⟩, And.right⟩
  have h : ∑ ζ ∈ U, mass (S ζ) ≤ logNorm D := by
    rw [Finset.sum_congr rfl extend, Finset.sum_comm, ← sum_order_weight hD]
    apply Finset.sum_le_sum
    intro v _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast counts v) (weight_nonneg v)
  simp only [totalWeightAt, criticalWeight_eq, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

/-- For a rational integer the degree normalization cancels exactly. -/
theorem totalWeightAt_le_log_of_local_count (n M D : ℕ) (hM : M ≠ 0) (hD : D ≠ 0)
    (counts : ∀ v : Place K, ((nthRootsFinset n (1:𝓞 K)).filter
      (fun ζ => v ∈ criticalPlaces n M hM ζ)).card ≤ order (D:𝓞 K) v) :
    totalWeightAt K n M hM ≤ Real.log D := by
  have h := totalWeightAt_le_logNorm_of_local_count n M hM (D:𝓞 K) (by exact_mod_cast hD) counts
  rwa [logNorm, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow, Real.log_pow,
    mul_div_cancel_left₀ _ (by exact_mod_cast (finrank_pos : 0 < finrank ℚ K).ne')] at h

noncomputable def circleSum (n : ℕ) : ℝ :=
  ∑ ξ ∈ nthRootsFinset n (1:ℂ), Real.posLog ‖1+ξ‖

theorem total_critical_weight (n M : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    (hM : M ≠ 0) (A B : ℝ) (C E : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) (abc : AllFieldsAt A B C E) :
    (2-A) * (n * circleSum n) ≤ A * totalWeightAt K n M hM +
      n * (A * (Real.log M + 3 * Real.log 2) + 2 * (B * Real.log n + C * (1+Real.log n)^E)) := by
  have bound (ζ : 𝓞 K) (h : ζ ∈ nthRootsFinset n (1:𝓞 K)) :=
    cyclotomic_weight n M hM ζ ((mem_nthRootsFinset (NeZero.pos n) 1).mp h) A B C E hA hB abc
  let err := A * (Real.log M + 3 * Real.log 2) + 2 * (B * Real.log n + C * (1+Real.log n)^E)
  have h := Finset.sum_le_sum (fun ζ hz => (bound ζ hz).trans_eq
    (show _ = A * criticalWeight n M hM ζ + err by dsimp only [err]; ring))
  rw [← Finset.mul_sum, ← Finset.mul_sum, height_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, (IsCyclotomicExtension.zeta_spec n ℚ K).toInteger_isPrimitiveRoot.card_nthRootsFinset,
    nsmul_eq_mul] at h
  exact h

private theorem norm_square_le_posLog (x : ℝ) (hx : 0 ≤ x) (h₂ : x ≤ 2) :
    x^2-1 ≤ 6*Real.posLog x := by
  have hp : 0 ≤ Real.posLog x := Real.posLog_nonneg
  by_cases h : 1 ≤ x
  · have hpos : 0 < x := by linarith
    have hlog := Real.one_sub_inv_le_log_of_pos hpos
    have h1 := mul_le_mul_of_nonneg_left hlog hx
    have h2 := mul_le_mul_of_nonneg_right h₂ (Real.log_nonneg h)
    have hi := mul_inv_cancel₀ hpos.ne'
    have h3 : Real.log x ≤ Real.posLog x := le_max_right ..
    nlinarith only [h1, h2, hi, h3, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₂)]
  · nlinarith only [hp, mul_self_le_mul_self hx (le_of_not_ge h)]

/-- An algebraic lower bound for the circle sum. It is uniform without any quadrature. -/
theorem circleSum_lower {n : ℕ} (hn : 1 < n) : (n:ℝ) ≤ 6 * circleSum n := by
  have hn₀ : 0 < n := by omega
  let : NeZero n := ⟨hn₀.ne'⟩
  let V := nthRootsFinset n (1:ℂ)
  have root := Complex.isPrimitiveRoot_exp n hn₀.ne'
  have hc : V.card = n := root.card_nthRootsFinset
  have hsum : ∑ x ∈ V, x = 0 := by
    rw [← root.geom_sum_eq_zero hn]
    symm
    apply Finset.sum_nbij (fun k => Complex.exp (2*Real.pi*Complex.I/n)^k)
    · intro k _
      apply (mem_nthRootsFinset hn₀ _).mpr
      rw [← pow_mul, Nat.mul_comm, pow_mul, root.pow_eq_one, one_pow]
    · intro i hi j hj he
      exact root.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
    · intro x hx
      obtain ⟨k, hk, hxk⟩ := root.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hn₀ _).mp hx)
      exact ⟨k, Finset.mem_range.mpr hk, hxk⟩
    · intros; rfl
  have hre : ∑ x ∈ V, x.re = 0 := by
    simpa using congrArg Complex.re hsum
  have bound (x : ℂ) (hx : x ∈ V) : 1 + 2*x.re ≤ 6*Real.posLog ‖1+x‖ := by
    have hu := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn₀ _).mp hx) hn₀.ne'
    have h2 : ‖1+x‖ ≤ 2 := by simpa [hu, one_add_one_eq_two] using norm_add_le (1:ℂ) x
    have eq : ‖1+x‖^2 = 1 + 2*x.re + ‖x‖^2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
        Complex.add_im, Complex.one_im, zero_add]
      ring
    have := norm_square_le_posLog _ (norm_nonneg _) h2
    rw [eq, hu] at this
    linarith
  have sum := Finset.sum_le_sum bound
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hre, Finset.sum_const, hc,
    ← Finset.mul_sum] at sum
  simpa [V, circleSum] using sum


open Filter

private theorem polylog_small (L : ℝ) (hL : 0 ≤ L) (E : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, L*(1+Real.log (n:ℝ))^E ≤ δ*n := by
  let D : ℝ := L*2^E+1
  have hD : 0 < D := by dsimp [D]; positivity
  apply (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (p := fun t : ℝ => L*(1+Real.log t)^E ≤ δ*t)
  filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := E)).bound (div_pos hδ hD),
    eventually_ge_atTop (Real.exp 1)] with t ht he
  have hpos := (Real.exp_pos 1).trans_le he
  have hl : 1 ≤ Real.log t := by simpa using Real.log_le_log (Real.exp_pos 1) he
  have hl₀ : 0 ≤ Real.log t := by linarith
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (pow_nonneg hl₀ E),
    abs_of_nonneg hpos.le] at ht
  have hh : (1+Real.log t)^E ≤ 2^E*(Real.log t)^E := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  calc
    _ ≤ L*(2^E*(δ/D*t)) := mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left ht (by positivity))) hL
    _ ≤ D*(δ/D*t) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (by positivity)
    _ = δ*t := by field_simp

private theorem excluded_log {n : ℕ} (hn : 1 < n) :
    Real.log (6*n*(n+1):ℕ) ≤ 12+2*Real.log n := by
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn₀ : (0:ℝ) < n := by linarith
  push_cast
  calc
    _ ≤ Real.log (12*(n:ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith)
    _ = Real.log 12+2*Real.log n := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]

/-- Uniform absorption of a fixed polylogarithmic error in the exponent. -/
theorem eventually_polylog_le (L : ℝ) (hL : 0 ≤ L) (E : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, L*(1+Real.log (n:ℝ))^E ≤ δ*n :=
  polylog_small L hL E δ hδ

/-- The good-prime weight covers any fixed fraction below (2-A)/A of the
circle height, uniformly in the cyclotomic realization and excluding 6n(n+1). -/
theorem coverage_at_slope (A B : ℝ) (C E : ℕ) (hA : 0 < A) (hB : 0 ≤ B)
    (abc : AllFieldsAt A B C E) (c : ℝ) (gap : A*c < 2-A) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 1 < n) (K : Type) [Field K] [NumberField K]
      [IsCyclotomicExtension {n} ℚ K],
      c*(n*circleSum n) ≤ totalWeightAt K n (6*n*(n+1)) (by simp [show n ≠ 0 by omega]) := by
  let δ := 2-A-A*c
  have hδ : 0 < δ := sub_pos.mpr gap
  let L := 20*A+2*B+2*C
  have hL : 0 ≤ L := by dsimp [L]; positivity
  filter_upwards [polylog_small L hL (E+1) (δ/6) (by positivity)] with n small
  intro hn K _ _ _
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg _
  let v := 1+Real.log (n:ℝ)
  have hl := Real.log_nonneg hn₁
  have hv : 1 ≤ v := by dsimp [v]; linarith
  have hvE : v^E ≤ v^(E+1) := pow_le_pow_right₀ hv (by omega)
  have hvv : v ≤ v^(E+1) := by
    simpa only [pow_one] using (pow_le_pow_right₀ hv (by omega : 1 ≤ E+1))
  have hlv : Real.log (n:ℝ) ≤ v^(E+1) := (show Real.log (n:ℝ) ≤ v by dsimp [v]; linarith).trans hvv
  have hm : Real.log (6*n*(n+1):ℕ)+3*Real.log 2 ≤ 20*v^(E+1) := by
    linarith only [excluded_log hn, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      hlv, hv.trans hvv]
  have hM : 6*n*(n+1) ≠ 0 := by positivity
  have h := total_critical_weight (K := K) n _ hM A B C E hA.le hB abc
  have bound : A*(Real.log (6*n*(n+1):ℕ)+3*Real.log 2)+2*(B*Real.log n+C*v^E) ≤ L*v^(E+1) := by
    dsimp only [L]
    linarith only [mul_le_mul_of_nonneg_left hm hA.le, mul_le_mul_of_nonneg_left hlv hB,
      mul_le_mul_of_nonneg_left hvE (Nat.cast_nonneg C : (0:ℝ) ≤ C)]
  have he := mul_le_mul_of_nonneg_left (bound.trans small) hn₀
  have hc := mul_le_mul_of_nonneg_left (circleSum_lower hn) (mul_nonneg hn₀ hδ.le)
  apply le_of_mul_le_mul_left (a := A) _ hA
  dsimp only [δ] at hc he
  dsimp only [v] at he
  nlinarith only [hc, he, h]

private theorem coverage_of_slopes (B C E : ℕ → ℕ) (abc : SlopeOneWith B C E)
    (c : ℝ) (hc : c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 1 < n) (K : Type) [Field K] [NumberField K]
      [IsCyclotomicExtension {n} ℚ K],
      c*(n*circleSum n) ≤ totalWeightAt K n (6*n*(n+1)) (by simp [show n ≠ 0 by omega]) := by
  obtain ⟨t, ht⟩ := exists_nat_gt (2/(1-c))
  have ht₀ : (0:ℝ) < (t:ℝ)+1 := by positivity
  have sep := (div_lt_iff₀ (by linarith : 0 < 1-c)).mp ht
  apply coverage_at_slope _ _ (C t) (E t) (by positivity) (Nat.cast_nonneg (B t)) (abc t)
  field_simp
  nlinarith only [sep, hc]

/-- Specialization to the supplied relative abc proposition with all constants fixed
before the conductor tends to infinity. -/
theorem critical_coverage_of_relative_abc (abc : AbcInequalityRelative.Statement)
    (c : ℝ) (hc : c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 1 < n) (K : Type) [Field K] [NumberField K]
      [IsCyclotomicExtension {n} ℚ K],
      c*(n*circleSum n) ≤ totalWeightAt K n (6*n*(n+1)) (by simp [show n ≠ 0 by omega]) :=
  coverage_of_slopes _ _ _ abc.2.2 c hc

#print axioms totalWeightAt_le_log_of_local_count
#print axioms coverage_at_slope
#print axioms critical_coverage_of_relative_abc
#print axioms power_simple_weight
#print axioms cyclotomic_weight
#print axioms height_sum
#print axioms total_critical_weight
#print axioms circleSum_lower
end FermatCriticalPrimeWeight
