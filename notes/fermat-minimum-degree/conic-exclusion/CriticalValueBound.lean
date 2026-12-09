import CriticalPlace

namespace FermatCriticalValueBound
open NumberField Module Polynomial IsDedekindDomain Height FermatCriticalPrimeWeight
open AbcInequalityRelative.AbcStatement AbcInequalityRelative.Arithmetic.ConstantSlope

variable {K : Type} [Field K] [NumberField K]

/-- The support count charges each prime only once, even if the value has
a high power factor. The bound is unnormalized on its right and left. -/
private theorem value_bound (A B : ℝ) (C E : ℕ) (pos : 0 ≤ A) (abc : AllFieldsAt A B C E)
    (z : 𝓞 K) (nz : z ≠ 0) (nw : z+1 ≠ 0) (bad : Finset (Place K)) :
    let d : ℝ := finrank ℚ K
    let w := z+1
    (2-A)*d*absoluteLogHeight (w:K) -
      A*(mass bad+2*mass (primes w nw)+d*Real.log 2) -
      2*d*(B*(Real.log |(discr K:ℝ)|/d)+C*(1+Real.log d)^E) ≤
      A*mass (simplePrimes z nz bad) := by
  dsimp only
  let w := z+1
  let d : ℝ := finrank ℚ K
  have hd : 0<d := by dsimp [d]; exact_mod_cast (finrank_pos : 0<finrank ℚ K)
  have wnz : (w:K)≠0 := by exact_mod_cast nw
  have wn1 : (w:K)≠1 := by
    change ((z+1:𝓞 K):K) ≠ 1
    simpa using (show (z:K) ≠ 0 by exact_mod_cast nz)
  have input := mul_le_mul_of_nonneg_right (abc K (w:K) wnz wn1) hd.le
  have wz : w^1-1=z := by simp [w]
  have r := power_radical_le w 1 nw (wz ▸ nz)
  simp only [pow_one,show w-1=z by simp [w]] at r
  have double := double_mass_le nz bad
  have norm : logNorm z ≤ d*(absoluteLogHeight (w:K)+Real.log 2) := by
    have cmp := logNorm_le_height nz
    have dz : (z:K)=(w:K)-1 := by simp [w]
    have hh := logHeight₁_sub_le (w:K) 1
    rw [← dz,logHeight₁_one,add_zero,NumberField.totalWeight_eq_finrank] at hh
    apply (cmp.trans hh).trans
    change d*Real.log 2+logHeight₁ (w:K) ≤ d*(logHeight₁ (w:K)/d+Real.log 2)
    rw [mul_add,mul_div_cancel₀ _ hd.ne',add_comm]
  change 2*mass (primes z nz) ≤ _ at double
  have rr : 2*(logarithmicRadical (w:K)*d) ≤
      mass (simplePrimes z nz bad)+mass bad+2*mass (primes w nw)+d*(absoluteLogHeight (w:K)+Real.log 2) := by
    linarith only [r,double,norm]
  have ar := mul_le_mul_of_nonneg_left rr pos
  dsimp only [d] at *
  change (2-A)*_ * absoluteLogHeight (w:K) - A*(_ + 2*mass (primes w nw)+_) - _ ≤ _
  linarith only [ar,input]

/-- Full prime norms dividing a product of field discriminants bound the sum of prime weights. -/
theorem mass_le_discriminant {ι : Type} [Fintype ι] (K : ι → Type) [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (S : ∀ i, Finset (Place (K i))) (F : ℤ[X])
    (cert : (∏ i, ∏ P ∈ S i, Ideal.absNorm P.asIdeal) ∣
      ∏ j : FermatNonmonicContact.orbits F, (discr (AdjoinRoot j.val)).natAbs) :
    ∑ i, mass (S i) ≤ Real.log ((∏ j : FermatNonmonicContact.orbits F,
      (discr (AdjoinRoot j.val)).natAbs : ℕ):ℝ) := by
  classical
  let D := ∏ j : FermatNonmonicContact.orbits F, (discr (AdjoinRoot j.val)).natAbs
  have dp : 0<D := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ =>
    Int.natAbs_ne_zero.mpr (discr_ne_zero (AdjoinRoot j.val)))
  have np (i) (P : Place (K i)) : 0<(Ideal.absNorm P.asIdeal:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)
  have le := Nat.le_of_dvd dp cert
  have hh := Real.log_le_log (Finset.prod_pos (fun i _ => Finset.prod_pos (fun P _ => np i P)))
      (show (∏ i, ∏ P ∈ S i, (Ideal.absNorm P.asIdeal:ℝ)) ≤ D by exact_mod_cast le)
  rw [Real.log_prod (fun i _ => (Finset.prod_pos (fun P _ => np i P)).ne')] at hh
  simpa only [Real.log_prod (fun P _ => (np _ P).ne'),mass,weight] using hh

/-- A finite conditional global bound for a moving section. The critical
field errors, the support of the critical values and the discarded primes
are explicit. All other first-order prime ideals contribute with full norm. -/
theorem critical_value_bound {ι : Type} [Fintype ι] (K : ι → Type) [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (b : ∀ i, 𝓞 (K i)) (H F : ℤ[X]) (hd : 0<F.natDegree)
    (gen : ∀ i, Algebra.adjoin ℚ {(b i:K i)}=⊤) (root : ∀ i, aeval (b i) H=0)
    (distinct : Function.Injective (fun i => minpoly ℤ (b i)))
    (critical : ∀ i, aeval (b i) F.derivative=0)
    (nz : ∀ i, aeval (b i) F ≠ 0) (nw : ∀ i, aeval (b i) F+1 ≠ 0)
    (nb : ∀ i, (F.leadingCoeff:𝓞 (K i))*aeval (b i) H.derivative≠0)
    (A B : ℝ) (C E : ℕ) (pos : 0 ≤ A) (abc : AllFieldsAt A B C E) :
    let w i := aeval (b i) F+1
    let d (i : ι) : ℝ := finrank ℚ (K i)
    let bad i := primes _ (nb i)
    (∑ i, ((2-A)*d i*absoluteLogHeight (w i:K i) -
      A*(mass (bad i)+2*mass (primes (w i) (nw i))+d i*Real.log 2) -
      2*d i*(B*(Real.log |(discr (K i):ℝ)|/d i)+C*(1+Real.log (d i))^E))) ≤
      A*Real.log ((∏ j : FermatNonmonicContact.orbits F, (discr (AdjoinRoot j.val)).natAbs : ℕ):ℝ) := by
  classical
  let bad i := primes _ (nb i)
  let S i := simplePrimes _ (nz i) (bad i)
  have info (i) (P : Place (K i)) (h : P ∈ S i) := Finset.mem_filter.mp h
  have good (i) (P : Place (K i)) (h : P ∈ S i) :
      (F.leadingCoeff:𝓞 (K i))*aeval (b i) H.derivative ∉ P.asIdeal :=
    fun e => (info i P h).2.1 ((mem_primes (nb i) P).mpr e)
  have cert := FermatCriticalPlace.critical_places_dvd b H gen root distinct S
    (fun i P h e => good i P h (P.asIdeal.mul_mem_left _ e)) F hd
    (fun i P h e => good i P h (P.asIdeal.mul_mem_right _ e)) (fun i P h => by
      refine ⟨(mem_primes (nz i) P).mp (info i P h).1,?_,by rw [critical]; exact P.asIdeal.zero_mem⟩
      intro hin
      have val := (mem_pow_iff_le_order (nz i) P 2).mp hin
      rw [(info i P h).2.2] at val; omega)
  have upper := mass_le_discriminant K S F cert
  refine (Finset.sum_le_sum (fun i _ => value_bound A B C E pos abc _ (nz i) (nw i) (bad i))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left upper pos

#print axioms critical_value_bound
end FermatCriticalValueBound
