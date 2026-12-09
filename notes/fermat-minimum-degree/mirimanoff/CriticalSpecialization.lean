import CriticalPrimeWeight
import CriticalFactors

namespace FermatCriticalSpecialization

open Polynomial FermatCriticalPrimeWeight

/-- The unscaled polynomial section with exponent n+1. -/
noncomputable def sectionPoly {R : Type*} [CommRing R] (n : ℕ) : R[X] := X^(n+1)+(1-X)^(n+1)-1

def difference {R : Type*} [CommRing R] (n : ℕ) (z : R) := (1+z)^n-1

/-- An integral representative of z/(1+z) modulo the square of any prime
dividing its critical difference. -/
def center {R : Type*} [CommRing R] (n : ℕ) (z : R) :=
  z*((1+z)^(n-1)*(1-difference n z))

private theorem deriv_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (sectionPoly (R := R) n).derivative.eval x = (n+1)*(x^n-(1-x)^n) := by
  simp [sectionPoly, derivative_pow_succ]
  ring

private theorem square_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) (z : R)
    (hz : z^n = 1) (hy : difference n z ^ 2 = 0) :
    (sectionPoly n).eval (center n z) = -difference n z ∧
      (sectionPoly n).derivative.eval (center n z) = 0 ∧
      (1+z)*center n z = z := by
  let t := 1+z
  let y := difference n z
  let b := t^(n-1)*(1-y)
  have ht : t^n*(1-y) = 1 := by
    have hty : t^n = 1+y := by dsimp [t,y,difference]; ring
    rw [hty]
    change (1+y)*(1-y) = 1
    linear_combination -hy
  have inv : t*b = 1 := by
    dsimp only [b]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
    exact ht
  have a : center n z = z*b := rfl
  have other : 1-center n z = b := by
    rw [a]
    change (1+z)*b = 1 at inv
    linear_combination -inv
  have hp : t^n*b^n = 1 := by rw [← mul_pow, inv, one_pow]
  have hb : b^n = 1-y := calc
    _ = b^n*(t^n*(1-y)) := by rw [ht,mul_one]
    _ = (t^n*b^n)*(1-y) := by ring
    _ = _ := by rw [hp,one_mul]
  constructor
  · simp only [sectionPoly, eval_sub, eval_add, eval_pow, eval_X, eval_one]
    rw [other, a, mul_pow, pow_succ z, hz, one_mul, pow_succ b]
    calc
      _ = (t*b)*b^n-1 := by dsimp [t]; ring
      _ = _ := by rw [inv, one_mul, hb]; dsimp [y]; ring
  refine ⟨?_, ?_⟩
  · rw [deriv_eval, other, a, mul_pow, hz, one_mul, sub_self, mul_zero]
  · rw [a]
    change t*(z*b) = z
    linear_combination z*inv

/-- The congruences in the original ring, without division by 1+z. -/
theorem critical_lift {R : Type*} [CommRing R] (J : Ideal R) {n : ℕ} (hn : 0 < n)
    (z : R) (hz : z^n=1) (hy : difference n z ^ 2 ∈ J) :
    (sectionPoly n).eval (center n z) + difference n z ∈ J ∧
    (sectionPoly n).derivative.eval (center n z) ∈ J ∧
    (1+z)*center n z-z ∈ J := by
  let q := Ideal.Quotient.mk J
  have hz' : (q z)^n = 1 := by rw [← map_pow, hz, map_one]
  have mapy : q (difference n z) = difference n (q z) := by simp [difference]
  have mapx : q (center n z) = center n (q z) := by simp [center,difference]
  have hy' : difference n (q z)^2 = 0 := by
    rw [← mapy, ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  obtain ⟨h₁,h₂,h₃⟩ := square_zero hn (q z) hz' hy'
  refine ⟨Ideal.Quotient.eq_zero_iff_mem.mp ?_, Ideal.Quotient.eq_zero_iff_mem.mp ?_,
    Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  · change q (_+_) = 0
    simp only [sectionPoly, eval_sub, eval_add, eval_pow, eval_one, eval_X] at h₁ ⊢
    simp only [map_add, map_sub, map_pow, map_one, mapx, mapy, h₁, neg_add_cancel]
  · change q _ = 0
    rw [deriv_eval] at h₂ ⊢
    simpa only [map_mul, map_add, map_natCast, map_one, map_sub, map_pow, mapx] using h₂
  · change q (_-_) = 0
    simp only [map_sub, map_mul, map_add, map_one, mapx, h₃, sub_self]

/-- Distinct n-th roots of unity remain distinct at every prime away from n.
The divided difference at coincident residues is n times a unit. -/
theorem distinct_roots_mod {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) [P.IsPrime]
    {n : ℕ} (hn : (n:R) ∉ P) {z w : R} (hz : z^n=1) (hw : w^n=1) (hne : z ≠ w) :
    Ideal.Quotient.mk P z ≠ Ideal.Quotient.mk P w := by
  classical
  intro he
  let q := Ideal.Quotient.mk P
  have h := (Commute.all z w).geom_sum₂_mul n
  rw [hz,hw,sub_self] at h
  have hsum := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hq := congrArg q hsum
  change q z = q w at he
  simp only [map_sum, map_mul, map_pow, map_zero, he, geom_sum₂_self] at hq
  have qn : (n : R ⧸ P) ≠ 0 := by
    simpa only [← map_natCast q] using (mt Ideal.Quotient.eq_zero_iff_mem.mp hn)
  have qwn : (q w)^n = 1 := by rw [← map_pow,hw,map_one]
  have hpos : n ≠ 0 := by rintro rfl; exact hn (by simp)
  have qw : q w ≠ 0 := by
    intro hh
    simp [hh, zero_pow hpos] at qwn
  exact (mul_ne_zero qn (pow_ne_zero _ qw)) hq


/-- A finite set of labelled nodes needs only an injective reduction map.
The degree bound on its size follows from monicity of the polynomial. -/
private theorem block_nodes {R ι : Type*} [CommRing R] (P : Ideal R) [P.IsMaximal]
    (f : R[X]) (hf : f.Monic) (hd : 0 < f.degree) (T : Finset ι) (x : ι → R)
    (hinj : Set.InjOn (fun i => Ideal.Quotient.mk P (x i)) (T : Set ι))
    (he : ∀ i ∈ T, f.eval (x i) ∈ P ∧ f.derivative.eval (x i) ∈ P) :
    f.discr ∈ P^T.card := by
  classical
  let q := Ideal.Quotient.mk P
  let g := f.map q
  let e := T.equivFin.symm
  have hmap : Set.MapsTo (fun i => q (x i)) (T : Set ι) (g.roots.toFinset : Set (R ⧸ P)) := by
    intro i hi
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (hf.map q).ne_zero).mpr
    change (f.map q).eval (q (x i)) = 0
    rw [eval_map_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (he i hi).1
  have count := (Finset.card_le_card_of_injOn _ hmap hinj).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' g).trans (natDegree_map_le)))
  apply FermatCriticalFactors.discr_mem_pow_of_nodes P f hf hd (by omega)
    (fun i => x (e i)) _ (fun i => he _ (e i).property)
  intro i j hij hij'
  have heq := (Ideal.Quotient.eq.mpr hij' : q (x (e j)) = q (x (e i)))
  exact hij.ne' (e.injective (Subtype.ext (hinj (e j).property (e i).property heq)))

/-- At an exact first-order critical value only one block can vanish, and
the derivative of that block vanishes modulo the same maximal ideal. -/
private theorem assign_block {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (k a : R) (hk : k ∉ P) (f g : R[X]) (F : R[X]) (eqn : F = C k*(f*g))
    (van : F.eval a ∈ P) (simple : F.eval a ∉ P^2) (crit : F.derivative.eval a ∈ P) :
    (f.eval a ∈ P ∧ f.derivative.eval a ∈ P) ∨
      (g.eval a ∈ P ∧ g.derivative.eval a ∈ P) := by
  let q := Ideal.Quotient.mk P
  have mul₀ : q (f.eval a)*q (g.eval a) = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr van
    rw [eqn,eval_mul,eval_C,eval_mul,map_mul,map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (mt Ideal.Quotient.eq_zero_iff_mem.mp hk)
  have sum₀ : q (f.derivative.eval a)*q (g.eval a) + q (f.eval a)*q (g.derivative.eval a) = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr crit
    rw [eqn, derivative_mul, derivative_C, zero_mul, zero_add, derivative_mul] at h
    simp only [eval_add, eval_mul, eval_C, map_add, map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (mt Ideal.Quotient.eq_zero_iff_mem.mp hk)
  have disj (h₁ : f.eval a ∈ P) (h₂ : g.eval a ∈ P) : False := by
    apply simple
    rw [eqn,eval_mul,eval_C,eval_mul,pow_two]
    exact (P*P).mul_mem_left _ (Ideal.mul_mem_mul h₁ h₂)
  rcases mul_eq_zero.mp mul₀ with hf|hg
  · have hm := Ideal.Quotient.eq_zero_iff_mem.mp hf
    have hg : q (g.eval a) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp (disj hm)
    rw [hf,zero_mul,add_zero] at sum₀
    exact Or.inl ⟨hm, Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp sum₀).resolve_right hg)⟩
  · have hm := Ideal.Quotient.eq_zero_iff_mem.mp hg
    have hf : q (f.eval a) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp (fun h => disj h hm)
    rw [hg,mul_zero,zero_add] at sum₀
    exact Or.inr ⟨hm, Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp sum₀).resolve_left hf)⟩

private theorem product_at_nodes {R ι : Type*} [CommRing R] (P : Ideal R) [P.IsMaximal]
    (f g : R[X]) (hf : f.Monic) (hg : g.Monic) (df : 0 < f.degree) (dg : 0 < g.degree)
    (T : Finset ι) (x : ι → R) (inj : Set.InjOn (fun i => Ideal.Quotient.mk P (x i)) (T : Set ι))
    (van : ∀ i ∈ T, (f.eval (x i) ∈ P ∧ f.derivative.eval (x i) ∈ P) ∨
      (g.eval (x i) ∈ P ∧ g.derivative.eval (x i) ∈ P)) :
    f.discr*g.discr ∈ P^T.card := by
  classical
  let pred i := f.eval (x i) ∈ P ∧ f.derivative.eval (x i) ∈ P
  have left := block_nodes P f hf df (T.filter pred) x (inj.mono (Finset.filter_subset ..))
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have right := block_nodes P g hg dg (T.filter (fun i => ¬ pred i)) x (inj.mono (Finset.filter_subset ..))
    (fun i hi => (van i (Finset.mem_filter.mp hi).1).resolve_left (Finset.mem_filter.mp hi).2)
  rw [← Finset.card_filter_add_card_filter_not (s := T) pred, pow_add]
  exact Ideal.mul_mem_mul left right


open NumberField IsDedekindDomain Module

variable {K : Type} [Field K] [NumberField K]

private theorem retained {n : ℕ} {ζ : 𝓞 K} {v : Place K} {hM : 6*n*(n+1) ≠ 0}
    (hv : v ∈ criticalPlaces n _ hM ζ) :
    difference n ζ ∈ v.asIdeal ∧ difference n ζ ∉ v.asIdeal^2 ∧
    (n:𝓞 K) ∉ v.asIdeal ∧ ((n:𝓞 K)+1) ∉ v.asIdeal := by
  classical
  dsimp only [criticalPlaces] at hv
  split at hv
  · simp at hv
  rename_i hy
  have hs := Finset.mem_filter.mp (show v ∈ (primes _ hy).filter _ from hv)
  have hnot := mt (mem_primes (K := K) (x := (6*n*(n+1):ℕ)) (by exact_mod_cast hM) v).mpr hs.2.1
  push_cast at hnot
  refine ⟨(mem_primes hy v).mp hs.1, ?_, ?_, ?_⟩
  · intro h
    have hle := (mem_pow_iff_le_order hy v 2).mp h
    rw [hs.2.2] at hle
    omega
  · intro h
    exact hnot (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  · intro h
    exact hnot (v.asIdeal.mul_mem_left _ h)

/-- The exact set of roots retained at one prime of the auxiliary field. -/
noncomputable def retainedRoots (n : ℕ) (hn : 0 < n) (v : Place K) : Finset (𝓞 K) := by
  classical
  exact (nthRootsFinset n (1:𝓞 K)).filter fun ζ =>
    v ∈ criticalPlaces n (6*n*(n+1)) (by positivity) ζ

/-- Geometric centers at one auxiliary prime are distinct, have first-order
Fermat value and vanishing derivative, and avoid the section scalar. -/
theorem retained_center_data (n : ℕ) (hn : 0 < n) (v : Place K) :
    Set.InjOn (fun i => Ideal.Quotient.mk v.asIdeal (center n i)) (retainedRoots n hn v : Set (𝓞 K)) ∧
    ∀ i ∈ retainedRoots n hn v,
      (sectionPoly n).eval (center n i) ∈ v.asIdeal ∧
      (sectionPoly n).eval (center n i) ∉ v.asIdeal^2 ∧
      (sectionPoly n).derivative.eval (center n i) ∈ v.asIdeal ∧ ((n:𝓞 K)+1) ∉ v.asIdeal := by
  classical
  let hM : 6*n*(n+1) ≠ 0 := by positivity
  let P := v.asIdeal
  let q := Ideal.Quotient.mk P
  let T := (nthRootsFinset n (1:𝓞 K)).filter fun ζ => v ∈ criticalPlaces n _ hM ζ
  have tag (i : 𝓞 K) (hi : i ∈ T) : i^n=1 ∧ v ∈ criticalPlaces n _ hM i :=
    ⟨(mem_nthRootsFinset hn _).mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  have down : P^2 ≤ P := by simpa using (Ideal.pow_le_pow_right (I := P) (by decide : 1 ≤ 2))
  have lift (i : 𝓞 K) (hi : i ∈ T) := critical_lift (P^2) hn i (tag i hi).1
    (Ideal.pow_mem_pow (retained (tag i hi).2).1 2)
  have center_id (i : 𝓞 K) (hi : i ∈ T) : (1+q i)*q (center n i) = q i := by
    have eq := Ideal.Quotient.eq_zero_iff_mem.mpr (down (lift i hi).2.2)
    apply sub_eq_zero.mp
    simpa only [map_sub, map_mul, map_add, map_one] using eq
  have inj : Set.InjOn (fun i => q (center n i)) (T : Set (𝓞 K)) := by
    intro i hi j hj same
    by_contra ne
    apply distinct_roots_mod P (retained (tag i hi).2).2.2.1 (tag i hi).1 (tag j hj).1 ne
    have a := center_id i hi
    have b := center_id j hj
    change q (center n i) = q (center n j) at same
    rw [same] at a
    change q i = q j
    linear_combination (1+q i)*b-(1+q j)*a
  refine ⟨inj, ?_⟩
  intro i hi
  obtain ⟨hy,hy₂,_,hk⟩ := retained (tag i hi).2
  obtain ⟨sum,der,_⟩ := lift i hi
  refine ⟨?_, ?_, down der, hk⟩
  · simpa using P.sub_mem (down sum) hy
  · intro h
    apply hy₂
    simpa using (P^2).sub_mem sum h

/-- Direct comparison for the actual Fermat section and any two monic blocks
over the ring of integers. The proof includes selection of distinct centers,
assignment to the blocks, ideal orders and the global norm sum. -/
theorem criticalWeight_le_block_discriminants (n : ℕ) (hn : 0 < n) (f g : (𝓞 K)[X])
    (hf : f.Monic) (hg : g.Monic) (df : 0 < f.degree) (dg : 0 < g.degree)
    (heq : sectionPoly n = C ((n:𝓞 K)+1)*(f*g)) (hd : f.discr*g.discr ≠ 0) :
    totalWeightAt K n (6*n*(n+1)) (by positivity) ≤
      logNorm (f.discr*g.discr) / finrank ℚ K := by
  classical
  apply totalWeightAt_le_logNorm_of_local_count _ _ _ _ hd
  intro v
  let T := retainedRoots n hn v
  obtain ⟨inj,localData⟩ := retained_center_data n hn v
  apply (mem_pow_iff_le_order hd v T.card).mp
  apply product_at_nodes v.asIdeal f g hf hg df dg T (center n) inj
  intro i hi
  obtain ⟨van,first,der,hk⟩ := localData i hi
  exact assign_block v.asIdeal _ _ hk f g (sectionPoly n) heq van first der

private theorem discr_map_monic {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    (φ : A →+* B) (hi : Function.Injective φ) (f : A[X]) (hf : f.Monic) (df : 0 < f.degree) :
    (f.map φ).discr = φ f.discr := by
  have dm : 0 < (f.map φ).degree := by rwa [degree_map_eq_of_injective hi]
  have h := resultant_deriv dm
  rw [Polynomial.derivative_map, resultant_map_map] at h
  simp only [natDegree_map_eq_of_injective hi,
    resultant_deriv df, map_mul, map_pow, map_neg, map_one, hf.leadingCoeff, (hf.map φ).leadingCoeff,
    mul_one] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h).symm

private theorem logNorm_int (j : ℤ) :
    logNorm (j : 𝓞 K) / finrank ℚ K = Real.log |(j:ℝ)| := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K).ne'
  have nat (i : ℕ) : logNorm (i : 𝓞 K) / finrank ℚ K = Real.log i := by
    rw [logNorm, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow, Real.log_pow,
      mul_div_cancel_left₀ _ hd]
  cases j with
  | ofNat i => simpa using nat i
  | negSucc i =>
    simp only [Int.cast_negSucc, logNorm, Ideal.span_singleton_neg, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (i+1) : (0:ℝ) ≤ ((i+1:ℕ):ℝ))]
    exact nat (i+1)

/-- A quantitative lower bound on the actual integer polynomial discriminants
of any two monic blocks of the full Fermat section. -/
theorem rational_block_discriminants (n : ℕ) (hn : 0 < n) (f g : ℤ[X])
    (hf : f.Monic) (hg : g.Monic) (df : 0 < f.degree) (dg : 0 < g.degree)
    (heq : sectionPoly n = C ((n:ℤ)+1)*(f*g)) (hd : f.discr*g.discr ≠ 0) :
    totalWeightAt K n (6*n*(n+1)) (by positivity) ≤ Real.log |((f.discr*g.discr:ℤ):ℝ)| := by
  let φ := Int.castRingHom (𝓞 K)
  have hi : Function.Injective φ := Int.cast_injective
  have eqn := congrArg (Polynomial.map φ) heq
  have mapF : (sectionPoly (R := ℤ) n).map φ = sectionPoly n := by simp [sectionPoly]
  rw [mapF, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_add, map_natCast, map_one] at eqn
  have discrs : (f.map φ).discr*(g.map φ).discr = φ (f.discr*g.discr) := by
    rw [discr_map_monic φ hi f hf df, discr_map_monic φ hi g hg dg, map_mul]
  have h := criticalWeight_le_block_discriminants n hn (f.map φ) (g.map φ) (hf.map φ) (hg.map φ)
    (by rwa [degree_map_eq_of_injective hi]) (by rwa [degree_map_eq_of_injective hi]) eqn
    (by rw [discrs]; exact fun h => hd (hi (h.trans (map_zero φ).symm)))
  rwa [discrs, show φ (f.discr*g.discr) = ((f.discr*g.discr:ℤ):𝓞 K) by rfl, logNorm_int] at h

open Filter

/-- From the supplied statement alone, every factorization of the indicated
kind eventually has log discriminant product at least c times the critical height
for every c below one. The conclusion contains only integer polynomials and
a complex root-of-unity sum. -/
theorem eventual_block_discriminants (abc : AbcInequalityRelative.Statement) (c : ℝ) (hc : c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f g : ℤ[X], f.Monic → g.Monic → 0 < f.degree → 0 < g.degree →
      sectionPoly n = C ((n:ℤ)+1)*(f*g) → f.discr*g.discr ≠ 0 →
      c*(n*circleSum n) ≤ Real.log |((f.discr*g.discr:ℤ):ℝ)| := by
  filter_upwards [critical_coverage_of_relative_abc abc c hc, eventually_gt_atTop 1] with n h hn
  intro f g hf hg df dg e d
  let : NeZero n := ⟨by omega⟩
  have cyclo (A : Algebra ℚ (CyclotomicField n ℚ)) :
      @IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) _ _ A := by
    rw [Subsingleton.elim A (CyclotomicField.algebra n ℚ)]
    exact CyclotomicField.isCyclotomicExtension n ℚ
  exact (@h hn (CyclotomicField n ℚ) _ _ (cyclo _)).trans
    (rational_block_discriminants (K := CyclotomicField n ℚ) n (by omega) f g hf hg df dg e d)


/-- A consequence stated entirely in terms of the integer section, its exponent,
and two ordinary polynomial discriminants. -/
theorem quadratic_discriminant_lower (abc : AbcInequalityRelative.Statement)
    (b : ℝ) (hb : 0 ≤ b) (hb' : b < 1/6) :
    ∀ᶠ n : ℕ in atTop, ∀ f g : ℤ[X], f.Monic → g.Monic → 0 < f.degree → 0 < g.degree →
      sectionPoly n = C ((n:ℤ)+1)*(f*g) → f.discr*g.discr ≠ 0 →
      b*(n:ℝ)^2 ≤ Real.log |((f.discr*g.discr:ℤ):ℝ)| := by
  filter_upwards [eventual_block_discriminants abc (6*b) (by linarith), eventually_gt_atTop 1]
    with n h hn
  intro f g hf hg df dg eqn d
  have h₂ := mul_le_mul_of_nonneg_left (circleSum_lower hn) (mul_nonneg hb (Nat.cast_nonneg n))
  nlinarith only [h₂, h f g hf hg df dg eqn d]

#print axioms quadratic_discriminant_lower
#print axioms eventual_block_discriminants
#print axioms rational_block_discriminants
#print axioms criticalWeight_le_block_discriminants
#print axioms critical_lift
#print axioms distinct_roots_mod
end FermatCriticalSpecialization
