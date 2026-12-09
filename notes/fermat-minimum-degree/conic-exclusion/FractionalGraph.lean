import FractionalCriticalValue

namespace FermatFractionalGraph
open scoped Classical
open Polynomial NumberField Module IsDedekindDomain Height FermatNonmonicContact
open FermatCriticalPrimeWeight FermatFractionalCriticalValue
open AbcInequalityRelative.AbcStatement AbcInequalityRelative.Arithmetic.ConstantSlope

/-- The low-degree polynomial controlling the good critical places. -/
noncomputable def control (n : ℕ) (G : ℤ[X]) :=
  (n:ℤ[X])*G.derivative*(X*G.derivative-G)+X*G*G.derivative.derivative

theorem control_identity (n : ℕ) (D : ℤ) (G : ℤ[X]) :
    X*G*(critical n D G).derivative - (n:ℤ[X])*G*critical n D G = G^n*control n G := by
  cases n with
  | zero => simp [control,critical]
  | succ k =>
    simp only [critical,control,derivative_add,derivative_mul,derivative_pow_succ,
      derivative_C,derivative_X,zero_mul,zero_add,mul_one,Nat.cast_succ]
    simp only [pow_succ,C_add,C_1,C_eq_natCast]
    ring

theorem critical_degree (n : ℕ) (D : ℤ) (G : ℤ[X]) (dg : 2≤G.natDegree) :
    0<(critical n D G).natDegree ∧ (critical n D G).leadingCoeff =
      (G.natDegree:ℤ)*G.leadingCoeff^(n+1) := by
  have gn : G ≠ 0 := fun e => by simp [e] at dg
  have gd : G.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have deg : (G^n*G.derivative).natDegree = n*G.natDegree+(G.natDegree-1) := by
    rw [natDegree_mul (pow_ne_zero _ gn) gd,natDegree_pow,natDegree_derivative]
  have small : (C (D^(n+1))*X^n).natDegree ≤ n := natDegree_mul_le.trans (by simp)
  have big : (C (D^(n+1))*X^n).natDegree < (G^n*G.derivative).natDegree := by
    rw [deg]; nlinarith only [small,dg,Nat.sub_add_cancel (show 1≤G.natDegree by omega)]
  unfold critical
  constructor
  · rw [natDegree_add_eq_left_of_natDegree_lt big]; exact (Nat.zero_le _).trans_lt big
  · rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree big),leadingCoeff_mul,leadingCoeff_pow,
      leadingCoeff_derivative,pow_succ]; ring

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem cast_eval (b : 𝓞 K) (f : ℤ[X]) :
    (aeval b f:K)=aeval (b:K) f := (aeval_algebraMap_apply (R := ℤ) (B := K) b f).symm

private theorem val_unit (P : Place K) (a : 𝓞 K) :
    P.valuation K (a:K)=1 ↔ a ∉ P.asIdeal := by
  rw [P.valuation_of_algebraMap,HeightOneSpectrum.intValuation_eq_one_iff]

/-- True sum of powers at a critical point. The factor raised to the high
power enters prime support only once. -/
private theorem graph_values (n : ℕ) (D : ℤ) (d0 : D≠0) (G : ℤ[X]) (x : K)
    (root : aeval x (critical n D G)=0) :
    let y := aeval x G/(D:K)
    let w := x^(n+1)+y^(n+1)
    w=y^n*((aeval x G-x*aeval x G.derivative)/(D:K)) ∧
      aeval x (graph n D G)=(D:K)^(n+1)*(w-1) := by
  have d : (D:K)≠0 := by exact_mod_cast d0
  let y := aeval x G/(D:K)
  have gy : aeval x G=(D:K)*y := (mul_div_cancel₀ _ d).symm
  have eqn : aeval x G^n*aeval x G.derivative+(D:K)^(n+1)*x^n=0 := by
    simpa [critical] using root
  rw [gy,mul_pow,pow_succ (D:K) n] at eqn
  have clear : (D:K)^n*(y^n*aeval x G.derivative+(D:K)*x^n)=0 := by
    linear_combination eqn
  have cr := (mul_eq_zero.mp clear).resolve_left (pow_ne_zero _ d)
  change x^(n+1)+y^(n+1)=y^n*((aeval x G-x*aeval x G.derivative)/(D:K)) ∧ _
  constructor
  · rw [← mul_div_assoc,eq_div_iff d,gy]
    linear_combination (norm := (simp only [pow_succ]; ring_nf)) x*cr
  · change aeval x (graph n D G)=(D:K)^(n+1)*(x^(n+1)+y^(n+1)-1)
    simp [graph,gy,mul_pow]
    ring

/-- Prime support of a product with a high-power factor. -/
private theorem power_mass (y v w : K) (hy : y≠0) (hv : v≠0) (hw : w≠0)
    (n : ℕ) (eq : w=y^n*v) :
    mass (fieldPrimes w hw) ≤ 2*(logHeight₁ y+logHeight₁ v) := by
  classical
  have incl : fieldPrimes w hw ⊆ fieldPrimes y hy ∪ fieldPrimes v hv := by
    intro P h
    by_contra hn
    simp only [Finset.mem_union,mem_fieldPrimes,not_or,not_not] at hn
    apply (mem_fieldPrimes w hw P).mp h
    rw [eq,map_mul,map_pow,hn.1,hn.2,one_pow,mul_one]
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun P : Place K => weight P) incl
    (fun P _ _ => weight_nonneg P)
  exact (le.trans (mass_union_le _ _)).trans (by
    linarith only [field_mass_le_height y hy,field_mass_le_height v hv])

private theorem good_derivative (n : ℕ) (D : ℤ) (G : ℤ[X]) (dg : 2≤G.natDegree)
    (P : Place K) (x : K) (b : 𝓞 K) (s : ℤ) (scale : s=(critical n D G).leadingCoeff)
    (coord : (b:K)=(s:K)*x) (root : aeval x (critical n D G)=0)
    (su : (s:𝓞 K) ∉ P.asIdeal) (xu : P.valuation K x=1)
    (gu : P.valuation K (aeval x G)=1) (ju : P.valuation K (aeval x (control n G))=1) :
    aeval b (critical n D G).integralNormalization.derivative ∉ P.asIdeal := by
  let U := critical n D G
  have e := congrArg (aeval x : ℤ[X] →ₐ[ℤ] K) (control_identity n D G)
  simp only [map_sub,map_mul,map_pow,aeval_X,root,mul_zero,sub_zero] at e
  have ue := congrArg (P.valuation K) e
  simp only [map_mul,map_pow,xu,gu,ju,one_mul,one_pow] at ue
  have sc : P.valuation K (s:K)=1 := (val_unit P (s:𝓞 K)).mpr su
  have h := scale_deriv U (critical_degree n D G dg).1 x
  change (U.leadingCoeff:K)*aeval ((U.leadingCoeff:K)*x) U.integralNormalization.derivative =
    (U.leadingCoeff:K)^_*aeval x U.derivative at h
  rw [← scale,← coord] at h
  have v := congrArg (P.valuation K) h
  simp only [map_mul,map_pow,sc,one_pow,one_mul] at v
  apply (val_unit P _).mp
  rw [cast_eval]
  exact v.trans ue

private theorem clean_scalars (n : ℕ) (D : ℤ) (G : ℤ[X]) (dg : 2≤G.natDegree)
    (P : Place K) (clean : ((D * (G.natDegree:ℤ) * G.leadingCoeff:ℤ):𝓞 K) ∉ P.asIdeal) :
    (D:𝓞 K) ∉ P.asIdeal ∧ ((critical n D G).leadingCoeff:𝓞 K) ∉ P.asIdeal ∧
      ((graph n D G).leadingCoeff:𝓞 K) ∉ P.asIdeal := by
  push_cast at clean
  have du (e : (D:𝓞 K) ∈ P.asIdeal) := clean
    (P.asIdeal.mul_mem_right _ (P.asIdeal.mul_mem_right _ e))
  have gu (e : (G.leadingCoeff:𝓞 K) ∈ P.asIdeal) := clean (P.asIdeal.mul_mem_left _ e)
  have hu (e : (G.natDegree:𝓞 K) ∈ P.asIdeal) := clean
    (P.asIdeal.mul_mem_right _ (P.asIdeal.mul_mem_left _ e))
  have power : (G.leadingCoeff:𝓞 K)^(n+1) ∉ P.asIdeal :=
    fun h => gu (P.isPrime.mem_of_pow_mem _ h)
  rw [(graph_degree n D G dg).2,(critical_degree n D G dg).2]
  push_cast
  exact ⟨du,fun h => (P.isPrime.mem_or_mem h).elim hu power,power⟩

/-- Contribution of one critical orbit. The field heights inside the error use
mathlib's unnormalized logarithmic height, equal to field degree times absolute height. -/
noncomputable def contribution (n : ℕ) (D : ℤ) (G : ℤ[X]) (x : K) (A B : ℝ) (C E : ℕ) : ℝ :=
  let M := D*(G.natDegree:ℤ)*G.leadingCoeff
  let d : ℝ := finrank ℚ K
  let y := aeval x G/(D:K)
  let v := (aeval x G-x*aeval x G.derivative)/(D:K)
  let w := x^(n+1)+y^(n+1)
  (2-A)*d*absoluteLogHeight w -
    A*(2*d*Real.log (M.natAbs:ℝ)+4*(logHeight₁ x+logHeight₁ (aeval x G)+
      logHeight₁ (aeval x (control n G))+logHeight₁ y+logHeight₁ v)+d*Real.log 2) -
    2*d*(B*(Real.log |(discr K:ℝ)|/d)+C*(1+Real.log d)^E)

/-- A finite inequality on every rational graph of degree at least two, at
any selected distinct critical orbits satisfying the listed nonvanishings.
The errors involve heights of the original coordinates and low-degree controls. -/
theorem graph_bound {ι : Type} [Fintype ι] (K : ι → Type) [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (n : ℕ) (D : ℤ) (d0 : D≠0) (G : ℤ[X]) (dg : 2≤G.natDegree)
    (x : ∀ i, K i) (b : ∀ i, 𝓞 (K i))
    (gen : ∀ i, Algebra.adjoin ℚ {(b i:K i)}=⊤) (distinct : Function.Injective (fun i => minpoly ℤ (b i)))
    (coord : ∀ i, (b i:K i)=((critical n D G).leadingCoeff:K i)*x i)
    (root : ∀ i, aeval (x i) (critical n D G)=0)
    (hx : ∀ i, x i≠0) (hg : ∀ i, aeval (x i) G≠0) (hj : ∀ i, aeval (x i) (control n G)≠0)
    (hv : ∀ i, aeval (x i) G-x i*aeval (x i) G.derivative≠0)
    (nw : ∀ i, x i^(n+1)+(aeval (x i) G/(D:K i))^(n+1) ≠ 1)
    (A B : ℝ) (C E : ℕ) (pos : 0≤A) (abc : AllFieldsAt A B C E) :
    (∑ i, contribution n D G (x i) A B C E) ≤
      A*Real.log ((∏ j : orbits (graph n D G), (discr (AdjoinRoot j.val)).natAbs : ℕ):ℝ) := by
  classical
  let F := graph n D G
  let U := critical n D G
  let s := U.leadingCoeff
  let M := D*(G.natDegree:ℤ)*G.leadingCoeff
  let d (i : ι) : ℝ := finrank ℚ (K i)
  let g i := aeval (x i) G
  let j i := aeval (x i) (control n G)
  let y i := g i/(D:K i)
  let v i := (g i-x i*aeval (x i) G.derivative)/(D:K i)
  let w i := x i^(n+1)+y i^(n+1)
  have ud : 0<U.natDegree := (critical_degree n D G dg).1
  have s0 : s ≠ 0 := leadingCoeff_ne_zero.mpr (fun e => by rw [e] at ud; simp at ud)
  have fd : 0<F.natDegree := by
    rw [(graph_degree n D G dg).1]; exact Nat.mul_pos (by omega) (Nat.succ_pos _)
  have m0 : M≠0 := mul_ne_zero (mul_ne_zero d0 (by exact_mod_cast (show G.natDegree≠0 by omega)))
    (leadingCoeff_ne_zero.mpr fun e => by simp [e] at dg)
  have dm (i) : (D:K i)≠0 := by exact_mod_cast d0
  have hy (i) : y i≠0 := div_ne_zero (hg i) (dm i)
  have vn (i) : v i≠0 := div_ne_zero (hv i) (dm i)
  have vals (i) := graph_values n D d0 G (x i) (root i)
  have hw (i) : w i≠0 := by
    rw [show w i=y i^n*v i from (vals i).1]; exact mul_ne_zero (pow_ne_zero _ (hy i)) (vn i)
  have ih (i) : aeval (b i) U.integralNormalization=0 := by
    apply IsFractionRing.injective (𝓞 (K i)) (K i)
    change (aeval (b i) U.integralNormalization:K i)=0
    rw [cast_eval,coord,scale_eval U ud,root,mul_zero]
  have scaled (i) (f : ℤ[X]) : (aeval (b i) (f.scaleRoots s):K i)=(s:K i)^f.natDegree*aeval (x i) f := by
    rw [cast_eval,coord]
    exact scaleRoots_eval₂_mul (algebraMap ℤ (K i)) _ _
  have der (i) : aeval (b i) (F.derivative.scaleRoots s)=0 := by
    apply IsFractionRing.injective (𝓞 (K i)) (K i)
    change (aeval (b i) (F.derivative.scaleRoots s):K i)=0
    rw [scaled,graph_derivative,map_mul,root,mul_zero,mul_zero]
  let c (i) : 𝓞 (K i) := (s:𝓞 (K i))^F.natDegree*(D:𝓞 (K i))^(n+1)
  have hc (i) : c i≠0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast s0)) (pow_ne_zero _ (by exact_mod_cast d0))
  have value (i) : w i-1=(aeval (b i) (F.scaleRoots s):K i)/c i := by
    apply (eq_div_iff (show (c i:K i)≠0 by exact_mod_cast hc i)).mpr
    rw [scaled,show aeval (x i) F=(D:K i)^(n+1)*(w i-1) from (vals i).2]
    simp only [c,map_mul,map_pow,map_intCast]
    ring
  have nz (i) : aeval (b i) (F.scaleRoots s)≠0 := by
    intro h
    apply nw i
    apply sub_eq_zero.mp
    change w i-1=0
    simpa [h] using value i
  have nn (i) : (M:𝓞 (K i))≠0 := by exact_mod_cast m0
  let T i := primes _ (nn i)
  let bad i := ((T i ∪ fieldPrimes (x i) (hx i)) ∪ fieldPrimes (g i) (hg i)) ∪ fieldPrimes (j i) (hj i)
  have outside (i) (P : Place (K i)) (h : P ∉ bad i) : c i ∉ P.asIdeal ∧
      (s:𝓞 (K i)) ∉ P.asIdeal ∧ (F.leadingCoeff:𝓞 (K i)) ∉ P.asIdeal ∧
      aeval (b i) U.integralNormalization.derivative ∉ P.asIdeal := by
    simp only [bad,T,Finset.mem_union,mem_primes,mem_fieldPrimes,not_or,not_not] at h
    obtain ⟨du,su,fu⟩ := clean_scalars n D G dg P h.1.1.1
    exact ⟨fun q => (P.isPrime.mem_or_mem q).elim (fun z => su (P.isPrime.mem_of_pow_mem _ z))
      (fun z => du (P.isPrime.mem_of_pow_mem _ z)),su,fu,
      good_derivative n D G dg P _ _ s rfl (coord i) (root i) su h.1.1.2 h.1.2 h.2⟩
  have bound := fractional_critical_bound K b U.integralNormalization F fd s gen ih distinct der w hw
    c hc nz value bad outside A B C E pos abc
  apply le_trans _ bound
  apply Finset.sum_le_sum
  intro i _
  have tm : mass (T i) ≤ d i*Real.log (M.natAbs:ℝ) := by
    have na : (M.natAbs:𝓞 (K i))≠0 := by exact_mod_cast Int.natAbs_ne_zero.mpr m0
    have eqn : T i=primes _ na := by
      ext P
      simp only [T,mem_primes]
      rcases le_or_gt 0 M with h|h
      · rw [← Int.cast_natCast (R := 𝓞 (K i)),Int.natCast_natAbs,abs_of_nonneg h]
      · rw [← Int.cast_natCast (R := 𝓞 (K i)),Int.natCast_natAbs,abs_of_neg h,Int.cast_neg,neg_mem_iff]
    rw [eqn]
    have di : 0<d i := by dsimp only [d]; exact_mod_cast (finrank_pos : 0<finrank ℚ (K i))
    have u := (div_le_iff₀ di).mp (mass_integer (K := K i) M.natAbs (Int.natAbs_ne_zero.mpr m0))
    linarith only [u]
  have bm : mass (bad i) ≤ d i*Real.log (M.natAbs:ℝ)+
      2*(logHeight₁ (x i)+logHeight₁ (g i)+logHeight₁ (j i)) := by
    have e := mass_union_le ((T i ∪ fieldPrimes (x i) (hx i)) ∪ fieldPrimes (g i) (hg i))
      (fieldPrimes (j i) (hj i))
    have f := mass_union_le (T i ∪ fieldPrimes (x i) (hx i)) (fieldPrimes (g i) (hg i))
    have q := mass_union_le (T i) (fieldPrimes (x i) (hx i))
    dsimp only [bad]
    linarith only [e,f,q,tm,field_mass_le_height _ (hx i),field_mass_le_height _ (hg i),
      field_mass_le_height _ (hj i)]
  have wm := power_mass (y i) (v i) (w i) (hy i) (vn i) (hw i) n (vals i).1
  dsimp only [contribution]
  apply sub_le_sub_right
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ pos
  change 2*mass (bad i)+2*mass (fieldPrimes (w i) (hw i))+d i*Real.log 2 ≤
    2*d i*Real.log (M.natAbs:ℝ)+4*(logHeight₁ (x i)+logHeight₁ (g i)+logHeight₁ (j i)+logHeight₁ (y i)+logHeight₁ (v i))+d i*Real.log 2
  linarith only [bm,wm]

/-- Every selected root is taken directly from a factor of the integral
normalization of the actual critical polynomial. The only conditions on a
chosen subset are nonvanishings at those critical points. -/
theorem canonical_graph_bound (n : ℕ) (D : ℤ) (d0 : D≠0) (G : ℤ[X]) (dg : 2≤G.natDegree)
    (T : Finset (orbits (critical n D G))) (A B : ℝ) (C E : ℕ) (pos : 0≤A) (abc : AllFieldsAt A B C E) :
    let x (i : T) := AdjoinRoot.root i.val.val/((critical n D G).leadingCoeff:AdjoinRoot i.val.val)
    (∀ i, x i ≠ 0 ∧ aeval (x i) G ≠ 0 ∧ aeval (x i) (control n G) ≠ 0 ∧
      aeval (x i) G-x i*aeval (x i) G.derivative ≠ 0 ∧
      x i^(n+1)+(aeval (x i) G/(D:AdjoinRoot i.val.val))^(n+1) ≠ 1) →
    (∑ i : T, contribution n D G (x i) A B C E) ≤
      A*Real.log ((∏ j : orbits (graph n D G), (discr (AdjoinRoot j.val)).natAbs : ℕ):ℝ) := by
  classical
  let U := critical n D G
  have ud : 0<U.natDegree := (critical_degree n D G dg).1
  have un : U≠0 := fun e => by simp [e] at ud
  obtain ⟨b,hb,gen,zero,distinct⟩ := FermatCriticalPlace.canonical_generators U.integralNormalization
    (monic_integralNormalization un)
  let K (i : T) := AdjoinRoot i.val.val
  let x (i : T) : K i := AdjoinRoot.root i.val.val/(U.leadingCoeff:K i)
  have s0 (i : T) : (U.leadingCoeff:K i)≠0 := by exact_mod_cast leadingCoeff_ne_zero.mpr un
  have coord (i : T) : (b i.val:K i)=(U.leadingCoeff:K i)*x i := (hb _).trans (mul_div_cancel₀ _ (s0 i)).symm
  have root (i : T) : aeval (x i) U=0 := by
    have z := congrArg (algebraMap (𝓞 (K i)) (K i)) (zero i.val)
    change (aeval (b i.val) U.integralNormalization:K i)=0 at z
    rw [cast_eval,coord,scale_eval U ud] at z
    exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (s0 i))
  dsimp only
  intro good
  exact graph_bound K n D d0 G dg x (fun i => b i.val) (fun i => gen i.val)
    (fun _ _ eq => Subtype.ext (distinct eq)) coord root
    (fun i => (good i).1) (fun i => (good i).2.1) (fun i => (good i).2.2.1)
    (fun i => (good i).2.2.2.1) (fun i => (good i).2.2.2.2) A B C E pos abc

#print axioms canonical_graph_bound
#print axioms graph_bound
#print axioms critical_degree
end FermatFractionalGraph
