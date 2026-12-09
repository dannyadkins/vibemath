import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.DiscreteValuationRing.Basic

namespace FermatDiscriminant
open NumberField IsLocalRing IsDiscreteValuationRing IsDedekindDomain
open scoped BigOperators nonZeroDivisors

section SelectedPlaces
variable (K : Type*) [Field K] [NumberField K]

/-- Any finite selection of distinct nonzero maximal ideals contributes at least
the product of its tame different bounds to the absolute field discriminant.
The inequality underlying this divisibility also holds at wild primes. -/
theorem selected_places_dvd (s : Finset (Ideal (𝓞 K)))
    (hmax : ∀ P ∈ s, P.IsMaximal) (hnz : ∀ P ∈ s, P ≠ ⊥) :
    (∏ P ∈ s, Ideal.absNorm P ^ (P.ramificationIdx ℤ - 1)) ∣ (discr K).natAbs := by
  classical
  let weight (P : Ideal (𝓞 K)) := P ^ (P.ramificationIdx ℤ - 1)
  have divides (P : Ideal (𝓞 K)) (hP : P ∈ s) :
      weight P ∣ differentIdeal ℤ (𝓞 K) := by
    let := hmax P hP
    have h0 : P.under ℤ ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot (hnz P hP)
    apply pow_sub_one_dvd_differentIdeal ℤ P (P.ramificationIdx ℤ) h0
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx (P.under ℤ) P h0]
    exact Ideal.dvd_iff_le.mpr Ideal.le_pow_ramificationIdx'
  have hprod : (∏ P ∈ s, weight P) ∣ differentIdeal ℤ (𝓞 K) := by
    apply Finset.prod_dvd_of_coprime _ divides
    intro P hP Q hQ hne
    let := hmax P hP
    let := hmax Q hQ
    exact (Ideal.isCoprime_of_isMaximal hne).pow
  have hnorm := map_dvd Ideal.absNorm hprod
  simpa [weight, NumberField.absNorm_differentIdeal K (𝓞 K)] using hnorm

/-- For distinct places over one rational prime the exponents add, including
when more than one selected place belongs to the same global number field. -/
theorem residue_degree_sum_dvd (q : ℤ) (s : Finset (Ideal (𝓞 K)))
    (hmax : ∀ P ∈ s, P.IsMaximal) (hnz : ∀ P ∈ s, P ≠ ⊥)
    (hover : ∀ P ∈ s, P.LiesOver (Ideal.span {q})) :
    q.natAbs ^ (∑ P ∈ s, P.inertiaDeg ℤ * (P.ramificationIdx ℤ - 1)) ∣
      (discr K).natAbs := by
  have heq : q.natAbs ^ (∑ P ∈ s, P.inertiaDeg ℤ * (P.ramificationIdx ℤ - 1)) =
      ∏ P ∈ s, Ideal.absNorm P ^ (P.ramificationIdx ℤ - 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro P hP
    let := hmax P hP
    let := hover P hP
    rw [pow_mul, Ideal.natAbs_pow_inertiaDeg q P]
  rw [heq]
  exact selected_places_dvd K s hmax hnz

end SelectedPlaces


/-- Localization selects one horizontal component as soon as the local
intersection is a domain. Its kernel is the least prime below the closed point. -/
theorem chart_generic_prime {A V : Type*} [CommRing A] [CommRing V] [IsDomain V]
    [Algebra A V] (m : Ideal A) [m.IsPrime] [IsLocalization.AtPrime V m] :
    let J := RingHom.ker (algebraMap A V)
    J.IsPrime ∧ J ≤ m ∧ ∀ Q : Ideal A, Q.IsPrime → Q ≤ m → J ≤ Q := by
  let J := RingHom.ker (algebraMap A V)
  have lower (Q : Ideal A) (hQ : Q.IsPrime) (hm : Q ≤ m) : J ≤ Q := by
    intro x hx
    change algebraMap A V x = 0 at hx
    have hz : algebraMap A V x = algebraMap A V 0 := by simpa only [map_zero] using hx
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl V).mp hz
    rw [mul_zero] at hc
    exact (hQ.mem_or_mem (hc ▸ Q.zero_mem)).resolve_left (fun h => c.prop (hm h))
  exact ⟨RingHom.ker_isPrime _, lower m inferInstance le_rfl, lower⟩

/-- Every element of the local ring's fraction field is a ratio of original
chart functions on this component, even when the intersection ring has zero divisors. -/
theorem chart_point_field {A V L : Type*} [CommRing A] [CommRing V] [IsDomain V]
    [Field L] [Algebra A V] (M : Submonoid A) [IsLocalization M V]
    [Algebra V L] [IsFractionRing V L] (z : L) :
    let g := (algebraMap V L).comp (algebraMap A V)
    ∃ a b : A, g b ≠ 0 ∧ g a / g b = z := by
  obtain ⟨x,y,hy, rfl⟩ := IsFractionRing.div_surjective V z
  obtain ⟨a,b,d,ha,hb⟩ := IsLocalization.surj₂ M V x y
  have hy' := (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  have hd : algebraMap V L (algebraMap A V d) ≠ 0 :=
    ((IsLocalization.map_units V d).map (algebraMap V L)).ne_zero
  have hyL : algebraMap V L y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective V L)).mpr hy'
  refine ⟨a,b,?_,?_⟩
  · change algebraMap V L (algebraMap A V b) ≠ 0
    rw [← hb, map_mul]
    exact mul_ne_zero hyL hd
  · change algebraMap V L (algebraMap A V a) / algebraMap V L (algebraMap A V b) = _
    rw [← ha, ← hb, map_mul, map_mul, mul_div_mul_right _ _ hd]


private theorem localization_at_center {A S K : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing S] [IsLocalRing S] [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra A S] [Algebra S K] [IsScalarTower A S K]
    (hinj : Function.Injective (algebraMap S K))
    (P : HeightOneSpectrum A)
    (hP : P.asIdeal = (maximalIdeal S).comap (algebraMap A S)) :
    IsLocalization.AtPrime S P.asIdeal where
  map_units d := by
    apply not_not.mp
    intro hn
    exact d.prop (show (d : A) ∈ P.asIdeal from (congrArg (fun I : Ideal A => (d : A) ∈ I) hP).mpr hn)
  surj z := by
    obtain ⟨n, d, h | h⟩ := P.exists_primeCompl_mul_eq_or_mul_eq (algebraMap S K z)
    · exact ⟨(n,d), hinj (by simpa only [map_mul, ← IsScalarTower.algebraMap_apply] using h)⟩
    · have eq : z * algebraMap A S n = algebraMap A S d := hinj (by
        simpa only [map_mul, ← IsScalarTower.algebraMap_apply] using h)
      have hd : IsUnit (algebraMap A S d) := not_not.mp (fun hn =>
        d.prop ((congrArg (fun I : Ideal A => (d : A) ∈ I) hP).mpr hn))
      have hu : IsUnit (z * algebraMap A S n) := eq ▸ hd
      refine ⟨(d, ⟨n, ?_⟩), eq⟩
      change n ∉ P.asIdeal
      rw [hP]
      exact fun hn => hn (isUnit_of_mul_isUnit_right hu)
  exists_of_eq {x y} h := by
    have h' := congrArg (algebraMap S K) h
    simp only [← IsScalarTower.algebraMap_apply] at h'
    exact ⟨1, by simp [(IsFractionRing.injective A K) h']⟩

/-- A chart reduction can be recovered just from the valuation in the point
field. In particular, no choice of a geometric embedding enters the center. -/
private theorem center_valuation_test {A S K : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing S] [IsLocalRing S] [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra A S] [Algebra S K] [IsScalarTower A S K]
    (hinj : Function.Injective (algebraMap S K)) (P : HeightOneSpectrum A)
    (hP : P.asIdeal = (maximalIdeal S).comap (algebraMap A S)) (z : S) :
    P.valuation K (algebraMap S K z) < 1 ↔ z ∈ maximalIdeal S := by
  let : IsLocalization.AtPrime S P.asIdeal := localization_at_center hinj P hP
  obtain ⟨⟨a,d⟩, eq⟩ := IsLocalization.surj P.asIdeal.primeCompl z
  change z * algebraMap A S d = algebraMap A S a at eq
  have hK := congrArg (algebraMap S K) eq
  simp only [map_mul, ← IsScalarTower.algebraMap_apply] at hK
  have hval := congrArg (P.valuation K) hK
  rw [map_mul, P.valuation_of_algebraMap d,
    (P.intValuation_eq_one_iff_mem_primeCompl _).mpr d.prop, mul_one] at hval
  rw [hval, P.valuation_lt_one_iff_mem, hP]
  change algebraMap A S a ∈ maximalIdeal S ↔ z ∈ maximalIdeal S
  rw [← eq]
  exact (maximalIdeal S).mul_unit_mem_iff_mem (IsLocalization.map_units S d)

variable (S K : Type*) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field K] [NumberField K] [Algebra S K] [IsFractionRing S K]

/-- Embed the integers of the point field in its integrally closed chart. -/
noncomputable def chartIntegers : 𝓞 K →+* S := by
  let lift (a : 𝓞 K) : S := IsIntegralClosure.mk' (R := S) S (a : K) (a.prop.tower_top (A := S))
  have hl (a : 𝓞 K) : algebraMap S K (lift a) = (a : K) :=
    IsIntegralClosure.algebraMap_mk' (R := S) S (a : K) (a.prop.tower_top (A := S))
  exact
    { toFun := lift
      map_one' := (IsFractionRing.injective S K) (by rw [hl]; simp)
      map_zero' := (IsFractionRing.injective S K) (by rw [hl]; simp)
      map_add' := fun x y => (IsFractionRing.injective S K) (by rw [hl, map_add, hl, hl]; rfl)
      map_mul' := fun x y => (IsFractionRing.injective S K) (by rw [hl, map_mul, hl, hl]; rfl) }

omit [NumberField K] in
@[simp] theorem chartIntegers_coe (a : 𝓞 K) :
    algebraMap S K (chartIntegers S K a) = (a : K) :=
  IsIntegralClosure.algebraMap_mk' (R := S) S (a : K) (a.prop.tower_top (A := S))

/-- The prime of the global integer ring selected by the closed chart point. -/
noncomputable def chartPlace : Ideal (𝓞 K) := (maximalIdeal S).comap (chartIntegers S K)

theorem chart_contact_place (q : ℤ) (hq : Prime q) {r : ℕ} (hr : 0 < r)
    (hv : addVal S (q : S) = (r : ℕ∞)) :
    let P := chartPlace S K
    P ≠ ⊥ ∧ P.IsMaximal ∧ P.LiesOver (Ideal.span {q}) ∧
      P.ramificationIdx ℤ = r ∧ Nonempty ((𝓞 K ⧸ P) ≃+* ResidueField S) := by
  let : Algebra (𝓞 K) S := (chartIntegers S K).toAlgebra
  let : IsScalarTower (𝓞 K) S K := IsScalarTower.of_algebraMap_eq fun a =>
    (chartIntegers_coe S K a).symm
  let P := chartPlace S K
  have hqS : (q : S) ∈ maximalIdeal S := by
    intro hu
    rw [addVal_eq_zero_iff.mpr hu] at hv
    exact hr.ne' (ENat.natCast_inj.mp hv.symm)
  have hqP : (q : 𝓞 K) ∈ P := by
    change chartIntegers S K (q : 𝓞 K) ∈ maximalIdeal S
    simpa using hqS
  have hP : P ≠ ⊥ := fun eq => hq.ne_zero (Int.cast_eq_zero.mp (eq ▸ hqP : (q : 𝓞 K) ∈ ⊥))
  let : P.IsPrime := Ideal.comap_isPrime _ _
  let : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  let : P.LiesOver (Ideal.span {q}) := by
    exact (Ideal.liesOver_span_iff (Ideal.IsMaximal.ne_top inferInstance) hq).mpr hqP
  let : IsLocalization.AtPrime S P :=
    localization_at_center (K := K) (IsFractionRing.injective S K) ⟨P, inferInstance, hP⟩ rfl
  refine ⟨hP, inferInstanceAs P.IsMaximal, inferInstanceAs (P.LiesOver _), ?_,
    ⟨(IsLocalization.AtPrime.equivQuotMaximalIdeal P S).toRingEquiv⟩⟩
  let V := Localization.AtPrime P
  let : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hP V
  let e := IsLocalization.algEquiv P.primeCompl S V
  obtain ⟨t, ht⟩ := exists_irreducible S
  have qeq : Ideal.span {(q : S)} = maximalIdeal S ^ r := by
    rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton,
      ← addVal_eq_iff_associated, ht.addVal_pow, hv]
  have h := congrArg (Ideal.map e.toRingHom) qeq
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_pow,
    map_maximalIdeal_of_surjective e.toRingHom e.surjective, map_intCast] at h
  apply Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow (Ideal.span {q}) P r
  rw [Ideal.map_span, Set.image_singleton]
  convert h using 3
  exact map_intCast (algebraMap ℤ (Localization.AtPrime P)) q

/-- Distinct closed points of one affine chart on a given generic component
give distinct global primes. The chart may have denominators away from those points. -/
theorem chart_centers_distinct {R ι : Type*} [CommRing R] (L : Type*) [Field L] [NumberField L]
    (V : ι → Type*) [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)]
    [∀ i, IsDiscreteValuationRing (V i)] [∀ i, Algebra (V i) L] [∀ i, IsFractionRing (V i) L]
    (f : ∀ i, R →+* V i) (g : R →+* L) (hg : ∀ i, (algebraMap (V i) L).comp (f i) = g)
    (hn : ∀ i, chartPlace (V i) L ≠ ⊥)
    (hc : Function.Injective fun i => (maximalIdeal (V i)).comap (f i)) :
    Function.Injective fun i => chartPlace (V i) L := by
  let P (i : ι) : HeightOneSpectrum (𝓞 L) :=
    ⟨chartPlace (V i) L, Ideal.comap_isPrime _ _, hn i⟩
  have test (i : ι) (x : R) :
      x ∈ (maximalIdeal (V i)).comap (f i) ↔ (P i).valuation L (g x) < 1 := by
    let : Algebra (𝓞 L) (V i) := (chartIntegers (V i) L).toAlgebra
    let : IsScalarTower (𝓞 L) (V i) L := IsScalarTower.of_algebraMap_eq fun a =>
      (chartIntegers_coe (V i) L a).symm
    rw [← hg i]
    exact (center_valuation_test (IsFractionRing.injective (V i) L) (P i) rfl (f i x)).symm
  intro i j eq
  have pp : P i = P j := by ext1; exact eq
  apply hc
  ext x
  exact (test i x).trans (pp ▸ (test j x).symm)

/-- A finite collection of chart contacts in one point field contributes
its full product of residue cardinalities, with exponent contact order minus one. -/
theorem chart_contacts_dvd {R ι : Type*} [CommRing R] [Fintype ι]
    (L : Type*) [Field L] [NumberField L] (V : ι → Type*)
    [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)] [∀ i, IsDiscreteValuationRing (V i)]
    [∀ i, Algebra (V i) L] [∀ i, IsFractionRing (V i) L]
    (f : ∀ i, R →+* V i) (g : R →+* L) (hg : ∀ i, (algebraMap (V i) L).comp (f i) = g)
    (hc : Function.Injective fun i => (maximalIdeal (V i)).comap (f i))
    (q : ι → ℤ) (hq : ∀ i, Prime (q i)) (r : ι → ℕ) (hr : ∀ i, 0 < r i)
    (hv : ∀ i, addVal (V i) (q i : V i) = (r i : ℕ∞)) :
    (∏ i, Nat.card (ResidueField (V i)) ^ (r i - 1)) ∣ (discr L).natAbs := by
  classical
  let P i := chartPlace (V i) L
  have h i := chart_contact_place (V i) L (q i) (hq i) (hr i) (hv i)
  have inj : Function.Injective P := chart_centers_distinct L V f g hg (fun i => (h i).1) hc
  have divis := selected_places_dvd L (Finset.univ.image P)
    (by rintro _ hm; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm; exact (h i).2.1)
    (by rintro _ hm; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm; exact (h i).1)
  rw [Finset.prod_image inj.injOn] at divis
  convert divis using 1
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨e⟩ := (h i).2.2.2.2
  rw [show (P i).ramificationIdx ℤ = r i from (h i).2.2.2.1, Ideal.absNorm_eq_natCard,
    Nat.card_congr e.toEquiv]

#print axioms selected_places_dvd
#print axioms residue_degree_sum_dvd
#print axioms chart_generic_prime
#print axioms chart_point_field
#print axioms chart_contacts_dvd

#print axioms chart_contact_place
end FermatDiscriminant
