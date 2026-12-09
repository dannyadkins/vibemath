import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.GroupTheory.Coset.Card
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic

namespace FermatContactDiscriminant

open NumberField IsDedekindDomain

/-- Membership of q in the r-th power of the center modulo the section equations, after localization.
A denominator outside the center is permitted. -/
def Contact {A : Type*} [CommRing A] (m J : Ideal A) (q : ℤ) (r : ℕ) : Prop :=
  ∃ u ∉ m, (q:A)*u ∈ m^r ⊔ J

/-- A contact holds at every maximal-order prime over the specified center. -/
theorem contact_mem_prime_power {A S : Type*} [CommRing A] [CommRing S] (φ : A →+* S)
    (P : Ideal S) [P.IsMaximal] {q : ℤ} {r : ℕ} (J : Ideal A) (zeroJ : J ≤ RingHom.ker φ)
    (h : Contact (P.comap φ) J q r) :
    (q:S) ∈ P^r := by
  obtain ⟨u,hu,hm⟩ := h
  obtain ⟨v,hv,z,hz,eq⟩ := Submodule.mem_sup.mp hm
  have drop : φ ((q:A)*u) = φ v := by rw [← eq, map_add, show φ z = 0 from zeroJ hz, add_zero]
  have hom := Ideal.mem_map_of_mem φ hv
  rw [Ideal.map_pow, ← drop, map_mul, map_intCast] at hom
  have hpow := (pow_le_pow_left' (Ideal.map_comap_le : (P.comap φ).map φ ≤ P) r) hom
  exact (Ideal.IsMaximal.mul_mem_pow P (mul_comm (q:S) (φ u) ▸ hpow)).resolve_left hu

private theorem residue_card_dvd {A : Type*} [CommRing A] (K : Type*) [Field K] [NumberField K]
    (φ : A →+* 𝓞 K) (m : Ideal A) (P : Ideal (𝓞 K)) (hm : P.comap φ = m) :
    Nat.card (A ⧸ m) ∣ Ideal.absNorm P := by
  rw [← hm, Ideal.absNorm_eq_natCard]
  let f := Ideal.quotientMap P φ le_rfl
  exact AddSubgroup.card_dvd_of_injective f.toAddMonoidHom Ideal.quotientMap_injective

/-- Distinct centers whose residue characters can be lifted to a common
number field. The map from the affine chart may have a kernel and an index. -/
theorem one_field {A C : Type*} [CommRing A] [Fintype C]
    (K : Type*) [Field K] [NumberField K] (φ : A →+* 𝓞 K)
    (m : C → Ideal A) (q : C → ℤ) (r : C → ℕ) (J : Ideal A)
    (hm : ∀ c, (m c).IsMaximal) (inj : Function.Injective m)
    (zeroJ : J ≤ RingHom.ker φ) (hker : ∀ c, RingHom.ker φ ≤ m c) (hq : ∀ c, Prime (q c))
    (hc : ∀ c, Contact (m c) J (q c) (r c)) :
    (∏ c, Nat.card (A ⧸ m c)^(r c-1)) ∣ (discr K).natAbs := by
  classical
  let : Algebra A (𝓞 K) := φ.toAlgebra
  let : Algebra.IsIntegral A (𝓞 K) := Algebra.IsIntegral.tower_top (R := ℤ)
  have lift (c : C) : ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ P.comap φ = m c := by
    let := hm c
    exact Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K) (m c) (hker c)
  choose P hP above using lift
  have pinj : Function.Injective P := fun i j h =>
    inj ((above i).symm.trans ((congrArg (Ideal.comap φ) h).trans (above j)))
  let D c := (P c)^(r c-1)
  have each (c : C) : D c ∣ differentIdeal ℤ (𝓞 K) := by
    let := hP c
    let p := Ideal.span ({q c}:Set ℤ)
    have hp : p ≠ ⊥ := by simp [p, (hq c).ne_zero]
    let : p.IsMaximal := Ideal.IsPrime.isMaximal ((Ideal.span_singleton_prime (hq c).ne_zero).mpr (hq c)) hp
    have ram := contact_mem_prime_power φ (P c) J zeroJ (by rw [above c]; exact hc c)
    apply pow_sub_one_dvd_differentIdeal ℤ (P c) (r c) hp
    rw [Ideal.dvd_iff_le, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    exact ram
  have all : (∏ c, D c) ∣ differentIdeal ℤ (𝓞 K) := by
    apply Finset.prod_dvd_of_coprime _ (fun c _ => each c)
    intro c _ d _ hcd
    let := hP c
    let := hP d
    exact (Ideal.isCoprime_of_isMaximal (pinj.ne hcd)).pow
  have hN := map_dvd Ideal.absNorm all
  rw [map_prod, NumberField.absNorm_differentIdeal K (𝓞 K)] at hN
  apply dvd_trans _ hN
  apply Finset.prod_dvd_prod_of_dvd
  intro c _
  dsimp only [D]
  rw [map_pow]
  exact pow_dvd_pow_of_dvd (residue_card_dvd K φ (m c) (P c) (above c)) _

/-- The residue center chooses its own component. The common kernel condition
holds for an integral model embedded in a product of point orders, and also
when its common kernel consists of nilpotents. -/
theorem point_fields {A C I : Type} [CommRing A] [Fintype C] [Fintype I]
    (K : I → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (φ : ∀ i, A →+* 𝓞 (K i)) (m : C → Ideal A) (q : C → ℤ) (r : C → ℕ) (J : Ideal A)
    (hm : ∀ c, (m c).IsMaximal) (inj : Function.Injective m)
    (zeroJ : ∀ i, J ≤ RingHom.ker (φ i)) (cover : ∀ c, (⨅ i, RingHom.ker (φ i)) ≤ m c)
    (hq : ∀ c, Prime (q c)) (hc : ∀ c, Contact (m c) J (q c) (r c)) :
    (∏ c, Nat.card (A ⧸ m c)^(r c-1)) ∣ ∏ i, (discr (K i)).natAbs := by
  classical
  have pick (c : C) : ∃ i, RingHom.ker (φ i) ≤ m c := by
    have bound : (∏ i, RingHom.ker (φ i)) ≤ m c :=
      le_trans (le_iInf fun i => Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))) (cover c)
    obtain ⟨i,_,hi⟩ := (hm c).isPrime.prod_le.mp bound
    exact ⟨i,hi⟩
  choose comp hcomp using pick
  rw [← Fintype.prod_fiberwise comp]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  apply one_field (K i) (φ i) (fun c : {c // comp c = i} => m c) (fun c => q c) (fun c => r c) J
    (fun c => hm c) (inj.comp Subtype.val_injective) (zeroJ i) _ (fun c => hq c) (fun c => hc c)
  intro c
  exact (congrArg (fun j => RingHom.ker (φ j) ≤ m c.val) c.property).mp (hcomp c.val)


open Polynomial

/-- An exact test on a monic integral polynomial. Each residue field is
presented by a surjection from ℤ[X]. The decomposition F = t^r L + q U
is checked over ℤ, and U must survive at that center. The point orders can
have arbitrary indices, and the factor multiplicities may exceed one. -/
theorem polynomial_contacts {C I : Type} [Fintype C] [Fintype I]
    (K : I → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (α : ∀ i, 𝓞 (K i)) (mult : I → ℕ) (hmult : ∀ i, mult i ≠ 0)
    (F : ℤ[X]) (fac : F = ∏ i, (minpoly ℤ (α i))^(mult i))
    (k : C → Type) [∀ c, Field (k c)] (ρ : ∀ c, ℤ[X] →+* k c)
    (onto : ∀ c, Function.Surjective (ρ c)) (distinct : Function.Injective (fun c => RingHom.ker (ρ c)))
    (q : C → ℤ) (r : C → ℕ) (hq : ∀ c, Prime (q c)) (charq : ∀ c, (q c : k c) = 0)
    (hr : ∀ c, r c ≠ 0) (t L U : C → ℤ[X])
    (expansion : ∀ c, F = (t c)^(r c)*L c + (q c : ℤ[X])*U c)
    (zero : ∀ c, ρ c (t c) = 0) (unit : ∀ c, ρ c (U c) ≠ 0) :
    (∏ c, Nat.card (k c)^(r c-1)) ∣ ∏ i, (discr (K i)).natAbs := by
  classical
  let m c := RingHom.ker (ρ c)
  let J := Ideal.span ({F} : Set ℤ[X])
  let ev (i : I) : ℤ[X] →+* 𝓞 (K i) := (aeval (α i)).toRingHom
  have hai (i : I) : IsIntegral ℤ (α i) := Algebra.IsIntegral.isIntegral _
  have kernel (i : I) : RingHom.ker (ev i) = Ideal.span ({minpoly ℤ (α i)} : Set ℤ[X]) :=
    minpoly.ker_eval (hai i)
  have vanishes (i : I) : J ≤ RingHom.ker (ev i) := by
    rw [kernel, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton, fac]
    exact (dvd_pow_self _ (hmult i)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have cover (c : C) : (⨅ i, RingHom.ker (ev i)) ≤ m c := by
    have hF : ρ c F = 0 := by simp [expansion c,zero c,hr c,charq c]
    rw [fac, map_prod, Finset.prod_eq_zero_iff] at hF
    obtain ⟨i,_,hi⟩ := hF
    rw [map_pow] at hi
    have hz := eq_zero_of_pow_eq_zero hi
    apply (iInf_le _ i).trans
    rw [kernel, Ideal.span_singleton_le_iff_mem]
    exact hz
  have contact (c : C) : Contact (m c) J (q c) (r c) := by
    refine ⟨U c,unit c,?_⟩
    have hpow := (m c ^ r c).mul_mem_right (L c) (Ideal.pow_mem_pow (show t c ∈ m c from zero c) _)
    have hin : F ∈ J := Ideal.subset_span (by simp)
    have hsub : F - t c^r c*L c ∈ m c^r c ⊔ J :=
      (m c^r c ⊔ J).sub_mem (Ideal.mem_sup_right hin) (Ideal.mem_sup_left hpow)
    simpa only [expansion c, add_sub_cancel_left] using hsub
  have h := point_fields K ev m q r J (fun c => RingHom.ker_isMaximal_of_surjective _ (onto c))
    distinct vanishes cover hq contact
  simpa only [m, fun c => Nat.card_congr ((ρ c).quotientKerEquivOfSurjective (onto c)).toEquiv] using h

#print axioms polynomial_contacts
#print axioms point_fields
end FermatContactDiscriminant
