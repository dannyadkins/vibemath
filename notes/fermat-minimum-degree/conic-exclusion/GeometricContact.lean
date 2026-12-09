import ContactDiscriminant
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Algebra.ZMod

namespace FermatGeometricContact

open NumberField Polynomial FermatContactDiscriminant

/-- Distinct closed residue roots are represented by distinct monic irreducible
polynomials. The degrees automatically give their residue-field weights. -/
theorem closed_factors {I : Type} [Fintype I] (q : ℕ) [Fact q.Prime]
    (K : I → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (α : ∀ i, 𝓞 (K i)) (mult : I → ℕ) (hmult : ∀ i, mult i ≠ 0)
    (F : ℤ[X]) (fac : F = ∏ i, (minpoly ℤ (α i))^(mult i))
    (T : Finset (ZMod q)[X]) (monic : ∀ c ∈ T, c.Monic) (irr : ∀ c ∈ T, Irreducible c)
    (data : ∀ c ∈ T, ∃ t L U : ℤ[X], t.map (Int.castRingHom (ZMod q)) = c ∧
      F = t^2*L+(q:ℤ[X])*U ∧ ¬c ∣ U.map (Int.castRingHom (ZMod q))) :
    q^(∑ c ∈ T, c.natDegree) ∣ ∏ i, (discr (K i)).natAbs := by
  classical
  let π := Int.castRingHom (ZMod q)
  let κ (c : T) := AdjoinRoot c.val
  let inst (c : T) : Fact (Irreducible c.val) := ⟨irr c c.property⟩
  let : ∀ c : T, Field (κ c) := fun c => @AdjoinRoot.instField _ _ c.val (inst c)
  let ρ (c : T) : ℤ[X] →+* κ c := (AdjoinRoot.mk c.val).comp (Polynomial.mapRingHom π)
  have onto (c : T) : Function.Surjective (ρ c) :=
    (AdjoinRoot.mk_surjective (g := c.val)).comp (Polynomial.map_surjective π (ZMod.intCast_surjective (n := q)))
  have kernel (c : T) (H : ℤ[X]) : ρ c H = 0 ↔ c.val ∣ H.map π := AdjoinRoot.mk_eq_zero
  choose t L U ht e hu using fun c : T => data c c.property
  have inj : Function.Injective (fun c : T => RingHom.ker (ρ c)) := by
    intro a b he
    have dvd {a b : T} (h : RingHom.ker (ρ a) = RingHom.ker (ρ b)) : b.val ∣ a.val := by
      rw [← ht a]
      apply (kernel b _).mp
      change t a ∈ RingHom.ker (ρ b)
      rw [← h]
      exact (kernel a _).mpr ((ht a).symm ▸ dvd_rfl)
    exact Subtype.ext (eq_of_monic_of_associated (monic a a.property) (monic b b.property)
      (associated_of_dvd_dvd (dvd he.symm) (dvd he)))
  have h := polynomial_contacts K α mult hmult F fac κ ρ onto inj (fun _ => (q:ℤ)) (fun _ => 2)
    (fun _ => Nat.prime_iff_prime_int.mp (Fact.out : q.Prime))
    (fun c => by
      change ((q:ℤ) : AdjoinRoot c.val) = 0
      simpa only [Int.cast_natCast, map_natCast, map_zero] using congrArg (AdjoinRoot.of c.val) (ZMod.natCast_self q))
    (fun _ => by decide) t L U e
    (fun c => (kernel c _).mpr ((ht c).symm ▸ dvd_rfl)) (fun c => mt (kernel c _).mp (hu c))
  have size (c : T) : Nat.card (κ c) = q^c.val.natDegree := by
    have eq := Nat.card_congr (AdjoinRoot.powerBasisAux' (monic c c.property)).equivFun.toEquiv
    simpa [κ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card] using eq
  simpa only [size, Nat.reduceSub, pow_one, Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort] using h


/-- A zero reduction of an integer polynomial is equivalent to coefficientwise
divisibility by the rational residue characteristic. -/
private theorem divisible_of_reduction {q : ℕ} (F : ℤ[X])
    (h : F.map (Int.castRingHom (ZMod q)) = 0) : (q:ℤ[X]) ∣ F := by
  rw [← C_eq_natCast, C_dvd_iff_dvd_coeff]
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa using congrArg (fun p : (ZMod q)[X] => p.coeff i) h

theorem eval_reduction {R k : Type*} [CommRing R] [Field k] {q : ℕ}
    [Algebra (ZMod q) k] (ψ : R →+* k) (a : R) (f : ℤ[X]) :
    aeval (ψ a) (f.map (Int.castRingHom (ZMod q))) = ψ (aeval a f) := by
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

/-- A repeated residue root has the square of its prime-field minimal polynomial
as a divisor. This uses separability over the finite prime field. -/
private theorem square_factor {q : ℕ} [Fact q.Prime] {k : Type*} [Field k] [Finite k]
    [Algebra (ZMod q) k] (a : k) (F : (ZMod q)[X]) (h : aeval a F = 0)
    (hd : aeval a F.derivative = 0) : (minpoly (ZMod q) a)^2 ∣ F := by
  let t := minpoly (ZMod q) a
  have hsep := (PerfectField.separable_of_irreducible
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ZMod q) a))).aeval_derivative_ne_zero
      (minpoly.aeval (ZMod q) a)
  obtain ⟨g,hg⟩ := minpoly.dvd (ZMod q) a h
  rw [hg,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero] at hd
  have hg' := minpoly.dvd (ZMod q) a ((mul_eq_zero.mp hd).resolve_left hsep)
  rw [hg,pow_two]
  exact mul_dvd_mul_left _ hg'

/-- A first-order node in any residue ring supplies a closed polynomial
certificate over the prime field. Each node may use its own lift ring. -/
theorem closed_witness {R k : Type} [CommRing R] [Field k] [Finite k] (q : ℕ) [Fact q.Prime]
    [CharP k q] [Algebra (ZMod q) k] (ψ : R →+* k) (a : R) (F : ℤ[X])
    (hv : ψ (aeval a F)=0) (hs : aeval a F ∉ (RingHom.ker ψ)^2)
    (hd : ψ (aeval a F.derivative)=0) :
    ∃ t L U : ℤ[X], t.map (Int.castRingHom (ZMod q)) = minpoly (ZMod q) (ψ a) ∧
      F=t^2*L+(q:ℤ[X])*U ∧ ¬minpoly (ZMod q) (ψ a) ∣ U.map (Int.castRingHom (ZMod q)) := by
  let π := Int.castRingHom (ZMod q)
  have hred := (eval_reduction (q := q) ψ a F).trans hv
  have hdred : aeval (ψ a) (F.map π).derivative = 0 := by
    rw [derivative_map]
    exact (eval_reduction (q := q) ψ a F.derivative).trans hd
  obtain ⟨L₀,e⟩ := square_factor (ψ a) (F.map π) hred hdred
  have surj := Polynomial.map_surjective π (ZMod.intCast_surjective (n := q))
  obtain ⟨t,ht⟩ := surj (minpoly (ZMod q) (ψ a))
  obtain ⟨L,hL⟩ := surj L₀
  have hz : (F-t^2*L).map π = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, ht, hL]
    exact sub_eq_zero.mpr e
  obtain ⟨U,hU⟩ := divisible_of_reduction _ hz
  have eqn : F = t^2*L+(q:ℤ[X])*U := by linear_combination hU
  refine ⟨t,L,U,ht,eqn,?_⟩
  intro bad
  have tzero : aeval a t ∈ RingHom.ker ψ := by
    change ψ (aeval a t) = 0
    rw [← eval_reduction (q := q), ht]
    exact minpoly.aeval _ _
  have uzero : aeval a U ∈ RingHom.ker ψ := by
    change ψ (aeval a U) = 0
    rw [← eval_reduction (q := q)]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero bad (minpoly.aeval _ _)
  apply hs
  rw [eqn,map_add,map_mul,map_pow,map_mul,map_natCast]
  let P := RingHom.ker ψ
  apply (P^2).add_mem ((P^2).mul_mem_right _ (Ideal.pow_mem_pow tzero 2))
  rw [pow_two]
  exact Ideal.mul_mem_mul (show (q:R) ∈ P by change ψ (q:R) = 0; simp) uzero

/-- Count geometric centers at any prime in an auxiliary ring or field of
definition. The result counts rational prime divisors of the genuine point
fields. All descent from geometric nodes to closed residue roots is included. -/
theorem geometric_nodes {I R k : Type} [Fintype I] [CommRing R] [Field k] [Finite k]
    (q : ℕ) [Fact q.Prime] [CharP k q] (ψ : R →+* k) (S : Finset R)
    (inj : Set.InjOn ψ (S : Set R))
    (K : I → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (α : ∀ i, 𝓞 (K i)) (mult : I → ℕ) (hmult : ∀ i, mult i ≠ 0)
    (F : ℤ[X]) (fac : F = ∏ i, (minpoly ℤ (α i))^(mult i))
    (h : ∀ a ∈ S, ψ (aeval a F) = 0 ∧ aeval a F ∉ (RingHom.ker ψ)^2 ∧
      ψ (aeval a F.derivative) = 0) :
    q^S.card ∣ ∏ i, (discr (K i)).natAbs := by
  classical
  let _ := ZMod.algebra k q
  let π := Int.castRingHom (ZMod q)
  let label (a : R) := minpoly (ZMod q) (ψ a)
  let T := S.image label
  have integral (a : R) := Algebra.IsIntegral.isIntegral (R := ZMod q) (ψ a)
  have rep {t : (ZMod q)[X]} (ht : t ∈ T) : ∃ a ∈ S, label a = t := Finset.mem_image.mp ht
  have monic (t) (ht : t ∈ T) : t.Monic := by
    obtain ⟨a,_,rfl⟩ := rep ht
    exact minpoly.monic (integral a)
  have irr (t) (ht : t ∈ T) : Irreducible t := by
    obtain ⟨a,_,rfl⟩ := rep ht
    exact minpoly.irreducible (integral a)
  have degree_bound (t) (ht : t ∈ T) :
      (S.filter (fun a => label a = t)).card ≤ t.natDegree := by
    let g := t.map (algebraMap (ZMod q) k)
    have nz : g ≠ 0 := ((monic t ht).map _).ne_zero
    have maps : Set.MapsTo ψ ((S.filter (fun a => label a = t)) : Set R)
        (g.roots.toFinset : Set k) := by
      intro a ha
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots nz).mpr
      change (map _ t).eval (ψ a) = 0
      rw [← (Finset.mem_filter.mp ha).2, eval_map]
      exact minpoly.aeval (ZMod q) (ψ a)
    exact (Finset.card_le_card_of_injOn ψ maps (inj.mono (Finset.filter_subset ..))).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' g).trans natDegree_map_le))
  have size : S.card ≤ ∑ t ∈ T, t.natDegree := by
    rw [Finset.card_eq_sum_card_image label S]
    exact Finset.sum_le_sum degree_bound
  refine (pow_dvd_pow q size).trans (closed_factors q K α mult hmult F fac T monic irr ?_)
  intro t ht
  obtain ⟨a,ha,rfl⟩ := rep ht
  obtain ⟨hv,hs,hd⟩ := h a ha
  exact closed_witness q ψ a F hv hs hd

#print axioms closed_factors
#print axioms geometric_nodes
end FermatGeometricContact
