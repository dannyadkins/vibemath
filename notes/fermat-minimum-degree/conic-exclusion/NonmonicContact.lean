import GeometricContact
import LargePointField
import Mathlib.RingTheory.Polynomial.IntegralNormalization

namespace FermatNonmonicContact
open Polynomial NumberField FermatLargePointField

/-- Root fields are indexed by the distinct monic rational factors of the
integral normalization. The change of affine coordinate rescales by the
nonzero leading coefficient of the original polynomial. -/
noncomputable abbrev orbits (F : ℤ[X]) := FermatLargePointField.factors F.integralNormalization

private theorem scale_eval {R : Type*} [CommRing R] (F : ℤ[X]) (hd : 0 < F.natDegree) (a : R) :
    aeval ((F.leadingCoeff:R)*a) F.integralNormalization =
      (F.leadingCoeff:R)^(F.natDegree-1)*aeval a F :=
  integralNormalization_eval₂_leadingCoeff_mul hd _ _

private theorem scale_deriv {R : Type*} [CommRing R] (F : ℤ[X]) (hd : 0 < F.natDegree) (a : R) :
    (F.leadingCoeff:R) * aeval ((F.leadingCoeff:R)*a) F.integralNormalization.derivative =
      (F.leadingCoeff:R)^(F.natDegree-1)*aeval a F.derivative := by
  have e := integralNormalization_eval₂_leadingCoeff_mul hd (C : ℤ →+* ℤ[X]) X
  change F.integralNormalization.comp (C F.leadingCoeff*X) =
    (C F.leadingCoeff)^(F.natDegree-1)*F.eval₂ C X at e
  rw [eval₂_C_X,← map_pow] at e
  have de := congrArg derivative e
  rw [derivative_comp,derivative_C_mul_X,derivative_C_mul] at de
  simpa [aeval_comp] using congrArg (aeval a : ℤ[X] →ₐ[ℤ] R) de

/-- Multiplication by an element nonzero in the finite residue image
preserves a first-order nonvanishing digit. Surjectivity is unnecessary. -/
private theorem first_digit {R k : Type*} [CommRing R] [Field k] [Finite k] (ψ : R →+* k)
    {z x : R} (nz : ψ z ≠ 0) (zero : ψ x=0) (digit : x ∉ (RingHom.ker ψ)^2) :
    z*x ∉ (RingHom.ker ψ)^2 := by
  classical
  let _ := Fintype.ofFinite k
  let b := z^(Fintype.card k-2)
  have dim := Fintype.one_lt_card (α := k)
  have bez : 1-b*z ∈ RingHom.ker ψ := by
    change ψ (1-b*z)=0
    rw [map_sub,map_one,map_mul,show ψ b=(ψ z)^(Fintype.card k-2) from map_pow ..,← pow_succ,
      show Fintype.card k-2+1=Fintype.card k-1 by omega,FiniteField.pow_card_sub_one_eq_one _ nz,sub_self]
  intro bad
  apply digit
  have hx : x ∈ RingHom.ker ψ := zero
  have h := Ideal.mul_mem_mul bez hx
  rw [← pow_two] at h
  have eq : x=(1-b*z)*x+b*(z*x) := by ring
  exact eq ▸ ((RingHom.ker ψ)^2).add_mem h (((RingHom.ker ψ)^2).mul_mem_left _ bad)

/-- Transport a single first-order contact through integral normalization. -/
theorem scaled_node {R k : Type} [CommRing R] [Field k] [Finite k] (ψ : R →+* k)
    (F : ℤ[X]) (hd : 0<F.natDegree) (unit : ψ (F.leadingCoeff:R) ≠ 0) (x : R)
    (z : ψ (aeval x F)=0) (d : aeval x F ∉ (RingHom.ker ψ)^2) (zd : ψ (aeval x F.derivative)=0) :
    ψ (aeval ((F.leadingCoeff:R)*x) F.integralNormalization)=0 ∧
    aeval ((F.leadingCoeff:R)*x) F.integralNormalization ∉ (RingHom.ker ψ)^2 ∧
    ψ (aeval ((F.leadingCoeff:R)*x) F.integralNormalization.derivative)=0 := by
  rw [scale_eval F hd]
  refine ⟨by rw [map_mul,z,mul_zero],first_digit ψ (by rw [map_pow]; exact pow_ne_zero _ unit) z d,?_⟩
  have eqn := congrArg ψ (scale_deriv F hd x)
  simp only [map_mul,zd,mul_zero] at eqn
  exact (mul_eq_zero.mp eqn).resolve_left unit

/-- A true discriminant divisibility for the distinct root fields of an
arbitrary positive-degree integral polynomial. Only the leading coefficient
has to survive at the selected residual characteristic. -/
theorem nonmonic_nodes {R k : Type} [CommRing R] [Field k] [Finite k] (q : ℕ) [Fact q.Prime]
    [CharP k q] (ψ : R →+* k) (S : Finset R) (inj : Set.InjOn ψ (S : Set R))
    (F : ℤ[X]) (hd : 0 < F.natDegree) (unit : ψ (F.leadingCoeff:R) ≠ 0)
    (contacts : ∀ a ∈ S, ψ (aeval a F) = 0 ∧ aeval a F ∉ (RingHom.ker ψ)^2 ∧
      ψ (aeval a F.derivative) = 0) :
    q^S.card ∣ ∏ i : orbits F, (discr (AdjoinRoot i.val)).natAbs := by
  classical
  let c := (F.leadingCoeff:R)
  let U := S.image (c*·)
  have ci : Set.InjOn (c*·) (S : Set R) := by
    intro a ha b hb eqn
    apply inj ha hb
    exact mul_left_cancel₀ unit (by simpa only [map_mul] using congrArg ψ eqn)
  have ji : Set.InjOn ψ (U : Set R) := by
    intro a ha b hb eqn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg (c*·) (inj hx hy (mul_left_cancel₀ unit (by simpa only [map_mul] using eqn)))
  have data (a) (ha : a ∈ U) : ψ (aeval a F.integralNormalization)=0 ∧
      aeval a F.integralNormalization ∉ (RingHom.ker ψ)^2 ∧
      ψ (aeval a F.integralNormalization.derivative)=0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z,d,zd⟩ := contacts x hx
    exact scaled_node ψ F hd unit x z d zd
  have nz : F ≠ 0 := fun e => by simp [e] at hd
  obtain ⟨α,e,b,coord,gen,root,he,fac,ds⟩ := factor_data F.integralNormalization (monic_integralNormalization nz)
  have h := FermatGeometricContact.geometric_nodes q ψ U ji
    (fun i : orbits F => AdjoinRoot i.val) α e he F.integralNormalization fac data
  rwa [show U.card=S.card from Finset.card_image_of_injOn ci] at h

/-- Every field in the product contains a root of the original polynomial
that generates it. -/
theorem coordinate (F : ℤ[X]) (hd : 0 < F.natDegree) (i : orbits F) :
    ∃ x : AdjoinRoot i.val, aeval x F=0 ∧ IntermediateField.adjoin ℚ {x}=⊤ := by
  have nz : F ≠ 0 := fun e => by simp [e] at hd
  have lc := leadingCoeff_ne_zero.mpr nz
  obtain ⟨_,_,b,_,_,root,_,_,_⟩ := factor_data F.integralNormalization (monic_integralNormalization nz)
  let L := AdjoinRoot i.val
  let r := AdjoinRoot.root i.val
  let c : L := (F.leadingCoeff:ℤ)
  have nc : c ≠ 0 := by dsimp [c]; exact_mod_cast lc
  let x := r/c
  have cr : c*x=r := mul_div_cancel₀ r nc
  have eqn := scale_eval F hd x
  change aeval (c*x) F.integralNormalization = c^_*aeval x F at eqn
  rw [cr,root i] at eqn
  refine ⟨x,(mul_eq_zero.mp eqn.symm).resolve_left (pow_ne_zero _ nc),?_⟩
  have eq : x = r*algebraMap ℚ L ((F.leadingCoeff:ℚ)⁻¹) := by simp [x,c,div_eq_mul_inv]
  rw [eq,IntermediateField.adjoin_simple_mul_algebraMap _ _ (inv_ne_zero (by exact_mod_cast lc))]
  apply top_unique
  intro z _
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← AdjoinRoot.aeval_eq]
  exact (IntermediateField.mem_adjoin_simple_iff ℚ _).mpr ⟨f,1,by
    simp only [r,map_one,div_one,aeval_def]
    congr 1⟩

#print axioms nonmonic_nodes
#print axioms coordinate

/-- Integral equation of the section on the rational graph y=G(x)/D. -/
noncomputable def graph (n : ℕ) (D : ℤ) (G : ℤ[X]) :=
  G^(n+1) + (C (D^(n+1))*X^(n+1)-C (D^(n+1)))

noncomputable def critical (n : ℕ) (D : ℤ) (G : ℤ[X]) :=
  G^n*G.derivative+C (D^(n+1))*X^n

private theorem graph_derivative (n : ℕ) (D : ℤ) (G : ℤ[X]) :
    (graph n D G).derivative=((n:ℤ[X])+1)*critical n D G := by
  simp only [graph,critical,derivative_add,derivative_sub,derivative_C,derivative_C_mul,
    derivative_pow_succ,derivative_X,mul_one,sub_zero,C_add,C_1,C_eq_natCast]
  ring

theorem graph_degree (n : ℕ) (D : ℤ) (G : ℤ[X]) (deg : 2 ≤ G.natDegree) :
    (graph n D G).natDegree=G.natDegree*(n+1) ∧
    (graph n D G).leadingCoeff=G.leadingCoeff^(n+1) := by
  let H : ℤ[X] := C (D^(n+1))*X^(n+1)-C (D^(n+1))
  have small : H.natDegree ≤ n+1 := by
    dsimp [H]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_mul_le).trans (by simp)
    · simp
  have big : H.natDegree < (G^(n+1)).natDegree := by rw [natDegree_pow]; nlinarith only [small,deg]
  constructor
  · exact (natDegree_add_eq_left_of_natDegree_lt big).trans (by rw [natDegree_pow,Nat.mul_comm])
  · exact (leadingCoeff_add_of_degree_lt' (degree_lt_degree big)).trans (leadingCoeff_pow ..)

/-- A finite set of good first-order critical contacts over varying residue
fields gives a single divisor of the product of maximal-order discriminants.
The graphs need not be monic. A rational denominator is allowed. -/
theorem graph_contacts (n : ℕ) (D : ℤ) (G : ℤ[X]) (dg : 2 ≤ G.natDegree)
    (T : Finset ℕ) (prime : ∀ q ∈ T, q.Prime) (R k : ℕ → Type)
    [∀ q, CommRing (R q)] [∀ q, Field (k q)] [∀ q, Finite (k q)]
    (charq : ∀ q ∈ T, CharP (k q) q) (ψ : ∀ q, R q →+* k q) (S : ∀ q, Finset (R q))
    (inj : ∀ q ∈ T, Set.InjOn (ψ q) (S q : Set (R q)))
    (unit : ∀ q ∈ T, ψ q (G.leadingCoeff:R q) ≠ 0)
    (contact : ∀ q ∈ T, ∀ a ∈ S q, ψ q (aeval a (graph n D G))=0 ∧
      aeval a (graph n D G) ∉ (RingHom.ker (ψ q))^2 ∧ ψ q (aeval a (critical n D G))=0) :
    (∏ q ∈ T, q^(S q).card) ∣ ∏ i : orbits (graph n D G), (discr (AdjoinRoot i.val)).natAbs := by
  classical
  obtain ⟨gd,lc⟩ := graph_degree n D G dg
  apply Finset.prod_dvd_of_isRelPrime
  · intro a ha b hb ne
    exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes _ _ (prime a ha) (prime b hb) ne)
  · intro q hq
    let : Fact q.Prime := ⟨prime q hq⟩
    let : CharP (k q) q := charq q hq
    apply nonmonic_nodes q (ψ q) (S q) (inj q hq) _ (by rw [gd]; exact Nat.mul_pos (by omega) (Nat.succ_pos _)) (by
      rw [lc,Int.cast_pow,map_pow]; exact pow_ne_zero _ (unit q hq))
    intro a ha
    obtain ⟨z,d,zd⟩ := contact q hq a ha
    exact ⟨z,d,by rw [graph_derivative,map_mul,map_mul,zd,mul_zero]⟩

#print axioms graph_contacts
end FermatNonmonicContact
