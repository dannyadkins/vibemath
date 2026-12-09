import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

namespace FermatCuspPencil
open Polynomial

/-- Remove the rational cusp from the section cut out by b(Y-Z)=aX.
The affine parameter T is Y/Z-1. -/
noncomputable def residual (p : ℕ) (a b : ℤ) : ℤ[X] :=
  C (a^p)*((X+1)^p).divX + C (b^p)*X^(p-1)

private theorem coefficient (p j : ℕ) (a b : ℤ) :
    (residual p a b).coeff j = a^p*(p.choose (j+1):ℤ) +
      b^p*(if j=p-1 then 1 else 0) := by
  simp only [residual,coeff_add,coeff_C_mul,coeff_divX,coeff_X_add_one_pow,coeff_X_pow]

private theorem primitive_eisenstein {P : Ideal ℤ} (hP : P.IsPrime) {f : ℤ[X]}
    (hf : f.IsEisensteinAt P) : f.primPart.IsEisensteinAt P := by
  have eqc (j) : f.coeff j = f.content*f.primPart.coeff j := by
    conv_lhs => rw [f.eq_C_content_mul_primPart,coeff_C_mul]
  have lead : f.leadingCoeff = f.content*f.primPart.leadingCoeff := by
    change f.coeff f.natDegree = f.content * f.primPart.coeff f.primPart.natDegree
    rw [f.natDegree_primPart]; exact eqc _
  have hc : f.content ∉ P := fun h => hf.leading (lead ▸ P.mul_mem_right _ h)
  refine ⟨fun h => hf.leading (lead ▸ P.mul_mem_left _ h),?_,?_⟩
  · intro j hj
    rw [f.natDegree_primPart] at hj
    exact (hP.mem_or_mem (eqc j ▸ hf.mem hj)).resolve_left hc
  · intro h
    exact hf.notMem (eqc 0 ▸ (P^2).mul_mem_left _ h)

/-- The entire degree p-1 residual section is irreducible over Q for every
prime p avoiding a(a+b). The coefficients can vary with p. -/
theorem residual_irreducible {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : ¬(p:ℤ) ∣ a) (hab : ¬(p:ℤ) ∣ a+b) :
    (residual p a b).natDegree = p-1 ∧
      Irreducible ((residual p a b).primPart.map (Int.castRingHom ℚ)) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := residual p a b
  have pos := hp.two_le
  have pi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have ln : ¬(p:ℤ) ∣ a^p+b^p := by
    intro d
    have eqn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    rw [Int.cast_add,Int.cast_pow,Int.cast_pow,ZMod.pow_card,ZMod.pow_card,← Int.cast_add] at eqn
    exact hab ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eqn)
  have top : f.coeff (p-1)=a^p+b^p := by
    simp [f,coefficient,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have deg : f.natDegree=p-1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      simp [f,coefficient,Nat.choose_eq_zero_of_lt (by omega : p<j+1),show j ≠ p-1 by omega]
    · rw [top]; exact fun h => ln (h ▸ dvd_zero _)
  let P := Ideal.span ({(p:ℤ)} : Set ℤ)
  have hP : P.IsPrime := (Ideal.span_singleton_prime pi.ne_zero).mpr pi
  have eis : f.IsEisensteinAt P := by
    refine ⟨?_,?_,?_⟩
    · rw [leadingCoeff,deg,top,Ideal.mem_span_singleton]
      exact ln
    · intro j hj
      rw [deg] at hj
      rw [Ideal.mem_span_singleton,coefficient]
      simp only [show j ≠ p-1 by omega,ite_false,mul_zero,add_zero]
      have hd := hp.dvd_choose_self (by omega : j+1 ≠ 0) (by omega : j+1<p)
      exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
    · intro h
      rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,coefficient] at h
      simp only [zero_add,Nat.choose_one_right,show 0 ≠ p-1 by omega,ite_false,mul_zero,add_zero] at h
      rw [pow_two,mul_comm (a^p),mul_dvd_mul_iff_left pi.ne_zero] at h
      exact ha (pi.dvd_of_dvd_pow h)
  refine ⟨deg,(IsPrimitive.Int.irreducible_iff_irreducible_map_cast f.isPrimitive_primPart).mp ?_⟩
  exact (primitive_eisenstein hP eis).irreducible hP f.isPrimitive_primPart (by
    rw [f.natDegree_primPart,deg]; omega)

/-- An actual noncuspidal Fermat point on any of these rational lines needs
field degree at least p-1. This conclusion has no height hypothesis. -/
theorem pencil_degree {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : ¬(p:ℤ) ∣ a) (hab : ¬(p:ℤ) ∣ a+b)
    (K : Type) [Field K] [NumberField K] (x y : K) (hy : y ≠ 1)
    (line : (b:K)*(y-1)=(a:K)*x) (ferm : x^p+y^p=1) :
    p-1 ≤ Module.finrank ℚ K := by
  obtain ⟨deg,irr⟩ := residual_irreducible hp ha hab
  let t := y-1
  let f := residual p a b
  have xt : x*(a:K) = t*(b:K) := by dsimp [t]; linear_combination -line
  have eqn : (a:K)^p*((t+1)^p-1)+(b:K)^p*t^p = 0 := by
    have powers := congrArg (fun u : K => u^p) xt
    simp only [mul_pow] at powers
    have ty : t+1=y := by dsimp [t]; ring
    rw [ty]
    linear_combination (a:K)^p*ferm-powers
  have ident : f*X = C (a^p)*((X+1)^p-1)+C (b^p)*X^p := by
    have shift := divX_mul_X_add ((X+1:ℤ[X])^p)
    simp [coeff_X_add_one_pow] at shift
    dsimp [f,residual]
    rw [add_mul,mul_assoc,mul_assoc,← pow_succ,Nat.sub_add_cancel hp.one_le]
    linear_combination C (a^p)*shift
  have z : aeval t f = 0 := by
    have h := congrArg (aeval t : ℤ[X] →ₐ[ℤ] K) ident
    simp only [map_mul,aeval_X,map_add,aeval_C,map_sub,map_one,map_pow] at h
    exact (mul_eq_zero.mp (h.trans eqn)).resolve_right (sub_ne_zero.mpr hy)
  have nf : f ≠ 0 := fun h => by change f.natDegree = _ at deg; rw [h,natDegree_zero] at deg; have := hp.two_le; omega
  have zp : aeval t f.primPart=0 := aeval_primPart_eq_zero nf z
  let g := f.primPart.map (Int.castRingHom ℚ)
  have zg : aeval t g=0 := by
    change aeval t (f.primPart.map (algebraMap ℤ ℚ)) = 0
    rw [aeval_map_algebraMap]; exact zp
  have assoc := (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ℚ) t)).associated_of_dvd
    irr (minpoly.dvd ℚ t zg)
  have bound := natDegree_le_of_dvd assoc.symm.dvd
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) t))
  rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)),f.natDegree_primPart,deg] at bound
  exact bound.trans (minpoly.natDegree_le t)

#print axioms residual_irreducible
#print axioms pencil_degree
end FermatCuspPencil
