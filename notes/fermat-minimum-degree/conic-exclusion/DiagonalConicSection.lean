import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

namespace FermatDiagonalConicSection
open Polynomial

/-- Eliminant in the ratio of the two affine Fermat coordinates. -/
noncomputable def eliminant (p : ℕ) (a b c : ℤ) : ℤ[X] :=
  C (c^p)*(1+X^p)^2-(C a*X^2+C b)^p

theorem eval_section {K : Type*} [Field K] (p : ℕ) (a b c : ℤ) (t : K) :
    aeval t (eliminant p a b c)=(c:K)^p*(1+t^p)^2-((a:K)*t^2+b)^p := by
  simp [eliminant]

/-- Oddness recovers the scale in the original field. This also excludes
spurious roots at simultaneous zeros of the two denominators. -/
theorem recover {K : Type*} [Field K] (m : ℕ) (R S c : K) (hr : R≠0) (hs : S≠0) (hc : c≠0) :
    c^(2*m+1)*S^2=R^(2*m+1) ↔
      ∃! y : K, R*y^2=c ∧ S*y^(2*m+1)=1 := by
  have uniq (y : K) (h : R*y^2=c ∧ S*y^(2*m+1)=1) :
      y=R^m/(c^m*S) := by
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hc) hs)).mpr
    rw [← h.1,mul_pow,← pow_mul]
    linear_combination (norm := (simp only [pow_succ]; ring_nf)) R^m*h.2
  constructor
  · intro eq
    let y := R^m/(c^m*S)
    have sy : R*y^2=c := by
      dsimp [y]
      rw [div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hc) hs)),
        mul_pow,← pow_mul,← pow_mul]
      rw [Nat.mul_comm m 2]
      linear_combination (norm := (simp only [pow_succ]; ring_nf)) -eq
    have power := congrArg (fun z : K => z^m) sy
    simp only [mul_pow,← pow_mul] at power
    have py : S*y^(2*m+1)=1 := by
      have id : y*(c^m*S)=R^m := div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hc) hs)
      apply mul_left_cancel₀ (pow_ne_zero m hr)
      calc
        R^m*(S*y^(2*m+1)) = (R^m*y^(2*m))*S*y := by rw [pow_succ]; ring
        _ = R^m*1 := by rw [power]; linear_combination id
    exact ⟨y,⟨sy,py⟩,fun z hz => uniq z hz⟩
  · rintro ⟨y,h,_⟩
    calc
      c^(2*m+1)*S^2 = R^(2*m+1)*(S*y^(2*m+1))^2 := by rw [← h.1,mul_pow]; ring
      _ = R^(2*m+1) := by rw [h.2]; ring

/-- The nondegenerate roots parametrize actual Fermat points on the conic.
Both directions take place over the given field, for every odd exponent. -/
theorem ratio_equivalence {K : Type*} [Field K] (m : ℕ) (a b c : ℤ) (t : K)
    (hr : (a:K)*t^2+b≠0) (hs : 1+t^(2*m+1)≠0) (hc : (c:K)≠0) :
    aeval t (eliminant (2*m+1) a b c)=0 ↔
      ∃! y : K, (a:K)*(t*y)^2+(b:K)*y^2=c ∧ (t*y)^(2*m+1)+y^(2*m+1)=1 := by
  rw [eval_section,sub_eq_zero,recover m _ _ _ hr hs hc]
  congr! 2 with y
  rw [mul_pow,mul_pow]
  constructor <;> rintro ⟨h,k⟩ <;> constructor
  · linear_combination h
  · linear_combination k
  · linear_combination h
  · linear_combination k

/-- All nontrivial critical ratios belong to one binomial family. The
derivative is evaluated for the original eliminant, allowing multiple poles. -/
theorem derivative_identity (n : ℕ) (a b c : ℤ) :
    let p := n+2
    let R := C a*X^2+C b
    let S := 1+X^p
    R*(eliminant p a b c).derivative-(p:ℤ[X])*R.derivative*eliminant p a b c =
      2*(p:ℤ[X])*C (c^p)*X*S*(C b*X^n-C a) := by
  dsimp only
  simp only [eliminant,derivative_sub,derivative_add,derivative_mul,derivative_one,derivative_C,
    derivative_X,derivative_pow_succ,zero_add,add_zero,zero_mul,mul_one,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,C_add,C_1,C_eq_natCast]
  ring_nf

theorem critical_value {K : Type*} [Field K] (n : ℕ) (a b c : ℤ) (t : K)
    (root : (b:K)*t^n=a) :
    let R := (a:K)*t^2+b
    let S := 1+t^(n+2)
    (b:K)*S=R ∧ aeval t (eliminant (n+2) a b c) =
      S^2*((c:K)^(n+2)-(b:K)^2*R^n) := by
  dsimp only
  have eqn : (b:K)*(1+t^(n+2))=(a:K)*t^2+b := by rw [pow_add,← root]; ring
  refine ⟨eqn,?_⟩
  rw [eval_section,pow_add ((a:K)*t^2+b),← eqn]
  ring

/-- On x²+r y²=1 the critical target is exactly a power of a translated
radical, and the radical satisfies vⁿ=r^(n+2). -/
theorem translated_power {K : Type*} [Field K] (n : ℕ) (r t : K) (rt : r*t^n=1) (ht : t≠0) :
    let v := r/t^2
    v^n=r^(n+2) ∧ r^2*(t^2+r)^n=(1+v)^n := by
  have rn : r≠0 := fun e => by simp [e] at rt
  have tn : t^n=r⁻¹ := by apply (mul_left_cancel₀ rn); rw [rt,mul_inv_cancel₀ rn]
  dsimp only
  constructor
  · rw [div_pow,pow_right_comm,tn,inv_pow,div_inv_eq_mul,pow_add]
  · have eqn : t^2+r=t^2*(1+r/t^2) := by field_simp
    rw [eqn,mul_pow,pow_right_comm,tn]
    field_simp

#print axioms ratio_equivalence
#print axioms derivative_identity
#print axioms critical_value
#print axioms translated_power
end FermatDiagonalConicSection
