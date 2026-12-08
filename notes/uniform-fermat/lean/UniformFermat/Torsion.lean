module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace UniformFermat
open Polynomial Module

private theorem six_and_five {K : Type*} [CommRing K] (a : K) (ha : a^2-a+1=0) :
    a^6=1 ∧ a^5=1-a := by
  constructor
  · linear_combination (a^4+a^3-a-1)*ha
  · linear_combination (a^3+a^2-1)*ha

private theorem prime_mod_six {p : ℕ} (hp : p.Prime) (h : 3 < p) : p%6 = 1 ∨ p%6 = 5 := by
  have h2 : ¬2 ∣ p := fun hd => (hp.eq_one_or_self_of_dvd _ hd).elim (by omega) (by omega)
  have h3 : ¬3 ∣ p := fun hd => (hp.eq_one_or_self_of_dvd _ hd).elim (by omega) (by omega)
  omega

private theorem pow_mod_six {K : Type*} [Monoid K] {x : K} (h : x^6=1) (p : ℕ) :
    x^p=x^(p%6) := by
  conv_lhs => rw [← Nat.mod_add_div p 6, pow_add, pow_mul, h, one_pow, mul_one]

/-- For all p>3 prime the same cyclotomic quadratic field gives a nonzero-coordinate point. -/
theorem quadratic_points {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (x y : K),
      finrank ℚ K = 2 ∧ x ≠ 0 ∧ y ≠ 0 ∧ x^p+y^p=1 ∧ x^6=1 ∧ y^6=1 := by
  let f := cyclotomic 6 ℚ
  let _ : Fact (Irreducible f) := ⟨cyclotomic.irreducible_rat (by decide)⟩
  let K := AdjoinRoot f
  let x : K := AdjoinRoot.root f
  let y : K := 1-x
  have hx : x^2-x+1=0 := by
    have hh := AdjoinRoot.eval₂_root f
    change Polynomial.eval₂ (AdjoinRoot.of f) x f = 0 at hh
    conv at hh => lhs; arg 3; rw [show f = X^2-X+1 from cyclotomic_six ℚ]
    simpa only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] using hh
  have hy : y^2-y+1=0 := by dsimp [y]; linear_combination hx
  obtain ⟨hx6,hx5⟩ := six_and_five x hx
  obtain ⟨hy6,hy5⟩ := six_and_five y hy
  refine ⟨K, inferInstance, inferInstance,x,y,?_,?_,?_,?_,hx6,hy6⟩
  · change finrank ℚ (ℚ[X] ⧸ Ideal.span {f}) = 2
    rw [finrank_quotient_span_eq_natDegree, natDegree_cyclotomic]
    decide
  · intro H
    simp [H] at hx6
  · intro H
    simp [H] at hy6
  · rw [pow_mod_six hx6 p, pow_mod_six hy6 p]
    rcases prime_mod_six hp h with h1 | h5
    · simp [h1,y]
    · rw [h5,hx5,hy5]
      simp [y]

/-- The powered coordinates of every complex torsion point satisfy the sixth cyclotomic polynomial. -/
theorem torsion_shape {x y : ℂ} {p : ℕ} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (eqn : x^p+y^p=1) : (x^p)^2-x^p+1=0 ∧ y^p=1-x^p := by
  let u := x^p
  have hv : y^p=1-u := by change y^p=1-x^p; linear_combination eqn
  have n1 : ‖u‖ = 1 := by simp [u, norm_pow, hx.norm_eq_one]
  have n2 : ‖1-u‖ = 1 := by rw [← hv,norm_pow,hy.norm_eq_one,one_pow]
  have q1 := Complex.sq_norm_sub_sq_re u
  have q2 := Complex.sq_norm_sub_sq_re (1-u)
  simp only [n1, n2, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at q1 q2
  have hr : 2*u.re = 1 := by nlinarith
  refine ⟨?_,hv⟩
  change u^2-u+1=0
  apply Complex.ext
  · simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith [congrArg (fun a : ℝ => a*u.re) hr]
  · simp only [pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im,
      Complex.zero_im, add_zero]
    nlinarith [congrArg (fun a : ℝ => a*u.im) hr]

/-- With one powered coordinate primitive of order six, every lift outside μ₆
generates a cyclotomic field of degree 2(p−1). -/
theorem nonstandard_coordinate_degree {K : Type} [Field K] [NumberField K] {a : K}
    {p : ℕ} (hp : p.Prime) (h : 3 < p) (h6 : IsPrimitiveRoot (a^p) 6) (ha : a^6 ≠ 1) :
    (minpoly ℚ a).natDegree = 2*(p-1) := by
  have hd : 6 ∣ orderOf a := h6.dvd_of_pow_eq_one _ (by rw [← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])
  have hu : orderOf a ∣ 6*p := orderOf_dvd_of_pow_eq_one (by rw [Nat.mul_comm, pow_mul, h6.pow_eq_one])
  obtain ⟨k,hk⟩ := hd
  rw [hk, Nat.mul_dvd_mul_iff_left (by decide : 0 < 6)] at hu
  have hkp := hp.eq_one_or_self_of_dvd _ hu
  have horder : orderOf a = 6*p := by
    rcases hkp with h1 | h1
    · rw [h1, mul_one] at hk
      exact False.elim (ha (hk ▸ pow_orderOf_eq_one a))
    · rwa [h1] at hk
  have primitive : IsPrimitiveRoot a (6*p) := horder ▸ IsPrimitiveRoot.orderOf a
  rw [← cyclotomic_eq_minpoly_rat primitive (by positivity), natDegree_cyclotomic]
  have hn : ¬p ∣ 6 := by
    intro hh
    have hsplit := hp.dvd_mul.mp (show p ∣ 2*3 from hh)
    rcases hsplit with h2 | h3
    · have := Nat.le_of_dvd (by decide : 0<2) h2
      omega
    · have := Nat.le_of_dvd (by decide : 0<3) h3
      omega
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hn).symm, Nat.totient_prime hp]
  rfl

/-- The large cyclotomic degree applies directly to solutions over every number field. -/
theorem other_torsion_degree {K : Type} [Field K] [NumberField K] {x y : K} {p : ℕ}
    (hp : p.Prime) (h : 3 < p) (eqn : x^p+y^p=1)
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (hex : x^6 ≠ 1 ∨ y^6 ≠ 1) :
    2*(p-1) ≤ finrank ℚ K := by
  let σ := (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace K))).embedding
  have aux (a b : K) (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) (hab : a^p+b^p=1)
      (hne : a^6 ≠ 1) : 2*(p-1) ≤ finrank ℚ K := by
    have he : (σ a)^p+(σ b)^p=1 := by simpa using congrArg σ hab
    have hh := (torsion_shape (σ.toMonoidHom.isOfFinOrder ha) (σ.toMonoidHom.isOfFinOrder hb) he).1
    have hq : (a^p)^2-a^p+1=0 := σ.injective (by simpa using hh)
    have hpr : IsPrimitiveRoot (a^p) 6 :=
      (isRoot_cyclotomic_iff_charZero (by decide : 0<6)).1 (by simpa [Polynomial.IsRoot, cyclotomic_six] using hq)
    rw [← nonstandard_coordinate_degree hp h hpr hne]
    exact minpoly.natDegree_le a
  rcases hex with he | he
  · exact aux x y hx hy eqn he
  · exact aux y x hy hx (by rwa [add_comm]) he

end UniformFermat
