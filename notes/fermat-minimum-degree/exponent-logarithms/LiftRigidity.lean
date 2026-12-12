import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatLift

section Newton
variable {R : Type*} [CommRing R]

private theorem product_dvd (p : R) (x : ℕ → R)
    (h : ∀ i, p ∣ x i) (L : List ℕ) : p ^ L.length ∣ (L.map x).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_dvd_mul (h i) ih

/-- In a monomial in the Newton power sum, all factors are divisible
by p and one difference gains another n digits. -/
theorem monomial (p : R) (n : ℕ) (x y : ℕ → R)
    (hx : ∀ i, p ∣ x i) (hy : ∀ i, p ∣ y i)
    (hd : ∀ i, p^(n+1) ∣ x i - y i) (L : List ℕ) :
    p ^ (n + L.length) ∣ (L.map x).prod - (L.map y).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have a := mul_dvd_mul (hd i) (product_dvd p x hx L)
    have b := mul_dvd_mul (hy i) ih
    rw [← pow_add, show n + 1 + L.length = n + (L.length + 1) by omega] at a
    rw [← pow_succ', show n + L.length + 1 = n + (L.length + 1) by omega] at b
    convert dvd_add a b using 1
    ring

theorem weight (s : ℕ) (L : List ℕ) (h : ∀ i ∈ L, i ≤ s) :
    L.sum ≤ s * L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.sum_cons, List.length_cons, Nat.mul_succ, add_comm]
    exact Nat.add_le_add (ih (fun i hi => h i (by simp [hi]))) (h a (by simp))

end Newton

/-- For l ≥ 2p the nonconstant coefficients of the local graph lose
at most f digits and the integral loses b. -/
theorem graph_tail (l p s f b : ℕ) (size : 2*s+1 ≤ p) (big : 2*p ≤ l)
    (graph : (p-1)*f ≤ l-2) (denom : 2*p*b ≤ l) :
    s*(f+b+1) < l := by
  have a := Nat.mul_le_mul_right f (show 2*s ≤ p-1 by omega)
  have c := Nat.mul_le_mul_right b (show 4*s ≤ 2*p by omega)
  nlinarith only [size,big,graph,denom,a,c,Nat.sub_le l 2]

theorem cusp_tail (p j s b : ℕ) (size : s+2 ≤ p) (big : p ≤ j+1)
    (denom : (p-1)*b ≤ j) : s*(j+b+1) < p*j := by
  have a := Nat.mul_le_mul_right b (show s ≤ p-1 by omega)
  have c := Nat.mul_le_mul_right j size
  nlinarith only [size,big,denom,a,c]

/-- R is the total weight at prime-field torus nodes, N their number,
U is the number at the remaining torus nodes. -/
theorem poles (p A B C R N U : ℕ) (count : N ≤ R)
    (degree : A+B+C+R+U+2 ≤ p)
    (strict : A=0 → A+B+C+R+U+3 ≤ p) :
    (A-1)+B+C+(R-N)+U < p-2-N := by omega

theorem large_cusp (p g A B C h L i : ℕ) (hp : p = 2*g+1)
    (big : g < A) (pair : 2 ≤ h) (deg : A+B+C+2*h+2 ≤ p)
    (cost : L+A+2 = p) (t : i < L) :
    L ≤ g-2 ∧ 2*h ≤ L ∧ B+4 ≤ L ∧ C+4 ≤ L ∧ A-1+(2+i) ≤ p-2 := by omega

theorem split_or_full (p g a b h n : ℕ) (hp : p=2*g+1) (gt : 11 ≤ p)
    (deg : a + 2*h + n + 2 ≤ p) (even : 2*b=n)
    (bound : n=0 ∨ 6 ≤ n) (choice : n=0 ∨ n+5=p ∨ n+7=p) :
    h ≤ g-1 ∧ (a=0 → a+2*h+n+3 ≤ p) ∧
    (n+5=p → h ≤ 1) ∧ (n+7=p → h ≤ 2) ∧
    (n ≠ 0 → p-2 < 2*n) := by omega

/-- The specialization of B₀ at the omitted arguments gives a
negative identity matrix. -/
theorem omitted (K : Type*) [Field K] [Fintype K]
    (s : Finset K) (c : K → K)
    (h : ∀ u ∈ s, ∑ x ∈ s, c x * ((u-x)^(Fintype.card K-1)-1) = 0) :
    ∀ u ∈ s, c u = 0 := by
  classical
  intro u hu
  specialize h u hu
  rw [Finset.sum_eq_single_of_mem u hu] at h
  · have hsize := Fintype.one_lt_card (α := K)
    have ne : Fintype.card K - 1 ≠ 0 := by omega
    simpa [zero_pow ne] using h
  · intro x _ hxu
    rw [FiniteField.pow_card_sub_one_eq_one (u-x) (sub_ne_zero.mpr (Ne.symm hxu)),
      sub_self, mul_zero]

#print axioms monomial
#print axioms weight
#print axioms graph_tail
#print axioms cusp_tail
#print axioms poles
#print axioms large_cusp
#print axioms split_or_full
#print axioms omitted
end FermatLift
