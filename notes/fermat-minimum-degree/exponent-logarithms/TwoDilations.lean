import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FermatTwoDilations

theorem dilationSize (p d c : ℤ) (nt : p < 5*(24*d+1))
    (size : c+d ≤ p-1) : c < 119*(p-c) := by omega

theorem logWindow (d p : ℤ) (big : 5*(d+1) ≤ p) :
    d+1 + 4*(d+1) ≤ p := by omega

theorem signRange (a p L : ℤ) (hp : 2^31 < p) (ha : 513 ≤ a) (loss : L ≤ 120) :
    3*171 ≤ min a (p-1-L) ∧ L+5 < 170 := by omega

variable {K : Type*} [Field K]

theorem mean (x y u v : K) :
    (x+y)*(x*u^2+y*v^2) - (x*u+y*v)^2 = x*y*(u-v)^2 := by ring

theorem variance (x y u v : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (total : x+y=1) (m : x*u+y*v=1) (m2 : x*u^2+y*v^2=1) :
    u=1 ∧ v=1 := by
  have h := mean x y u v
  rw [total, m, m2, one_pow, one_mul, sub_self] at h
  have eq := (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hx hy)
  have huv := sub_eq_zero.mp (sq_eq_zero_iff.mp eq)
  constructor
  · rw [← huv] at m
    linear_combination m-u*total
  · rw [huv] at m
    linear_combination m-v*total

theorem eta (u v : K) : (u-1)^2 =
    -(u-1)*(v-1) + (u+v-2)*(u-1) := by ring

theorem product (d e f g t z x : K) (rel : x^2 = z+t*x) :
    (1+z*d+x*e)*(1+z*f+x*g) =
      1+z*(d+f+z*d*f+e*g)+x*(e+g+z*(d*g+f*e)+t*e*g) := by
  linear_combination e*g*rel

theorem solvePair (a b n c d f g : K)
    (hn : n ≠ 0) (hd : d*n-2*c ≠ 0)
    (one : a+n*f-2*g=0) (two : b+c*f-d*g=0) :
    g=(n*b-c*a)/(n*d-2*c) ∧ f=(2*g-a)/n := by
  rw [mul_comm d n] at hd
  constructor
  · rw [eq_div_iff hd]
    linear_combination c*one - n*two
  · rw [eq_div_iff hn]
    linear_combination one

theorem determinant (n c d : K)
    (hc : 6*c=(n+2)*(n+1)*n) (hd : 2*d=(n+2)*(n+1)) :
    6*(n*d-2*c) = n*(n+1)*(n+2) := by
  linear_combination 3*n*hd - 2*hc

theorem impossible (u v t z : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (tr : t=u+v-2) (n : z= -(u-1)*(v-1)) (cert : 1+t-z = 0) :
    False := by
  apply mul_ne_zero hu hv
  linear_combination cert - tr + n

theorem bothZero (a b u v : K) (ha : a ≠ 0)
    (one : a+b=0) (two : a*u+b*v=0) : u=v := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show a*(u-v)=0 by linear_combination two-v*one)).resolve_left ha

theorem tailSize (a b p g L : ℤ) (ha : 513 ≤ a) (hp : p=2*g+1)
    (big : 2^31 < p) (loss : L ≤ 120) (small : a-1 < g)
    (h : a-1 + (a-1)/2 ≤ b) :
    a+11 ≤ min b (p-1-L) ∧ a+11 < 2*a := by omega

theorem oneCopy (p h a b : ℤ) (big : 0 < h) (ha : 0 < a) (hb : a < b)
    (odd : a%2=1 ∧ b%2=1)
    (div : h ∣ p-1) (da : h ∣ a) (db : h ∣ b) (bp : b < p-1) :
    3*h ≤ a ∨ (h=a ∧ 4*a ≤ p-1) := by
  obtain ⟨k,hk⟩ := da
  obtain ⟨l,hl⟩ := db
  obtain ⟨m,hm⟩ := div
  have k1 : 1 ≤ k := by
    by_contra! h
    have : a ≤ 0 := by nlinarith
    omega
  have m1 : k < l := by nlinarith
  have m2 : l < m := by nlinarith
  have nk : k ≠ 2 := by rintro rfl; omega
  have nl : l ≠ 2 := by rintro rfl; omega
  rcases eq_or_lt_of_le k1 with he | hgt
  · rw [← he, mul_one] at hk
    right
    constructor
    · exact hk.symm
    · have : 4 ≤ m := by omega
      nlinarith
  · left
    have : 3 ≤ k := by omega
    nlinarith

theorem smallRatios (n a : ℤ) (hn : 22 ≤ n) (size : a ≤ (n+1)^2) :
    100*a < 3*(53*n^2) := by nlinarith

theorem manyRatios (n a : ℤ) (hn : 100 ≤ n) (size : a ≤ (n+1)^2) :
    225*a < (26*n-30)^2 - 423*n^2 := by nlinarith

#print axioms dilationSize
#print axioms logWindow
#print axioms signRange
#print axioms mean
#print axioms variance
#print axioms eta
#print axioms product
#print axioms solvePair
#print axioms determinant
#print axioms impossible
#print axioms bothZero
#print axioms tailSize
#print axioms oneCopy
#print axioms smallRatios
#print axioms manyRatios

end FermatTwoDilations
