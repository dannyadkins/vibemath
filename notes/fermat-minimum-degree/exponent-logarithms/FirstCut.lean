import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatFirstCut

/-- With k = 2t or k = 2t-1 and N = k(k+1)/2, there is exactly one
    more multiplier coefficient than there are cancellation constraints. -/
theorem dimensions (t N k : ℤ) (hN : 2*N = k*(k+1))
    (par : k = 2*t ∨ k = 2*t-1) :
    t*(N+1) - t*(k + t - (k%2)) =
      ((t-1)*(N+1) - t*(t-1)) + 1 := by
  rcases par with he|ho
  · have h : k % 2 = 0 := by omega
    rw [h, he]
    rw [he] at hN
    linarith
  · have h : k % 2 = 1 := by omega
    rw [h, ho]
    rw [ho] at hN
    linarith

/-- j is the first moment in the relation. If it is the final odd moment,
    no other moment occurs and that multiplier can be removed. -/
theorem previous (k j h r : ℤ) (top : j ≤ 2*k-1)
    (root : r ≤ 1) (last : j = 2*k-1 → r = 0)
    (nonneg : 0 ≤ h) (order : j < h → 2*(h-1-j)+1 ≤ r) :
    h ≤ 2*k-1 ∧ max 0 (2*h-2*k+1) ≤ h := by omega

theorem excess (h k : ℤ) (pos : 0 ≤ h) (hk : 1 ≤ k) :
    max 0 (2*h-2*k+1) ≤ h + max 0 (h-2*k+1) := by omega

theorem mass (p K d U m X M N : ℤ) (degree : d = K + m + M)
    (prior : 2*p < 2*U + 3*K + 2*N + 4)
    (cost : U ≤ m + M + X) :
    2*p - 2*d - K - 2*N - 4 < 2*X := by omega

theorem cubic (k h : ℤ) (hk : 0 ≤ k) (size : 2*k ≤ h) :
    27*k*(k-1)*(h-2*k+3) ≤ (h+3)^3 := by
  have eqn : (h+3)^3 - 27*k*(k-1)*(h-2*k+3) =
      (h+3-3*k)^2*(h+3+6*k) + 27*k*(h-2*k+3) := by ring
  have h₁ := mul_nonneg (sq_nonneg (h+3-3*k)) (by omega : 0 ≤ h+3+6*k)
  have h₂ := mul_nonneg (by omega : 0 ≤ 27*k) (by omega : 0 ≤ h-2*k+3)
  omega

theorem endpoint (h : ℤ) (hh : 8 ≤ h) :
    27*h*(h+2) ≤ 2*(h+3)^3 := by
  have eqn : 2*(h+3)^3 - 27*h*(h+2) = (2*h-9)*h^2 + 54 := by ring
  have hp := mul_nonneg (by omega : 0 ≤ 2*h-9) (sq_nonneg h)
  omega

theorem finish (h k x n N p d K : ℤ) (hk : 4 ≤ k) (hb : 2*k ≤ h)
    (prior : 2*p - 2*d - K - 2*N - 4 < 2*x)
    (roots : 4*n ≤ k*(k-1)) (hn : 2*N ≤ k*(k-1))
    (exc : x ≤ n * (h-2*k+1)) :
    54*(2*p-2*d-K-4) < (h+3)^3 := by
  have q := mul_le_mul_of_nonneg_right roots (by omega : 0 ≤ h-2*k+1)
  have hh := cubic k h (by omega) hb
  linarith

theorem allowance (p H b N K d : ℤ)
    (lo : 8 ≤ H) (bb : 2*b ≤ H) (hb : 4 ≤ b) (hn : 2*N = b*(b+1))
    (deficit : (H+3)^3 ≤ 54*(2*p-2*d-K-4)) :
    2*N ≤ 2*p-2*d-K-4 := by
  have eq := endpoint H lo
  have prod := mul_le_mul_of_nonneg_left bb (by omega : 0 ≤ 2*b+2)
  have prod' := mul_le_mul_of_nonneg_right (show 2*b+2 ≤ H+2 by omega) (by omega : 0 ≤ H)
  linarith

#print axioms dimensions
#print axioms previous
#print axioms excess
#print axioms mass
#print axioms cubic
#print axioms endpoint
#print axioms finish
#print axioms allowance

end FermatFirstCut

namespace FermatFirstCut

theorem wider (k a q N : ℤ) (hk : 4 ≤ k) (ha : 1 ≤ a) (nq : 0 ≤ q)
    (lo : 4*a*q ≤ 2*k-1) (hi : 2*k-1 < 4*a*(q+1))
    (hn : N = (a+3)*k) :
    2*k-1+2*q ≤ N ∧ k*(k+1)+2*q*(2*k+q) < 2*(q+1)*(N+1) := by
  have qk : q ≤ k := by nlinarith
  have m := mul_lt_mul_of_pos_right hi (show 0 < k by omega)
  constructor
  · nlinarith
  · rw [hn]
    nlinarith [mul_le_mul_of_nonneg_right qk nq]

theorem widerCap (k h a q : ℤ) (ha : 1 ≤ a)
    (cap : h ≤ 2*k-1+2*q) (lo : 4*a*q ≤ 2*k-1) (ph : 0 ≤ h) :
    2*a*max 0 (2*h-2*k+1) ≤ (2*a+1)*h := by
  rcases le_total h (2*k-1) with hl | hl
  · have hmax : max 0 (2*h-2*k+1) ≤ h := by omega
    nlinarith [mul_le_mul_of_nonneg_left hmax (by omega : 0 ≤ 2*a)]
  · rw [max_eq_right (show 0 ≤ 2*h-2*k+1 by omega)]
    nlinarith [mul_le_mul_of_nonneg_left cap (by omega : 0 ≤ 2*a)]

theorem widerMass (p d K m M U N T a X : ℤ) (ha : 1 ≤ a)
    (degree : d = K + m + M) (budget : N ≤ T)
    (prior : 2*p < 2*U + 3*K + 2*N + 4)
    (cost : 2*a*U ≤ 2*a*(m + M + X) + M) :
    2*a*(p-d-2-T)-a*K-M < 2*a*X := by
  have h : 2*p-2*d-4-2*T-K < 2*U-2*m-2*M := by omega
  linarith [mul_lt_mul_of_pos_left h (show 0 < a by omega)]

theorem noCut (x n b a p : ℤ) (hn : 0 ≤ n) (hb : 0 < b)
    (cost : (2*b+1)*n ≤ x) (size : x ≤ p) (root : p ≤ (a+3)*b^2) :
    2*n ≤ (a+3)*b := by
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_left h hb]

theorem ninety (p d K M T X : ℤ) (hp : 10000 < p)
    (deg : 10*d+5*K ≤ 9*p) (ht : 25*T ≤ p+375)
    (hm : M ≤ d) (hk : 0 ≤ K)
    (conc : 24*(p-d-2-T)-12*K-M < 24*X) : p < 50*X := by omega

#print axioms wider
#print axioms widerCap
#print axioms widerMass
#print axioms noCut
#print axioms ninety

end FermatFirstCut

namespace FermatFirstCut

theorem ceiling (p b : ℤ) (hp : 10000 < p) (hb : 1 ≤ b)
    (lo : 15*(b-1)^2 < p) (hi : p ≤ 15*b^2) :
    4 ≤ b ∧ 25*(15*b) ≤ p+375 ∧ 15*b ≤ (p-1)/2-3 := by
  have h25 : 25 ≤ b := by
    by_contra! h
    nlinarith
  have h375 : 25*(15*b) ≤ p+375 := by
    by_cases h : b = 25
    · omega
    · have : 26 ≤ b := by omega
      nlinarith
  omega

theorem wideCount (n p b : ℤ) (hp : 10000 < p) (hb : 1 ≤ b)
    (lo : 15*(b-1)^2 < p) (hi : p ≤ 15*b^2)
    (hn : 0 ≤ n) (count : 2*n ≤ 14*b ∨ (2*b+1)*n ≤ p) :
    n^2 ≤ 4*p := by
  have h25 : 25 ≤ b := by
    by_contra! h
    nlinarith
  rcases count with h|h
  · have hn' : n ≤ 7*b := by omega
    nlinarith
  · have hn' : 2*n ≤ 15*b := by
      by_contra! hh
      nlinarith [mul_lt_mul_of_pos_left hh (show 0 < b by omega)]
    nlinarith [mul_le_mul_of_nonneg_right hn' hn]

theorem maxMult (n p H X : ℤ) (hp : 10000 < p)
    (hn : n^2 ≤ 4*p) (hX : X ≤ n*H) (hx : p < 50*X) :
    p < 10000*H^2 := by
  have h := mul_le_mul_of_nonneg_right hn (sq_nonneg H)
  have h' : p < 50*(n*H) := by omega
  have h'' : p^2 < (50*(n*H))^2 := by nlinarith
  by_contra! hbad
  nlinarith [mul_le_mul_of_nonneg_left hbad (show 0 ≤ p by omega)]

#print axioms ceiling
#print axioms wideCount
#print axioms maxMult

end FermatFirstCut

namespace FermatFirstCut

theorem small (p g d U K m M : ℤ) (hp : 10000 < p) (hg : p = 2*g+1)
    (deg : d = K+m+M) (hk : 0 ≤ K) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (tiny : U ≤ m ∨ U ≤ m+2*M-7)
    (fails : 2*p < 2*U+3*K+10) :
    g+1 < d ∧ p-d-2 ≤ g-3 := by omega

theorem short (p d U K m M : ℤ) (deg : d = K+m+M)
    (size : 2*d+K ≤ 2*p-10) (cost : U ≤ m+M) :
    2*U+3*K+10 ≤ 2*p := by omega

#print axioms small
#print axioms short

end FermatFirstCut
