import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatConcentration

theorem more (t : ℤ) (ht : 2 ≤ t) :
    (t-1)*(8*t-7) < ( (3*t-1)/2 ) * (7*t-7-(3*t-1)/2) := by
  let r := (3*t-1)/2
  have h : 2*r = 3*t-1 ∨ 2*r = 3*t-2 := by unfold r; omega
  change _ < r * (7*t-7-r)
  rcases h with he|he <;> nlinarith [congrArg (fun a : ℤ => a*r) he,
    congrArg (fun a : ℤ => a*t) he]

/-- Existence of a nonzero combination for any linear coefficient map. -/
theorem relation {K : Type*} [Field K] {n m : ℕ} (h : m < n)
    (L : (Fin n → K) →ₗ[K] (Fin m → K)) : ∃ x, x ≠ 0 ∧ L x = 0 := by
  by_contra! fail
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    by_contra hn
    exact fail x hn hx
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  simp at hh
  omega

theorem rootCount (p t d l K : ℤ) (test : 2*(2*d-p)-K+18*t-12 ≤ 2*l) :
    2*(2*(d-K)-l)+3*K+2*(9*t-8)+4 ≤ 2*p := by omega

theorem uniquePole (r s i j e : ℤ) (large : i < r) (simple : e ≤ 1)
    (other : i ≤ j ∧ s ≤ r ∧ (i < j ∨ s < r)) :
    0 < 2*(r-i)+1-e ∧ 2*(s-j)+1 < 2*(r-i)+1-e := by omega

theorem cap (s t : ℕ) (ht : 2 ≤ t) :
    2 * (2 * min s (5*t-1) - 7) ≤ 5 * min (2*s) (4*(t-1)+1) := by
  simp only [min_def]
  split_ifs <;> omega

theorem reflection (p a c T K q N : ℤ)
    (bound : 2*T+3*K+2*N+4 ≤ 2*p)
    (ht : 0 ≤ T) (hn : 0 ≤ N) (size : a+c ≤ K) (nonneg : 0 ≤ c)
    (budget : q = N+1-p+2*a+c+T) :
    2*q+2+c ≤ a ∧ a+q < p := by omega

theorem swap (p A B C T N : ℤ)
    (bound : 2*T+3*(A+B+C)+2*N+4 ≤ 2*p)
    (order : 0 ≤ C ∧ C ≤ B ∧ B ≤ A) :
    N+1-p+A+2*B+T < 0 := by omega

theorem mass (p d K m T X b L : ℤ)
    (failure : 2*p-10 < 2*T+3*K)
    (total : T ≤ 2*(d-K)-m) (short : 2*T ≤ 2*m+4*X+5*(L-m))
    (prior : 2*L ≤ 2*(2*d-p)-K+18*b-12) :
    8*p-12*d+4*m-45*b+10 < 4*X := by omega

theorem parameters (p b : ℤ) (hp : 10000 < p)
    (lo : 36*(b-1)^2 ≤ p) (hi : p < 36*b^2) (hb : 1 ≤ b) :
    17 ≤ b ∧ 600*(b-1) ≤ p ∧ 9*b-8 ≤ (p-1)/2-3 := by
  have a : 17 ≤ b := by
    by_contra! lt
    have : b ≤ 16 := by omega
    nlinarith
  have h : 600*(b-1) ≤ p := by
    by_cases he : b = 17
    · omega
    · have : 18 ≤ b := by omega
      nlinarith
  omega

theorem few (p d b n : ℤ) (deg : 3*d ≤ 2*p) (hb : 17 ≤ b)
    (upper : p < 36*b^2)
    (cases : 2*n ≤ 7*b-8 ∨ 4*b*n ≤ 2*d-p+9*b-6) :
    2*n ≤ 7*(b-1) := by
  rcases cases with h|h
  · omega
  · by_contra! hn
    have : 0 < b * (2*n-7*(b-1)) := mul_pos (by omega) (by omega)
    nlinarith

theorem many (p d b X : ℤ) (deg : 20*d ≤ 13*p) (hb : 17 ≤ b)
    (lower : 600*(b-1) ≤ p) (bound : 8*p-12*d-45*b+10 < 4*X) :
    3*p < 100*X ∧ (8*d ≤ 5*p → p < 10*X) := by omega

theorem adaptive (p d s b n X : ℤ) (hs : 4 ≤ s)
    (range : 9*s ≤ p) (cutoff : b = (s+1)/2)
    (small : 2*n ≤ 7*b-8) (bound : 8*p-12*d-45*b+10 < 4*X)
    (total : X ≤ n*s) :
    9*b-8 ≤ (p-1)/2-3 ∧ 16*p-24*d < 14*s^2+27*s+25 := by
  have hn : 4*n ≤ 7*s-9 := by omega
  constructor
  · omega
  · have : 2*b ≤ s+1 := by omega
    nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ s by omega)]

theorem cluster (p d s : ℤ) (hp : 10000 < p) (hs : 0 ≤ s)
    (deg : 20*d ≤ 13*p) (bound : 16*p-24*d < 14*s^2+27*s+25) :
    p < 49*s^2 ∧ (8*d ≤ 5*p → p < 16*s^2) := by
  constructor
  · by_contra! h
    by_cases a : s ≤ 14
    · nlinarith
    · nlinarith
  · intro hd
    by_contra! h
    by_cases a : s ≤ 25
    · nlinarith
    · nlinarith

#print axioms more
#print axioms relation
#print axioms rootCount
#print axioms uniquePole
#print axioms cap
#print axioms reflection
#print axioms swap
#print axioms mass
#print axioms parameters
#print axioms few
#print axioms many
#print axioms adaptive
#print axioms cluster
end FermatConcentration
