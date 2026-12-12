import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace FermatSparseInterval

variable {K : Type*} [Field K]

/-- The loss in the incomplete cusp chart is at most two. -/
theorem cusp (p g a d c : ℕ) (odd : p=2*g+1) (upper : g<a)
    (test : a ≤ 2*d+1) (count : c+d ≤ p-1) : c/(p-c) ≤ 2 := by
  have h : 0 < p-c := by omega
  have f : c < 3*(p-c) := by omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h).mpr f)

/-- Reflecting two successive equations eliminates the harmonic term. -/
theorem reflect (x y u h r s : K) (hr : r+s ≠ 0)
    (a : x+y*h=0) (b : -x+y*(h+r)=0)
    (c : u+y*(h+r)=0) (d : -u+y*(h+r+s)=0) :
    y=0 ∧ x=0 ∧ u=0 := by
  have e : y*(r+s)=0 := by linear_combination c + d - a - b
  have hy := (mul_eq_zero.mp e).resolve_right hr
  subst y
  simp_all

theorem reciprocals (m : K) (a : m ≠ 0) (b : m+1 ≠ 0) (c : 2*m+1 ≠ 0) :
    m⁻¹ + (m+1)⁻¹ ≠ 0 := by
  intro h
  field_simp at h
  apply c
  linear_combination h

/-- The simultaneous pigeonhole step, for an arbitrary choice of buckets. -/
theorem boxes {r N : ℕ} (bucket : Fin (N^r+1) → Fin r → Fin N) :
    ∃ i j, i < j ∧ bucket i = bucket j := by
  obtain ⟨a,b,h,ne⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket
    (by simp)
  rcases lt_or_gt_of_ne h with less|more
  · exact ⟨a,b,less,ne⟩
  · exact ⟨b,a,more,ne.symm⟩

/-- No run as long as the support can consist entirely of zero coefficients
when visiting the cosets in generator order. -/
theorem active {n : ℕ} (t c : Fin n → K) (distinct : Function.Injective t)
    (nonzero : c ≠ 0) (start : ℕ) (units : ∀ i, t i ≠ 0) :
    ∃ j : Fin n, ∑ i, c i * t i ^ (start+j.val) ≠ 0 := by
  by_contra! bad
  have hdet := Matrix.det_vandermonde_ne_zero_iff.mpr distinct
  have hz : (fun i => c i * t i ^ start) = 0 := by
    apply Matrix.eq_zero_of_vecMul_eq_zero hdet
    ext j
    simpa only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply,
        Pi.zero_apply, mul_assoc, pow_add] using bad j
  apply nonzero
  ext i
  exact (mul_eq_zero.mp (congrFun hz i)).resolve_right (pow_ne_zero _ (units i))

/-- A root of a two-term sum gives the same character ratio as every other. -/
theorem binomial (a b x y z w : K) (ha : a ≠ 0)
    (hx : a*x+b*y=0) (hz : a*z+b*w=0) : x*w=z*y := by
  apply mul_left_cancel₀ ha
  linear_combination w*hx-y*hz

/-- The interval estimate with a density lower bound and squared error. -/
theorem bound {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (t M E d p r e count : R) (hM : 0 ≤ M)
    (hd : 0 < d) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (density : 1 ≤ r*d) (upper : count ≤ M) (lower : d*t-count ≤ e)
    (energy : e^2 ≤ p*d*(1-d)) (cover : p*(r-1) ≤ E^2) :
    t ≤ r*M+E := by
  have h : e ≤ d*E := by
    have le : p*d*(1-d) ≤ (d*E)^2 := by
      have h1 := mul_le_mul_of_nonneg_left density (mul_nonneg hp hd.le)
      have h2 := mul_le_mul_of_nonneg_left cover (sq_nonneg d)
      nlinarith only [h1,h2]
    nlinarith only [energy.trans le, mul_nonneg hd.le hE]
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [h,lower,upper,mul_le_mul_of_nonneg_right density hM]

#print axioms cusp
#print axioms reflect
#print axioms reciprocals
#print axioms boxes
#print axioms active
#print axioms binomial
#print axioms bound
end FermatSparseInterval
