import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Confluent evaluation with arbitrary polynomial rows and repeated
nodes. Each node occurs as many times as the number of derivatives there.
The labels distinguish different clusters even when two values coincide.
This file does not formalize the arithmetic estimates or adelic theorems. -/
noncomputable section
open Polynomial Finset Matrix
namespace Uniformity.Jets
variable {R I B : Type*} [CommRing R] [LinearOrder I]

def omega (u : I → R) (s : Finset I) : R[X] := ∏ i ∈ s, (X - C (u i))

/-- Repeated monic division, with no field or noncollision hypothesis. -/
theorem expandNewton (u : I → R) (s : Finset I) (f : R[X]) :
    ∃ (a : I → R) (g : R[X]),
      f = (∑ i ∈ s, C (a i) * omega u (s.filter (· < i))) + omega u s * g := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, f, by simp [omega]⟩
  | insert x s hx ih =>
    obtain ⟨a,g,hg⟩ := ih
    obtain ⟨q,hq⟩ := (show X - C (u x) ∣ g - C (g.eval (u x)) from
      X_sub_C_dvd_sub_C_eval)
    have hn : x ∉ s := fun h => lt_irrefl _ (hx x h)
    let b := Function.update a x (g.eval (u x))
    refine ⟨b,q,?_⟩
    rw [Finset.sum_insert hn]
    have hh : (insert x s).filter (· < x) = s := by
      rw [filter_insert, ite_eq_right (lt_irrefl x), filter_true_of_mem hx]
    rw [hh,show b x = g.eval (u x) by simp [b]]
    have he : ∑ i ∈ s, C (b i) * omega u ((insert x s).filter (· < i)) =
        ∑ i ∈ s, C (a i) * omega u (s.filter (· < i)) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [filter_insert, ite_eq_right (not_lt.mpr (hx i hi).le),
        show b i = a i by simp [b,(hx i hi).ne]]
    rw [he,show omega u (insert x s) = (X - C (u x))*omega u s by
      exact prod_insert hn,hg]
    conv_lhs => rhs; rhs; rw [sub_eq_iff_eq_add.mp hq]
    ring

variable [Fintype I] [DecidableEq B]
def earlier (i : I) : Finset I := Finset.univ.filter (· < i)

def orderAt (l : I → B) (j : I) : ℕ :=
  ((earlier j).filter fun i => l i = l j).card

def jet (l : I → B) (x : B → R) (j : I) (f : R[X]) : R :=
  (taylor (x (l j)) f).coeff (orderAt l j)

/-- The predecessors at the same node give the exact Taylor order.
The other predecessors supply the cross differences. -/
theorem factorAt (l : I → B) (x : B → R) (j : I) :
    omega (x ∘ l) (earlier j) =
      (X - C (x (l j))) ^ orderAt l j *
        omega (x ∘ l) ((earlier j).filter fun i => l i ≠ l j) := by
  unfold omega orderAt
  rw [← prod_filter_mul_prod_filter_not (earlier j) (fun i => l i = l j)
       (fun i => X - C ((x ∘ l) i))]
  congr 1
  rw [← prod_const]
  exact prod_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]

theorem diagonal (l : I → B) (x : B → R) (j : I) :
    jet l x j (omega (x ∘ l) (earlier j)) =
     ∏ i ∈ (earlier j).filter (fun i => l i ≠ l j), (x (l j) - x (l i)) := by
  unfold jet
  rw [factorAt, taylor_mul, taylor_pow, taylor_X_sub_C, coeff_X_pow_mul',
      ite_eq_left le_rfl, tsub_self, taylor_coeff_zero]
  simp [omega,eval_prod]

theorem vanish (l : I → B) (x : B → R) (j : I) (s : Finset I)
    (hs : insert j (earlier j) ⊆ s) (q : R[X]) :
    jet l x j (omega (x ∘ l) s * q) = 0 := by
  have h : omega (x ∘ l) (insert j (earlier j)) ∣ omega (x ∘ l) s :=
    Finset.prod_dvd_prod_of_subset _ _ (fun i => X - C ((x ∘ l) i)) hs
  obtain ⟨r,hr⟩ := h
  have hj : j ∉ earlier j := by simp [earlier]
  rw [hr, show omega (x ∘ l) (insert j (earlier j)) =
      (X - C (x (l j))) * omega (x ∘ l) (earlier j) from prod_insert hj, factorAt]
  unfold jet
  simp only [taylor_mul,taylor_pow,taylor_X_sub_C]
  rw [← mul_assoc X (X ^ orderAt l j), ← pow_succ',
      mul_assoc, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega)]

/-- Confluent Vandermonde divisibility for all polynomials over any
commutative ring. In the equal-multiplicity case every pair of distinct
labels occurs exactly m² times in the displayed divisor, up to sign. -/
theorem confluent (l : I → B) (x : B → R) (f : I → R[X]) :
    (∏ j, ∏ i ∈ (earlier j).filter (fun i => l i ≠ l j),
            (x (l j) - x (l i))) ∣
       (Matrix.of fun i j => jet l x j (f i)).det := by
  let N : Matrix I I R :=
      Matrix.of fun i j => jet l x j (omega (x ∘ l) (earlier i))
  have ht : N.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    change jet l x j (omega _ (earlier i)) = 0
    rw [← mul_one (omega _ (earlier i))]
    apply vanish
    intro a ha
    simp only [earlier,mem_insert,mem_filter,mem_univ,true_and] at ha ⊢
    rcases ha with rfl|ha
    · exact hji
    · exact lt_trans ha hji
  have hd : N.det = ∏ j, ∏ i ∈ (earlier j).filter (fun i => l i ≠ l j),
            (x (l j) - x (l i)) := by
    rw [Matrix.det_of_isUpperTriangular ht]
    exact prod_congr rfl fun j _ => diagonal l x j
  choose a g h using (fun i => expandNewton (x ∘ l) univ (f i))
  have he : (Matrix.of fun i j => jet l x j (f i)) = Matrix.of a * N := by
    ext i j
    rw [Matrix.of_apply,h i]
    have hv := vanish l x j univ (subset_univ _) (g i)
    simp only [jet] at hv ⊢
    rw [map_add,coeff_add,hv,add_zero,map_sum,finsetSum_coeff,Matrix.mul_apply]
    refine sum_congr rfl ?_
    intro k _
    simp only [taylor_mul,taylor_C,coeff_C_mul,Matrix.of_apply,N,jet,earlier]
  rw [he,Matrix.det_mul,← hd]
  exact dvd_mul_left _ _

#print axioms confluent
end Uniformity.Jets

namespace Uniformity.Jets

/-- The cross product over two packets has the asserted exponent. -/
theorem crossMultiplicity {R : Type*} [CommMonoid R] (m n : ℕ) (z : R) :
    (∏ _i : Fin m, ∏ _j : Fin n, z) = z ^ (m*n) := by
  simp [pow_mul, Nat.mul_comm m n]

/-- Trace-dual extension of derivations. The cancellation hypothesis
is exactly the image of the separability tensor identity by applying
the difference of the basis connection and extended derivation. -/
theorem traceCorrection {A J : Type*} [CommRing A] [Fintype J]
    (a b : J → A) (z : A) (D nabla : A → A)
    (h1 : ∑ j, a j*b j = 1)
    (prodRule : ∀ u v, D (u*v) = D u*v + u*D v)
    (balanced : ∑ j, a j*(nabla (b j*z) - D (b j*z)) =
                 ∑ j, (z*a j)*(nabla (b j) - D (b j))) :
    D z = (∑ j, a j*nabla (b j*z)) - z*(∑ j, a j*nabla (b j)) := by
  have h := congrArg (fun x : A => x - ∑ j, (z*a j)*(nabla (b j)-D (b j))) balanced
  rw [sub_self, ← Finset.sum_sub_distrib] at h
  have aux (j : J) : a j*(nabla (b j*z)-D (b j*z)) -
         z*a j*(nabla (b j)-D (b j)) =
         a j*nabla (b j*z) - z*(a j*nabla (b j)) - (a j*b j)*D z := by
    rw [prodRule]; ring
  simp only [aux, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, h1, one_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- Exact different budget in base uniformizer units for the
coefficient prime. Avoid floating point and division. -/
theorem kummerGap (p e : ℤ) (he : 1 ≤ e) (hp : e+2 < p) :
    (e*p+p-1)*(p-1) > p*(e*(p-1)+e) := by
  nlinarith

/-- One packet above one unramified embedding gives the missing
boundary contribution, even for fractional parameter valuations. -/
theorem boundaryUnit (r : ℕ) (hr : 0 < r) (v : Fin r → ℚ)
    (h : ∀ i, 1 ≤ (r : ℚ)*v i) :
    1 ≤ ∑ i, v i := by
  have hp : 0 < (r : ℚ) := by exact_mod_cast hr
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at ha
  exact le_of_mul_le_mul_left ha hp

/-- Detect a bad squarefree product before paying for all primes. -/
theorem firstCross (u : List ℕ) (R : ℕ) (hR : 1 ≤ R)
    (h : ∀ p ∈ u, p ≤ R) (hb : R < u.prod) :
    ∃ v : List ℕ, v.Sublist u ∧ R < v.prod ∧ v.prod ≤ R^2 := by
  induction u with
  | nil => simp at hb; omega
  | cons a u ih =>
    by_cases hu : R < u.prod
    · obtain ⟨v,hv,hl,hr⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) hu
      exact ⟨v, hv.cons a, hl,hr⟩
    · refine ⟨a::u, List.Sublist.refl _,hb,?_⟩
      rw [List.prod_cons,pow_two]
      exact Nat.mul_le_mul (h a (by simp)) (le_of_not_gt hu)

#print axioms crossMultiplicity
#print axioms traceCorrection
#print axioms kummerGap
#print axioms boundaryUnit
#print axioms firstCross
end Uniformity.Jets
