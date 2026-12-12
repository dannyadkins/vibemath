import frey_mazur.formal.Local
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
noncomputable section
open Matrix Module
namespace Coleman.Metric
variable {n r : ℕ} {R : Type} [Ring R]

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def hs (x : Sq n) : ℝ := ∑ i, ∑ j, x i j ^ 2

theorem hs_nonneg (x : Sq n) : 0 ≤ hs x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hs_pos {x : Sq n} (nz : x ≠ 0) : 0 < hs x := by
  obtain ⟨i,j,h⟩ : ∃ i j, x i j ≠ 0 := by
    by_contra! e
    exact nz (Matrix.ext e)
  exact (sq_pos_of_ne_zero h).trans_le
    ((Finset.single_le_sum (f := fun k => x i k ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, x l k ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)))

theorem hs_transpose (x : Sq n) : hs xᵀ = hs x := by
  simp only [hs,transpose_apply]
  exact Finset.sum_comm

theorem hs_formula (x : Sq n) : trace (x * xᵀ) = hs x := by
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,hs,sq]

theorem hs_submul (x y : Sq n) : hs (x*y) ≤ hs x * hs y := by
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, x i k ^ 2) * (∑ k, y k j ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [Matrix.mul_apply]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun k => x i k) (fun k => y k j)
    _ = hs x * hs y := by
      simp_rw [← Finset.mul_sum,← Finset.sum_mul]
      exact congrArg (hs x * ·) (Finset.sum_comm (f := fun j k => y k j ^ 2))

theorem hs_cs (x y : Sq n) : trace (x*y) ^ 2 ≤ hs x * hs y := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : Fin n × Fin n => x a.1 a.2) (fun a => y a.2 a.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  rw [Finset.sum_comm (f := fun i j => y j i ^ 2)] at e
  simpa only [trace,diag_apply,Matrix.mul_apply,hs] using e

#print axioms hs_submul
#print axioms hs_cs

/-- The real representation is written in orthonormal coordinates. -/
structure Orth (T : R →+ ℤ) (dag : R →+ R) (w : R →+* Sq n) : Prop where
  inj : Function.Injective w
  adjoint : ∀ x, w (dag x) = (w x)ᵀ
  compare : ∀ x, trace (w x) = (T x : ℝ)

def norm2 (T : R →+ ℤ) (dag : R →+ R) (x : R) := (T (x * dag x)).natAbs

variable {T : R →+ ℤ} {dag : R →+ R} {w : R →+* Sq n}
    (H : Orth T dag w)

include H

theorem formula (x : R) : hs (w x) = (T (x * dag x) : ℝ) := by
  rw [← H.compare,map_mul,H.adjoint,hs_formula]

theorem cast_norm (x : R) : (norm2 T dag x : ℝ) = hs (w x) := by
  unfold norm2
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,← formula H,abs_of_nonneg (hs_nonneg _)]

theorem norm_one : norm2 T dag 1 = n := by
  have e := cast_norm H 1
  rw [map_one,← hs_formula,transpose_one,one_mul,trace_one,Fintype.card_fin] at e
  exact_mod_cast e

theorem positive {X : Type} [AddCommGroup X] [Module ℚ X]
    (e : R →+ X) (inj : Function.Injective e) :
    Local.Positive e (norm2 T dag) T dag := by
  refine ⟨inj,?_,?_,?_,?_,?_⟩
  · intro x y
    apply Int.cast_injective (α := ℝ)
    rw [← H.compare,← H.compare,map_mul,map_mul,trace_mul_comm]
  · intro x hx
    have p := hs_pos (x := w x) (fun he => hx (H.inj (he.trans (map_zero w).symm)))
    rw [formula H] at p
    exact_mod_cast p
  · intro x
    apply Nat.cast_injective (R := ℝ)
    rw [cast_norm H,cast_norm H,H.adjoint,hs_transpose]
  · intro b x y hx hy
    have sx : hs (w x) ≤ (b : ℝ) := (cast_norm H x).symm.trans_le (by exact_mod_cast hx)
    have sy : hs (w y) ≤ (b : ℝ) := (cast_norm H y).symm.trans_le (by exact_mod_cast hy)
    have a := (hs_cs (w x) (w y)).trans (mul_le_mul sx sy (hs_nonneg _) (Nat.cast_nonneg _))
    rw [← map_mul,H.compare,← sq,← sq_abs] at a
    have q : |(T (x*y) : ℝ)| ≤ (b : ℝ) := le_of_sq_le_sq a (Nat.cast_nonneg b)
    exact_mod_cast q
  · intro x y
    have a := hs_submul (w x) (w y)
    rw [← map_mul,← cast_norm H,← cast_norm H,← cast_norm H] at a
    exact_mod_cast a

#print axioms positive

omit H

abbrev RatSpace (r : ℕ) := Fin r → ℚ

def rat (b : Basis (Fin r) ℤ R) : R →+ RatSpace r where
  toFun x j := b.coord j x
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp

theorem rat_inj (b : Basis (Fin r) ℤ R) : Function.Injective (rat b) := by
  intro x y e
  apply Orders.ext_coord b
  intro j
  exact Int.cast_injective (α := ℚ) (congrFun e j)

theorem of_basis {rBound start coeff U : ℕ} (b : Basis (Fin r) ℤ R)
    (w : R →+* Sq n) (hw : Orth T dag w)
    (hr : r ≤ rBound) (hn : n ≤ start)
    (levels : Local.AllPrimes (rat b) (norm2 T dag) T dag coeff U) :
    Local.Presented rBound start coeff U T := by
  refine ⟨RatSpace r,inferInstance,inferInstance,inferInstance,rat b,norm2 T dag,dag,
    positive hw _ (rat_inj b),?_,?_,(norm_one hw).trans_le hn,levels⟩
  · simpa only [RatSpace,finrank_pi,Fintype.card_fin] using hr
  · simp only [RatSpace,finrank_pi,Fintype.card_fin]
    exact ⟨b⟩

theorem rank_basis (ρ : R →+* AV.Rect n n) (inj : Function.Injective ρ) :
    ∃ r : ℕ, r ≤ n^2 ∧ Nonempty (Basis (Fin r) ℤ R) := by
  obtain ⟨s,⟨b⟩⟩ := AV.matrix_basis ρ.toAddMonoidHom inj
  let _ := Module.Free.of_basis b
  let _ := Module.Finite.of_basis b
  have e := LinearMap.finrank_le_finrank_of_injective
    (f := ρ.toAddMonoidHom.toIntLinearMap) inj
  rw [Module.finrank_eq_card_basis b,Fintype.card_fin] at e
  refine ⟨s,e.trans ?_,⟨b⟩⟩
  simp only [AV.Rect,Module.finrank_matrix,Module.finrank_self,Fintype.card_fin]
  exact le_of_eq (by ring)

#print axioms of_basis
#print axioms rank_basis
end Coleman.Metric
end
