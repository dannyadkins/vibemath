import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! A single denominator for a derivation at a vertical valuation.
No ramification index, residue separability or estimate for a different
is assumed. Both the trace and the matrices are the field constructions. -/
noncomputable section
namespace SmallPoints.Gauss
open Module Algebra Matrix
variable {K L I : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype I] [DecidableEq I]

structure Lift (K L : Type*) [Field K] [Field L] [Algebra K L] where
  d : K →+ K
  D : L →+ L
  leibniz : ∀ x y, D (x*y) = D x*y + x*D y
  res : ∀ t : K, D (algebraMap K L t) = algebraMap K L (d t)

variable (b : Basis I K L) (δ : Lift K L)

def connection : Matrix I I K := .of fun i j => b.repr (δ.D (b j)) i

lemma deriv_smul (t : K) (x : L) :
    δ.D (t • x) = δ.d t • x + t • (δ.D x) := by
  simp only [Algebra.smul_def, δ.leibniz, δ.res]

lemma deriv_coordinates (z : L) (i : I) :
    b.repr (δ.D z) i = δ.d (b.repr z i) +
      ∑ j, connection b δ i j * b.repr z j := by
  have h := congrArg δ.D (b.sum_repr z)
  rw [map_sum] at h
  have e : δ.D z = (∑ j, δ.d (b.repr z j) • b j) + ∑ j, b.repr z j • δ.D (b j) := by
    simpa only [deriv_smul,Finset.sum_add_distrib] using h.symm
  rw [e,map_add,map_sum,map_sum,Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply]
  simp [connection, Finsupp.single_apply, mul_comm]

theorem regular_matrix (z : L) :
    leftMulMatrix b (δ.D z) + leftMulMatrix b z * connection b δ =
      (leftMulMatrix b z).map δ.d + connection b δ * leftMulMatrix b z := by
  ext i j
  have e := deriv_coordinates b δ (z * b j) i
  rw [δ.leibniz,map_add,Finsupp.add_apply] at e
  have e' := congrFun (leftMulMatrix_mulVec_repr b z (δ.D (b j))) i
  rw [← e',mulVec,dotProduct] at e
  simpa only [Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,connection,of_apply,
    leftMulMatrix_eq_repr_mul] using e

theorem trace_formula (z y : L) :
    Algebra.trace K L (y * δ.D z) =
       Matrix.trace (leftMulMatrix b y * (leftMulMatrix b z).map δ.d) := by
  have h := congrArg (fun M => Matrix.trace (leftMulMatrix b y * M)) (regular_matrix b δ z)
  have com : leftMulMatrix b y * leftMulMatrix b z = leftMulMatrix b z * leftMulMatrix b y := by
    rw [← map_mul, ← map_mul,mul_comm]
  have eq : Matrix.trace (leftMulMatrix b y * (leftMulMatrix b z * connection b δ)) =
      Matrix.trace (leftMulMatrix b y * (connection b δ * leftMulMatrix b z)) := by
    rw [← mul_assoc,com,mul_assoc,trace_mul_comm, mul_assoc]
  simp only [mul_add,trace_add,eq] at h
  rw [trace_eq_matrix_trace b,map_mul]
  exact add_right_cancel h

structure Integral (b : Basis I K L) (δ : Lift K L) where
  S : Subring K
  V : Subring L
  val : ∀ x : L, x ∉ V → x⁻¹ ∈ V
  entries : ∀ x ∈ V, ∀ i j, leftMulMatrix b x i j ∈ S
  stable : ∀ x ∈ S, δ.d x ∈ S

theorem trace_integral (v : Integral b δ) {z y : L} (hz : z ∈ v.V) (hy : y ∈ v.V) :
    Algebra.trace K L (y * δ.D z) ∈ v.S := by
  rw [trace_formula b δ]
  apply v.S.sum_mem
  intro i _
  change (_ * _ : Matrix I I K) i i ∈ v.S
  rw [Matrix.mul_apply]
  exact v.S.sum_mem (fun j _ => v.S.mul_mem (v.entries y hy i j)
    (v.stable _ (v.entries z hz j i)))

theorem clear (v : Integral b δ) (c : K)
    (hc : (Fintype.card I) • c⁻¹ ∉ v.S) {z : L} (hz : z ∈ v.V) :
    algebraMap K L c * δ.D z ∈ v.V := by
  by_contra bad
  have h := trace_integral b δ v hz (v.val _ bad)
  have nz : δ.D z ≠ 0 := by
    intro eq
    simp [eq] at bad
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ nz,mul_one, ← map_inv₀,trace_algebraMap_of_basis b] at h
  exact hc h

theorem clear_iterate (v : Integral b δ) (c : K)
    (hc : (Fintype.card I) • c⁻¹ ∉ v.S) (h0 : δ.d c = 0)
    {z : L} (hz : z ∈ v.V) (n : ℕ) :
    algebraMap K L c ^ n * δ.D^[n] z ∈ v.V := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have hpow : ∀ m : ℕ, δ.D (algebraMap K L c ^ m) = 0 := by
      intro m
      induction m with
      | zero =>
        have e := δ.leibniz 1 1
        simp only [one_mul,mul_one] at e
        rw [pow_zero]
        exact add_left_cancel (e.symm.trans (add_zero _).symm)
      | succ m hi => rw [pow_succ,δ.leibniz,hi,δ.res,h0,map_zero,zero_mul,mul_zero,zero_add]
    have e := clear b δ v c hc ih
    rw [δ.leibniz,hpow,zero_mul,zero_add, ← mul_assoc,← pow_succ'] at e
    rw [Function.iterate_succ_apply']
    exact e

#print Lift
#print Integral
#check clear_iterate
#print axioms regular_matrix
#print axioms trace_formula
#print axioms clear
#print axioms clear_iterate
end SmallPoints.Gauss
