import Pairs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision

/-! Combine distinct local expansions over an arbitrary commutative ring.
At finite precision a convergent local expansion needs only a polynomial. -/
namespace SmallPoints
open Uniformity.Jets Finset Polynomial Matrix
variable {I B K U R : Type*} [LinearOrder I] [Fintype I] [DecidableEq B]
    [Fintype B] [Fintype K] [Fintype U] [DecidableEq U] [CommRing R]

omit [DecidableEq B] in
theorem interpolate (x : B → R) (c : B → U) (m : ℕ)
    (separate : ∀ i j, c i ≠ c j → IsUnit (x i - x j))
    (f : U → R[X]) :
    ∃ g : R[X], ∀ v, (X - C (x v))^m ∣ g - f (c v) := by
  let parts := fun u => ∏ i ∈ univ.filter (fun i => c i = u), (X-C (x i))^m
  let J := fun u => Ideal.span ({parts u} : Set R[X])
  have co : Pairwise (Function.onFun IsCoprime J) := by
    intro i j ne
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    apply IsCoprime.prod_left
    intro a ha
    apply IsCoprime.prod_right
    intro b hb
    apply IsCoprime.pow
    apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    apply separate
    rwa [(mem_filter.mp ha).2,(mem_filter.mp hb).2]
  obtain ⟨g,hg⟩ := Ideal.exists_forall_sub_mem_ideal co f
  refine ⟨g, fun v => dvd_trans ?_ (Ideal.mem_span_singleton.mp (hg (c v)))⟩
  exact dvd_prod_of_mem _ (by simp)

theorem jetsTogether (l : I → B) (x : B → R) (c : B → U) (m : ℕ)
    (separate : ∀ i j, c i ≠ c j → IsUnit (x i - x j))
    (sizes : ∀ v, (univ.filter (fun i => l i = v)).card = m) (f : U → R[X]) :
    ∃ g : R[X], ∀ j, jet l x j g = jet l x j (f (c (l j))) := by
  obtain ⟨g,hg⟩ := interpolate x c m separate f
  refine ⟨g, fun j => ?_⟩
  have hj : orderAt l j < m := by
    rw [← sizes (l j)]
    apply card_lt_card
    constructor
    · exact filter_subset_filter _ (subset_univ _)
    · intro sub
      have bad := sub (show j ∈ univ.filter (fun i => l i = l j) by simp)
      simp [earlier] at bad
  obtain ⟨r,hr⟩ := hg (l j)
  have H := congrArg (fun h : R[X] => (taylor (x (l j)) h).coeff (orderAt l j)) hr
  simp only [taylor_mul,taylor_pow,taylor_X_sub_C,
    coeff_X_pow_mul',ite_eq_right (not_le.mpr hj)] at H
  rw [map_sub,coeff_sub] at H
  exact sub_eq_zero.mp H

theorem clusterDet (l : I → B) (x : B → R) (c : B → U) (f : I → U → R[X])
    (a b : K → B) (m : ℕ) (inj : Function.Injective b) (ne : ∀ k, a k ≠ b k)
    (separate : ∀ i j, c i ≠ c j → IsUnit (x i - x j))
    (sizes : ∀ v, (univ.filter (fun i => l i = v)).card = m)
    (ordered : ∀ k i j, l i = a k → l j = b k → i < j)
    (t : R) (close : ∀ k, t ∣ x (b k) - x (a k)) :
    t^(Fintype.card K*m*m) ∣
      (Matrix.of fun i j => jet l x j (f i (c (l j)))).det := by
  choose g hg using (fun i => jetsTogether l x c m separate sizes (f i))
  have eq : (Matrix.of fun i j => jet l x j (f i (c (l j)))) =
      (Matrix.of fun i j => jet l x j (g i)) := by
    ext i j
    exact (hg i j).symm
  rw [eq]
  exact paired l x g a b m inj ne sizes ordered t close

#check clusterDet
#print axioms interpolate
#print axioms jetsTogether
#print axioms clusterDet
end SmallPoints
