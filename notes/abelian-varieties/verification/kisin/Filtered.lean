import kisin.Contraction
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Submodule.Basic

/-!
A direct obstruction on the filtered special fibre. The projection need
only preserve two steps of the filtration. There is no second limit and
no assumption that the projection commutes with the grading operator.
-/
namespace IntegralFrobenius
namespace Filtered

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- For D = diag(0,0,1,1), the lower block triangular matrices. -/
def preserves (D x : A) : Prop := D * (x * D) = x * D

/-- The strictly lower block, regarded as a subspace. -/
def high (k : Type*) [Field k] [Algebra k A] (D : A) : Submodule k A where
  carrier := {x | D * x = x ∧ x * D = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    exact ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2, zero_add]⟩
  smul_mem' a x hx := by
    exact ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2, smul_zero]⟩

variable {D x y : A}

private theorem diff (hx : preserves D x) (hy : preserves D y) :
    preserves D (x - y) := by
  unfold preserves at *
  rw [sub_mul, mul_sub, hx, hy]

private theorem near (hy : y ∈ high k D) (x : A) : preserves D (comm x y) := by
  unfold preserves comm
  rw [sub_mul, mul_assoc x y D, hy.2, mul_zero, mul_sub, mul_zero,
    ← mul_assoc D (y*x) D, ← mul_assoc D y x, hy.1]

private theorem higher (hx : preserves D x) (hy : y ∈ high k D) :
    comm x y ∈ high k D := by
  unfold preserves at hx
  have left : D * (x*y) = x*y := by
    calc
      _ = D * ((x*D)*y) := by rw [mul_assoc x D y, hy.1]
      _ = _ := by rw [← mul_assoc D, hx, mul_assoc, hy.1]
  have right : y * (x*D) = 0 := by
    calc
      _ = y * (D * (x*D)) := by rw [hx]
      _ = 0 := by rw [← mul_assoc, hy.2, zero_mul]
  unfold comm
  exact ⟨by rw [mul_sub, left, ← mul_assoc D y x, hy.1],
    by rw [sub_mul, mul_assoc, hy.2, mul_zero, mul_assoc, right, sub_zero]⟩

private theorem reverseHigher (hy : preserves D y) (hx : x ∈ high k D) :
    comm x y ∈ high k D := by
  rw [show comm x y = -comm y x by unfold comm; rw [neg_sub]]
  exact (high k D).neg_mem (higher hy hx)

private theorem vanishes (hx : x ∈ high k D) (hy : y ∈ high k D) : x*y = 0 := by
  calc
    _ = x * (D*y) := by rw [hy.1]
    _ = _ := by rw [← mul_assoc, hx.2, zero_mul]

variable (P : A →ₗ[k] A) (D : A)

structure Compatible : Prop where
  zeroStep : ∀ x, preserves D x → preserves D (P x)
  oneStep : ∀ x, x ∈ high k D → P x ∈ high k D

/-- Commutation with the image of P raises the input filtration by one. -/
structure Raises (z : A) : Prop where
  all : ∀ x, preserves D (comm (P x) z)
  middle : ∀ x, preserves D x → comm (P x) z ∈ high k D
  top : ∀ x, x ∈ high k D → comm (P x) z = 0

theorem raisesHigh (h : Compatible P D) {z : A} (hz : z ∈ high k D) :
    Raises P D z where
  all x := near hz (P x)
  middle x hx := higher (h.zeroStep x hx) hz
  top x hx := by
    unfold comm
    rw [vanishes (h.oneStep x hx) hz, vanishes hz (h.oneStep x hx), sub_zero]

/-- Trace-dual matrix units have opposite weights. -/
def Opposite (k : Type*) [Field k] [Algebra k A] (D : A) (u v : Fin 16 → A) : Prop :=
  ∀ i, u i ∈ high k D ∨ v i ∈ high k D ∨ (preserves D (u i) ∧ preserves D (v i))

theorem contractionHigh (h : Compatible P D) (u v : Fin 16 → A)
    (dual : Opposite k D u v) {z : A} (hz : Raises P D z) :
    contracted P u v z ∈ high k D := by
  apply (high k D).smul_mem
  apply Submodule.sum_mem
  intro i _
  rcases dual i with hu | hv | ⟨hu,hv⟩
  · exact reverseHigher (hz.all _) (h.oneStep _ hu)
  · rw [hz.top _ hv]
    simp [comm]
  · exact higher (h.zeroStep _ hu) (hz.middle _ hv)

def errorTerm : A := (D - P D) + (D - P D) - 1

theorem raisesError (h : Compatible P D) (square : D*D = D)
    (idem : ∀ x, P (P x) = P x)
    (inv : ∀ x y, P (comm (P x) y) = comm (P x) (P y)) :
    Raises P D (errorTerm P D) := by
  have formula (x : A) :
      comm (P x) (errorTerm P D) =
        let b := comm (P x) D
        b - P b + (b - P b) := by
    dsimp only
    rw [inv]
    unfold errorTerm comm
    noncomm_ring
  constructor
  · intro x
    let b := comm (P x) D - P x
    have hb : preserves D b := by
      unfold preserves b comm
      rw [sub_mul, sub_mul, mul_assoc (P x) D, square, mul_assoc D (P x),
        mul_sub, mul_sub, ← mul_assoc D D, square]
      noncomm_ring
    have hr := diff hb (h.zeroStep b hb)
    have he : comm (P x) (errorTerm P D) = (b - P b) + (b - P b) := by
      rw [formula]
      unfold b
      rw [map_sub, idem]
      noncomm_ring
    rw [he]
    unfold preserves at *
    rw [add_mul, mul_add, hr]
  · intro x hx
    have hx' := h.zeroStep x hx
    unfold preserves at hx'
    have hb : comm (P x) D ∈ high k D := by
      unfold comm
      exact ⟨by rw [mul_sub, hx', ← mul_assoc D D, square],
        by rw [sub_mul, mul_assoc, square, mul_assoc, hx', sub_self]⟩
    rw [formula]
    exact (high k D).add_mem ((high k D).sub_mem hb (h.oneStep _ hb))
      ((high k D).sub_mem hb (h.oneStep _ hb))
  · intro x hx
    have hh := h.oneStep x hx
    rw [formula]
    dsimp only
    unfold comm
    rw [hh.1, hh.2, map_sub, map_zero, idem, sub_self, zero_add]

theorem errorHigh (h : Compatible P D) (u v : Fin 16 → A)
    (dual : Opposite k D u v) (two : (2 : k) ≠ 0) (three : (3 : k) ≠ 0)
    (tr : A →ₗ[k] k) (trOne : tr 1 = 4) (trD : tr D = 2)
    (trZero : ∀ x, tr (P x) = 0) (square : D*D = D)
    (idem : ∀ x, P (P x) = P x)
    (inv : ∀ x y, P (comm (P x) y) = comm (P x) (P y))
    (cert : ∀ z, let T := contracted P u v
      T (T (T z)) - (20 : k) • T (T z) + (108 : k) • T z - (144 : k) • z =
      ((-36 : k) * tr z) • (1 : A)) :
    errorTerm P D ∈ high k D := by
  have a := contractionHigh P D h u v dual (raisesError P D h square idem inv)
  have b := contractionHigh P D h u v dual (raisesHigh P D h a)
  have c := contractionHigh P D h u v dual (raisesHigh P D h b)
  have tz : tr (errorTerm P D) = 0 := by
    unfold errorTerm
    rw [map_sub, map_add, map_sub, trZero, trD, trOne]
    ring
  have eq := cert (errorTerm P D)
  dsimp only at eq
  rw [tz, mul_zero, zero_smul] at eq
  have mem : (144 : k) • errorTerm P D ∈ high k D := by
    rw [← sub_eq_zero.mp eq]
    exact (high k D).add_mem ((high k D).sub_mem c ((high k D).smul_mem _ b))
      ((high k D).smul_mem _ a)
  have nz : (144 : k) ≠ 0 := by
    rw [show (144 : k) = 2^4 * 3^2 by ring]
    exact mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ three)
  have mul := (high k D).smul_mem (144 : k)⁻¹ mem
  rwa [← mul_smul, inv_mul_cancel₀ nz, one_smul] at mul

theorem involution (square : D*D = D) (he : errorTerm P D ∈ high k D) :
    (P (D + D))^2 = 1 := by
  have heq : P (D + D) = D + D - 1 - errorTerm P D := by
    unfold errorTerm
    rw [map_add]
    noncomm_ring
  rw [heq, pow_two]
  simp only [sub_mul, mul_sub, add_mul, mul_add, vanishes he he, square,
    he.1, he.2, mul_one, one_mul]
  noncomm_ring

theorem excludeFiltered (h : Compatible P D) (u v : Fin 16 → A)
    (dual : Opposite k D u v) (two : (2 : k) ≠ 0) (three : (3 : k) ≠ 0)
    (tr : A →ₗ[k] k) (trOne : tr 1 = 4) (trD : tr D = 2)
    (trZero : ∀ x, tr (P x) = 0) (square : D*D = D)
    (idem : ∀ x, P (P x) = P x)
    (inv : ∀ x y, P (comm (P x) y) = comm (P x) (P y))
    (cert : ∀ z, let T := contracted P u v
      T (T (T z)) - (20 : k) • T (T z) + (108 : k) • T z - (144 : k) • z =
      ((-36 : k) * tr z) • (1 : A))
    (quartic : ∀ x, 100 * tr ((P x)^4) = 41 * (tr ((P x)^2))^2) : False := by
  have e := errorHigh P D h u v dual two three tr trOne trD trZero square idem inv cert
  have h₂ := involution P D square e
  have h₄ : (P (D+D))^4 = 1 := by
    rw [show 4 = 2 + 2 from rfl, pow_add, h₂, one_mul]
  have bad := quartic (D+D)
  rw [h₄, h₂, trOne] at bad
  apply pow_ne_zero 8 two
  calc
    (2 : k)^8 = 41 * 4^2 - 100 * 4 := by ring
    _ = 0 := sub_eq_zero.mpr bad.symm

#print axioms raisesHigh
#print axioms contractionHigh
#print axioms raisesError
#print axioms errorHigh
#print axioms involution
#print axioms excludeFiltered
end Filtered
end IntegralFrobenius
