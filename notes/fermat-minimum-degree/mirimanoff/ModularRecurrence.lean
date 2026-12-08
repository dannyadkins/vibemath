import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

namespace Mirimanoff

variable {A : Type*} [CommRing A]

/-- One step in Tzermias's recurrence for the unnormalized invariant polynomial,
evaluated at j. Shifting back is possible over any commutative ring. -/
def shift (j : A) : Equiv.Perm (A × A × A) where
  toFun s := (s.2.1, s.2.2, s.1 + (6*j-j^2-3)*s.2.1 + (2*j+3)*s.2.2)
  invFun s := (s.2.2 - (2*j+3)*s.2.1 - (6*j-j^2-3)*s.1, s.1, s.2.1)
  left_inv := by
    rintro ⟨a,b,c⟩
    dsimp
    congr 1
    ring
  right_inv := by
    rintro ⟨a,b,c⟩
    dsimp
    congr 1
    congr 1
    ring

def seed (j : A) : A × A × A := (0, 7, 13*(j+2))

theorem first_step (j : A) :
    shift j (seed j) = (7, 13*(j+2), 19*(j^2+7*j+3)) := by
  unfold shift seed
  dsimp
  congr 1
  congr 1
  ring

theorem second_step (j : A) :
    shift j (7, 13*(j+2), 19*(j^2+7*j+3)) =
      (13*(j+2), 19*(j^2+7*j+3), 25*j^3+375*j^2+630*j+100) := by
  unfold shift
  dsimp
  congr 1
  congr 1
  ring

/-- At arbitrarily large prime indices p = 1 + 6 k the recurrence has
zero first component, in any fixed finite ring. -/
theorem prime_returns [Finite A] (j : A) (bound : ℕ) :
    ∃ k : ℕ, (1+6*k).Prime ∧ bound < 1+6*k ∧
      (((shift j)^k) (seed j)).1 = 0 := by
  let h := orderOf (shift j)
  have hh : 0 < h := orderOf_pos _
  obtain ⟨p, hp, hpb, hcong⟩ := Nat.exists_prime_gt_modEq_one bound
    (show 6*h ≠ 0 from Nat.mul_ne_zero (by decide) hh.ne')
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_of_lt hp.one_lt)).mp hcong.symm
  have heq : 1 + 6*(h*v) = p := by
    rw [← Nat.mul_assoc, ← hv]
    omega
  refine ⟨h*v, heq ▸ hp, heq ▸ hpb, ?_⟩
  rw [pow_mul, show (shift j)^h = 1 from pow_orderOf_eq_one _, one_pow]
  rfl

#print axioms prime_returns
end Mirimanoff
