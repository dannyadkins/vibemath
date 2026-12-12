import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace FermatPoweredRatios

variable {R : Type*} [CommRing R]

def D (t : R) : ℕ → R
  | 0 => 2
  | 1 => t
  | n+2 => t*D t (n+1) - D t n

theorem D_next (e : R) (j : ℕ) : D e (j+2) = e*D e (j+1) - D e j := by rw [D]

def pair (e a b : R) := a^2+e*a*b+b^2

def err (e a b : R) (n : ℕ) := (a^2)^n+(b^2)^n-(a*b)^n*D (-e) n

theorem divides_err (e a b : R) (n : ℕ) : pair e a b ∣ err e a b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [err,D]; ring_nf; simp
    | 1 => convert dvd_refl (pair e a b) using 1; unfold err pair; rw [D]; ring
    | j+2 =>
      have h : err e a b (j+2) =
          (a^2+b^2)*err e a b (j+1) - (a*b)^2*err e a b j +
          pair e a b*((a*b)^(j+1)*D (-e) (j+1)) := by
        unfold err pair
        rw [D_next (-e) j]
        simp only [pow_add, pow_one]
        ring
      rw [h]
      obtain ⟨x, hx⟩ := ih (j+1) (by omega)
      obtain ⟨y, hy⟩ := ih j (by omega)
      rw [hx,hy]
      refine ⟨(a^2+b^2)*x-(a*b)^2*y+(a*b)^(j+1)*D (-e) (j+1), ?_⟩
      ring

theorem neg_D (e : R) (n : ℕ) : D (-e) n = (-1)^n * D e n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [D]
    | 1 => simp [D]
    | j+2 =>
      rw [D_next (-e) j, D_next e j, ih (j+1) (by omega), ih j (by omega)]
      simp only [pow_add, pow_one]
      ring

theorem pair_dvd (e a b : R) {p : ℕ} (hp : Odd p) :
    pair e a b ∣ pair (D e p) (a^p) (b^p) := by
  convert divides_err e a b p using 1
  unfold pair err
  rw [neg_D, hp.neg_one_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [Nat.mul_comm p 2]
  ring

def H (e a b c : R) := pair e a b * pair e b c * pair e c a

/-- After powering, the symmetric sum vanishes. The cubic is consequently
a linear combination of two fixed polynomials. This divisibility counts
repeated roots without assuming any separability. -/
theorem line_pencil (e a b c : R) {p : ℕ} (hp : Odd p)
    (hf : a^p+b^p+c^p=0) :
    H e a b c ∣ (D e p-2)*(a^p*b^p+b^p*c^p+c^p*a^p)^3 +
      (D e p-1)^3*(a^p*b^p*c^p)^2 := by
  have collapse (x y z u : R) (eq : x+y+z=0) :
      H u x y z = (u-2)*(x*y+y*z+z*x)^3 + (u-1)^3*(x*y*z)^2 := by
    have hz : z = -(x+y) := by linear_combination eq
    rw [hz]
    unfold H pair
    ring
  rw [← collapse _ _ _ _ hf]
  exact mul_dvd_mul (mul_dvd_mul (pair_dvd e a b hp) (pair_dvd e b c hp))
    (pair_dvd e c a hp)

#print axioms divides_err
#print axioms pair_dvd
#print axioms line_pencil

end FermatPoweredRatios
