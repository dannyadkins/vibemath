import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FiniteCrossing
variable {M D : ℕ}

/-- Move the high M-slot into the low M-slot by division.
    Both the invertibility and the bounds are independent of gcd(M,D). -/
def move (M D : ℕ) : Fin M × Fin D ≃ Fin D × Fin M :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm M D)).trans finProdFinEquiv.symm)

lemma move_formula (p : Fin M × Fin D) :
    (move M D p).2.val + M*(move M D p).1.val = p.2.val + D*p.1.val := by
  have h : finProdFinEquiv (move M D p) =
      (finCongr (Nat.mul_comm M D)) (finProdFinEquiv p) := by
    unfold move
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact congrArg Fin.val h

def balanced (M D : ℕ) :
    (Fin M × Fin D) × (Fin D × Fin M) ≃ (Fin D × Fin M) × (Fin M × Fin D) :=
  Equiv.prodCongr (move M D) (move M D).symm

lemma opposite_formula (p : Fin D × Fin M) :
    ((move M D).symm p).2.val + D*((move M D).symm p).1.val =
      p.2.val + M*p.1.val := by
  simpa using (move_formula ((move M D).symm p)).symm

/-- On the interior the inverse block rearrangement uses the original
    coarse address. No division by a parameter in the conclusion. -/
lemma address {L s h x q r : ℕ} (hd : D = M*L + s)
    (eqn : r + M*q = x + D*h) (hr : r < M)
    (interior : x+s*h < M*L) :
    L*h ≤ q ∧ q < L*(h+1) := by
  rw [hd] at eqn
  constructor
  · by_contra! hn
    have t := Nat.mul_le_mul_left M (show q+1 ≤ L*h from hn)
    nlinarith only [t, eqn, hr, Nat.zero_le x, Nat.zero_le (s*h)]
  · by_contra! hn
    have t := Nat.mul_le_mul_left M hn
    nlinarith only [t, eqn, interior, Nat.zero_le r]

/-- Residual rounding errors, after subtracting the indicated translation
    from the second register. -/
lemma residual {d m l s h g x z q y r c b x' z' : ℤ}
    (hd : d = m*l+s) (a : r + m*q = x+d*h)
    (e : y+d*g = c+m*z)
    (u : x' = m*(q-l*h)+b) (v : z' = l*h+(y-b)/m)
    (divisible : m ∣ y-b) :
    x'-x = s*h+b-r ∧ m*(z'-z)-d*(h-g) = -s*h+c-b := by
  have hdv := Int.mul_ediv_cancel' divisible
  rw [hd] at a e ⊢
  constructor
  · rw [u]
    linarith only [a]
  · rw [v]
    linarith only [hdv,e]

#print axioms move_formula
#print axioms opposite_formula
#print axioms address
#print axioms residual
end FiniteCrossing
