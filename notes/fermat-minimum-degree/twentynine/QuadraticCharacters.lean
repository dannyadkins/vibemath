import Lean.Elab.Tactic.Omega

namespace FermatQuadratic

/-- Identifying a character on all logarithm coordinates from its values on
the doubling generators and its value beyond the last coordinate. -/
theorem doubling_unique (g : Nat) (C A : Nat → Bool)
    (tail : ∀ i, g < i → C i = A i)
    (step : ∀ i, 0 < i → (C i ^^ C (2*i)) = (A i ^^ A (2*i))) :
    ∀ i, 0 < i → C i = A i := by
  have cutoff : ∀ n i : Nat, 0 < i → g < i+n → C i = A i := by
    intro n
    induction n with
    | zero =>
      intro i _ hi
      exact tail i (by omega)
    | succ n ih =>
      intro i hi bound
      have bigger : C (2*i) = A (2*i) := ih (2*i) (by omega) (by omega)
      have same := step i hi
      rw [bigger] at same
      exact Bool.xor_left_inj.mp same
  exact fun i hi => cutoff (g+1) i hi (by omega)

/-- The two torus trace sums cannot vanish together when the exponent is 5 modulo 6.
The second sum counts the indices 1 modulo 3 among 1,...,g. -/
theorem complementary_counts {p g : Nat} (hp : p % 6 = 5) (hg : g = p/2) :
    g % 2 = 1 ∨ ((g+2)/3) % 2 = 1 := by omega

/-- The third-coordinate test separates the two deep cusp columns. -/
theorem cusp_indices {p g : Nat} (hp : p % 6 = 5) (h : 11 ≤ p) (hg : g = p/2) :
    (p-2) % 3 = 0 ∧ (p-2*g) % 3 ≠ 0 := by omega

#print axioms doubling_unique
#print axioms complementary_counts
#print axioms cusp_indices
end FermatQuadratic
