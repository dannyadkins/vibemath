import Mathlib.Data.Nat.GCD.Basic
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

/-- With n = p-2, these count odd multiples in the first torus digit. -/
private def shallowCounts (n : Nat) : List Nat :=
  [((n+1)/2)%2, ((n/3+1)/2)%2,
   ((n+4-n%4)/4)%2, ((n/3+4-(3*n)%4)/4)%2, ((n/5+4-n%4)/4)%2]

private theorem shallow_period (n : Nat) : shallowCounts (n+120) = shallowCounts n := by
  unfold shallowCounts
  have hm : (3*(n+120))%4=(3*n)%4 := by
    rw [Nat.mul_add, Nat.add_mod]
    simp
  have hd : (n+120)/3=n/3+40 := by omega
  have he : (n+120)/5=n/5+24 := by omega
  have ha : n/3+40+4-(3*n)%4=(n/3+4-(3*n)%4)+40 := by
    have := Nat.mod_lt (3*n) (by decide : 0 < 4)
    omega
  simp only [List.cons.injEq, and_true, eq_self, hm, hd, he, ha]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem shallow_reduce (n : Nat) : shallowCounts n = shallowCounts (n%120) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 120
    · rw [Nat.mod_eq_of_lt hn]
    · have h := ih (n-120) (by omega)
      have h' := shallow_period (n-120)
      rw [show n-120+120=n by omega] at h'
      rw [h', h, show (n-120)%120=n%120 by omega]

private theorem shallow_table : ∀ a : Fin 120, Nat.Coprime (a.val+2) 30 →
    (1 ∈ shallowCounts a.val ↔ (a.val+2)%120 ≠ 1 ∧ (a.val+2)%120 ≠ 49) := by
  decide

/-- For p coprime to 30, the five torus characters miss precisely two residue classes.
The input n is p-2. -/
theorem shallow_torus_classes (n : Nat) (hn : Nat.Coprime (n%120+2) 30) :
    (1 ∈ shallowCounts n ↔ (n+2)%120 ≠ 1 ∧ (n+2)%120 ≠ 49) := by
  rw [shallow_reduce n]
  have h := shallow_table ⟨n%120, Nat.mod_lt _ (by decide)⟩ hn
  change (1 ∈ shallowCounts (n%120) ↔ (n%120+2)%120 ≠ 1 ∧ (n%120+2)%120 ≠ 49) at h
  rwa [show (n%120+2)%120=(n+2)%120 by omega] at h

#print axioms shallow_torus_classes
#print axioms doubling_unique
#print axioms complementary_counts
#print axioms cusp_indices
end FermatQuadratic
