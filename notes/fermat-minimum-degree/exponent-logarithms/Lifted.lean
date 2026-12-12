import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatLifted
variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W]

/-- Transfer back from a prime-to-p extension after passing modulo p. -/
theorem transfer (res : V →ₗ[K] W) (cor : W →ₗ[K] V)
    (d : K) (hd : d ≠ 0) (h : ∀ x, cor (res x) = d • x)
    {v : V} (van : res v = 0) : v = 0 := by
  have z := h v
  rw [van, map_zero] at z
  exact (smul_eq_zero.mp z.symm).resolve_left hd

/-- A nonzero pairing annihilating a codimension one subspace detects
exactly the same zeros as a scalar null vector. -/
theorem cup (C : V →ₗ[K] W) (f : V →ₗ[K] K)
    (nonzero : ∃ x, C x ≠ 0) (surj : ∃ x, f x = 1)
    (kill : ∀ x, f x = 0 → C x = 0) (v : V) (h : C v = 0) : f v = 0 := by
  obtain ⟨u, hu⟩ := surj
  have fac (x : V) : C x = f x • C u := by
    have step := kill (x - f x • u) (by simp [hu])
    rwa [map_sub, map_smul, sub_eq_zero] at step
  obtain ⟨w, hw⟩ := nonzero
  rw [fac] at hw h
  exact (smul_eq_zero.mp h).resolve_right (fun hz => hw (by rw [hz,smul_zero]))

/-- The two known controls have independent coordinates at 3 and 5
when 7 and the indicated denominators are units. -/
theorem controls (a b : K) (seven : (7 : K) ≠ 0)
    (ha : 3*a = -2) (hb : 27*b = -25) : a ≠ b := by
  intro h
  subst b
  apply seven
  linear_combination hb - 9*ha

/-- Remove both controls when the space of solutions has dimension two. -/
theorem remove (R : V →ₗ[K] W) (l q : V)
    (hl : R l = 0) (hq : R q = 0)
    (rank : Module.finrank K (LinearMap.ker R) = 2)
    (f g : V →ₗ[K] K) (fl : f l = 1) (gl : g l = 1) (distinct : f q ≠ g q)
    (v : V) (hv : R v = 0) : ∃ a b : K, v = a • l + b • q := by
  let L : LinearMap.ker R := ⟨l,hl⟩
  let Q : LinearMap.ker R := ⟨q,hq⟩
  have li : LinearIndependent K ![L,Q] := by
    rw [LinearIndependent.pair_iff]
    intro a b eq
    have e : a • l + b • q = (0 : V) := congrArg Subtype.val eq
    have x := congrArg f e
    have y := congrArg g e
    simp only [map_add,map_smul,fl,gl,smul_eq_mul,mul_one,map_zero] at x y
    have z : b * (f q - g q) = 0 := by linear_combination x - y
    have hb := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr distinct)
    subst b
    simp_all
  have span := li.span_eq_top_of_card_eq_finrank (by simp [rank])
  have mem : (⟨v,hv⟩ : LinearMap.ker R) ∈ Submodule.span K (Set.range ![L,Q]) := by
    rw [span]; trivial
  rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at mem
  obtain ⟨a,b,h⟩ := mem
  exact ⟨a,b, congrArg Subtype.val h.symm⟩

#print axioms transfer
#print axioms cup
#print axioms controls
#print axioms remove
/-- Auxiliary polynomial dimensions and multiplicity bound. -/
theorem auxiliary (p N : ℕ) (hp : 131 ≤ p) (h : 17*N ≤ 8*p+21) :
    26*5 ≤ p ∧ 17*30+136 < 26*5*5 ∧ 2*N+5 < p := by omega

/-- The integer multiplicities at simple and double roots cannot wrap. -/
theorem lift_count (p a b r : ℕ) (lim : 6*a < p) (cap : b < p)
    (double : r ≤ 2) (h : b % p = (r*a) % p) : b = r*a := by
  have hr := Nat.mul_le_mul_right a double
  rw [Nat.mod_eq_of_lt cap, Nat.mod_eq_of_lt (show r*a < p by omega)] at h
  exact h

#print axioms auxiliary
#print axioms lift_count
end FermatLifted
