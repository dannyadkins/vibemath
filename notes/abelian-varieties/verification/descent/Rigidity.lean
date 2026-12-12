import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Descent on the integral Hom lattice for a full torsion field.

The proof uses finite differences of periodic sequences. In particular it
needs neither a choice of invariant norm nor a splitting field for roots of unity.
-/
namespace PolarizationDescent

variable {ι : Type*}
abbrev Lattice (ι : Type*) := ι → ℤ

variable (U : Module.End ℤ (Lattice ι)) (m : ℤ)

private theorem multiple {x : Lattice ι} {z : Lattice ι} (h : U x - x = m • z)
    (i : ℕ) : ∀ j, (U^(i+1)) x j - (U^i) x j = m * ((U^i) z j) := by
  intro j
  have eq := congrArg (U^i) h
  rw [map_sub, map_smul] at eq
  rw [pow_succ]
  exact congrFun eq j

/-- Every finite order automorphism congruent to the identity modulo m > 2
is the identity. The orbit bound is applied one coordinate at a time. -/
theorem trivial (hm : 2 < m) (r : ℕ) (hr : 0 < r) (per : U^r = 1)
    (level : ∀ x, ∃ z, U x - x = m • z) : U = 1 := by
  have small (j : ι) (b : ℕ) (x : Lattice ι)
      (h : ∀ i : ℕ, -(b : ℤ) ≤ (U^i) x j ∧ (U^i) x j ≤ b) :
      ∀ i : ℕ, (U^i) x j = x j := by
    induction b generalizing x with
    | zero =>
      intro i
      have h0 := h 0
      rw [pow_zero, one_apply_eq_self] at h0
      specialize h i
      omega
    | succ b ih =>
      obtain ⟨z,hz⟩ := level x
      have dz := multiple U m hz
      have zsmall : ∀ i : ℕ, (U^i) z j = z j := by
        apply ih
        intro i
        have a := h i
        have a' := h (i+1)
        have d := dz i j
        push_cast at a a'
        constructor
        · by_contra! bad
          have hn : (U^i) z j ≤ - (b : ℤ) - 1 := by omega
          nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ m by omega)]
        · by_contra! bad
          have hn : (b : ℤ) + 1 ≤ (U^i) z j := by omega
          nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ m by omega)]
      have lin (i : ℕ) : (U^i) x j = x j + i * (m * z j) := by
        induction i with
        | zero => simp
        | succ i ih' =>
          have d := dz i j
          rw [zsmall, ih'] at d
          push_cast
          linarith
      have e := lin r
      rw [per, one_apply_eq_self] at e
      have rp : (r : ℤ) ≠ 0 := by omega
      have eq : m * z j = 0 := (mul_eq_zero.mp (show (r : ℤ) * (m * z j) = 0 by
        linarith)).resolve_left rp
      intro i
      rw [lin, eq, mul_zero, add_zero]
  apply LinearMap.ext
  intro x
  funext j
  let f (i : ℕ) := ((U^i) x j).natAbs
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.range r) f
    ⟨0, Finset.mem_range.mpr hr⟩
  have bound (i : ℕ) : -(f k : ℤ) ≤ (U^i) x j ∧ (U^i) x j ≤ f k := by
    have modpow : U^i = U^(i%r) := by
      calc
        _ = U^(i%r + r*(i/r)) := congrArg (U^·) (Nat.mod_add_div i r).symm
        _ = _ := by rw [pow_add, pow_mul, per, one_pow, mul_one]
    rw [modpow]
    have t := hk (i%r) (Finset.mem_range.mpr (Nat.mod_lt i hr))
    unfold f at t ⊢
    omega
  simpa using small j (f k) x bound 1

/-- A nonzero fixed vector gives a primitive fixed vector. -/
theorem primitive (x : Lattice ι) (hx : U x = x) (hne : x ≠ 0) :
    ∃ (v : Lattice ι) (f : Lattice ι →ₗ[ℤ] ℤ), U v = v ∧ f v = 1 := by
  classical
  let coord (j : ι) : Lattice ι →ₗ[ℤ] ℤ := LinearMap.proj j
  let good (a : ℕ) := 0 < a ∧ ∃ f : Lattice ι →ₗ[ℤ] ℤ, f x = (a : ℤ)
  have ex : ∃ a, good a := by
    have some : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨j,hj⟩ := some
    refine ⟨(x j).natAbs, by omega, ?_⟩
    rcases lt_or_gt_of_ne hj with h | h
    · exact ⟨-coord j, show -(x j) = _ by omega⟩
    · exact ⟨coord j, show x j = _ by omega⟩
  let d : ℤ := Nat.find ex
  obtain ⟨hp,f,hf⟩ := Nat.find_spec ex
  change f x = d at hf
  have hd : 0 < d := by unfold d; exact_mod_cast hp
  let v : Lattice ι := fun i => x i / d
  have rep : x = d • v := by
    funext i
    have nonneg := Int.emod_nonneg (x i) hd.ne'
    have less := Int.emod_lt_of_pos (x i) hd
    have rem : x i % d = 0 := by
      by_contra bad
      have g : good (x i % d).toNat := by
        refine ⟨by omega, coord i - (x i / d) • f, ?_⟩
        change x i - (x i / d) * f x = _
        rw [hf, mul_comm, ← Int.emod_def]
        omega
      have contra := Nat.find_min' ex g
      have ds : (Nat.find ex : ℤ) = d := rfl
      omega
    change x i = d * (x i / d)
    have eq := Int.emod_add_mul_ediv (x i) d
    omega
  refine ⟨v,f,?_,?_⟩
  · rw [rep, map_smul] at hx
    funext i
    exact mul_left_cancel₀ hd.ne' (show d * U v i = d * v i from congrFun hx i)
  · rw [rep, map_smul, smul_eq_mul] at hf
    exact mul_left_cancel₀ hd.ne' (hf.trans (mul_one d).symm)

/-- A finite order action scalar modulo m and fixing one nonzero vector
is trivial. The scalar is 1 modulo m. -/
theorem fixesHom (hm : 2 < m) (r : ℕ) (hr : 0 < r) (per : U^r = 1)
    (c : ℤ) (scalar : ∀ y, ∃ z, U y - c • y = m • z)
    (x : Lattice ι) (hx : U x = x) (hne : x ≠ 0) :
    m ∣ 1 - c ∧ U = 1 := by
  obtain ⟨v,f,fixed,unit⟩ := primitive U x hx hne
  obtain ⟨z,hz⟩ := scalar v
  have eq := congrArg f hz
  rw [fixed, map_sub, map_smul, map_smul, unit, smul_eq_mul, mul_one, smul_eq_mul] at eq
  refine ⟨⟨f z,eq⟩,trivial U m hm r hr per ?_⟩
  intro y
  obtain ⟨w,hw⟩ := scalar y
  refine ⟨w - (f z) • y, ?_⟩
  rw [smul_sub, ← mul_smul, ← eq, ← hw, sub_smul, one_smul]
  abel

#print axioms trivial
#print axioms primitive
#print axioms fixesHom
end PolarizationDescent
