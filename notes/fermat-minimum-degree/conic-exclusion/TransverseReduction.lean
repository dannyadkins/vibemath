import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FermatTransverseReduction

/-- Rescaling both local parameters at a center of multiplicity r. Reduction
of the normalized restriction is the tangent form evaluated on (1,c),
times the r-th power of the residual parameter. The target can be a
polynomial or a power series ring. -/
theorem rescale_center {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (ρ U V : R) (c : S) (hρ : φ ρ = 0)
    (hV : φ V = c * φ U) (I : Finset (ℕ × ℕ)) (b : ℕ × ℕ → R) (r : ℕ)
    (low : ∀ j ∈ I, j.1 + j.2 < r → ρ ^ (r+1) ∣ b j) :
    ∃ H : R, (∑ j ∈ I, b j * (ρ*U)^j.1 * (ρ*V)^j.2) = ρ^r * H ∧
      φ H = (∑ j ∈ I, if j.1+j.2 = r then φ (b j) * c^j.2 else 0) * (φ U)^r := by
  classical
  have term (j : ℕ × ℕ) (hj : j ∈ I) : ∃ t : R,
      b j * (ρ*U)^j.1 * (ρ*V)^j.2 = ρ^r*t ∧
      φ t = (if j.1+j.2=r then φ (b j)*c^j.2 else 0) * (φ U)^r := by
    have factor (a : R) :
        a * (ρ*U)^j.1 * (ρ*V)^j.2 = ρ^(j.1+j.2) * (a * U^j.1 * V^j.2) := by
      simp only [mul_pow, pow_add]
      ring
    rw [factor]
    by_cases h : j.1 + j.2 < r
    · obtain ⟨u, hu⟩ := low j hj h
      refine ⟨ρ * (ρ^(j.1+j.2) * u * U^j.1 * V^j.2), ?_, ?_⟩
      · rw [hu, pow_succ]
        ring
      · simp [hρ, Nat.ne_of_lt h]
    · have hr : r ≤ j.1+j.2 := Nat.le_of_not_gt h
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hr
      refine ⟨ρ^k * (b j * U^j.1 * V^j.2), ?_, ?_⟩
      · rw [hk, pow_add]
        ring
      · cases k with
        | zero =>
          have hd : j.1+j.2 = r := by simpa using hk
          simp only [pow_zero, one_mul, map_mul, map_pow, hV, hd, ↓reduceIte, mul_pow]
          rw [← hd, pow_add]
          ring
        | succ k =>
          have hd : j.1+j.2 ≠ r := by omega
          simp [hρ, hd]
  choose t ht using fun j : I => term j.val j.property
  refine ⟨∑ j : I, t j, ?_, ?_⟩
  · rw [← Finset.sum_attach I (fun j => b j * (ρ*U)^j.1 * (ρ*V)^j.2)]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => (ht j).1)
  · rw [map_sum, Finset.sum_mul]
    rw [← Finset.sum_attach I (fun j => (if j.1+j.2=r then φ (b j)*c^j.2 else 0) * (φ U)^r)]
    exact Finset.sum_congr rfl (fun j _ => (ht j).2)

/-- At a nonrational center there are f conjugate disks. A line through
this center uses one component in every disk. These bounds put the
ramification radius strictly inside the range of the binomial-jet test. -/
theorem nonrational_radius (p e f m r s : ℕ) (hf : 2 ≤ f)
    (he : 2*e ≤ p+1) (hm : f*m ≤ e) (hr : r ≤ 2*m)
    (hs : f*s + 2 ≤ p) : s+r < p := by
  have a : 2*s ≤ f*s := Nat.mul_le_mul_right s hf
  have b : 2*m ≤ f*m := Nat.mul_le_mul_right m hf
  omega

#print axioms rescale_center
#print axioms nonrational_radius
end FermatTransverseReduction
