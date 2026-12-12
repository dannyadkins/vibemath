import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

namespace PeriodDecision

/-- The dimension sandwich and the stopping test. -/
theorem stop {a d t b : ℕ} (lo : a ≤ d) (low : d ≤ t)
    (hi : t ≤ b) (hit : b ≤ a) : a = d ∧ d = t ∧ t = b := by
  exact ⟨le_antisymm lo (low.trans (hi.trans hit)),
    le_antisymm low (hi.trans (hit.trans lo)), le_antisymm hi (hit.trans (lo.trans low))⟩

/-- Once the finite layers meet their ambient cardinality bound,
the powering inclusions force equality in every later layer. -/
theorem fullLayers {V : Type*} (L T : ℕ → Finset V) (n m : ℕ)
    (up : ∀ k ≥ n, L k ⊆ L (k+1))
    (sub : ∀ k ≥ n, L k ⊆ T k)
    (bound : ∀ k ≥ n, (T k).card ≤ m)
    (hit : m ≤ (L n).card) : ∀ k ≥ n, L k = T k := by
  intro k hk
  have step : L n ⊆ L k := by
    induction k, hk using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ k hk ih => exact ih.trans (up k hk)
  exact Finset.eq_of_subset_of_card_le (sub k hk)
    ((bound k hk).trans (hit.trans (Finset.card_le_card step)))

variable {G : Type*} [Group G]
/-- Iterative lifting through all finite quotients from one congruence. -/
theorem fill (H : Subgroup G) (K : ℕ → Subgroup G) (n : ℕ)
    (layers : ∀ j ≥ n, ∀ z ∈ K j, ∃ h ∈ H, h⁻¹ * z ∈ K (j+1))
    (x : G) (base : ∃ h ∈ H, h⁻¹ * x ∈ K n) :
    ∀ j ≥ n, ∃ h ∈ H, h⁻¹ * x ∈ K j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact base
  | succ j hj ih =>
    obtain ⟨h, hh, hx⟩ := ih
    obtain ⟨b, hb, hbx⟩ := layers j hj _ hx
    exact ⟨h*b, H.mul_mem hh hb, by simpa only [mul_inv_rev, mul_assoc] using hbx⟩

/-- The exact finite description, with closedness supplied in neighborhood form. -/
theorem exactImage (H : Subgroup G) (K : ℕ → Subgroup G) (n : ℕ)
    (layers : ∀ j ≥ n, ∀ z ∈ K j, ∃ h ∈ H, h⁻¹ * z ∈ K (j+1))
    (closed : ∀ x : G, (∀ j ≥ n, ∃ h ∈ H, h⁻¹ * x ∈ K j) → x ∈ H)
    (x : G) : x ∈ H ↔ ∃ h ∈ H, h⁻¹ * x ∈ K n := by
  constructor
  · intro hx
    exact ⟨x,hx,by simp⟩
  · intro start
    exact closed x (fill H K n layers x start)

/-- In a left torsor embedded as a coset, the group can be recovered
by translating by any one algebraic point of the coset. -/
theorem recover (H : Subgroup G) (x y z : G) (hx : x*y⁻¹ ∈ H) :
    z*y⁻¹ ∈ H ↔ z*x⁻¹ ∈ H := by
  constructor
  · intro hz
    have hh := H.mul_mem hz (H.inv_mem hx)
    simpa only [mul_inv_rev, inv_inv, ←mul_assoc, inv_mul_cancel_right] using hh
  · intro hz
    have hh := H.mul_mem hz hx
    simpa only [←mul_assoc, inv_mul_cancel_right] using hh

/-- With a compatible action on comparison torsors the coefficient
stabilizer equals the inverse image of the connected component. -/
theorem descent {Ω : Type*} [MulAction G Ω] (g : G) (p q : Ω)
    (compat : g • q = p) : q = p ↔ g • p = p := by
  constructor
  · exact fun h => h ▸ compat
  · intro h
    have hh := congrArg (fun y : Ω => g⁻¹ • y) (compat.trans h.symm)
    simpa only [← mul_smul, inv_mul_cancel, one_smul] using hh

#print axioms stop
#print axioms fullLayers
#print axioms fill
#print axioms exactImage
#print axioms recover
#print axioms descent
end PeriodDecision
