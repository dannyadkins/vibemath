import kisin.Weights
import Mathlib.Data.Finset.Max

/-!
Coefficient estimates on the Frobenius cycle. The value assigned to zero
is irrelevant. All inequalities involving an order are for nonzero entries.
-/
namespace IntegralFrobenius.FrobeniusCycle
variable {F k ι I : Type*} [Field F] [Field k]

structure OrderData (F : Type*) [Field F] where
  ord : F → ℤ
  prod : ∀ {x y}, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  sum : ∀ {x y}, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ord x) (ord y) ≤ ord (x+y)
  one : ord 1 = 0

namespace OrderData
variable (v : OrderData F)
def lower (m : ℤ) (x : F) : Prop := x ≠ 0 → m ≤ v.ord x

theorem add {x y : F} {m : ℤ} (hx : v.lower m x) (hy : v.lower m y) : v.lower m (x+y) := by
  by_cases a : x = 0
  · rwa [a,zero_add]
  by_cases b : y = 0
  · rwa [b,add_zero]
  exact fun h => le_trans (le_min (hx a) (hy b)) (v.sum a b h)

theorem mul {x y : F} {m n : ℤ} (hx : v.lower m x) (hy : v.lower n y) :
    v.lower (m+n) (x*y) := by
  intro h
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
  rw [v.prod a b]
  exact add_le_add (hx a) (hy b)

theorem power {x : F} (hx : x ≠ 0) (p : ℕ) : v.ord (x^p) = p * v.ord x := by
  induction p with
  | zero => simp [v.one]
  | succ p ih =>
    rw [pow_succ, v.prod (pow_ne_zero p hx) hx, ih]
    push_cast
    ring

theorem total (s : Finset I) (f : I → F) {m : ℤ} (h : ∀ i, v.lower m (f i)) :
    v.lower m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact fun n => (n rfl).elim
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact v.add (h i) ih

end OrderData

abbrev Entry (ι : Type*) := (ι × ι) × (ι × ι)

/-- Coefficients of Ad M ∘ x ∘ Ad R when R is the inverse of M. -/
def transform [Fintype ι] (M R : ι → ι → F) (x : Entry ι → F) (z : Entry ι) : F :=
  ∑ a : Entry ι, M z.1.1 a.1.1 * R a.1.2 z.1.2 * x a * R a.2.1 z.2.1 * M z.2.2 a.2.2

variable [Fintype ι] (v : OrderData F)
theorem estimate {M R : ι → ι → F} {x : Entry ι → F} {e m : ℤ}
    (hM : ∀ i j, v.lower 0 (M i j)) (hR : ∀ i j, v.lower (-e) (R i j))
    (hx : ∀ a, v.lower m (x a)) (z : Entry ι) :
    v.lower (m - 2*e) (transform M R x z) := by
  unfold transform
  apply v.total
  intro a
  rw [show m - 2*e = 0 + -e + m + -e + 0 by ring]
  exact v.mul (v.mul (v.mul (v.mul (hM _ _) (hR _ _)) (hx a)) (hR _ _)) (hM _ _)

/-- Integrality is simultaneous over all coefficient Frobenius conjugates. -/
theorem integral [Fintype I] {p : ℕ} {e : ℤ} (ram : 2*e < (p : ℤ)-1) (he : 0 ≤ e)
    (M R : ι → ι → F) (hM : ∀ i j, v.lower 0 (M i j))
    (hR : ∀ i j, v.lower (-e) (R i j)) (next : I → I) (T : I → Entry ι → F)
    (eq : ∀ i z, (T i z)^p = transform M R (T (next i)) z) :
    ∀ i z, v.lower 0 (T i z) := by
  classical
  intro i z nz
  let s := Finset.univ.filter (fun a : I × Entry ι => T a.1 a.2 ≠ 0)
  let f := fun a : I × Entry ι => v.ord (T a.1 a.2)
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image s f
    ⟨(i,z),Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩
  have na := (Finset.mem_filter.mp ha).2
  have bound (j : I) (w : Entry ι) : v.lower (f a) (T j w) :=
    fun h => hmin (j,w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have d := estimate v hM hR (bound (next a.1)) a.2
  rw [← eq] at d
  have e₁ := d (pow_ne_zero p na)
  rw [v.power na] at e₁
  exact (nonnegative ram he e₁).trans (bound i z nz)

def shift (w : ι → ℤ) (a : Entry ι) :=
  (w a.1.1 - w a.1.2) - (w a.2.1 - w a.2.2)

/-- Reduction at the first specialization gives the correct filtration
inequalities on the actual entries of the matrix operator. -/
theorem firstReduction [DecidableEq ι] {p : ℕ} {e : ℤ} (ram : 2*e < (p : ℤ)-1)
    (he : 0 < e) [Fintype I] (M R : ι → ι → F)
    (hM : ∀ i j, v.lower 0 (M i j)) (hR : ∀ i j, v.lower (-e) (R i j))
    (next : I → I) (T : I → Entry ι → F)
    (eq : ∀ i z, (T i z)^p = transform M R (T (next i)) z)
    (i₀ : I) (U U' V V' : ι → ι → F)
    (hU : ∀ i j, v.lower 0 (U i j)) (hU' : ∀ i j, v.lower 0 (U' i j))
    (hV : ∀ i j, v.lower 0 (V i j)) (hV' : ∀ i j, v.lower 0 (V' i j))
    (w : ι → ℤ) (binary : ∀ i, w i = 0 ∨ w i = 1)
    (B c : Entry ι → F) (defB : B = transform V V' (T (next i₀)))
    (nc : ∀ a, c a ≠ 0) (ordc : ∀ a, v.ord (c a) = e * shift w a)
    (diagonal : ∀ a, B a * c a = transform U' U (fun b => (T i₀ b)^p) a)
    (red : F → k) (rzero : red 0 = 0) (rpos : ∀ x, 0 < v.ord x → red x = 0)
    (P : Matrix ι ι k →ₗ[k] Matrix ι ι k)
    (coeff : ∀ x i j, P x i j = ∑ a, ∑ b, red (B ((i,j),(a,b))) * x a b) :
    (∀ a, v.lower 0 (B a)) ∧ Filtered.Compatible P (Filtered.grade k w) := by
  have h := integral v ram he.le M R hM hR next T eq
  have hp (a : Entry ι) : v.lower 0 ((T i₀ a)^p) := by
    intro nz
    have n : T i₀ a ≠ 0 := by
      intro zero
      have pos : 0 < p := by omega
      exact nz (by rw [zero, zero_pow pos.ne'])
    rw [v.power n]
    exact mul_nonneg (by omega) (h _ _ n)
  constructor
  · intro a
    rw [defB]
    simpa using estimate v (e := 0) hV (by simpa using hV') (h (next i₀)) a
  · apply Filtered.compatibleOfWeights w binary P
    refine ⟨⟨fun i j a b => red (B ((i,j),(a,b))),coeff,?_⟩⟩
    intro i j a b lt
    let z : Entry ι := ((i,j),(a,b))
    change red (B z) = 0
    by_cases n : B z = 0
    · rw [n,rzero]
    have hc : v.lower 0 (B z * c z) := by
      rw [diagonal]
      simpa using estimate v (e := 0) hU' (by simpa using hU) hp z
    have d := hc (mul_ne_zero n (nc z))
    rw [v.prod n (nc z), ordc] at d
    exact rpos _ (negativeWeightVanishes he (show shift w z < 0 from sub_neg.mpr lt) d)

#print axioms estimate
#print axioms integral
#print axioms firstReduction
end IntegralFrobenius.FrobeniusCycle
