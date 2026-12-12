import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace FermatSparseLogs

variable {K : Type*} [Field K]
variable {ι κ : Type*}

/-- Pivot coordinates detect a vector in the stable space. Hence differentiating
    an echelon row kills it, even if the ambient field has new constants. -/
theorem echelon (D : K → K) (S : Set (ι → K)) (pivot : κ → ι)
    (dz : D 0 = 0) (do' : D 1 = 0)
    (stable : ∀ v ∈ S, (fun i => D (v i)) ∈ S)
    (detect : ∀ v ∈ S, (∀ j, v (pivot j) = 0) → ∀ i, v i = 0)
    (v : ι → K) (mem : v ∈ S)
    (basis : ∀ j, v (pivot j) = 0 ∨ v (pivot j) = 1) :
    ∀ i, D (v i) = 0 := by
  apply detect _ (stable v mem)
  intro j
  rcases basis j with h | h
  · rw [h, dz]
  · rw [h, do']

/-- Restoring each column by its power after a scaled pivot solve. -/
theorem restore [Fintype ι] [Fintype κ] (M : κ → ι → K)
    (r u : ι → K) (v : κ → K) (d : K) (i : ι)
    (id : ∀ j, (∑ k, v k * M k j) * u j = d * u i * r j) :
    d * u i * (∑ j, r j) = ∑ k, v k * ∑ j, M k j * u j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (k : κ) (j : ι) => v k * (M k j * u j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [← id j, Finset.sum_mul]
  simp only [mul_assoc]

/-- Recursion for the entries of the cleared matrix. -/
theorem nextEntry (Q u f dQ du df : K) (k : ℕ) (hu : u ≠ 0) :
    Q * ((k:K) * Q^(k-1) * dQ * f / u + Q^k * df / u -
      Q^k * f * du / u^2) - (k:K) * dQ * (Q^k*f/u) +
      Q * (du/u) * (Q^k*f/u) = Q^(k+1)*df/u := by
  cases k with
  | zero => simp; field_simp; ring
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp
    ring

theorem normalized (a b da db : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (flat : da*b-a*db=0) : da/a=db/b := by
  rw [div_eq_div_iff ha hb, mul_comm db]
  exact sub_eq_zero.mp flat

theorem leading (p a bound : ℤ) (deg : bound ≤ p-2-a)
    (three : 2*a ≤ bound) : 3*a ≤ p-2 := by omega

theorem longInterval (a p g : ℤ) (size : 3*a ≤ p-2)
    (half : p=2*g+1) : p+1 ≤ 6*(g+1-(a+1)) := by omega

theorem room (z n p a g : ℤ) (size : 3*a ≤ p-2)
    (half : p=2*g+1) (hn : 1 ≤ n)
    (hp : 1 ≤ p) (large : 12*(n+1)*(z+n+2)<p) :
    (n+1)*(z+n)<g+1-(a+1) := by
  have h := longInterval a p g size half
  nlinarith

theorem pivotBound (h H A M : ℤ) (hh : 1 ≤ h) (he : h ≤ H)
    (ha : 0 ≤ A) (hm : 1 ≤ M) :
    2*h*A + M*h*(h-1)+2*h ≤ 2*H*(A+M*H+1) := by
  have e := mul_le_mul_of_nonneg_left
    (show h*(h-1) ≤ 2*H*H by nlinarith) (show 0 ≤ M by omega)
  nlinarith

theorem incompatible (ord u z n cut h : ℤ) (deg : ord < z)
    (size : u < cut-z-n) (rank : h ≤ n)
    (same : cut-h+1 ≤ ord+u) : False := by omega

theorem loss (p d M n c : ℤ) (big : 2*(M+1) < p)
    (bound : p < (M+1)*(2*d*M*n+1)) (size : c+d ≤ p-1)
    (hd : 1 ≤ d) (hm : 1 ≤ M) (hn : 1 ≤ n) :
    c < 4*M*n*(M+1)*(p-c) := by
  have hi : p < 4*M*n*(M+1)*d := by linarith
  have h := mul_le_mul_of_nonneg_left (show d ≤ p-c by omega)
    (show 0 ≤ 4*M*n*(M+1) from mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega))
  linarith

#print axioms echelon
#print axioms restore
#print axioms nextEntry
#print axioms normalized
#print axioms leading
#print axioms longInterval
#print axioms room
#print axioms pivotBound
#print axioms incompatible
#print axioms loss

end FermatSparseLogs
