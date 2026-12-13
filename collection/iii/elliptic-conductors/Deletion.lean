import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Weighted deletion for elliptic conductor multiplicities. -/
noncomputable section
namespace Conductors
open Finset
variable {ι α : Type*} [DecidableEq ι]

/-- Optional support T is admissible inside S. Each missed place costs a factor q. -/
def weight (q : ℝ) (S T : Finset ι) : ℝ :=
  if T ⊆ S then q ^ (S \ T).card else 0

lemma weight_nonneg {q : ℝ} (hq : 0 ≤ q) (S T : Finset ι) :
    0 ≤ weight q S T := by
  unfold weight
  split
  · exact pow_nonneg hq _
  · exact le_rfl

lemma weight_le_one {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (S T : Finset ι) :
    weight q S T ≤ 1 := by
  unfold weight
  split
  · exact pow_le_one₀ hq hq'
  · exact zero_le_one

lemma missed {q : ℝ} {S T : Finset ι} (h : T ⊆ S) {v : ι} (hv : v ∈ S \ T) :
    weight q S T = q * weight q (S.erase v) T := by
  have he : T ⊆ S.erase v := by
    intro a ha
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ ha), h ha⟩
  have diff : S.erase v \ T = (S \ T).erase v := by
    ext a
    simp [and_assoc]
  have heq : ((S \ T).erase v).card + 1 = (S \ T).card :=
    card_erase_add_one hv
  unfold weight
  simp only [h, he, ↓reduceIte, diff]
  rw [← heq, pow_succ, mul_comm]

/-- A nonexceptional point misses at least the fraction c of the weight.
Summing the contributions from deleting one of its missed places pays
for the point, with an additional factor q. -/
lemma deletion_step {q c : ℝ} (hq : 0 ≤ q) (w : ι → ℝ) (hw : ∀ v, 0 ≤ w v)
    (S T : Finset ι) (h : T ⊆ S) (hmiss : c * ∑ v ∈ S, w v ≤ ∑ v ∈ S \ T, w v) :
    (c * ∑ v ∈ S, w v) * weight q S T ≤
      q * ∑ v ∈ S, w v * weight q (S.erase v) T := by
  calc
    _ ≤ (∑ v ∈ S \ T, w v) * weight q S T :=
      mul_le_mul_of_nonneg_right hmiss (weight_nonneg hq S T)
    _ = q * ∑ v ∈ S \ T, w v * weight q (S.erase v) T := by
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun v hv => ?_
      rw [missed h hv]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hq
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun i _ _ => mul_nonneg (hw i) (weight_nonneg hq _ _))

/-- Uniform weighted count. The high set H S has size ≤ C for each remaining
support S. For every other admissible point, the places absent from T x
carry at least a fraction c of the total mass of S, with S nonempty.
The set F is any finite set of candidates satisfying the mandatory conditions. -/
theorem weighted_count [DecidableEq α] (F : Finset α) (T : α → Finset ι)
    (w : ι → ℝ) (hw : ∀ v, 0 < w v) (A : Finset ι)
    (H : Finset ι → Finset α) {q c C M : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hc : 0 < c)
    (hC : C ≤ M) (hM : c * C + q * M ≤ c * M)
    (high : ∀ S ⊆ A, ((H S).card : ℝ) ≤ C)
    (low : ∀ S ⊆ A, ∀ x ∈ F, x ∉ H S → T x ⊆ S →
      S.Nonempty ∧ c * ∑ v ∈ S, w v ≤ ∑ v ∈ S \ T x, w v) :
    ∑ x ∈ F, weight q A (T x) ≤ M := by
  suffices ∀ S ⊆ A, ∑ x ∈ F, weight q S (T x) ≤ M from this A (Subset.refl _)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    have hcount : ∑ x ∈ F, (if x ∈ H S then (1:ℝ) else 0) ≤ C := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hsub : F.filter (· ∈ H S) ⊆ H S := fun _ h => (mem_filter.mp h).2
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (high S hS)
    by_cases hne : S.Nonempty
    · let W := ∑ v ∈ S, w v
      have hW : 0 < W := sum_pos (fun v _ => hw v) hne
      have hpos : 0 < c * W := mul_pos hc hW
      have step (x : α) (hx : x ∈ F) :
          c * W * weight q S (T x) ≤
          c * W * (if x ∈ H S then (1:ℝ) else 0) +
            q * ∑ v ∈ S, w v * weight q (S.erase v) (T x) := by
        have hn : 0 ≤ q * ∑ v ∈ S, w v * weight q (S.erase v) (T x) :=
          mul_nonneg hq (sum_nonneg fun v _ =>
            mul_nonneg (hw v).le (weight_nonneg hq _ _))
        by_cases ex : x ∈ H S
        · simp only [ex, ↓reduceIte, mul_one]
          exact (mul_le_of_le_one_right hpos.le (weight_le_one hq hq' _ _)).trans
            (le_add_of_nonneg_right hn)
        · simp only [ex, ↓reduceIte, mul_zero, zero_add]
          by_cases ha : T x ⊆ S
          · exact deletion_step hq w (fun v => (hw v).le) S (T x) ha
              (low S hS x hx ex ha).2
          · simpa [weight, ha] using hn
      have hrec : (∑ x ∈ F, ∑ v ∈ S, w v * weight q (S.erase v) (T x)) ≤ W * M := by
        rw [sum_comm]
        unfold W
        rw [sum_mul]
        apply sum_le_sum
        intro v hv
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (ih _ (erase_ssubset hv) ((erase_subset _ _).trans hS)) (hw v).le
      have total := sum_le_sum step
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at total
      apply le_of_mul_le_mul_left _ hpos
      calc
        _ ≤ _ := total
        _ ≤ c * W * C + q * (W * M) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hcount hpos.le)
            (mul_le_mul_of_nonneg_left hrec hq)
        _ = W * (c * C + q * M) := by ring
        _ ≤ W * (c * M) := mul_le_mul_of_nonneg_left hM hW.le
        _ = _ := by ring
    · refine le_trans (b := ∑ x ∈ F, (if x ∈ H S then (1:ℝ) else 0)) ?_ (hcount.trans hC)
      apply sum_le_sum
      intro x hx
      by_cases ex : x ∈ H S
      · simpa [ex] using weight_le_one hq hq' S (T x)
      · have ha : ¬T x ⊆ S := fun h => hne (low S hS x hx ex h).1
        simp [weight, ha, ex]

/-- The finite conclusion of Proposition 3 after the height argument.
Here b is the log mass of mandatory places, T x the optional contacts,
q = 1/r, and l the retained fraction λ. Cardinality is the only
hypothesis on the exceptional part at each support. -/
theorem weighted_deletion [DecidableEq α] (F : Finset α) (T : α → Finset ι)
    (w : ι → ℝ) (hw : ∀ v, 0 < w v) (A : Finset ι)
    (H : Finset ι → Finset α) {q l C b : ℝ}
    (hq : 0 < q) (hl : 0 ≤ l) (hgap : q < 1 - l) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (high : ∀ S ⊆ A, ((H S).card : ℝ) ≤ C)
    (low : ∀ S ⊆ A, ∀ x ∈ F, x ∉ H S → T x ⊆ S →
      b + (∑ v ∈ T x, w v) < l * (b + ∑ v ∈ S, w v)) :
    ∑ x ∈ F, weight q A (T x) ≤ (1 - l) * C / (1 - l - q) := by
  have hd : 0 < 1 - l - q := by linarith
  have hc : 0 < 1 - l := hq.trans hgap
  refine weighted_count F T w hw A H hq.le (by linarith) hc ?_ ?_ high ?_
  · apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg hC hq.le]
  · apply le_of_eq
    field_simp
    ring
  · intro S hS x hx he hs
    have small := low S hS x hx he hs
    have total := sum_sdiff hs (f := w)
    have lt : (1 - l) * (∑ v ∈ S, w v) < ∑ v ∈ S \ T x, w v := by
      nlinarith only [small, total, mul_nonneg hc.le hb]
    refine ⟨?_, lt.le⟩
    by_contra h
    have hz := not_nonempty_iff_eq_empty.mp h
    simp [hz] at lt

#check weighted_deletion
#print axioms weighted_deletion
#print axioms weight_nonneg
#print axioms weight_le_one
#print axioms missed
#print axioms deletion_step
#print axioms weighted_count
end Conductors
end
