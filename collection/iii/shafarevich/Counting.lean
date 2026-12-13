import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The deletion argument for an arbitrary subexponential high part.
Tests on all finite sets allow the conclusion to imply finiteness as well. -/
noncomputable section
namespace Shafarevich
open Finset

variable {ι α : Type*} [DecidableEq ι]

def mass (w : ι → ℝ) (S : Finset ι) := ∑ p ∈ S, w p

/-- For any ratio r > 1, a high part bounded by C r^s suffices if
each low point misses at least a fraction c > 1/r of the total weight. -/
theorem count (T : α → Finset ι) (w : ι → ℝ) (hw : ∀ p, 0 < w p)
    (high : Finset ι → α → Prop) {r c C M : ℝ} (hr : 1 < r) (hc : 0 < c)
    (base : C ≤ M) (budget : c * C * r + M ≤ c * M * r)
    (bound : ∀ S (F : Finset α), (∀ x ∈ F, T x ⊆ S ∧ high S x) →
      (F.card : ℝ) ≤ C * r ^ S.card)
    (miss : ∀ S x, T x ⊆ S → ¬ high S x →
      S.Nonempty ∧ c * mass w S ≤ mass w (S \ T x)) :
    ∀ S (F : Finset α), (∀ x ∈ F, T x ⊆ S) → (F.card : ℝ) ≤ M * r ^ S.card := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro F fits
    by_cases hS : S.Nonempty
    · let L := F.filter (fun x => ¬ high S x)
      let H := F.filter (high S)
      have Hcard := bound S H (by
        intro x hx
        exact ⟨fits x (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
      have W : 0 < mass w S := sum_pos (fun p _ => hw p) hS
      have low (x : α) (hx : x ∈ L) :
          c * mass w S ≤ ∑ p ∈ S, (if p ∉ T x then w p else 0) := by
        rw [← sum_filter]
        have eq : S.filter (fun p => p ∉ T x) = S \ T x := by ext; simp
        rw [eq]
        exact (miss S x (fits x (mem_filter.mp hx).1) (mem_filter.mp hx).2).2
      have recStep (p : ι) (hp : p ∈ S) :
          ∑ x ∈ L, (if p ∉ T x then w p else 0) ≤
            w p * (M * r ^ (S.card - 1)) := by
        have ind := ih (S.erase p) (erase_ssubset hp) (L.filter (fun x => p ∉ T x)) (by
          intro x hx y hy
          have ex := mem_filter.mp hx
          refine mem_erase.mpr ⟨?_, fits x (mem_filter.mp ex.1).1 hy⟩
          exact fun he => ex.2 (he ▸ hy))
        rw [card_erase_of_mem hp] at ind
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ind (hw p).le
      have E := sum_le_sum low
      rw [sum_const, nsmul_eq_mul, sum_comm] at E
      have B := sum_le_sum recStep
      rw [← sum_mul] at B
      have cost : c * (L.card : ℝ) ≤ M * r ^ (S.card - 1) := by
        apply le_of_mul_le_mul_left _ W
        calc
          _ = (L.card : ℝ) * (c * mass w S) := by ring
          _ ≤ _ := E.trans B
      have split : (H.card : ℝ) + (L.card : ℝ) = (F.card : ℝ) := by
        rw [← Nat.cast_add]
        exact congrArg Nat.cast (card_filter_add_card_filter_not (high S))
      have hpow : r ^ S.card = r * r ^ (S.card - 1) := by
        have h : 1 ≤ S.card := card_pos.mpr hS
        simpa only [Nat.sub_add_cancel h] using pow_succ' r (S.card - 1)
      have hr0 : 0 < r := by linarith
      rw [hpow] at Hcard ⊢
      rw [← split]
      apply le_of_mul_le_mul_left _ hc
      calc
        _ = c * H.card + c * L.card := by ring
        _ ≤ c * (C * (r * r ^ (S.card - 1))) + M * r ^ (S.card - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left Hcard hc.le) cost
        _ = (c * C * r + M) * r ^ (S.card - 1) := by ring
        _ ≤ (c * M * r) * r ^ (S.card - 1) :=
          mul_le_mul_of_nonneg_right budget (by positivity)
        _ = _ := by ring
    · have allHigh : ∀ x ∈ F, T x ⊆ S ∧ high S x := by
        intro x hx
        exact ⟨fits x hx, by_contra fun h => hS (miss S x (fits x hx) h).1⟩
      have hr0 : 0 < r := by linarith
      exact (bound S F allHigh).trans (mul_le_mul_of_nonneg_right base (by positivity))

/-- A bound for the weighted support relative to height and subexponential
counts above every proportional threshold imply a subexponential bound for
all points. The same ratio r is retained in the conclusion. -/
theorem allPoints (T : α → Finset ι) (w : ι → ℝ) (H : α → ℝ)
    (hw : ∀ p, 1 ≤ w p) (floorH : ∀ x, 1 ≤ H x)
    {A : ℝ} (hA : 1 ≤ A) (controls : ∀ x, mass w (T x) ≤ A * H x)
    (high : ∀ η : ℝ, 0 < η → ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 ≤ C ∧
      ∀ S (F : Finset α), (∀ x ∈ F, T x ⊆ S ∧ η * (1 + mass w S) ≤ H x) →
        (F.card : ℝ) ≤ C * r ^ S.card) :
    ∀ r : ℝ, 1 < r → ∃ M : ℝ, 0 ≤ M ∧
      ∀ S (F : Finset α), (∀ x ∈ F, T x ⊆ S) → (F.card : ℝ) ≤ M * r ^ S.card := by
  intro r hr
  have hr0 : 0 < r := by linarith
  have hA0 : 0 < A := by linarith
  let c := (r + 1) / (2*r)
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c < 1 := by
    unfold c
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have gap : 0 < c * r - 1 := by
    have he : c * r = (r + 1) / 2 := by unfold c; field_simp
    linarith
  let η := (1 - c) / (2*A)
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  have hη1 : η ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨C,hC,bound⟩ := high η hη r hr
  let M := c * C * r / (c * r - 1)
  have Mpos : 0 ≤ M := by unfold M; positivity
  have base : C ≤ M := by
    apply (le_div_iff₀ gap).mpr
    nlinarith
  have budget : c * C * r + M ≤ c * M * r := by
    have h : M * (c * r - 1) = c * C * r := div_mul_cancel₀ _ gap.ne'
    linarith
  have hw0 (p : ι) : 0 < w p := lt_of_lt_of_le zero_lt_one (hw p)
  refine ⟨M, Mpos, count T w hw0 (fun S x => η * (1 + mass w S) ≤ H x)
    hr hc base budget bound ?_⟩
  intro S x fits hx
  have hlt : H x < η * (1 + mass w S) := lt_of_not_ge hx
  have hS : S.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    simp [mass, he] at hlt
    exact (not_lt_of_ge ((hη1.trans (floorH x)))) hlt
  obtain ⟨p,hp⟩ := hS
  have hW : 1 ≤ mass w S :=
    (hw p).trans (single_le_sum (fun a _ => (hw0 a).le) hp)
  have hlow : mass w (T x) < (1 - c) * mass w S := by
    calc
      _ ≤ A * H x := controls x
      _ < A * (η * (1 + mass w S)) := mul_lt_mul_of_pos_left hlt hA0
      _ ≤ A * (η * (2 * mass w S)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hη.le) hA0.le
      _ = _ := by unfold η; field_simp
  refine ⟨⟨p,hp⟩, ?_⟩
  unfold mass at *
  linarith only [sum_sdiff fits (f := w), hlow]

#print axioms count
#print axioms allPoints
end Shafarevich
end
