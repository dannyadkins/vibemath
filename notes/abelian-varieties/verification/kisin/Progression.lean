import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! A symmetric polynomial separating geometric progressions from a spectrum
with two distinct positive values. The product uses both orientations of a cut. -/
set_option autoImplicit false
namespace LocalWeights
open Finset
variable {I R : Type*} [Fintype I] [CommRing R]
open scoped Classical

def cut (x : I → R) (b : I → Bool) : R :=
  ∏ i, ∏ j, ∏ k, if b i = b j then 1 else (x i)^2 - x j * x k

def mixed (b : I → Bool) : Prop := ∃ i j, b i ≠ b j

noncomputable def test (x : I → R) : R :=
  ∑ b ∈ univ.filter mixed, cut x b

theorem permute (x : I → R) (e : Equiv.Perm I) : test (x ∘ e) = test x := by
  apply sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool))
  · intro b
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,j,h⟩
      refine ⟨e i,e j,?_⟩
      simpa [Equiv.arrowCongr] using h
    · rintro ⟨i,j,h⟩
      exact ⟨e.symm i,e.symm j,h⟩
  · intro b _
    unfold cut
    apply Fintype.prod_equiv e
    intro i
    apply Fintype.prod_equiv e
    intro j
    apply Fintype.prod_equiv e
    intro k
    simp [Equiv.arrowCongr]

theorem cross {x : I → R} {b : I → Bool} {i j k : I}
    (h : b i ≠ b j) (e : x i ^ 2 = x j * x k) : cut x b = 0 := by
  apply prod_eq_zero (mem_univ i)
  apply prod_eq_zero (mem_univ j)
  apply prod_eq_zero (mem_univ k)
  simp [h,e]

theorem progression {n : ℕ} (hn : 3 ≤ n) (x : Fin n → R)
    (step : ∀ i : ℕ, ∀ hi : i+2 < n,
      x ⟨i+1, by omega⟩ ^ 2 = x ⟨i,by omega⟩ * x ⟨i+2,hi⟩) : test x = 0 := by
  apply sum_eq_zero
  intro b hb
  by_contra h
  have same (i : ℕ) (hi : i+2 < n) :
      b ⟨i+1,by omega⟩ = b ⟨i,by omega⟩ ∧ b ⟨i+1,by omega⟩ = b ⟨i+2,hi⟩ := by
    constructor
    · exact by_contradiction fun he => h (cross he (step i hi))
    · exact by_contradiction fun he => h (cross he ((step i hi).trans (mul_comm _ _)))
  have const (i : ℕ) (hi : i < n) : b ⟨i,hi⟩ = b ⟨0,by omega⟩ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      refine Eq.trans ?_ (ih (by omega))
      cases i with
      | zero => exact (same 0 (by omega)).1
      | succ j => exact (same j hi).2.symm
  obtain ⟨i,j,hij⟩ := (mem_filter.mp hb).2
  exact hij ((const i i.isLt).trans (const j j.isLt).symm)

def pair (s : I → Bool) (i : I) : ℤ := if s i then 2 else 1

theorem pairs (s : I → Bool) (hs : mixed s) : test (pair s) ≠ 0 := by
  let c := fun i => !(s i)
  have hc : mixed c := by
    obtain ⟨i,j,h⟩ := hs
    exact ⟨i,j,by simpa [c] using h⟩
  have ne : s ≠ c := by
    obtain ⟨i,j,h⟩ := hs
    intro h'
    have := congrFun h' i
    simp [c] at this
  have good : cut (pair s) s ≠ 0 := by
    simp only [cut, prod_ne_zero_iff]
    intro i _ j _ k _
    unfold pair
    cases s i <;> cases s j <;> cases s k <;> decide
  have flip : cut (pair s) c = cut (pair s) s := by simp [cut,c]
  have rem (b : I → Bool) (hb : mixed b) (h : cut (pair s) b ≠ 0) :
      b = s ∨ b = c := by
    have f (i j : I) (e : s i = s j) : b i = b j := by
      by_contra u
      exact h (cross (k := i) u (by simp only [pair,e,pow_two]))
    obtain ⟨i,j,hij⟩ := hb
    have sn : s i ≠ s j := fun e => hij (f i j e)
    have comp {x y : Bool} (u : x ≠ y) : x = !y := by
      cases x <;> cases y <;> first | rfl | exact False.elim (u rfl)
    have other (k : I) (sk : s k ≠ s i) : s k = s j :=
      (comp sk).trans (comp sn.symm).symm
    by_cases hbi : b i = s i
    · left
      funext k
      by_cases sk : s k = s i
      · exact (f k i sk).trans (hbi.trans sk.symm)
      · have e := other k sk
        rw [f k j e,e,comp hij.symm,hbi,← comp sn.symm]
    · right
      funext k
      change b k = !(s k)
      by_cases sk : s k = s i
      · rw [f k i sk,sk,comp hbi]
      · have e := other k sk
        rw [f k j e,e,comp hij.symm,comp hbi,← comp sn.symm]
  unfold test
  rw [← sum_subset (s₁ := {s,c}) (by
    intro b hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _,hs⟩
    · exact mem_filter.mpr ⟨mem_univ _,hc⟩) (by
    intro b hb hbc
    by_contra h
    exact hbc (by simpa only [mem_insert,mem_singleton] using rem b (mem_filter.mp hb).2 h))]
  rw [sum_pair ne,flip,← two_mul]
  exact mul_ne_zero (by decide) good

#print axioms permute
#print axioms progression
#print axioms pairs
end LocalWeights
