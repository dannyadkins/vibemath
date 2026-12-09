import OrbitBounds

namespace FermatOrbitConcentration

open FermatLineDeterminant

private theorem pair_le_sum {I : Type*} [Fintype I] {a b : I} (ne : a ≠ b)
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) : f a + f b ≤ ∑ i, f i := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),add_comm]
  exact add_le_add_left (Finset.single_le_sum (fun i _ => hf i)
    (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ b⟩)) _

/-- A finite comparison using the two largest candidate degrees. The remainder
can include arbitrarily many factors of arbitrary multiplicity. -/
theorem at_most_one {I : Type*} [Fintype I] (t u D : I → ℝ)
    (tn : ∀ i, 0 ≤ t i) (un : ∀ i, 0 ≤ u i)
    (degree : ∑ i, t i ≤ 1) (height : ∑ i, u i ≤ 1+1/1000000)
    (global : 99/100 ≤ ∑ i, D i)
    (localDisc : ∀ i, D i+(t i)^2/2 ≤ 2*t i*u i+(1/1000000)*t i)
    (localUnit : ∀ i, u i ≤ (9/4)*D i+(1/1000000)*t i) :
    ∀ a b, 1/5 ≤ t a → 1/5 ≤ t b → a = b := by
  classical
  suffices ordered : ∀ a b, a ≠ b → 1/5 ≤ t a → t a ≤ t b → False by
    intro a b ha hb
    by_contra ne
    rcases le_total (t a) (t b) with h|h
    · exact ordered a b ne ha h
    · exact ordered b a (Ne.symm ne) hb h
  intro a b ne ha hab
  let S := Finset.univ.erase a
  have bS : b ∈ S := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ b⟩
  obtain ⟨m,hm,maximal⟩ := S.exists_max_image t ⟨b,bS⟩
  have am : a ≠ m := (Finset.ne_of_mem_erase hm).symm
  have ham := hab.trans (maximal _ bS)
  have mass := (pair_le_sum am t tn).trans degree
  have ta₁ : t a ≤ 1/2 := by linarith
  have tm₁ : t m ≤ 1 := by linarith
  have single := Finset.single_le_sum (s := Finset.univ) (fun i _ => un i) (Finset.mem_univ a)
  have ua₂ : u a ≤ 2 := by linarith
  have mix : (∑ i, t i*u i) ≤ t a*u a+t m*((∑ i, u i)-u a) := by
    have rest := Finset.sum_le_sum (s := S) fun i hi => mul_le_mul_of_nonneg_right (maximal i hi) (un i)
    rw [← Finset.mul_sum] at rest
    have su := Finset.sum_erase_add Finset.univ u (Finset.mem_univ a)
    have st := Finset.sum_erase_add Finset.univ (fun i => t i*u i) (Finset.mem_univ a)
    change (∑ i ∈ S, u i)+u a = _ at su
    change (∑ i ∈ S, t i*u i)+t a*u a = _ at st
    rw [← st, ← su,add_sub_cancel_right]
    linarith only [rest]
  have square := pair_le_sum am (fun i => (t i)^2/2) (fun _ => by positivity)
  have ds := Finset.sum_le_sum (s := Finset.univ) fun i _ => localDisc i
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at ds
  have bound : (∑ i, D i) ≤ 2*t a*u a+2*t m*(1-u a)-((t a)^2+(t m)^2)/2+3/1000000 := by
    nlinarith only [ds,square,mix,mul_le_mul_of_nonneg_left height (tn m),degree,tm₁]
  have small : (9/4)*(1/2)*(t a)^2 ≤ (2*(9/4)*t a-1)*u a+1/20000 := by
    nlinarith only [localUnit a,localDisc a,ta₁]
  by_cases half : 1/2 ≤ u a
  · have loss := mul_nonneg (sub_nonneg.mpr ham) (sub_nonneg.mpr half)
    have sa := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/5) ha
    have sm := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/5) (ha.trans ham)
    nlinarith only [bound,loss,sa,sm,mass,global]
  · have mono := mul_nonneg (show 0 ≤ 1-t a-t m by linarith)
      (show 0 ≤ 2*(1-u a)-((1-t a)+t m)/2 by linarith [tn a])
    apply no_split_with_errors ha ta₁ (un a) ua₂ small (D := ∑ i, D i)
    · nlinarith only [bound,mono]
    · linarith only [global]

#print axioms at_most_one
end FermatOrbitConcentration
