module

public import Icosahedral.Characters
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-! An exhaustive computation with actual even permutations of five letters. -/
@[expose] public section
namespace Icosahedral

abbrev A5 := alternatingGroup (Fin 5)
abbrev S5 := Equiv.Perm (Fin 5)

theorem order_A5 : Fintype.card A5 = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

def representative : Class → S5
  | .id => 1
  | .two => Equiv.swap 0 1 * Equiv.swap 2 3
  | .three => Equiv.swap 0 1 * Equiv.swap 1 2
  | .fiveA => finRotate 5
  | .fiveB => (finRotate 5)^2

def evenPerms : List S5 :=
  (permsOfList (List.finRange 5)).filter fun p => Equiv.Perm.sign p = 1

theorem mem_evenPerms (p : S5) : p ∈ evenPerms ↔ p ∈ alternatingGroup (Fin 5) := by
  have h : p ∈ permsOfList (List.finRange 5) := mem_permsOfList_of_mem (by simp)
  simp [evenPerms, h, Equiv.Perm.mem_alternatingGroup]

def letters (p : S5) : List (Fin 5) := List.ofFn fun i => p i

theorem letters_injective : Function.Injective letters := by
  intro p q hp
  exact Equiv.ext (congrFun (List.ofFn_injective hp))

def orbit (c : Class) : Finset (List (Fin 5)) :=
  (evenPerms.map fun h => letters (h * representative c * h⁻¹)).toFinset

theorem orbit_iff (p : S5) (c : Class) :
    letters p ∈ orbit c ↔ ∃ h : A5, h.val * representative c * h.val⁻¹ = p := by
  simp only [orbit, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨h, hh, he⟩
    exact ⟨⟨h, (mem_evenPerms h).1 hh⟩, letters_injective he⟩
  · rintro ⟨h, he⟩
    exact ⟨h.val, (mem_evenPerms _).2 h.property, congrArg letters he⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem orbit_sizes (c : Class) : (orbit c).card = size c := by
  cases c <;> decide +kernel

def labels : List Class := [.id, .two, .three, .fiveA, .fiveB]

theorem mem_labels (c : Class) : c ∈ labels := by cases c <;> decide

def classify (w : List (Fin 5)) : Class :=
  if w ∈ orbit .id then .id else if w ∈ orbit .two then .two else
  if w ∈ orbit .three then .three else if w ∈ orbit .fiveA then .fiveA else .fiveB

private def censusCheck : Bool :=
  (evenPerms.map letters).all fun w => labels.all fun c =>
    decide (w ∈ orbit c ↔ classify w = c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem censusPasses : censusCheck = true := by decide +kernel

theorem conjugacy_class (p : A5) (c : Class) :
    classify (letters p.val) = c ↔ ∃ h : A5, h.val * representative c * h.val⁻¹ = p.val := by
  have hm : letters p.val ∈ evenPerms.map letters :=
    List.mem_map.mpr ⟨p.val, (mem_evenPerms _).2 p.property, rfl⟩
  have hc := List.all_eq_true.mp (List.all_eq_true.mp censusPasses _ hm) c (mem_labels c)
  rw [← orbit_iff]
  exact (of_decide_eq_true hc).symm


def classOf (p : A5) : Class := classify (letters p.val)

def evenRepresentative (c : Class) : A5 :=
  ⟨representative c, by rw [Equiv.Perm.mem_alternatingGroup]; cases c <;> decide +kernel⟩

theorem classOf_eq_iff_isConj (p : A5) (c : Class) :
    classOf p = c ↔ IsConj (evenRepresentative c) p := by
  rw [classOf, conjugacy_class, isConj_iff]
  constructor
  · rintro ⟨h, he⟩
    exact ⟨h, Subtype.ext he⟩
  · rintro ⟨h, he⟩
    exact ⟨h, congrArg Subtype.val he⟩

def classMembers (c : Class) : Finset A5 := Finset.univ.filter fun p => classOf p = c

private def memberWord {c : Class} (p : ↥(classMembers c)) : ↥(orbit c) :=
  ⟨letters p.val.val, (orbit_iff _ _).2 <| (conjugacy_class _ _).1
    (Finset.mem_filter.mp p.property).2⟩

theorem class_population (c : Class) : (classMembers c).card = size c := by
  rw [← orbit_sizes, ← Fintype.card_coe, ← Fintype.card_coe]
  apply Fintype.card_congr (Equiv.ofBijective memberWord _)
  constructor
  · intro p q h
    exact Subtype.ext (Subtype.ext (letters_injective (congrArg Subtype.val h)))
  · rintro ⟨w, hw⟩
    simp only [orbit, List.mem_toFinset, List.mem_map] at hw
    obtain ⟨h, hm, he⟩ := hw
    let a : A5 := ⟨h, (mem_evenPerms _).1 hm⟩
    let g := a * evenRepresentative c * a⁻¹
    have hg : classOf g = c := (classOf_eq_iff_isConj _ _).2 (isConj_iff.2 ⟨a, rfl⟩)
    exact ⟨⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩, Subtype.ext he⟩

/-- The Gram identity summed over the elements of mathlib's alternating group. -/
theorem group_orthogonality (i j : Row) :
    ∑ p : A5, character i (classOf p) * character j (classOf p) =
    if i = j then 60 else 0 := by
  let f := fun c => character i c * character j c
  have h := Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset A5))
    (t := labels.toFinset) (g := classOf)
    (fun a _ => List.mem_toFinset.mpr (mem_labels (classOf a))) f
  change ∑ p : A5, f (classOf p) = _
  rw [← h]
  have hc (c : Class) : (Finset.univ.filter (fun p : A5 => classOf p = c)).card = size c := class_population c
  simp only [Finset.sum_const, hc, nsmul_eq_mul]
  rw [← orthogonality]
  simp [labels, size, weighted, f]
  ring

set_option maxRecDepth 16000 in
private theorem involution_check :
    evenPerms.all (fun p => decide ((letters (p*p) = letters 1) →
      (classify (letters p) = .id ∨ classify (letters p) = .two))) = true := by decide +kernel

theorem possible_conjugations (g : A5) (hg : g*g = 1) :
    classOf g = .id ∨ classOf g = .two := by
  have h := of_decide_eq_true (List.all_eq_true.mp involution_check g.val ((mem_evenPerms _).2 g.property))
  exact h (congrArg letters (congrArg Subtype.val hg))

set_option maxRecDepth 16000 in
private theorem fixed_letter_check : evenPerms.all (fun p => decide
    (fixedLetters (classify (letters p)) =
      ((List.finRange 5).filter fun i => p i = i).length)) = true := by decide +kernel

theorem quintic_fixed_letters (g : A5) :
    (((List.finRange 5).filter fun i => g.val i = i).length : ℝ) = 1 + character .tensor (classOf g) := by
  have h := of_decide_eq_true (List.all_eq_true.mp fixed_letter_check g.val ((mem_evenPerms _).2 g.property))
  rw [← h]
  exact quintic_character _

set_option maxRecDepth 16000 in
private theorem inverse_check : evenPerms.all (fun p => decide
    (classify (letters p⁻¹) = classify (letters p))) = true := by decide +kernel

theorem classOf_inv (g : A5) : classOf g⁻¹ = classOf g :=
  of_decide_eq_true (List.all_eq_true.mp inverse_check g.val ((mem_evenPerms _).2 g.property))

theorem classOf_identity (g : A5) : classOf g = .id ↔ g = 1 := by
  rw [classOf_eq_iff_isConj, isConj_iff]
  change (∃ h : A5, h * 1 * h⁻¹ = g) ↔ g = 1
  simp [eq_comm]

end Icosahedral
