import Mathlib.Order.WellFounded
import Mathlib.Basic.Real.Basic

/-!
# Selecting maximal special subvarieties by defect pairs

The order is inclusion of irreducible relatively closed subvarieties in a
fixed input. The label p identifies the smooth rank stratum containing the
general point. All geometric hypotheses are explicit. No stratification,
period comparison, degree estimate or oracle for the optima is built here.
-/

namespace DefectPairs

variable {X I : Type*} [PartialOrder X]

def optimal (b : X → ℤ) (x : X) : Prop := ∀ y, x < y → b x < b y

def candidate (p : X → I) (b : X → ℤ) (x : X) : Prop :=
  ∀ y, x < y → p x = p y → b x < b y

def passes (b : X → ℤ) (x : X) : Prop :=
  ∀ y, x < y → optimal b y → b x ≤ b y

def lastIn (P : X → Prop) (x : X) : Prop := P x ∧ ∀ y, x < y → ¬ P y

variable (wf : WellFounded ((· > ·) : X → X → Prop))

include wf in
theorem extendToMax (P : X → Prop) {x : X} (hx : P x) :
    ∃ z, x ≤ z ∧ lastIn P z := by
  classical
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ :=
    wf.has_min {y : X | x ≤ y ∧ P y} ⟨x, le_rfl, hx⟩
  exact ⟨z, h1, h2, fun y hy hpy => h3 y ⟨h1.trans hy.le, hpy⟩ hy⟩

include wf in
theorem specialTest (b : X → ℤ) (special : X → Prop)
    (base : ∀ x y, x < y → special x → b x ≤ b y)
    (drop : ∀ x, ¬ special x → ∃ y, x < y ∧ b y < b x)
    (x : X) : passes b x ↔ special x := by
  constructor
  · intro hx
    by_contra h
    obtain ⟨y, hxy, hy⟩ := drop x h
    obtain ⟨z, hyz, hz, hmax⟩ := extendToMax wf (fun t => b t < b x) hy
    have opt : optimal b z := by
      intro t ht
      exact hz.trans_le (le_of_not_gt (hmax t ht))
    exact (not_le.mpr hz) (hx z (hxy.trans_le hyz) opt)
  · exact fun h y hy _ => base x y hy h

/-- For every predicate on pairs, every maximal member occurs among
the candidates. Only special subvarieties need satisfy the fiber identity. -/
theorem candidateOfMax (p : X → I) (b e : X → ℤ) (special : X → Prop)
    (base : ∀ x y, x < y → special x → b x ≤ b y)
    (drop : ∀ x, ¬ special x → ∃ y, x < y ∧ b y < b x)
    (fiber : ∀ x y, special x → special y → p x = p y → e x - b x = e y - b y)
    (test : ℤ → ℤ → Prop) (x : X)
    (hx : lastIn (fun t => special t ∧ test (b t) (e t)) x) :
    candidate p b x := by
  intro y hxy hp
  have h := base x y hxy hx.1.1
  by_contra hn
  have hb := le_antisymm h (le_of_not_gt hn)
  have hs : special y := by
    by_contra bad
    obtain ⟨z, hyz, hz⟩ := drop y bad
    exact (not_le.mpr (hz.trans_eq hb.symm)) (base x z (hxy.trans hyz) hx.1.1)
  have he := fiber x y hx.1.1 hs hp
  rw [hb] at he
  have eq : e x = e y := sub_left_injective he
  exact hx.2 y hxy ⟨hs, hb ▸ eq ▸ hx.1.2⟩

include wf in
theorem filterCorrect (p : X → I) (b e : X → ℤ) (special : X → Prop)
    (base : ∀ x y, x < y → special x → b x ≤ b y)
    (drop : ∀ x, ¬ special x → ∃ y, x < y ∧ b y < b x)
    (fiber : ∀ x y, special x → special y → p x = p y → e x - b x = e y - b y)
    (test : ℤ → ℤ → Prop) (x : X) :
    lastIn (fun t => candidate p b t ∧ passes b t ∧ test (b t) (e t)) x ↔
    lastIn (fun t => special t ∧ test (b t) (e t)) x := by
  simp only [specialTest wf b special base drop]
  have candidates := candidateOfMax p b e special base drop fiber test
  constructor
  · intro hx
    refine ⟨hx.1.2, ?_⟩
    intro y hxy hy
    obtain ⟨z, hyz, hz⟩ := extendToMax wf
      (fun t => special t ∧ test (b t) (e t)) hy
    exact hx.2 z (hxy.trans_le hyz) ⟨candidates z hz, hz.1⟩
  · exact fun h => ⟨⟨candidates x h, h.1⟩, fun y hy ht => h.2 y hy ht.2⟩

#print axioms extendToMax
#print axioms specialTest
#print axioms candidateOfMax
#print axioms filterCorrect

end DefectPairs
