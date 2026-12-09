import Mathlib.Tactic

namespace FermatReduction

variable {K : Type*} [Field K]

def moment3 (t : K) := 2*t^3 - 3*t^2 + t

def moment5 (t : K) := 24*t^5 - 60*t^4 + 50*t^3 - 15*t^2 + t

/-- The third moment on the three coordinate charts, after clearing denominators. -/
theorem chart_factors (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (hu' : 1-u ≠ 0) (hv' : 1-v ≠ 0)
    (h₀ : moment3 u + moment3 v = 0)
    (h₁ : moment3 u⁻¹ + moment3 v⁻¹ = 0)
    (h₂ : moment3 (1-u)⁻¹ + moment3 (1-v)⁻¹ = 0) :
    let a := u+v
    let b := u*v
    (a-1)*(2*a^2-a-6*b)=0 ∧
    (b-a)*((a+6)*b-2*a^2)=0 ∧
    (b-1)*((a-8)*b+a^2+a)=0 := by
  dsimp [moment3] at *
  constructor
  · linear_combination h₀
  constructor
  · field_simp [hu,hv] at h₁
    linear_combination h₁
  · field_simp [hu',hv'] at h₂
    linear_combination -h₂

/-- One chart has unit sum. The three alternatives are its original,
reciprocal, and reciprocal-complement coordinate descriptions. -/
theorem one_chart {a b : K} (hb : b ≠ 0) (h₆ : (6 : K) ≠ 0)
    (h₀ : (a-1)*(2*a^2-a-6*b)=0)
    (h₁ : (b-a)*((a+6)*b-2*a^2)=0) :
    a=1 ∨ b=a ∨ b=1 := by
  by_cases ha : a=1
  · exact Or.inl ha
  by_cases hba : b=a
  · exact Or.inr (Or.inl hba)
  have f := (mul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr ha)
  have g := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hba)
  have h : a*(b-1)=0 := by linear_combination f + g
  rcases mul_eq_zero.mp h with az | bz
  · subst a
    have eq : (6:K)*b=0 := by linear_combination -f
    exact False.elim (hb ((mul_eq_zero.mp eq).resolve_left h₆))
  · exact Or.inr (Or.inr (sub_eq_zero.mp bz))

/-- In the unit-sum chart the fifth-moment test removes the exceptional
product 2/7 in all characteristics prime to 210. -/
theorem normalized_pair {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hc : (210 : K) ≠ 0) (hs : u+v=1)
    (h₃ : moment3 u⁻¹ + moment3 v⁻¹ = 0)
    (h₅ : moment5 u⁻¹ + moment5 v⁻¹ = 0) : u*v=1 := by
  have v_eq : v=1-u := by linear_combination hs
  have third : (u*v-1)*(7*(u*v)-2)=0 := by
    unfold moment3 at h₃
    field_simp [hu,hv] at h₃
    rw [v_eq] at h₃ ⊢
    linear_combination h₃
  have fifth : 31*(u*v)^4-285*(u*v)^3+410*(u*v)^2-180*(u*v)+24=0 := by
    unfold moment5 at h₅
    field_simp [hu,hv] at h₅
    rw [v_eq] at h₅ ⊢
    linear_combination h₅
  rcases mul_eq_zero.mp third with h | h
  · exact sub_eq_zero.mp h
  · have bad : (210:K)*2^5=0 := by
      linear_combination (74431*(u*v)^3-663019*(u*v)^2+794976*(u*v)-205044)*h - 7^5*fifth
    have h₂ : (2:K) ≠ 0 := by
      intro hz
      apply hc
      linear_combination 105*hz
    exact False.elim ((mul_ne_zero hc (pow_ne_zero _ h₂)) bad)

#print axioms chart_factors
#print axioms one_chart
#print axioms normalized_pair

end FermatReduction
