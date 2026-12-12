import frey_mazur.formal.Grid
import frey_mazur.formal.Growth

set_option autoImplicit false
noncomputable section
namespace Coleman.Sampling
open Grid Growth
variable {g b d n : ℕ} {C : ℝ}

abbrev Coeff (g d : ℕ) := (Fin (g+1) → Fin d) → ℂ
abbrev Sections (g b d : ℕ) := Coeff g d →ₗ[ℂ] (Fin b → V g → ℂ)

def measure (s : Sections g b d) (v : Fin n → ℂ) :
    Coeff g d →ₗ[ℂ] (Fin b × (Fin g → Fin n) → ℂ) where
  toFun x t := s x t.1 (v ∘ t.2)
  map_add' := by intro x y;funext t;rw [map_add];rfl
  map_smul' := by intro c x;funext t;rw [map_smul];rfl

theorem kernel (s : Sections g b d) (v : Fin n → ℂ) (lt : b*n^g < d^(g+1)) :
    ∃ a, a ≠ 0 ∧ ∀ i α, s a i (v ∘ α) = 0 := by
  have k : LinearMap.ker (measure s v) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Coeff,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,
      Fintype.card_fun,Fintype.card_fin] using lt
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  exact ⟨x,ne,fun i α => congrFun (LinearMap.mem_ker.mp hx) (i,α)⟩

def Controlled (s : Sections g b d) (C : ℝ) : Prop :=
  ∀ a, a ≠ 0 → ∃ M : ℝ, 0 < M ∧ (∀ i, regular (s a i) (C ^ d * M)) ∧
    ∃ i x, ‖x‖ ≤ 1 ∧ M ≤ ‖s a i x‖

theorem obstruction (s : Sections g b d) (lt : b*n^g < d^(g+1))
    (rate : ratio g n d C < 1) : ¬ Controlled s C := by
  intro h
  obtain ⟨v,hv⟩ := Nodes.exists_good n
  obtain ⟨a,ne,vanish⟩ := kernel s v lt
  obtain ⟨M,pos,reg,i,x,nx,low⟩ := h a ne
  have upper := low.trans (Grid.grid (reg i) hv (vanish i) x nx)
  apply (mul_lt_of_lt_one_left pos rate).not_ge
  unfold ratio
  convert upper using 1
  ring

theorem impossible (c : 1 ≤ C)
    (s : ∀ d, 0 < d → Sections g b d) :
    ¬ ∀ d hd, Controlled (s d hd) C := by
  obtain ⟨n,d,hd,lt,t⟩ := Growth.choose g b c
  exact fun h => obstruction (s d hd) lt t (h d hd)

#print axioms kernel
#print axioms obstruction
#print axioms impossible

end Coleman.Sampling
end
