import frey_mazur.formal.Smooth
import frey_mazur.formal.Compact
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
noncomputable section
namespace Coleman.Rosati
open Module
variable {R : Type} [Ring R]

/-- An integral positive symmetric pairing, for example
the ordinary trace of x times the Rosati adjoint of y. -/
structure Form (R : Type) [Ring R] where
  B : R →+ R →+ ℤ
  symm : ∀ u v, B u v = B v u
  pos : ∀ x, x ≠ 0 → 0 < B x x

namespace Form
variable (H : Form R)

def weight (s : Finset R) := ∏ z ∈ s, H.B z z

def coef (s : Finset R) (x z : R) : ℤ :=
  open scoped Classical in
  H.B z x * H.weight (s.erase z)

def Orth (s : Finset R) : Prop :=
  (∀ u ∈ s, u ≠ 0) ∧ (∀ u ∈ s, ∀ v ∈ s, u ≠ v → H.B u v = 0)

def remainder (s : Finset R) (x : R) :=
  H.weight s • x - ∑ z ∈ s, H.coef s x z • z

theorem weight_pos {s : Finset R} (h : H.Orth s) : 0 < H.weight s :=
  Finset.prod_pos fun z hz => H.pos z (h.1 z hz)

theorem weight_split {s : Finset R} {u : R} (hu : u ∈ s) (x : R) :
    H.weight s * H.B u x = H.coef s x u * H.B u u := by
  classical
  rw [coef,weight,← Finset.mul_prod_erase s (fun t => H.B t t) hu,weight]
  ring

theorem perpendicular {s : Finset R} (h : H.Orth s) (x : R) {u : R} (hu : u ∈ s) :
    H.B u (H.remainder s x) = 0 := by
  classical
  simp only [remainder,map_sub,map_sum,map_zsmul]
  simp only [zsmul_eq_mul,Int.cast_id]
  rw [Finset.sum_eq_single_of_mem u hu,← H.weight_split hu,sub_self]
  exact fun v hv e => by rw [h.2 u hu v hv e.symm,mul_zero]

theorem test {s : Finset R} (h : H.Orth s) (x z : R) (k : ∀ u ∈ s, H.B u z = 0)
    (e : H.B (H.remainder s x) z = 0) : H.B x z = 0 := by
  rw [H.symm,remainder,map_sub,map_zsmul,map_sum] at e
  have l : ∑ t ∈ s, H.B z (H.coef s x t • t) = 0 := Finset.sum_eq_zero (fun t ht => by
    rw [map_zsmul,H.symm,k t ht,smul_zero])
  rw [l,sub_zero,zsmul_eq_mul,H.symm] at e
  exact (mul_eq_zero.mp e).resolve_left (H.weight_pos h).ne'

theorem enlarge (t : Finset R) :
    ∃ s : Finset R, H.Orth s ∧ ∀ z, (∀ u ∈ s, H.B u z = 0) → ∀ x ∈ t, H.B x z = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Orth]⟩
  | @insert x t _ ih =>
    obtain ⟨s,h,p⟩ := ih
    by_cases e : H.remainder s x = 0
    · refine ⟨s,h,fun z k => ?_⟩
      rw [Finset.forall_mem_insert]
      exact ⟨H.test h x z k (by simp [e]),p z k⟩
    refine ⟨insert (H.remainder s x) s,⟨?_,?_⟩,?_⟩
    · rw [Finset.forall_mem_insert]
      exact ⟨e,h.1⟩
    · intro u hu v hv f
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · exact (f rfl).elim
        rw [H.symm]
        exact H.perpendicular h x hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact H.perpendicular h x hu
      exact h.2 u hu v hv f
    intro z k
    rw [Finset.forall_mem_insert] at k ⊢
    exact ⟨H.test h x z k.2 k.1,p z k.2⟩

theorem spanning {r : ℕ} (b : Basis (Fin r) ℤ R) :
    ∃ s : Finset R, H.Orth s ∧ ∀ x, H.weight s • x = ∑ z ∈ s, H.coef s x z • z := by
  classical
  obtain ⟨s,h,q⟩ := H.enlarge (Finset.univ.image b)
  refine ⟨s,h,fun x => sub_eq_zero.mp ?_⟩
  let z := H.remainder s x
  have f := q z (fun _ hu => H.perpendicular h x hu)
  have e : H.B z z = 0 := by
    calc
      H.B z z = H.B z (∑ i, b.repr z i • b i) := by rw [b.sum_repr]
      _ = 0 := by
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro i hi
        rw [map_zsmul,H.symm,f (b i) (Finset.mem_image_of_mem b hi),smul_zero]
  exact Classical.byContradiction fun nz => (H.pos z nz).ne' e

#print axioms perpendicular
#print axioms enlarge
#print axioms spanning
end Form

open scoped Matrix
open scoped Classical
variable {n : ℕ}
local notation "V" => Fin n → ℝ

namespace Form
variable (H : Form R) (s : Finset R)
    (F : R →+* Module.End ℝ (Fin n → ℝ))

def Bsum (x y : V) := ∑ i ∈ s, (H.weight (s.erase i) : ℝ) * (F i x ⬝ᵥ F i y)

theorem symmetric (x y : V) : H.Bsum s F x y = H.Bsum s F y x := by
  apply Finset.sum_congr rfl
  exact fun i _ => by rw [dotProduct_comm]

def vector : LinearMap.BilinForm ℝ (V) where
  toFun x := {
    toFun := H.Bsum s F x
    map_add' := by
      intro y z
      simp only [Bsum,map_add,dotProduct_add,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro a y
      simp only [Bsum,map_smul,dotProduct_smul,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring }
  map_add' := by
    intro y z
    apply LinearMap.ext
    intro x
    change H.Bsum s F (y+z) x = H.Bsum s F y x + H.Bsum s F z x
    simp only [Bsum,map_add,add_dotProduct,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a y
    apply LinearMap.ext
    intro x
    change H.Bsum s F (a • y) x = a • H.Bsum s F y x
    simp only [Bsum,map_smul,smul_dotProduct,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

variable (h : H.Orth s)
    (sp : ∀ x, H.weight s • x = ∑ z ∈ s, H.coef s x z • z)

include sp in
theorem expand (x : V) (a : R) :
    (H.weight s : ℝ) • F a x = ∑ i ∈ s, (H.coef s a i : ℝ) • F i x := by
  have e := congrArg (fun u => F u x) (sp a)
  simp only [map_zsmul,map_sum,LinearMap.sum_apply,LinearMap.smul_apply] at e
  simpa only [Int.cast_smul_eq_zsmul] using e

include h sp in
theorem positive (x : V) (hx : x ≠ 0) : 0 < H.Bsum s F x x := by
  have a (i : R) : 0 < (H.weight (s.erase i) : ℝ) := by
    have hp : 0 < H.weight (s.erase i) :=
      Finset.prod_pos fun z hz => H.pos z (h.1 z (Finset.mem_of_mem_erase hz))
    exact Int.cast_pos.mpr hp
  have b (z : V) : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have m : ∃ i ∈ s, F i x ≠ 0 := by
    by_contra! bad
    have e := H.expand s F sp x 1
    rw [Finset.sum_eq_zero (fun i hi => by rw [bad i hi,smul_zero]),map_one] at e
    exact hx ((smul_eq_zero.mp e).resolve_left (Int.cast_ne_zero.mpr (H.weight_pos h).ne'))
  obtain ⟨i,hi,hz⟩ := m
  exact Finset.sum_pos' (fun j _ => mul_nonneg (a j).le (b _))
    ⟨i,hi,mul_pos (a i) (lt_of_le_of_ne (b _) (fun e => hz (dotProduct_self_eq_zero.mp e.symm)))⟩

include sp in
theorem transition (u : R) (x y : V) :
    (H.weight s : ℝ) * H.Bsum s F (F u x) y =
      ∑ i ∈ s, ∑ j ∈ s, (H.weight (s.erase i) : ℝ) *
        (H.coef s (i*u) j : ℝ) * (F j x ⬝ᵥ F i y) := by
  rw [Bsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_left_comm,← smul_eq_mul (H.weight s : ℝ),← smul_dotProduct,
    show F i (F u x) = F (i*u) x by rw [map_mul];rfl,
    H.expand s F sp x (i*u),sum_dotProduct,Finset.mul_sum]
  simp only [smul_dotProduct,smul_eq_mul,mul_assoc]

include h sp in
theorem adjoint {u v : R} (adj : ∀ a b, H.B (a*u) b = H.B a (b*v)) (x y : V) :
    H.Bsum s F (F u x) y = H.Bsum s F x (F v y) := by
  apply mul_left_cancel₀ (Int.cast_ne_zero (α := ℝ) |>.mpr (H.weight_pos h).ne')
  rw [H.symmetric s F x (F v y),H.transition s F sp,H.transition s F sp,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [coef,coef,H.symm j (i*u),adj i j,dotProduct_comm]
  push_cast
  ring

#print axioms positive
#print axioms adjoint
end Form

/-- A positive symmetric form on real coordinates admits an orthonormal frame. -/
theorem orthonormal (B : LinearMap.BilinForm ℝ (V))
    (sym : ∀ x y, B x y = B y x) (pos : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ P : (V) ≃ₗ[ℝ] (V), ∀ x y, P x ⬝ᵥ P y = B x y := by
  have sy : LinearMap.IsSymm B := ⟨sym⟩
  have ex := LinearMap.BilinForm.exists_orthogonal_basis sy
  rw [Module.finrank_pi,Fintype.card_fin] at ex
  obtain ⟨b,h⟩ := ex
  let w := fun i => Real.sqrt (B (b i) (b i))
  let f : (V) →ₗ[ℝ] (V) := {
    toFun := fun x i => w i * b.repr x i
    map_add' := by intro x y;funext i;simp [mul_add]
    map_smul' := by intro c x;funext i;simp;ring }
  have eq (x y) : f x ⬝ᵥ f y = B x y := by
    calc
      _ = ∑ i, b.repr x i * b.repr y i * B (b i) (b i) := by
        apply Finset.sum_congr rfl
        intro i _
        change (w i * b.repr x i) * (w i * b.repr y i) = _
        rw [← Real.sq_sqrt (pos (b i) (b.ne_zero i)).le]
        dsimp [w]
        ring
      _ = B (∑ i, b.repr x i • b i) y := by
        rw [map_sum,LinearMap.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,LinearMap.smul_apply]
        have e : B (b i) y = b.repr y i * B (b i) (b i) := by
          calc
            _ = B (b i) (∑ j, b.repr y j • b j) := by rw [b.sum_repr]
            _ = _ := by
              simp only [map_sum,map_smul,smul_eq_mul]
              rw [Finset.sum_eq_single i]
              · intro j _ ne
                rw [h ne.symm,mul_zero]
              · simp
        rw [e,smul_eq_mul,mul_assoc]
      _ = _ := by rw [b.sum_repr]
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    by_contra ne
    have hpos := pos x ne
    rw [← eq,hx,zero_dotProduct] at hpos
    exact lt_irrefl _ hpos
  exact ⟨LinearEquiv.ofInjectiveEndo f inj,eq⟩

/-- Right multiplication adjoints for a positive integral form on a ring
give Euclidean adjoints for every finite-dimensional real representation. -/
theorem realize {r : ℕ} (b : Basis (Fin r) ℤ R) (H : Form R)
    (F : R →+* Module.End ℝ (V)) :
    ∃ P : (V) ≃ₗ[ℝ] (V), ∀ u v, (∀ a b, H.B (a*u) b = H.B a (b*v)) →
      ∀ x y, P (F u x) ⬝ᵥ P y = P x ⬝ᵥ P (F v y) := by
  obtain ⟨s,h,sp⟩ := H.spanning b
  obtain ⟨P,hP⟩ := orthonormal (H.vector s F) (H.symmetric s F) (H.positive s F h sp)
  refine ⟨P,fun u v adj x y => ?_⟩
  rw [hP,hP]
  exact H.adjoint s F h sp adj x y

#print axioms orthonormal
#print axioms realize
end Coleman.Rosati
end
