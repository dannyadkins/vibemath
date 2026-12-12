import frey_mazur.formal.Fractions

set_option autoImplicit false
noncomputable section
namespace Coleman.Windows
open Grid Sampling Fractions Filter Topology Metric Set
variable {g d b : ℕ} {Y : Type} [TopologicalSpace Y] {p : V g → Y}
    {U : Set Y} {w : Fin (g+1) → Y → ℂ}

structure Window (p : V g → Y) (U : Set Y) (w : Fin (g+1) → Y → ℂ) where
  F : Local p U w
  L : V g → V g
  dif : Differentiable ℂ L
  maps : ∀ z, ‖z‖ ≤ 4 → p (L z) ∈ F.W
  inner : IsOpen ((p ∘ L) '' ball 0 1)

def Window.core (D : Window p U w) : Set Y := (p ∘ D.L) '' ball 0 1

theorem Window.mem (D : Window p U w) : D.core ⊆ D.F.W := by
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_ball,dist_zero_right] at hx
  exact D.maps x (hx.le.trans (by norm_num))

theorem center (hp : Continuous p) (op : IsOpenMap p) (F : Local p U w)
    (x : V g) (hx : p x ∈ F.W) : ∃ D : Window p U w, p x ∈ D.core := by
  obtain ⟨r,hr,sm⟩ := Metric.mem_nhds_iff.mp ((F.op.preimage hp).mem_nhds hx)
  let c : ℂ := (r / 5 : ℝ)
  have nc : ‖c‖ = r / 5 := by rw [show c = ((r/5 : ℝ) : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have c0 : c ≠ 0 := norm_pos_iff.mp (nc.symm ▸ (by positivity : (0 : ℝ) < r / 5))
  let L := fun z : V g => x + c • z
  have o : IsOpenMap L := (Homeomorph.addLeft x).isOpenMap.comp (isOpenMap_smul₀ c0)
  have m (z : V g) (hz : ‖z‖ ≤ 4) : p (L z) ∈ F.W := by
    apply sm
    rw [mem_ball,dist_eq_norm,show L z = x + c • z from rfl,add_sub_cancel_left,norm_smul,nc]
    exact (mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ r / 5)).trans_lt (by linarith)
  exact ⟨⟨F,L,by unfold L;fun_prop,m,op.comp o _ isOpen_ball⟩,0,
    mem_ball_self zero_lt_one,by simp [L]⟩

theorem finite [CompactSpace Y] (hp : Continuous p) (op : IsOpenMap p)
    (onto : Function.Surjective p) (loc : ∀ y : Y, ∃ F : Local p U w, y ∈ F.W) :
    ∃ b : ℕ, ∃ D : Fin b → Window p U w, ∀ y, ∃ i, y ∈ (D i).core := by
  classical
  have h : ∀ y, ∃ D : Window p U w, y ∈ D.core := by
    intro y
    obtain ⟨x,rfl⟩ := onto y
    obtain ⟨F,hF⟩ := loc (p x)
    exact center hp op F x hF
  choose D hd using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun y => (D y).core)
    (fun y => (D y).inner) (fun y _ => mem_iUnion.mpr ⟨y,hd y⟩)
  let e := Fintype.equivFin ↥s
  refine ⟨_,fun i => D (e.symm i),?_⟩
  intro y
  obtain ⟨z,hz,hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  exact ⟨e ⟨z,hz⟩,by simpa using hy⟩

#print axioms center
#print axioms finite
end Coleman.Windows
end
