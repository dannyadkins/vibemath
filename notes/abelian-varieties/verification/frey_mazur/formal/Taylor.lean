import frey_mazur.formal.Inverse

set_option autoImplicit false
noncomputable section
namespace Coleman.Taylor
open Filter Topology Inverse
variable {n : ℕ}

structure Coordinates (n : ℕ) (Y : Type) [NormedAddCommGroup Y] where
  e : OpenPartialHomeomorph (Fin n → ℝ) Y
  origin : 0 ∈ e.source
  zero : e 0 = 0
  c : ℝ
  r : ℝ
  pos : 0 < r
  lower : ∀ᶠ x in 𝓝 0, ‖x‖ ≤ c * ‖e x‖
  quad : ∀ x y, ‖x‖ + ‖y‖ < r → dist (e (x+y)) (e x + e y) ≤ c * (‖x‖ + ‖y‖)^2

theorem prescribed {Y : Type} [NormedAddCommGroup Y] [CompactSpace Y]
    (T : Coordinates n Y) :
    ∃ H : Inverse.Local (Fin n → ℝ) Y, H.e = T.e := by
  obtain ⟨B,hB⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := Y)).isBounded
  let C := max 1 (max T.c (B / T.r^2))
  have cp : 0 < C := lt_max_of_lt_left zero_lt_one
  have cC : T.c ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨⟨⟨T.e,T.zero,T.e.continuousAt T.origin,C,cp,?_⟩,?_,?_⟩,rfl⟩
  · intro x y
    by_cases e : ‖x‖ + ‖y‖ < T.r
    · exact (T.quad x y e).trans (mul_le_mul_of_nonneg_right cC (sq_nonneg _))
    have r := T.pos
    have b : B ≤ C*T.r^2 := (div_le_iff₀ (by positivity : 0 < T.r^2)).mp
      ((le_max_right _ _).trans (le_max_right _ _))
    exact (hB (Set.mem_univ _) (Set.mem_univ _)).trans (b.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.le (le_of_not_gt e) 2) cp.le))
  · filter_upwards [T.lower] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right cC (norm_nonneg _))
  · intro S hS
    have h := T.e.map_nhds_eq T.origin
    rw [T.zero] at h
    rw [← h]
    exact Filter.image_mem_map hS

theorem local_model {Y : Type} [NormedAddCommGroup Y] [CompactSpace Y]
    (T : Coordinates n Y) : Nonempty (Inverse.Local (Fin n → ℝ) Y) :=
  ⟨(prescribed T).choose⟩

#print axioms prescribed

def Model (n : ℕ) (Y : Type) [a : AddCommGroup Y] [t : TopologicalSpace Y] : Prop :=
  ∃ N : NormedAddCommGroup Y, N.toAddCommGroup = a ∧ N.toMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
    Nonempty (@Coordinates n Y N)

theorem chart {Y : Type} [a : AddCommGroup Y] [t : TopologicalSpace Y] [CompactSpace Y]
    [PreconnectedSpace Y] (h : Model n Y) : Nonempty (Logarithm.Chart n Y) := by
  obtain ⟨N,rfl,rfl,⟨T⟩⟩ := h
  obtain ⟨U⟩ := local_model T
  exact Inverse.chart U

#print axioms local_model
#print axioms chart
end Coleman.Taylor
end
