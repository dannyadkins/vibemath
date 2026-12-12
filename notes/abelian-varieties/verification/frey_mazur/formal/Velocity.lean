import frey_mazur.formal.Tangent
import frey_mazur.formal.Coordinates

set_option autoImplicit false
noncomputable section
namespace Coleman.Velocity
open Filter Topology Asymptotics Bump Period
variable {n : ℕ}
local notation "V" => Fin n → ℝ

theorem metric {Y : Type} [NormedAddCommGroup Y] [CompactSpace Y] [PreconnectedSpace Y]
    (T : Differential.Frame (V) Y) :
    ∃ q : (V) →+ Y, IsCoveringMap q ∧
      HasFDerivAt (fun x => T.e.symm (q x)) (ContinuousLinearMap.id ℝ (V)) 0 := by
  obtain ⟨S,hs⟩ := Differential.prescribed T
  obtain ⟨H,hh⟩ := Taylor.prescribed S
  rw [hs] at hh
  refine ⟨H.exp,Inverse.cover H,?_⟩
  obtain ⟨K,U,hU,lip⟩ := T.inv
  have ht : Tendsto T.e (𝓝 0) (𝓝 0) := T.zero ▸ T.e.continuousAt T.origin
  have he : Tendsto H.exp (𝓝 0) (𝓝 0) := by simpa using H.continuous.tendsto 0
  have z : T.e.symm 0 = 0 := by rw [← T.zero,T.e.left_inv T.origin]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  have c : Continuous (fun x : V => K * (2 * H.C * ‖x‖)) := by fun_prop
  have b := (c.tendsto 0).eventually (gt_mem_nhds (a := ε) (by simpa using hε))
  filter_upwards [T.e.open_source.mem_nhds T.origin,ht hU,he hU,b] with x hx a d e
  simp only [map_zero,z,sub_zero,zero_add,ContinuousLinearMap.id_apply]
  have l := lip.dist_le_mul _ d _ a
  rw [T.e.left_inv hx,dist_eq_norm,dist_comm] at l
  have k := H.close x
  rw [hh] at k
  refine l.trans ((mul_le_mul_of_nonneg_left k K.coe_nonneg).trans ?_)
  rw [sq,← mul_assoc (2 * H.C),← mul_assoc (K : ℝ)]
  exact mul_le_mul_of_nonneg_right e.le (norm_nonneg x)

#print axioms metric

def AtZero {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] (e : OpenPartialHomeomorph (V) Y) :=
  ∃ q : (V) →+ Y, IsCoveringMap q ∧
    HasFDerivAt (fun x => e.symm (q x)) (ContinuousLinearMap.id ℝ (V)) 0

variable {Y : Type} [AddCommGroup Y] [TopologicalSpace Y]

theorem prescribed {Y : Type} [AddCommGroup Y] [t : TopologicalSpace Y] [CompactSpace Y] [PreconnectedSpace Y]
    {n : ℕ} (U : Lie.Chart (Fin n → ℝ) Y) (G : AddGroupNorm Y)
    (good : G.toNormedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace = t)
    (K : ℝ) (hk : 0 ≤ K) (S : Set (Fin n → ℝ)) (hs : S ∈ 𝓝 0) (src : S ⊆ U.e.source)
    (b : ∀ x ∈ S, ∀ y ∈ S, G (U.e x - U.e y) ≤ K^2 * dist x y ∧
        dist x y ≤ K * G (U.e x - U.e y)) : AtZero U.e := by
  subst t
  let _ := G.toNormedAddCommGroup
  refine metric (Y := Y) ⟨U.e,U.o,U.zero,?_,?_,U.add⟩
  · refine ⟨⟨K^2,sq_nonneg _⟩,S,hs,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    rw [dist_eq_norm (U.e x)]
    exact (b x hx y hy).1
  · have im : U.e '' S ∈ 𝓝 (0 : Y) := by
      have eq := U.e.map_nhds_eq U.o
      rw [U.zero] at eq
      rw [← eq]
      exact Filter.image_mem_map hs
    refine ⟨⟨K,hk⟩,U.e '' S,im,LipschitzOnWith.of_dist_le_mul ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [U.e.left_inv (src hx),U.e.left_inv (src hy),dist_eq_norm (U.e x)]
    exact (b x hx y hy).2

theorem local_exp {n : ℕ} [CompactSpace Y] [PreconnectedSpace Y] [IsTopologicalAddGroup Y]
    (U : Lie.Chart (Fin n → ℝ) Y) : AtZero U.e := by
  obtain ⟨r,hr,K,d⟩ := Lie.bounds U
  obtain ⟨S,hs,src,h⟩ := d.both
  exact prescribed U _ (compatible _ d.cont) K d.nonneg S hs src h


theorem normalized [CompactSpace Y] [PreconnectedSpace Y] [IsTopologicalAddGroup Y]
    (U : Lie.Chart (V) Y) {p : (V) →+ Y} (hp : IsCoveringMap p) :
    ∃ L : (V) ≃L[ℝ] (V), HasFDerivAt (fun x => U.e.symm (p x)) L.toContinuousLinearMap 0 := by
  obtain ⟨q,hq,h⟩ := local_exp U
  obtain ⟨D,hD⟩ := Tangent.coordinate hp hq
  let L := D.toContinuousLinearEquiv
  refine ⟨L,?_⟩
  have a : HasFDerivAt (fun x => U.e.symm (q x)) (ContinuousLinearMap.id ℝ (V)) (L 0) :=
    (map_zero L).symm ▸ h
  have e : (fun x => U.e.symm (p x)) = (fun x => U.e.symm (q x)) ∘ L :=
    funext fun x => congrArg U.e.symm (hD x).symm
  rw [e]
  exact a.comp 0 L.hasFDerivAt

#print axioms local_exp
#print axioms normalized
end Coleman.Velocity
end
