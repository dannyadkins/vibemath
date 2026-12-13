import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Continuity

open Filter MeasureTheory Set
open scoped ENNReal

open scoped Topology

/-!
# Simultaneous selection in the two comparison proofs

The success event at index i refers to the entire list of tests at replica
count 2^i. The block limit is taken with i fixed. Only finite intersections
of successes are needed, so a support argument for full binary words can
be replaced by removing a countable collection of null events.
-/
namespace SimultaneousSelection

def joint {Ω : Type*} (E : ℕ → Set Ω) (J : Finset ℕ) : Set Ω :=
  {ω | ∀ i ∈ J, ω ∈ E i}

/-- A common positive marginal lower bound gives unboundedly many successes
whose finite subcollections have positive joint mass. -/
theorem recurrent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (E i))
    {δ : ℝ≥0∞} (hd : 0 < δ) (hl : ∀ i, δ ≤ μ (E i)) :
    ∃ s : Set ℕ, (∀ n, ∃ i ∈ s, n ≤ i) ∧
      ∀ J : Finset ℕ, (↑J : Set ℕ) ⊆ s → 0 < μ.real (joint E J) := by
  let T : ℕ → Set Ω := fun n => ⋃ i ≥ n, E i
  have hT : ∀ n, MeasurableSet (T n) :=
    fun _ => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i
  have mono : Antitone T := by
    intro n m h x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr
      (by obtain ⟨hmi, he⟩ := mem_iUnion.mp hi; exact ⟨h.trans hmi, he⟩)⟩
  have large : δ ≤ μ (⋂ n, T n) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_measure_iInter_atTop (fun n => (hT n).nullMeasurableSet) mono
        ⟨0, measure_ne_top μ _⟩) ?_
    exact Eventually.of_forall fun n =>
      (hl n).trans (measure_mono (fun _ h => mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, h⟩⟩))
  have support : ∀ᵐ x ∂μ, ∀ J : Finset ℕ, x ∈ joint E J → μ (joint E J) ≠ 0 := by
    refine ae_all_iff.mpr fun J => ?_
    by_cases h : μ (joint E J) = 0
    · exact ae_iff.mpr (measure_mono_null (fun x hx => by
        by_contra hn
        exact hx (fun hmem => (hn hmem).elim)) h)
    · exact Eventually.of_forall fun _ _ => h
  obtain ⟨x, hx, good⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ne_of_gt (hd.trans_le large)) (ae_restrict_of_ae support)
  refine ⟨{i | x ∈ E i}, ?_, ?_⟩
  · intro n
    obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
    obtain ⟨le, hit⟩ := mem_iUnion.mp hi
    exact ⟨i, hit, le⟩
  · intro J hJ
    exact ENNReal.toReal_pos (good J (fun _ hi => hJ hi)) (measure_ne_top μ _)

/-- One choice per block realizes every eventually feasible family of
nested finite requirements. The filter need only tend to infinity. -/
theorem diagonal {X : ℕ → Type*} [∀ b, Nonempty (X b)]
    {l : Filter ℕ} (top : Tendsto id l atTop)
    (P : ∀ b, ℕ → X b → Prop)
    (down : ∀ b i j x, i ≤ j → P b j x → P b i x)
    (feasible : ∀ n, ∀ᶠ b in l, ∃ x, P b n x) :
    ∃ f : ∀ b, X b, ∀ n, ∀ᶠ b in l, P b n (f b) := by
  classical
  let best (b : ℕ) := Nat.findGreatest (fun j => ∃ x, P b j x) b
  have pick : ∀ b, ∃ x, (∃ y, P b (best b) y) → P b (best b) x := by
    intro b
    by_cases h : ∃ y, P b (best b) y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨Classical.arbitrary _, fun hy => (h hy).elim⟩
  choose f hf using pick
  refine ⟨f, fun n => ?_⟩
  filter_upwards [top.eventually (eventually_ge_atTop n), feasible n] with b hnb h
  have hb : n ≤ b := hnb
  exact down b n (best b) (f b)
    (Nat.le_findGreatest (P := fun j => ∃ x, P b j x) hb h)
    (hf b (Nat.findGreatest_spec (P := fun j => ∃ x, P b j x) hb h))

/-- One sequence satisfies every admissibility test eventually, and for
unboundedly many replica indices its whole success test holds eventually.

The sample space, measure and tests may change at each block b. The limit
law is supplied by its joint hit probabilities for finite index sets.
No independence assumption is made on tests, samples or replica indices. -/
theorem select {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : ℕ → Set Ω)
    (hm : ∀ i, MeasurableSet (E i)) {δ : ℝ≥0∞} (hd : 0 < δ) (hl : ∀ i, δ ≤ μ (E i))
    {X : ℕ → Type*} [∀ b, MeasurableSpace (X b)] [∀ b, Nonempty (X b)]
    (ν : ∀ b, Measure (X b)) [∀ b, IsFiniteMeasure (ν b)]
    (hit bad : ∀ b, ℕ → Set (X b)) {l : Filter ℕ} (top : Tendsto id l atTop)
    (law : ∀ J : Finset ℕ,
      Tendsto (fun b => (ν b).real (joint (hit b) J)) l (𝓝 (μ.real (joint E J))))
    (rare : ∀ i, Tendsto (fun b => (ν b).real (bad b i)) l (𝓝 0)) :
    ∃ f : ∀ b, X b, (∀ i, ∀ᶠ b in l, f b ∉ bad b i) ∧
      ∀ n, ∃ i ≥ n, ∀ᶠ b in l, f b ∈ hit b i := by
  classical
  obtain ⟨s, unbounded, mass⟩ := recurrent μ E hm hd hl
  let J (n : ℕ) := (Finset.range n).filter (· ∈ s)
  let P (b n : ℕ) (x : X b) :=
    x ∈ joint (hit b) (J n) ∧ ∀ i < n, x ∉ bad b i
  have down : ∀ b i j x, i ≤ j → P b j x → P b i x := by
    intro b i j x hij h
    refine ⟨fun k hk => h.1 k ?_, fun k hk => h.2 k (hk.trans_le hij)⟩
    obtain ⟨hr, hs⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.range_mono hij hr, hs⟩
  have feasible : ∀ n, ∀ᶠ b in l, ∃ x, P b n x := by
    intro n
    have pos := mass (J n) (fun _ hi => (Finset.mem_filter.mp hi).2)
    have vanish : Tendsto (fun b => ∑ i ∈ Finset.range n, (ν b).real (bad b i)) l (𝓝 0) := by
      simpa using tendsto_finsetSum (f := fun i b => (ν b).real (bad b i))
        (a := fun _ => 0) (Finset.range n) (fun i _ => rare i)
    filter_upwards [vanish.eventually_lt (law (J n)) pos] with b h
    by_contra hno
    have sub : joint (hit b) (J n) ⊆ ⋃ i ∈ Finset.range n, bad b i := by
      intro x hx
      by_contra hout
      exact hno ⟨x, hx, fun i hi hbad =>
        hout (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_range.mpr hi, hbad⟩⟩)⟩
    exact (not_le.mpr h) ((measureReal_mono sub (measure_ne_top (ν b) _)).trans
      (measureReal_biUnion_finset_le (μ := ν b) (Finset.range n) (bad b)))
  obtain ⟨f, hf⟩ := diagonal top P down feasible
  refine ⟨f, fun i => (hf (i+1)).mono fun _ h => h.2 i (Nat.lt_succ_self i), ?_⟩
  intro n
  obtain ⟨i, hi, hni⟩ := unbounded n
  exact ⟨i, hni, (hf (i+1)).mono fun _ h => h.1 i
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self i), hi⟩)⟩

/-- Version for a block ultrafilter. The proof constructs the limiting
binary law by compactness. Even a different sample space at each block
is allowed. A positive eventual lower bound may be taken strictly below
the common lower bound on the limiting marginal probabilities. -/
theorem block_selection
    {X : ℕ → Type*} [∀ b, MeasurableSpace (X b)] [∀ b, Nonempty (X b)]
    (ν : ∀ b, ProbabilityMeasure (X b))
    (stream : ∀ b, X b → ℕ → Bool) (hm : ∀ b, Measurable (stream b))
    (bad : ∀ b, ℕ → Set (X b)) (l : Ultrafilter ℕ)
    (top : Tendsto id (l : Filter ℕ) atTop)
    {δ : ℝ≥0∞} (hd : 0 < δ)
    (bound : ∀ i, ∀ᶠ b in (l : Filter ℕ),
      δ ≤ (ν b : Measure (X b)) {x | stream b x i = true})
    (rare : ∀ i, Tendsto (fun b => (ν b : Measure (X b)).real (bad b i))
      (l : Filter ℕ) (𝓝 0)) :
    ∃ f : ∀ b, X b, (∀ i, ∀ᶠ b in (l : Filter ℕ), f b ∉ bad b i) ∧
      ∀ n, ∃ i ≥ n, ∀ᶠ b in (l : Filter ℕ), stream b (f b) i = true := by
  let Y := ℕ → Bool
  let laws : ℕ → ProbabilityMeasure Y := fun b => (ν b).map (stream b)
  have compact : IsCompact (univ : Set (ProbabilityMeasure Y)) := isCompact_univ
  obtain ⟨μ, _, hμ⟩ := compact.ultrafilter_le_nhds (l.map laws) (by simp)
  rw [Ultrafilter.coe_map] at hμ
  have weak : Tendsto laws (l : Filter ℕ) (𝓝 μ) := hμ
  have cyl : ∀ A : Set Y, IsClopen A →
      Tendsto (fun b => (ν b : Measure (X b)) (stream b ⁻¹' A))
        (l : Filter ℕ) (𝓝 ((μ : Measure Y) A)) := by
    intro A ha
    have t := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak
      (E := A) (by rw [ha.frontier_eq, measure_empty])
    have eqn (b : ℕ) : (laws b : Measure Y) A =
        (ν b : Measure (X b)) (stream b ⁻¹' A) :=
      Measure.map_apply (hm b) ha.isOpen.measurableSet
    simp only [eqn] at t
    exact t
  let E : ℕ → Set Y := fun i => {w | w i = true}
  have hc : ∀ i, IsClopen (E i) :=
    fun i => (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply i)
  have hl : ∀ i, δ ≤ (μ : Measure Y) (E i) :=
    fun i => le_of_tendsto_of_tendsto tendsto_const_nhds (cyl (E i) (hc i)) (bound i)
  let hit : ∀ b, ℕ → Set (X b) := fun b i => stream b ⁻¹' E i
  refine select (μ : Measure Y) E (fun i => (hc i).isOpen.measurableSet) hd hl
    (fun b => (ν b : Measure (X b))) hit bad top ?_ rare
  intro J
  have cl : IsClopen (joint E J) := by
    have h : joint E J = ⋂ i ∈ J, E i := by ext; simp [joint]
    rw [h]
    exact isClopen_biInter_finset (fun i _ => hc i)
  exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Y) _)).comp (cyl _ cl)

#print axioms recurrent
#print axioms diagonal
#print axioms select
#print axioms block_selection
end SimultaneousSelection
