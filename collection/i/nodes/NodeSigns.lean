import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.BigOperators.Pi

/-!
Diagonal monodromy on relations among vanishing spheres. The geometric
inputs are stability and the asserted distinctions between coordinates.
The proof allows an arbitrary family of diagonal operators over a field.
No finiteness or group law is needed for the indexing set of operators.
-/
namespace NodeSigns

open scoped Classical

variable {S G K : Type*} [Field K]

/-- The operator indexed by g acts by the specified diagonal entries. -/
def act (χ : S → G → K) (g : G) (v : S → K) : S → K :=
  fun i => χ i g * v i

/-- The transport hypothesis is needed only for relations supported on T.
One can change the family of operators when changing T. -/
def StableOn (R : Submodule K (S → K)) (χ : S → G → K) (T : Set S) : Prop :=
  ∀ v ∈ R, (∀ i ∉ T, v i = 0) → ∀ g, act χ g v ∈ R

/-- Restrict to the coordinates with the same complete sign pattern c. -/
noncomputable def block (χ : S → G → K) (c : G → K) (v : S → K) : S → K :=
  fun i => if χ i = c then v i else 0

theorem block_eigen (χ : S → G → K) (c : G → K) (v : S → K) (g : G) :
    act χ g (block χ c v) = c g • block χ c v := by
  funext i
  by_cases hi : χ i = c <;> simp [act, block, hi]

variable [Fintype S] {R : Submodule K (S → K)} {χ : S → G → K}
    {T : Set S} {v : S → K}

/-- Remove unwanted coordinates one at a time by normalized differences
of a diagonal operator and a scalar operator. -/
theorem block_mem (h : StableOn R χ T) (hv : v ∈ R)
    (hs : ∀ i ∉ T, v i = 0) (c : G → K) : block χ c v ∈ R := by
  have aux (s : Finset S) : ∃ w ∈ R, (∀ i ∉ T, w i = 0) ∧
      (∀ i, χ i = c → w i = v i) ∧ (∀ i ∈ s, χ i ≠ c → w i = 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, hs, fun _ _ => rfl, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨w, hw, ht, he, hz⟩ := ih
      by_cases hi : χ i = c
      · refine ⟨w, hw, ht, he, ?_⟩
        intro j hj hjc
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hjc hi).elim
        · exact hz j hj hjc
      have hex : ∃ g, c g ≠ χ i g := by
        by_contra hn
        exact hi (funext fun g => (not_not.mp fun hne => hn ⟨g, hne⟩).symm)
      obtain ⟨g, hg⟩ := hex
      let a := c g - χ i g
      have ha : a ≠ 0 := sub_ne_zero.mpr hg
      let y := a⁻¹ • (act χ g w - χ i g • w)
      have hy : y ∈ R := R.smul_mem _ (R.sub_mem (h w hw ht g) (R.smul_mem _ hw))
      have val (j : S) : y j = a⁻¹ * ((χ j g - χ i g) * w j) := by
        simp only [y, Pi.smul_apply, smul_eq_mul, act, Pi.sub_apply, sub_mul]
      refine ⟨y, hy, ?_, ?_, ?_⟩
      · intro j hj
        simp [val, ht j hj]
      · intro j hj
        rw [val, hj, ← mul_assoc]
        change a⁻¹ * a * w j = v j
        rw [inv_mul_cancel₀ ha, one_mul, he j hj]
      · intro j hj hjc
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [val]
        · simp [val, hz j hj hjc]
  obtain ⟨w, hw, _, he, hz⟩ := aux Finset.univ
  have eq : block χ c v = w := by
    funext i
    by_cases hi : χ i = c
    · simp [block, hi, he i hi]
    · simp [block, hi, hz i (Finset.mem_univ i) hi]
  exact eq.symm ▸ hw

/-- The sum is over distinct patterns, so repeated characters cause no
multiplicity. Each block is itself a relation and a simultaneous eigenvector. -/
theorem split (h : StableOn R χ T) (hv : v ∈ R) (hs : ∀ i ∉ T, v i = 0) :
    (∀ c, block χ c v ∈ R ∧ ∀ g, act χ g (block χ c v) = c g • block χ c v) ∧
      (∑ c ∈ Finset.univ.image χ, block χ c v) = v := by
  refine ⟨fun c => ⟨block_mem h hv hs c, block_eigen χ c v⟩, ?_⟩
  funext i
  simp [Finset.sum_apply, block, Finset.mem_image]

/-- Distinguishing p from each other index of the support suffices.
The distinguishing operator can depend on that other index. -/
theorem isolate [DecidableEq S] (h : StableOn R χ T) (hv : v ∈ R)
    (hs : ∀ i ∉ T, v i = 0) {p : S} (hp : v p ≠ 0)
    (hd : ∀ q, q ≠ p → v q ≠ 0 → ∃ g, χ q g ≠ χ p g) :
    Pi.single p (1 : K) ∈ R := by
  have he : (Pi.single p (1 : K) : S → K) = (v p)⁻¹ • block χ (χ p) v := by
    funext q
    by_cases hq : q = p
    · subst q
      simp [block, hp]
    by_cases hz : v q = 0
    · simp [block, hz, hq]
    obtain ⟨g, hg⟩ := hd q hq hz
    have hc : χ q ≠ χ p := fun hqp => hg (congrFun hqp g)
    simp [block, hc, hq]
  rw [he]
  exact R.smul_mem _ (block_mem h hv hs (χ p))

/-- A single coordinate with trivial character in the support of each
nonzero simultaneous eigenrelation forces fixedness of the entire space. -/
theorem fixed_of_blocks (h : StableOn R χ Set.univ)
    (ht : ∀ (w : S → K), w ∈ R → w ≠ 0 → ∀ c : G → K,
      (∀ g, act χ g w = c g • w) → ∃ p, w p ≠ 0 ∧ ∀ g, χ p g = 1)
    (hv : v ∈ R) (g : G) : act χ g v = v := by
  funext i
  by_cases hi : v i = 0
  · simp [act, hi]
  have hb := block_mem h hv (by simp) (χ i)
  have hn : block χ (χ i) v ≠ 0 := by
    intro hz
    apply hi
    simpa [block] using congrFun hz i
  obtain ⟨p, hp, hp'⟩ := ht _ hb hn _ (block_eigen χ (χ i) v)
  have he : χ p = χ i := by
    by_contra hne
    exact hp (by simp [block, hne])
  simp [act, ← he, hp' g]

#print axioms block_mem
#print axioms block_eigen
#print axioms split
#print axioms isolate
#print axioms fixed_of_blocks

end NodeSigns
