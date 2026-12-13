import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ConjugatePaths
open scoped commutatorElement
variable {I G : Type*} [DecidableEq I] [Group G]

def edge (i j : I) (x : G) : I → G :=
  Pi.mulSingle i x * Pi.mulSingle j x⁻¹

/-- Translation remaining after conjugating a pure permutation. -/
theorem rotate {i j k : I} (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) (x : G) :
    edge i j x * (edge i k x)⁻¹ = edge j k x⁻¹ := by
  funext a
  by_cases ai : a = i
  · subst a
    simp [edge,h,h']
  by_cases aj : a = j
  · subst a
    simp [edge,h.symm,h'']
  by_cases ak : a = k
  · subst a; simp [edge,ai,aj]
  simp [edge,ai,aj,ak]

/-- Two edges with just one shared vertex give a local commutator. -/
theorem local_comm {i j k : I} (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) (x y : G) :
    ⁅edge i j x, edge i k y⁆ = Pi.mulSingle i ⁅x,y⁆ := by
  funext a
  by_cases ai : a = i
  · subst a
    simp [edge,commutatorElement_def,h,h']
  by_cases aj : a = j
  · subst a
    simp [edge,commutatorElement_def,h.symm,h'']
  simp [edge,commutatorElement_def,ai,aj]

variable [Fintype I]
def traceHom : (I → G) →* Group.Abelianization G where
  toFun v := ∏ i, Group.Abelianization.of (v i)
  map_one' := by simp
  map_mul' := by intros; simp [Finset.prod_mul_distrib]

@[simp] theorem trace_single (i : I) (x : G) :
    traceHom (Pi.mulSingle i x) = Group.Abelianization.of x := by
  change (∏ a : I, Group.Abelianization.of ((Pi.mulSingle i x : I → G) a)) = _
  rw [Finset.prod_eq_single i]
  · simp
  · intro a _ ha; simp [ha]
  · simp

@[simp] theorem trace_edge (i j : I) (x : G) :
    traceHom (edge i j x) = 1 := by
  simp [edge]

omit [Fintype I] in
theorem eliminate (H : Subgroup (I → G)) (b : I)
    (e : ∀ i j x, i ≠ j → edge i j x ∈ H)
    (v : I → G) (s : Finset I) :
    ∃ w ∈ H, ∀ i ∈ s, i ≠ b → w i = v i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,H.one_mem,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨w,hw,p⟩ := ih
    by_cases hb : a = b
    · exact ⟨w,hw,by simpa [hb] using p⟩
    refine ⟨edge a b (v a * (w a)⁻¹) * w,H.mul_mem (e _ _ _ hb) hw,?_⟩
    intro i hi hi'
    rcases Finset.mem_insert.mp hi with rfl|hi
    · simp [edge,hb,mul_assoc]
    have ne : i ≠ a := by intro h; subst i; exact ha hi
    simp [edge,ne,hi',p i hi hi']

/-- Exact subdirect product, without an assumption that G is abelian. -/
theorem exact_kernel (H : Subgroup (I → G)) {b j k : I}
    (h : b ≠ j) (h' : b ≠ k) (h'' : j ≠ k)
    (e : ∀ i j x, i ≠ j → edge i j x ∈ H)
    (upper : H ≤ traceHom.ker) : H = traceHom.ker := by
  have hc : commutator G ≤ H.comap (MonoidHom.mulSingle (fun _ : I => G) b) := by
    rw [commutator_def,Subgroup.commutator_le]
    intro x _ y _
    change Pi.mulSingle b ⁅x,y⁆ ∈ H
    rw [← local_comm h h' h'']
    exact H.mul_mem (H.mul_mem (H.mul_mem (e _ _ _ h) (e _ _ _ h'))
      (H.inv_mem (e _ _ _ h))) (H.inv_mem (e _ _ _ h'))
  apply le_antisymm upper
  intro v hv
  obtain ⟨w,hw,eq⟩ := eliminate H b e v Finset.univ
  let x := v b * (w b)⁻¹
  have hx : v * w⁻¹ = Pi.mulSingle b x := by
    funext a
    by_cases hab : a = b
    · subst a; simp [x]
    simp [hab,eq a (Finset.mem_univ _) hab]
  have hk : v * w⁻¹ ∈ traceHom.ker :=
    (traceHom (I := I) (G := G)).ker.mul_mem hv ((traceHom (I := I) (G := G)).ker.inv_mem (upper hw))
  rw [hx,MonoidHom.mem_ker,trace_single] at hk
  have c : x ∈ commutator G := by rw [← Group.Abelianization.ker_of]; exact hk
  have v' : v * w⁻¹ ∈ H := by rw [hx]; exact hc c
  simpa using H.mul_mem v' hw

#print axioms rotate
#print axioms local_comm
#print axioms exact_kernel
end ConjugatePaths
