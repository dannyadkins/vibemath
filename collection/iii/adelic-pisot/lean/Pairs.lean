import Jets

/-! Factor from a prescribed family of pairs, over any commutative
coefficient ring, in particular a quotient by a high uniformizer power. -/
namespace SmallPoints
open Uniformity.Jets Finset Polynomial Matrix
variable {I B K R : Type*} [LinearOrder I] [Fintype I] [DecidableEq B]
  [Fintype B] [Fintype K] [CommRing R]

private lemma uniformFactor {α : Type*} (u : Finset α) (t : R) (f : α → R)
    (h : ∀ i ∈ u, t ∣ f i) : t^u.card ∣ ∏ i ∈ u, f i := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',prod_insert hi]
    exact mul_dvd_mul (h i (mem_insert_self i u))
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem paired (l : I → B) (x : B → R) (f : I → R[X]) (a b : K → B) (m : ℕ)
    (inj : Function.Injective b) (ne : ∀ k, a k ≠ b k)
    (sizes : ∀ v, (univ.filter (fun i => l i = v)).card = m)
    (ordered : ∀ k i j, l i = a k → l j = b k → i < j)
    (t : R) (close : ∀ k, t ∣ x (b k) - x (a k)) :
    t^(Fintype.card K*m*m) ∣ (Matrix.of fun i j => jet l x j (f i)).det := by
  classical
  apply dvd_trans _ (confluent l x f)
  let P := fun j => ∏ i ∈ (earlier j).filter (fun i => l i ≠ l j), (x (l j) - x (l i))
  change _ ∣ ∏ j, P j
  rw [← Finset.prod_fiberwise univ l P]
  apply dvd_trans _ (prod_dvd_prod_of_subset (univ.image b) univ
    (fun v => ∏ j ∈ univ.filter (fun i => l i = v), P j) (subset_univ _))
  rw [prod_image inj.injOn, Nat.mul_assoc,Nat.mul_comm (Fintype.card K),pow_mul,← card_univ (α:=K)]
  apply uniformFactor
  intro k _
  rw [pow_mul,← sizes (b k)]
  apply uniformFactor
  intro j hj
  have ej := (mem_filter.mp hj).2
  have sub : univ.filter (fun i => l i = a k) ⊆ (earlier j).filter (fun i => l i ≠ l j) := by
    intro i hi
    have ei := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i, ordered k i j ei ej⟩,
      by rw [ei,ej];exact ne k⟩
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun i => x (l j) - x (l i)) sub)
  rw [sizes (b k),← sizes (a k)]
  apply uniformFactor
  intro i hi
  rw [ej,(mem_filter.mp hi).2]
  exact close k

#check paired
#print axioms paired
end SmallPoints
