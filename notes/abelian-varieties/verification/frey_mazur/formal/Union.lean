import frey_mazur.formal.Forms

set_option autoImplicit false
noncomputable section
namespace Coleman.Union
open MvPolynomial Forms
variable {k : Type} [Field k] {N s b : ℕ}

abbrev Poly (k : Type) [Field k] (N : ℕ) := MvPolynomial (Fin N) k

def marker (i : Fin b) : Poly k (N+1) := X 0 + C (-(i.val : k))

def guard (S : Finset (Fin b)) : Poly k (N+1) := ∏ i ∈ S, marker i

def equations (T : Fin b → Set (Poly k N)) : Set (Poly k (N+1)) :=
  {g | g = guard (Finset.univ : Finset (Fin b)) ∨
    ∃ i, ∃ f ∈ T i, g = guard (Finset.univ.erase i) * rename Fin.succ f}

theorem guard_bound (S : Finset (Fin b)) :
    (guard S : Poly k (N+1)).totalDegree ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [guard]
  | @insert i S hi ih =>
    have le : (marker i : Poly k (N+1)).totalDegree ≤ 1 := by
      exact (totalDegree_add _ _).trans (by rw [totalDegree_X,totalDegree_C];simp)
    rw [guard,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,add_comm S.card 1]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add le ih)

theorem degree {T : Fin b → Set (Poly k N)} (h : ∀ i, ∀ f ∈ T i, totalDegree f ≤ s) :
    ∀ g ∈ equations T, totalDegree g ≤ b+s := by
  rintro _ (rfl|⟨i,f,hf,rfl⟩)
  · exact (guard_bound _).trans (by simp)
  · apply (totalDegree_mul _ _).trans
    exact Nat.add_le_add ((guard_bound _).trans (by simp)) ((totalDegree_rename_le _ _).trans (h i f hf))

def put (i : Fin b) (x : Fin N → k) : Fin (N+1) → k := Fin.cons (i.val : k) x

theorem satisfies {T : Fin b → Set (Poly k N)} (i : Fin b) (x : Fin N → k)
    (h : ∀ f ∈ T i, eval x f = 0) : ∀ g ∈ equations T, eval (put i x) g = 0 := by
  have kill (S : Finset (Fin b)) (hi : i ∈ S) : eval (put i x) (guard S) = 0 := by
    rw [guard,map_prod]
    exact Finset.prod_eq_zero hi (by simp [marker,put])
  rintro _ (rfl|⟨j,f,hf,rfl⟩)
  · exact kill _ (Finset.mem_univ _)
  rw [map_mul]
  by_cases e : i = j
  · subst j
    rw [eval_rename,show (put i x) ∘ Fin.succ = x by ext; simp [put], h f hf,mul_zero]
  rw [kill _ (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩),zero_mul]

theorem put_inj [CharZero k] {i j : Fin b} {x y : Fin N → k}
    (h : put i x = put j y) : i = j ∧ x = y := by
  have e : (i.val : k) = j.val := by simpa [put] using congrFun h 0
  exact ⟨Fin.ext (Nat.cast_injective (R := k) e),funext fun a => by
    simpa [put] using congrFun h a.succ⟩

#print axioms degree
#print axioms satisfies
#print axioms put_inj

variable {R : Type} [CommRing R] [Algebra k R]

theorem restrict_surj (q : Poly k (N+1) →ₐ[k] R) (sur : Function.Surjective q)
    (a : k) (h : q (X 0) = q (C a)) :
    Function.Surjective (q.comp (rename Fin.succ)) := by
  let j : Fin (N+1) → Poly k N := Fin.cons (C a) X
  have e : (q.comp (rename Fin.succ)).comp (aeval j) = q := by
    ext i
    cases i using Fin.cases with
    | zero => simpa only [AlgHom.comp_apply,aeval_X,j,Fin.cons_zero,rename_C] using h.symm
    | succ i => simp [j]
  intro y
  obtain ⟨f,rfl⟩ := sur y
  exact ⟨aeval j f,DFunLike.congr_fun e f⟩

theorem marker_eq (q : Poly k (N+1) →ₐ[k] R) (j : Fin b) :
    q (marker j) = 0 ↔ q (X 0) = q (C (j.val : k)) := by
  rw [marker,map_add,map_neg,map_neg,← sub_eq_add_neg,sub_eq_zero]

theorem component [CharZero k] [IsDomain R] {T : Fin b → Set (Poly k N)}
    (q : Poly k (N+1) →ₐ[k] R) (sur : Function.Surjective q)
    (zero : ∀ f ∈ equations T, q f = 0) :
    ∃ i, Function.Surjective (q.comp (rename Fin.succ)) ∧
      ∀ f ∈ T i, (q.comp (rename Fin.succ)) f = 0 := by
  have e := zero _ (Or.inl rfl)
  rw [guard,map_prod,Finset.prod_eq_zero_iff] at e
  obtain ⟨i,_,hi⟩ := e
  rw [marker_eq] at hi
  refine ⟨i,restrict_surj q sur _ hi,?_⟩
  intro f hf
  have h := zero _ (Or.inr ⟨i,f,hf,rfl⟩)
  rw [map_mul,guard,map_prod] at h
  apply (mul_eq_zero.mp h).resolve_left
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj hz
  rw [marker_eq] at hz
  have h' : algebraMap k R (j.val : k) = algebraMap k R (i.val : k) := by
    rw [← q.commutes,← q.commutes]
    exact hz.symm.trans hi
  exact (Finset.mem_erase.mp hj).1 (Fin.ext (Nat.cast_injective (R := k)
    ((algebraMap k R).injective h')))

theorem hyperbolic [CharZero k] {T : Fin b → Set (Poly k N)} (H : ∀ i, Hyperbolic (T i)) :
    Hyperbolic (equations T) := by
  intro R F _ _ _ _ _ _ _ _ q sur zero
  obtain ⟨i,onto,eq⟩ := component q sur zero
  exact H i R F _ onto eq

#print axioms restrict_surj
#print axioms component
#print axioms hyperbolic
end Coleman.Union
end
