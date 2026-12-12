import frey_mazur.formal.Union

set_option autoImplicit false
noncomputable section
namespace Coleman.Tables
open AV AV.Power Coleman.Union MvPolynomial
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {n m N b g s M : ℕ} {K : Type} [Field K] [CharZero K]
    {D : Adjoint K}


def tag (b M : ℕ) : Fin b × Fin M.factorial ≃ Fin (b*M.factorial) :=
  finProdFinEquiv

def code (hn : n ≤ M) : Equiv.Perm (Fin n) ↪ Fin M.factorial :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]
    exact Nat.factorial_le hn))

variable {T : Fin b → Set (Poly (AlgebraicClosure K) N)}

def copies (M : ℕ) (T : Fin b → Set (Poly (AlgebraicClosure K) N)) (i : Fin (b*M.factorial)) :=
  T ((tag b M).symm i).1

def united (M : ℕ) (bound : ∀ i, ∀ f ∈ T i, totalDegree f ≤ s)
    (hyp : ∀ i, Forms.Hyperbolic (T i)) :
    Level.Chart (AlgebraicClosure K) (N+1) (N+1+(b*M.factorial+s)) :=
  Forms.chart (equations (copies M T)) (Nat.le_add_right _ _)
    (fun f hf => (Union.degree (T := copies M T)
      (fun i => bound ((tag b M).symm i).1) f hf).trans (Nat.le_add_left _ _))
    (Union.hyperbolic (fun i => hyp ((tag b M).symm i).1))

/-- Only one marking per principally polarized variety is needed. -/
structure Selected (D : Adjoint K) (T : Fin b → Set (Poly (AlgebraicClosure K) N)) (g m n : ℕ) where
  index : ∀ (Y : AV K), Y.dim ≤ 32*g → D.Pol Y → Nonempty (Fin n ≃ Y.torsion m) → Fin b
  basis : ∀ (Y : AV K), Y.dim ≤ 32*g → D.Pol Y → Nonempty (Fin n ≃ Y.torsion m) →
    Fin n ≃ Y.torsion m
  coord : ∀ (Y : AV K), Y.dim ≤ 32*g → D.Pol Y → Nonempty (Fin n ≃ Y.torsion m) →
    Fin N → (AlgebraicClosure K)
  mem : ∀ Y d u e, ∀ f ∈ T (index Y d u e), eval (coord Y d u e) f = 0
  fixed : ∀ Y d u e, ∀ z : Gal K, (∀ y : Y.torsion m, act z y = y) →
    ∀ j, z (coord Y d u e j) = coord Y d u e j
  iso : ∀ Y d u e Z a v l, index Y d u e = index Z a v l → coord Y d u e = coord Z a v l →
    ∃ (f : Y.geometric.Hom Z.geometric) (r : Z.geometric.Hom Y.geometric),
      D.rel u v f r ∧ (∀ x, ev r (ev f x) = x) ∧ (∀ y, ev f (ev r y) = y) ∧
      ∀ i, ev f (basis Y d u e i).val = (basis Z a v l i).val

namespace Selected
variable (B : Selected D T g m n) (hn : n ≤ M)

def label (Y : AV K) (d : Y.dim ≤ 32*g) (u : D.Pol Y) (e : Fin n ≃ Y.torsion m) :
    Fin (b*M.factorial) :=
  tag b M (B.index Y d u ⟨e⟩,code hn (e.trans (B.basis Y d u ⟨e⟩).symm))

def point (Y : AV K) (d : Y.dim ≤ 32*g) (u : D.Pol Y) (e : Fin n ≃ Y.torsion m) :=
  put (B.label hn Y d u e) (B.coord Y d u ⟨e⟩)

omit [CharZero K] in
theorem valid (Y : AV K) (d : Y.dim ≤ 32*g) (u : D.Pol Y) (e : Fin n ≃ Y.torsion m) :
    ∀ f ∈ equations (copies M T), eval (B.point hn Y d u e) f = 0 := by
  apply satisfies
  rw [copies,label,Equiv.symm_apply_apply]
  exact B.mem Y d u ⟨e⟩

omit [CharZero K] in
theorem invariant (Y : AV K) (d : Y.dim ≤ 32*g) (u : D.Pol Y) (e : Fin n ≃ Y.torsion m)
    (z : Gal K) (h : ∀ y : Y.torsion m, act z y = y) (j : Fin (N+1)) :
    z (B.point hn Y d u e j) = B.point hn Y d u e j := by
  cases j using Fin.cases with
  | zero => simp [point,put]
  | succ j => simpa [point,put] using B.fixed Y d u ⟨e⟩ z h j
end Selected

namespace Selected
variable (B : Selected D T g m n) (hn : n ≤ M)

theorem identify (Y : AV K) (d : Y.dim ≤ 32*g) (u : D.Pol Y) (e : Fin n ≃ Y.torsion m)
    (Z : AV K) (a : Z.dim ≤ 32*g) (v : D.Pol Z) (l : Fin n ≃ Z.torsion m)
    (h : B.point hn Y d u e = B.point hn Z a v l) :
    ∃ (f : Y.geometric.Hom Z.geometric) (r : Z.geometric.Hom Y.geometric),
      D.rel u v f r ∧ (∀ x, ev r (ev f x) = x) ∧ (∀ y, ev f (ev r y) = y) ∧
      ∀ i, ev f (e i).val = (l i).val := by
  obtain ⟨tagEq,coordEq⟩ := put_inj h
  have eq := (tag b M).injective tagEq
  have idx : B.index Y d u ⟨e⟩ = B.index Z a v ⟨l⟩ := congrArg Prod.fst eq
  have perm : e.trans (B.basis Y d u ⟨e⟩).symm = l.trans (B.basis Z a v ⟨l⟩).symm :=
    (code hn).injective (congrArg Prod.snd eq)
  obtain ⟨f,r,adj,fe,re,hf⟩ := B.iso _ _ _ _ _ _ _ _ idx coordEq
  refine ⟨f,r,adj,fe,re,?_⟩
  intro i
  have eq' := hf ((e.trans (B.basis Y d u ⟨e⟩).symm) i)
  conv_rhs at eq' => rw [perm]
  simpa using eq'

def fine (bound : ∀ i, ∀ f ∈ T i, totalDegree f ≤ s)
    (hyp : ∀ i, Forms.Hyperbolic (T i)) : Fine D (united M bound hyp) g m n where
  point := B.point hn
  mem := B.valid hn
  fixed := B.invariant hn
  iso := B.identify hn

#print axioms valid
#print axioms identify
#print axioms fine
end Selected
end Coleman.Tables
end
