import frey_mazur.formal.Marked
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

set_option autoImplicit false
noncomputable section
namespace Coleman.Forms
open UniformBombieriLang.BirationalTypes IntermediateField MvPolynomial
variable {k L : Type} [Field k] [Field L] [Algebra k L] {n m : ℕ}

/-- A finite sum of products of local top forms. All coefficients and
all the arguments of the differentials are in the valuation ring. -/
def AtCenter (O : ValuationSubring L) (D : Fin n → Derivation k L L) (m : ℕ) (x : L) : Prop :=
  ∃ (t : ℕ) (a : Fin t → O) (u : Fin t → Fin m → Fin n → O),
    x = ∑ i, (a i : L) * ∏ j, (Matrix.of fun r s => D r (u i j s)).det

theorem largest (O : ValuationSubring L) {t : ℕ} (a : Fin t → O)
    (d : Fin t → Fin m → L) (hm : 0 < m) (ht : 0 < t) :
    ∃ i j, O.valuation (∑ i, (a i : L) * ∏ j, d i j) ≤ O.valuation (d i j ^ m) := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let _ : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  obtain ⟨⟨i,j⟩,_,max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin t × Fin m))
    (fun q => O.valuation (d q.1 q.2)) Finset.univ_nonempty
  refine ⟨i,j,O.valuation.map_sum_le (fun r _ => ?_)⟩
  rw [map_mul,map_prod,map_pow]
  refine (mul_le_of_le_one_left' (O.valuation_le_one (a r))).trans ?_
  calc
    _ ≤ ∏ _s : Fin m, O.valuation (d i j) :=
      Finset.prod_le_prod (fun s _ => max (r,s) (Finset.mem_univ _))
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem regular {D : Fin n → Derivation k L L} (hm : 0 < m) {x : L}
    (h : ∀ O : ValuationSubring L, IsDiscreteValuationRing O →
      (∀ c : k, algebraMap k L c ∈ O) → AtCenter O D m x) : Regular D m x := by
  intro O ho hk
  obtain ⟨t,a,u,e⟩ := h O ho hk
  by_cases ht : 0 < t
  · obtain ⟨i,j,le⟩ := largest O a
      (fun i j => (Matrix.of fun r s => D r (u i j s)).det) hm ht
    obtain ⟨b,hb⟩ := (O.valuation_le_iff _ _).mp le
    exact ⟨b,u i j,e.trans hb.symm⟩
  · have := Nat.eq_zero_of_not_pos ht
    subst t
    refine ⟨0,0,?_⟩
    simpa using e

#print axioms largest
#print axioms regular

theorem zero (h : ∀ x : L, IsAlgebraic k x) (fg : (⊤ : IntermediateField k L).FG) :
    GeneralType k L := by
  let D : Fin 0 → Derivation k L L := Fin.elim0
  let z : Fin 0 → L := Fin.elim0
  refine ⟨fg,0,z,D,1,1,⟨algebraicIndependent_empty_type,?_⟩,?_,by decide,one_ne_zero,?_,?_⟩
  · intro s hs sub
    exact sub.antisymm fun x hx => (hs.transcendental ⟨x,hx⟩ (h x)).elim
  · exact Matrix.ext fun i => Fin.elim0 i
  · intro O _ _
    exact ⟨1,Fin.elim0,by simp⟩
  · intro i
    exact Fin.elim0 i

/-- The ordinary top form expressed against an arbitrary frame of derivations. -/
def jac (D : Fin n → Derivation k L L) (x : Fin n → L) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i j => D i (x j)

def rebase (B : Matrix (Fin n) (Fin n) L) (D : Fin n → Derivation k L L) :
    Fin n → Derivation k L L := fun i => ∑ j, B i j • D j

theorem change (B : Matrix (Fin n) (Fin n) L) (D : Fin n → Derivation k L L)
    (x : Fin n → L) : jac (rebase B D) x = B * jac D x := by
  ext i j
  let ev : Derivation k L L →+ L :=
    { toFun := fun F => F (x j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (∑ a, B i a • D a) = _
  rw [map_sum,Matrix.mul_apply]
  rfl

#print axioms zero
#print axioms change

theorem rebase_at {O : ValuationSubring L} {D : Fin n → Derivation k L L} {x : L}
    (B : Matrix (Fin n) (Fin n) L) (h : AtCenter O D m x) :
    AtCenter O (rebase B D) m (B.det ^ m * x) := by
  obtain ⟨t,a,u,rfl⟩ := h
  refine ⟨t,a,u,?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let w := fun j s => (u i j s : L)
  change B.det ^ m * ((a i : L) * ∏ j, (jac D (w j)).det) =
    (a i : L) * ∏ j, (jac (rebase B D) (w j)).det
  simp only [change,Matrix.det_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,mul_left_comm]

/-- The generic tensor underlying a regular pluricanonical section.
The chosen field derivations need not be dual to section ratios. -/
def Pluri (D : Fin n → Derivation k L L) (m : ℕ) (c : L) :=
  ∀ O : ValuationSubring L, IsDiscreteValuationRing O →
    (∀ a : k, algebraMap k L a ∈ O) → AtCenter O D m c

theorem pluri_regular (B : Matrix (Fin n) (Fin n) L) (hm : 0 < m)
    {D : Fin n → Derivation k L L} {c : L} (h : Pluri D m c) :
    Regular (rebase B D) m (B.det ^ m * c) :=
  regular hm (fun O ho hk => rebase_at B (h O ho hk))

/-- Sections whose ratios give a transcendence basis, in any frame
of derivations with invertible Jacobian on those ratios. -/
def Big (k L : Type) [Field k] [Field L] [Algebra k L] : Prop :=
  (∀ x : L, IsAlgebraic k x) ∨
    ∃ (n : ℕ) (z : Fin n → L) (D : Fin n → Derivation k L L) (m : ℕ) (c : L),
      IsTranscendenceBasis k z ∧ (jac D z).det ≠ 0 ∧ 0 < m ∧ c ≠ 0 ∧
      Pluri D m c ∧ ∀ i, Pluri D m (c * z i)

theorem general (h : Big k L) (fg : (⊤ : IntermediateField k L).FG) : GeneralType k L := by
  rcases h with h|⟨n,z,D,m,c,b,unit,hm,nz,h,all⟩
  · exact zero h fg
  let B := (jac D z)⁻¹
  have inv : B * jac D z = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr unit)
  have detB : B.det ≠ 0 := by
    intro e
    have d := congrArg Matrix.det inv
    simp only [Matrix.det_mul,e,zero_mul,Matrix.det_one] at d
    exact zero_ne_one d
  refine ⟨fg,n,z,rebase B D,m,B.det ^ m * c,b,?_,hm,mul_ne_zero (pow_ne_zero _ detB) nz,
    pluri_regular B hm h,?_⟩
  · exact (change B D z).trans inv
  · intro i
    rw [mul_assoc]
    exact pluri_regular B hm (all i)

theorem tuple {N : ℕ} (x : Fin N → L) (h : Big k (adjoin k (Set.range x))) :
    GeneralType k (adjoin k (Set.range x)) :=
  general h (fg_top_iff.mpr inferInstance)

#print axioms rebase_at
#print axioms pluri_regular
#print axioms general
#print axioms tuple

open scoped IntermediateField.algebraAdjoinAdjoin
open UniformBombieriLang.UniformBounds.GeneralPosition

/-- The extension fields in this condition are function fields of
integral closed subvarieties, represented by a domain quotient of
the coordinate algebra and its field of fractions. -/
def Hyperbolic {k : Type} [Field k] {N : ℕ} (T : Set (MvPolynomial (Fin N) k)) : Prop :=
  ∀ (R F : Type) [CommRing R] [IsDomain R] [Algebra k R] [Field F] [Algebra k F]
    [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F]
    (q : MvPolynomial (Fin N) k →ₐ[k] R), Function.Surjective q →
    (∀ f ∈ T, q f = 0) → Big k F

theorem generic {N : ℕ} {T : Set (MvPolynomial (Fin N) k)}
    (h : Hyperbolic T) (x : Fin N → L) (hx : ∀ f ∈ T, aeval x f = 0) :
    GeneralType k (adjoin k (Set.range x)) := by
  let R := Algebra.adjoin k (Set.range x)
  have e : R = (aeval x : MvPolynomial (Fin N) k →ₐ[k] L).range :=
    Algebra.adjoin_range_eq_range_aeval _ _
  let q := (aeval x : MvPolynomial (Fin N) k →ₐ[k] L).codRestrict R
    (fun f => by rw [e]; exact ⟨f,rfl⟩)
  have surj : Function.Surjective q := by
    intro y
    have hy := (show R ≤ (aeval x : MvPolynomial (Fin N) k →ₐ[k] L).range from e.le) y.property
    obtain ⟨f,hf⟩ := hy
    exact ⟨f,Subtype.ext hf⟩
  apply tuple
  exact h R (adjoin k (Set.range x)) q surj (fun f hf => Subtype.ext (hx f hf))

def chart {N σ : ℕ} (T : Set (MvPolynomial (Fin N) k)) (bound : N ≤ σ)
    (degree : ∀ f ∈ T, f.totalDegree ≤ σ) (h : Hyperbolic T) : Level.Chart k N σ where
  size := bound
  X := {x | ∀ f ∈ T, eval x f = 0}
  equations := ⟨T,degree,rfl⟩
  general _ _ _ x hx := generic h x (fun f hf => hx f (fun _ hy => hy f hf))

#print axioms generic
#print axioms chart

open AV AV.Power AV.Power.Zarhin Module UniformBombieriLang.UniformPoints.PointBounds

/-- A finite presentation of the marked moduli problem, with the geometric
condition expressed for domain quotients of the polynomial algebra. -/
def Inputs (g : ℕ) : Prop :=
  ∃ (m N σ : ℕ) (Bnd : ℕ → ℕ), 2 < m ∧ ∀ (K : Type) [Field K] [NumberField K],
    ∃ (D : Adjoint K) (T : Set (MvPolynomial (Fin N) (AlgebraicClosure K)))
      (bound : N ≤ σ) (degree : ∀ f ∈ T, f.totalDegree ≤ σ) (h : Hyperbolic T),
      Coleman.Level.Capped Bnd {x | ∀ f ∈ T, eval x f = 0} ∧
      (∀ n, n ≤ (m ^ (16*g))^4 → Nonempty (Fine D (chart T bound degree h) g m n)) ∧
      (∀ A : AV K, Nonempty (Polarizable D A)) ∧
      (∀ Z : AV K, Nonempty (D.Pol Z) → ∃ T : Model.Polar Z,
        ∀ p : ℕ, ∀ [Fact p.Prime], m < p → Nonempty (Polarized D T p))

theorem Inputs.classical_geometry {g : ℕ} (h : Inputs g) : ClassicalGeometry g := by
  obtain ⟨m,N,σ,Bnd,hm,all⟩ := h
  refine ⟨m,N,σ,Bnd,hm,?_⟩
  intro K _ _
  obtain ⟨D,T,b,d,c,cap,fine,pol,pp⟩ := all K
  exact ⟨D,chart T b d c,cap,fine,pol,pp⟩

theorem coleman {g : ℕ} (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Zarhin.coleman h.classical_geometry deg

theorem tate {g : ℕ} (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Zarhin.tate h.classical_geometry deg

#print axioms Inputs.classical_geometry
#print axioms coleman
#print axioms tate
end Coleman.Forms
end
