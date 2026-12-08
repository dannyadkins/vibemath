module

public import Icosahedral.Characters
public import Icosahedral.Holomorphy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A conditional assembly lemma with an explicit analytic interface.
The arithmetic input and the entire Euler product below use the supplied definitions.
The local Langlands and automorphic objects in 'Theory' are parameters of the theorem.
This file does not construct an adelic realization of that interface. -/
@[expose] public section
namespace Icosahedral

open NumberField IsDedekindDomain

/-- An actual irreducible nontrivial rank-two Artin representation over ℚ,
presented through a finite Galois extension. -/
structure BinaryDatum where
  L : Type
  [fieldL : Field L]
  [numberL : NumberField L]
  [galois : IsGalois ℚ L]
  V : Type
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  [finiteV : FiniteDimensional ℂ V]
  [nontrivialV : Nontrivial V]
  rankTwo : Module.finrank ℂ V = 2
  rep : Representation ℂ (L ≃ₐ[ℚ] L) V
  irreducible : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, rep g x ∈ W) → W = ⊥ ∨ W = ⊤
  nonidentity : ∃ g, rep g ≠ 1

attribute [instance] BinaryDatum.fieldL BinaryDatum.numberL BinaryDatum.galois
  BinaryDatum.addV BinaryDatum.modV BinaryDatum.finiteV BinaryDatum.nontrivialV

def EntireArtin (d : BinaryDatum) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ P : ℂ → ℂ, ArtinHolomorphy.ArtinLSeries.IsEulerFactor d.rep v P) ∧
  ∀ P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ,
    (∀ v, ArtinHolomorphy.ArtinLSeries.IsEulerFactor d.rep v (P v)) →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)

theorem entire_of_artin (H : ArtinHolomorphy.Statement) (d : BinaryDatum) : EntireArtin d :=
  H ℚ d.L d.V d.rep d.nontrivialV d.irreducible d.nonidentity

/-- The real place and all rational primes. -/
abbrev QPlace := Option Nat.Primes

def poleMass (m : List ℕ) : ℕ := (m.map (fun a => a*a)).sum

theorem single_constituent {m : List ℕ} (hp : ∀ a ∈ m, 0 < a) (hm : poleMass m = 1) : m = [1] := by
  cases m with
  | nil => simp [poleMass] at hm
  | cons a l =>
    have ha := hp a (by simp)
    have he : a*a + poleMass l = 1 := by simpa [poleMass] using hm
    have ha' : a = 1 := by nlinarith [Nat.zero_le (poleMass l)]
    subst a
    cases l with
    | nil => rfl
    | cons b t =>
      have hb := hp b (by simp)
      have he' : 1 + (b*b + poleMass t) = 1 := by simpa [poleMass] using he
      nlinarith [Nat.zero_le (poleMass t)]

/-- Each parameter is an isomorphism class. The normalized operations include the determinant twist.
'P v n' is the type of rank n local parameters at v in an interpretation of the interface. -/
structure LocalOperations (P : QPlace → ℕ → Type) where
  unit (v) : P v 1
  adj (v) : P v 2 → P v 3
  tensor (v) : P v 2 → P v 2 → P v 4
  sym4 (v) : P v 2 → P v 5

def rowParameter {P : QPlace → ℕ → Type} (O : LocalOperations P)
    (x y : (v : QPlace) → P v 2) (i : Row) (v : QPlace) : P v (degree i) :=
  match i with
  | .unit => O.unit v
  | .adj => O.adj v (x v)
  | .adj' => O.adj v (y v)
  | .tensor => O.tensor v (x v) (y v)
  | .sym4 => O.sym4 v (x v)

/-- General analytic inputs, separated from the particular binary pair.
'localPole' represents the negative order at 1 of the partial self Rankin–Selberg product.
The tensor operation on parameters uses the inverse determinant of its first argument. -/
structure Theory (P : QPlace → ℕ → Type) (O : LocalOperations P) where
  isoRep : ℕ → Type
  localAt {n} : isoRep n → (v : QPlace) → P v n
  cusp {n} : isoRep n → Prop
  artinAt : BinaryDatum → (v : QPlace) → P v 2
  bookerMartin (d : BinaryDatum) : EntireArtin d →
    ∃ a : isoRep 2, cusp a ∧ ∀ v, localAt a v = artinAt d v
  trivialCharacter : ∃ a : isoRep 1, ∀ v, localAt a v = O.unit v
  symmetricSquare (a : isoRep 2) : cusp a →
    ∃ b : isoRep 3, ∀ v, localAt b v = O.adj v (localAt a v)
  tensorProduct (a b : isoRep 2) : cusp a → cusp b →
    ∃ d : isoRep 4, ∀ v, localAt d v = O.tensor v (localAt a v) (localAt b v)
  symmetricFourth (a : isoRep 2) : cusp a →
    ∃ b : isoRep 5, ∀ v, localAt b v = O.sym4 v (localAt a v)
  multiplicities {n} : isoRep n → List ℕ
  posMultiplicity {n} (a : isoRep n) : ∀ k ∈ multiplicities a, 0 < k
  cuspOfSingle {n} (a : isoRep n) : multiplicities a = [1] → cusp a
  localPole {n : ℕ} : ((v : QPlace) → P v n) → ℝ
  /-- The pole law is only needed for representations with finite-image unramified parameters.
  'boundedAtGood' encodes unramified temperedness here. -/
  boundedAtGood {n : ℕ} : ((v : QPlace) → P v n) → Prop
  rankinSelberg {n} (a : isoRep n) : boundedAtGood (localAt a) →
    (poleMass (multiplicities a) : ℝ) = localPole (localAt a)
  strongMultiplicityOne {n} (a b : isoRep n) : cusp a → cusp b →
    (∀ v, localAt a v = localAt b v) → a = b

/-- Transfer existence uses just the four global constructions and the two input cusp forms. -/
theorem transfer_exists {P O} (T : Theory P O) (d e : BinaryDatum)
    (hd : EntireArtin d) (he : EntireArtin e) (i : Row) :
    ∃ a : T.isoRep (degree i), T.localAt a = rowParameter O (T.artinAt d) (T.artinAt e) i := by
  obtain ⟨p, cp, lp⟩ := T.bookerMartin d hd
  obtain ⟨q, cq, lq⟩ := T.bookerMartin e he
  cases i with
  | unit =>
    obtain ⟨a, h⟩ := T.trivialCharacter
    exact ⟨a, funext h⟩
  | adj =>
    obtain ⟨a, h⟩ := T.symmetricSquare p cp
    exact ⟨a, funext fun v => (h v).trans (congrArg (O.adj v) (lp v))⟩
  | adj' =>
    obtain ⟨a, h⟩ := T.symmetricSquare q cq
    exact ⟨a, funext fun v => (h v).trans (congrArg (O.adj v) (lq v))⟩
  | tensor =>
    obtain ⟨a, h⟩ := T.tensorProduct p q cp cq
    refine ⟨a, funext fun v => ?_⟩
    change T.localAt a v = O.tensor v (T.artinAt d v) (T.artinAt e v)
    rw [← lp v, ← lq v]
    exact h v
  | sym4 =>
    obtain ⟨a, h⟩ := T.symmetricFourth p cp
    exact ⟨a, funext fun v => (h v).trans (congrArg (O.sym4 v) (lp v))⟩

/-- Abstract all-place deduction, under the listed analytic theorems and the Artin pole formula
for this pair. The latter is the Brauer–Hecke formula applied to the descended characters. -/
theorem reciprocity_from_transfers {P O} (T : Theory P O) (H : ArtinHolomorphy.Statement)
    (d e : BinaryDatum)
    (bounded : ∀ i, T.boundedAtGood (rowParameter O (T.artinAt d) (T.artinAt e) i))
    (brauerHecke : ∀ i, 60 * T.localPole (rowParameter O (T.artinAt d) (T.artinAt e) i) =
      weighted (character i) (character i)) (i : Row) :
    ∃! a : T.isoRep (degree i),
      T.cusp a ∧ T.localAt a = rowParameter O (T.artinAt d) (T.artinAt e) i := by
  obtain ⟨a, ha⟩ := transfer_exists T d e (entire_of_artin H d) (entire_of_artin H e) i
  have hb := T.rankinSelberg a (ha ▸ bounded i)
  rw [ha] at hb
  have hp := brauerHecke i
  simp only [orthogonality, ↓reduceIte] at hp
  rw [← hb] at hp
  have hm : (poleMass (T.multiplicities a) : ℝ) = 1 := by linarith
  have hc := T.cuspOfSingle a (single_constituent (T.posMultiplicity a) (by exact_mod_cast hm))
  refine ⟨a, ⟨hc, ha⟩, ?_⟩
  intro b h
  exact T.strongMultiplicityOne b a h.1 hc (congrFun (h.2.trans ha.symm))

end Icosahedral
