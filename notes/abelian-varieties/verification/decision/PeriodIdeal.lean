import Mathlib.Data.Nat.Find
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations

/-! A stopping theorem in the actual prime spectrum of a Noetherian ring.

Think of R as the coordinate ring of GL_N, T as the prime of the comparison
torsor and actual as the kernel of evaluation. The terms of the sequence of
ideals need not be prime. A prime *radical* is tested only at a successful
stage. The arithmetic and period lower bounds are explicit hypotheses. -/

namespace PeriodDecision
open Order

variable {R : Type*} [CommRing R]

/-- Dimension equality for a pair of nested irreducible closed loci. -/
theorem nested {x y : PrimeSpectrum R} (h : x.asIdeal ≤ y.asIdeal)
    (hf : coheight y < ⊤) (e : coheight x ≤ coheight y) : x = y := by
  have h' : x ≤ y := (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp h
  exact h'.eq_or_lt.resolve_right fun lt => (not_lt.mpr e) (coheight_strictAnti lt hf)

/-- A complete increasing enumeration of equations reaches its ideal at
a finite stage and remains there. -/
theorem stabilize [IsNoetherianRing R] (I : ℕ →o Ideal R) (T : Ideal R)
    (sound : ∀ n, I n ≤ T)
    (complete : ∀ r ∈ T, ∃ n, r ∈ I n) :
    ∃ n, ∀ m ≥ n, I m = T := by
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) I
  have e : I n = T := by
    refine le_antisymm (sound n) ?_
    intro r hr
    obtain ⟨k,hk⟩ := complete r hr
    rw [hn (max k n) (le_max_right _ _)]
    exact I.monotone (le_max_left k n) hk
  exact ⟨n, fun m hm => (hn m hm).symm.trans e⟩

/-- This predicate uses only the current equations and a single finite digit. -/
def certificate (I : Ideal R) (a : ℕ) : Prop :=
  ∃ p : PrimeSpectrum R, I.radical = p.asIdeal ∧ coheight p = a

theorem certificate_sound (T actual : PrimeSpectrum R) (I : Ideal R) (a : ℕ)
    (eqs : I ≤ T.asIdeal) (real : T.asIdeal ≤ actual.asIdeal)
    (lower : (a : ENat) ≤ coheight actual) (hit : certificate I a) :
    I.radical = actual.asIdeal := by
  obtain ⟨p,hp,hsize⟩ := hit
  have h : p.asIdeal ≤ actual.asIdeal := by
    rw [← hp]
    exact (Ideal.IsPrime.radical_le_iff actual.isPrime).mpr (eqs.trans real)
  have fin : coheight actual < ⊤ :=
    (coheight_anti ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp h)).trans_lt
      (by rw [hsize]; simp)
  exact hp.trans (congrArg PrimeSpectrum.asIdeal (nested h fin (hsize.le.trans lower)))

theorem termination [IsNoetherianRing R] (I : ℕ →o Ideal R) (T : PrimeSpectrum R)
    (a : ℕ → ℕ) (sound : ∀ n, I n ≤ T.asIdeal)
    (complete : ∀ r ∈ T.asIdeal, ∃ n, r ∈ I n)
    (full : ∃ n, ∀ m ≥ n, coheight T = a m) :
    ∃ n, ∀ m ≥ n, certificate (I m) (a m) := by
  obtain ⟨i,hi⟩ := stabilize I T.asIdeal sound complete
  obtain ⟨j,hj⟩ := full
  refine ⟨max i j, fun m hm => ⟨T,?_,hj m ((le_max_right _ _).trans hm)⟩⟩
  rw [hi _ ((le_max_left _ _).trans hm), Ideal.IsPrime.radical T.isPrime]


/-- Select the first successful stage from a decidable finite test. -/
def first (test : ℕ → Bool) (exists_hit : ∃ n, test n = true) : ℕ :=
  Nat.find exists_hit

/-- For any realizable finite test, the first affirmative answer exists and its
radical is exactly the kernel of the given evaluation homomorphism. -/
theorem first_correct [IsNoetherianRing R] {L : Type*} [Field L]
    (ev : R →+* L) (T : PrimeSpectrum R) (I : ℕ →o Ideal R)
    (a : ℕ → ℕ) (test : ℕ → Bool)
    (checks : ∀ n, test n = true ↔ certificate (I n) (a n))
    (sound : ∀ n, I n ≤ T.asIdeal)
    (complete : ∀ r ∈ T.asIdeal, ∃ n, r ∈ I n)
    (bounded : ∀ n, (a n : ENat) ≤ coheight T)
    (full : ∃ n, ∀ m ≥ n, coheight T = a m)
    (on_locus : T.asIdeal ≤ RingHom.ker ev)
    (period : coheight T ≤ coheight (⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩ : PrimeSpectrum R)) :
    ∃ h : ∃ n, test n = true,
      (I (first test h)).radical = RingHom.ker ev ∧
      ∀ j < first test h, test j = false := by
  obtain ⟨n,success⟩ := termination I T a sound complete full
  have h : ∃ k, test k = true := ⟨n, (checks n).mpr (success n le_rfl)⟩
  refine ⟨h,?_,?_⟩
  · exact certificate_sound T ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩ _ _
      (sound _) on_locus ((bounded _).trans period) ((checks _).mp (Nat.find_spec h))
  · intro j hj
    exact Bool.eq_false_iff.mpr (Nat.find_min h hj)

#print axioms nested
#print axioms stabilize
#print axioms certificate_sound
#print axioms termination
#print axioms first_correct
end PeriodDecision
