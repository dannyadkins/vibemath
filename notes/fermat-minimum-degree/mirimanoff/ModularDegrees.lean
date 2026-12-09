import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace MirimanoffModularDegrees

open Polynomial
open scoped Polynomial

/-- Repeated entries represent repeated factors. -/
def subsetDegrees : List ℕ → List ℕ
  | [] => [0]
  | d :: ds =>
    let rest := subsetDegrees ds
    rest ++ rest.map (d + ·)

/-- The finite-field calculation supplies the product, its irreducible factors
and their degrees, in any order. -/
def HasShape {K : Type*} [Field K] (P : K[X]) (degrees : List ℕ) : Prop :=
  ∃ fs : List K[X], (∀ f ∈ fs, f.Monic ∧ Irreducible f) ∧ fs.prod = P ∧
    fs.map natDegree = degrees

private theorem degree_mem {K : Type*} [Field K] (fs : List K[X])
    (hirr : ∀ f ∈ fs, f.Monic ∧ Irreducible f) (g h : K[X]) (hg : g.Monic)
    (hh : h.Monic) (heq : g * h = fs.prod) :
    g.natDegree ∈ subsetDegrees (fs.map natDegree) := by
  induction fs generalizing g h with
  | nil =>
    have he := congrArg natDegree heq
    simp [hg.natDegree_mul hh] at he
    simp [subsetDegrees, he.1]
  | cons f fs ih =>
    obtain ⟨hf, hp⟩ := hirr f (List.mem_cons_self ..)
    have ht : ∀ a ∈ fs, a.Monic ∧ Irreducible a :=
      fun a ha => hirr a (List.mem_cons_of_mem _ ha)
    rw [List.prod_cons] at heq
    have hd : f ∣ g * h := ⟨fs.prod, heq⟩
    simp only [List.map_cons, subsetDegrees, List.mem_append, List.mem_map]
    rcases hp.prime.dvd_or_dvd hd with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have ha := hf.of_mul_monic_left hg
      have hc : a * h = fs.prod := mul_left_cancel₀ hf.ne_zero ((mul_assoc ..).symm.trans heq)
      exact Or.inr ⟨a.natDegree, ih ht a h ha hh hc, (hf.natDegree_mul ha).symm⟩
    · have ha := hf.of_mul_monic_left hh
      have hc : g * a = fs.prod := mul_left_cancel₀ hf.ne_zero ((mul_left_comm ..).trans heq)
      exact Or.inl (ih ht g a hg ha hc)

theorem degree_mem_of_shape {K : Type*} [Field K] (φ : ℤ →+* K)
    {P g h : ℤ[X]} {degrees : List ℕ} (shape : HasShape (P.map φ) degrees)
    (hg : g.Monic) (hh : h.Monic) (heq : g * h = P) :
    g.natDegree ∈ subsetDegrees degrees := by
  obtain ⟨fs, hirr, hprod, hdegrees⟩ := shape
  rw [← hdegrees, ← hg.natDegree_map φ]
  apply degree_mem fs hirr (g.map φ) (h.map φ) (hg.map φ) (hh.map φ)
  rw [← Polynomial.map_mul, heq, hprod]

def mod3Degrees := [1, 1, 10, 23, 10887]
def mod7Degrees := [1, 1, 116, 2024, 8780]
def mod5Degrees := [1, 7, 10, 15, 20, 53, 201, 217, 450, 3113, 6835]
def mod11Degrees := [2, 4, 7, 7, 12, 190, 198, 732, 1496, 1726, 6548]

private def survivors : List ℕ :=
  (subsetDegrees mod3Degrees).filter fun k =>
    0 < k && k ≤ 5461 && (subsetDegrees mod7Degrees).contains k &&
      (subsetDegrees mod5Degrees).contains k && (subsetDegrees mod11Degrees).contains k

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private theorem no_survivors : survivors = [] := by decide

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The implication for the invariant at exponent 65537. The four modular
factorizations and construction of the input polynomial are computed in Python. -/
theorem irreducible_of_four_shapes {P : ℤ[X]} (hm : P.Monic) (hd : P.natDegree = 10922)
    (h3 : HasShape (P.map (Int.castRingHom (ZMod 3))) mod3Degrees)
    (h7 : HasShape (P.map (Int.castRingHom (ZMod 7))) mod7Degrees)
    (h5 : HasShape (P.map (Int.castRingHom (ZMod 5))) mod5Degrees)
    (h11 : HasShape (P.map (Int.castRingHom (ZMod 11))) mod11Degrees) :
    Irreducible (P.map (algebraMap ℤ ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  refine hm.irreducible_iff_natDegree'.mpr ⟨?_, ?_⟩
  · intro he
    simp [he] at hd
  · intro h g hh hg he hk
    rw [Finset.mem_Ioc, hd] at hk
    have eq := (mul_comm g h).trans he
    have h3' := degree_mem_of_shape _ h3 hg hh eq
    have h7' := degree_mem_of_shape _ h7 hg hh eq
    have h5' := degree_mem_of_shape _ h5 hg hh eq
    have h11' := degree_mem_of_shape _ h11 hg hh eq
    have hmem : g.natDegree ∈ survivors := by
      simp [survivors, h3', h7', h5', h11', hk.1, show g.natDegree ≤ 5461 from hk.2]
    simp [no_survivors] at hmem

#print axioms degree_mem_of_shape
#print axioms irreducible_of_four_shapes

end MirimanoffModularDegrees
