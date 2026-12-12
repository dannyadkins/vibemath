import frey_mazur.Similitudes

namespace FreyMazur
open Matrix
open scoped Matrix

section Pairing
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev TorsionCoordinates (ι R : Type*) := (ι → R) × (ι → R)

def symp (x y : TorsionCoordinates ι R) : R := x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1

def mix (M : Matrix ι ι R) (x : TorsionCoordinates ι R) : TorsionCoordinates ι R :=
  (M *ᵥ x.1, M *ᵥ x.2)

theorem gram_dot (M : Matrix ι ι R) (c : R) (h : Mᵀ * M = c • (1 : Matrix ι ι R))
    (x y : ι → R) : (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = c * (x ⬝ᵥ y) := by
  rw [← vecMul_transpose M x, ← dotProduct_mulVec, mulVec_mulVec, h,
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

/-- The scalar multiplier of the torsion identification is absorbed by the
Gram multiplier. This proves isotropy for all pairs of vectors on the graph. -/
theorem graph_isotropic (M : Matrix ι ι R) (mu c : R) (hc : mu * c = -1)
    (h : Mᵀ * M = c • (1 : Matrix ι ι R)) (x y : TorsionCoordinates ι R) :
    symp x y + mu * symp (mix M x) (mix M y) = 0 := by
  simp only [symp, mix, gram_dot _ _ h, ← mul_sub, ← mul_assoc, hc]
  ring

def graphSet (f : TorsionCoordinates ι R → TorsionCoordinates ι R) :
    Set (TorsionCoordinates ι R × TorsionCoordinates ι R) := {z | z.2 = f z.1}

theorem mix_faithful {M N : Matrix ι ι R} (h : mix M = mix N) : M = N := by
  ext i j
  have ht := congrArg (fun f : TorsionCoordinates ι R → TorsionCoordinates ι R =>
    (f (Pi.single j 1, 0)).1 i) h
  simpa [mix, Matrix.mulVec_single_one] using ht

theorem graphSet_injective {A B : Type*} {f g : A → B}
    (h : {z : A × B | z.2 = f z.1} = {z : A × B | z.2 = g z.1}) : f = g := by
  funext x
  have hmem : (x, f x) ∈ {z : A × B | z.2 = f z.1} := rfl
  rw [h] at hmem
  exact hmem

end Pairing

/-- Distinct labels give distinct isotropic graphs. Both the count and the
pairing assertion include powers of two. Coordinates in the second factor
are transported through the given torsion isomorphism. -/
theorem distinct_isotropic_graphs {n : ℕ} [NeZero n] (mu : (ZMod n)ˣ) :
    ∃ M : Labels n ↪ Mat8 n,
      (∀ v, IsUnit (M v)) ∧
      (Function.Injective (fun v => graphSet (mix (M v)))) ∧
      ∀ v x y, symp x y + (mu : ZMod n) * symp (mix (M v) x) (mix (M v) y) = 0 := by
  let c : (ZMod n)ˣ := -mu⁻¹
  have hc : (mu : ZMod n) * (c : ZMod n) = -1 := by simp [c]
  obtain ⟨M,hM⟩ := labelled_matrices (c : ZMod n)
  refine ⟨M, fun v => invertible_of_gram c _ (hM v), ?_, fun v => graph_isotropic _ _ _ hc (hM v)⟩
  intro v w h
  exact M.injective (mix_faithful (graphSet_injective h))

#print axioms distinct_isotropic_graphs
end FreyMazur
