import frey_mazur.Gluing
import frey_mazur.MarkedRigidity
import Mathlib.Data.Nat.Factorization.Basic

namespace FreyMazur

/-- Polarized quotient and moduli data at a fixed torsion order and auxiliary
level. The arithmetic argument supplies agreement on both axes from equality
of marked moduli points when the curves are nonisogenous over the base. -/
structure Quotients (n : ℕ) (Point : Type*) (I : Type*)
    (M : I → Mat8 n) where
  Y : I → Type
  [groupY : ∀ t, AddCommGroup (Y t)]
  q : ∀ t, (TorsionCoordinates (Fin 8) (ZMod n) × TorsionCoordinates (Fin 8) (ZMod n)) →+ Y t
  kernel_graph : ∀ t x, q t x = 0 ↔ x.2 = mix (M t) x.1
  point : I → Point
  axes : ∀ i j, point i = point j →
    ∃ h : Y i ≃+ Y j,
      (∀ x, h (q i (x,0)) = q j (x,0)) ∧ (∀ y, h (q i (0,y)) = q j (0,y))

theorem injective_moduli_points {n : ℕ} {P I : Type*} (M : I ↪ Mat8 n)
    (Q : Quotients n P I M) : Function.Injective Q.point := by
  let _ : ∀ t, AddCommGroup (Q.Y t) := Q.groupY
  intro i j he
  obtain ⟨h, ha, hb⟩ := Q.axes i j he
  have hk := marked_kernels_eq (Q.q i) (Q.q j) h ha hb
  apply M.injective
  apply mix_faithful
  funext x
  have hi := (Q.kernel_graph i (x, mix (M i) x)).2 rfl
  have hmem : (x, mix (M i) x) ∈ (Q.q i).ker := hi
  rw [hk] at hmem
  exact (Q.kernel_graph j _).1 hmem

/-- A numerical consequence for one field and one torsion order, with the
geometric quotient data explicit and the n^4 labels produced internally. -/
theorem point_count {n : ℕ} [NeZero n] {P : Type*} [Fintype P]
    (mu : (ZMod n)ˣ)
    (realize : ∀ M : Labels n ↪ Mat8 n, (∀ i, IsUnit (M i)) →
      (∀ i x y, symp x y + (mu : ZMod n) * symp (mix (M i) x) (mix (M i) y) = 0) →
      Nonempty (Quotients n P (Labels n) M)) : n ^ 4 ≤ Fintype.card P := by
  obtain ⟨M,hunit,_,hiso⟩ := distinct_isotropic_graphs mu
  obtain ⟨Q⟩ := realize M hunit hiso
  exact many_points ⟨Q.point, injective_moduli_points M Q⟩

/-- Separate the odd part and the 2-part so that the two uniform moduli counts
work for every torsion order. The bound at the divisor 1 is included. -/
theorem composite_cutoff {n B243 B256 : ℕ} (hn : n ≠ 0)
    (oddLevel : ∀ u : ℕ, u ∣ n → u.Coprime 256 → u ^ 4 ≤ B256)
    (threeLevel : ∀ v : ℕ, v ∣ n → v.Coprime 243 → v ^ 4 ≤ B243) : n ^ 4 ≤ B243 * B256 := by
  have hodd := (Nat.coprime_ordCompl Nat.prime_two hn).symm
  have hu : (ordCompl[2] n).Coprime 256 := hodd.pow_right 8
  have hv : (ordProj[2] n).Coprime 243 := (show Nat.Coprime 2 243 by decide).pow_left _
  calc n ^ 4 = (ordProj[2] n * ordCompl[2] n) ^ 4 := by rw [Nat.ordProj_mul_ordCompl_eq_self]
       _ = (ordProj[2] n) ^ 4 * (ordCompl[2] n) ^ 4 := mul_pow _ _ _
       _ ≤ B243 * B256 := Nat.mul_le_mul (threeLevel _ (Nat.ordProj_dvd n 2) hv)
          (oddLevel _ (Nat.ordCompl_dvd n 2) hu)

#print axioms point_count
#print axioms composite_cutoff
end FreyMazur
