import frey_mazur.formal.GraphMap
import frey_mazur.formal.Siegel

set_option autoImplicit false
noncomputable section
namespace Coleman.Detection
open AV AV.Change AV.Power AV.ExtensionPoints Model Period Reduction
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
variable {a b n : ℕ}

def Full (u : Λ a →+ Λ b) : Prop :=
  ∀ p, Nat.Prime p → ∀ y, ∃ x, reduce p (u x) = reduce p y

theorem same {u : Λ a →+ Λ b} (le : a ≤ b) (h : Full u) : a = b := by
  let M := LinearMap.toMatrix' u.toIntLinearMap
  let T := M.map (Int.castRingHom (ZMod 2))
  have sur : Function.Surjective T.mulVec := by
    intro v
    obtain ⟨y,rfl⟩ := Reduction.onto 2 v
    obtain ⟨x,hx⟩ := h 2 Nat.prime_two y
    refine ⟨reduce 2 x,?_⟩
    rw [← hx]
    have e : u x = M *ᵥ x := by
      change u x = Matrix.toLin' (LinearMap.toMatrix' u.toIntLinearMap) x
      rw [Matrix.toLin'_toMatrix']
      rfl
    rw [e]
    funext i
    exact (RingHom.map_mulVec (Int.castRingHom (ZMod 2)) M x i).symm
  have card := Fintype.card_le_of_surjective _ sur
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at card
  exact le.antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp card)

theorem onto_lattice {u : Λ a →+ Λ b} (le : a ≤ b) (h : Full u) :
    Function.Surjective u := by
  obtain rfl := same le h
  let M := LinearMap.toMatrix' u.toIntLinearMap
  have e (x) : u x = M *ᵥ x := by
    change u x = Matrix.toLin' (LinearMap.toMatrix' u.toIntLinearMap) x
    rw [Matrix.toLin'_toMatrix']
    rfl
  suffices IsUnit M by
    intro y
    obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr this y
    exact ⟨x,(e x).trans hx⟩
  rw [Matrix.isUnit_iff_isUnit_det,Int.isUnit_iff_natAbs_eq]
  by_contra ne
  obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd ne
  let T := (Int.castRingHom (ZMod p)).mapMatrix M
  have s : Function.Surjective T.mulVec := by
    intro v
    obtain ⟨y,rfl⟩ := Reduction.onto p v
    obtain ⟨x,hx⟩ := h p hp y
    refine ⟨reduce p x,?_⟩
    rw [← hx,e]
    funext i
    exact (RingHom.map_mulVec (Int.castRingHom (ZMod p)) M x i).symm
  have _ : Fact p.Prime := ⟨hp⟩
  apply (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (Matrix.mulVec_surjective_iff_isUnit.mp s)).ne_zero
  unfold T
  rw [← RingHom.map_det]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact div))

theorem real_iso {u : Λ a →+ Λ b} {f : RealSpace a →ₗ[ℝ] RealSpace b}
    (le : a ≤ b) (h : Full u) (e : ∀ x, vec (u x) = f (vec x)) :
    Function.Bijective f := by
  have s : Function.Surjective f := by
    intro y
    choose l hl using onto_lattice le h
    refine ⟨∑ i, y i • vec (l (Pi.single i 1)),?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun i _ => by rw [map_smul,← e,hl])).trans
      (Riemann.expand y).symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [same le h])).mpr s,s⟩

#print axioms onto_lattice
#print axioms real_iso

variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K}

def TorsionSurj (q : A.Hom B) : Prop :=
  ∀ p, Nat.Prime p → ∀ y : B.Points, p • y = 0 → ∃ x, p • x = 0 ∧ pts q x = y

theorem full (q : A.Hom B) (h : TorsionSurj q) :
    Full (Cross.act (geometric_map q)) := by
  intro p hp y
  obtain ⟨x,hx,e⟩ := h p hp _ (Cross.killed hp.pos y)
  obtain ⟨z,rfl⟩ := Cross.onto hp.pos hx
  refine ⟨z,(Cross.eq_iff (A := B) hp.pos _ _).mp ?_⟩
  rw [← Cross.eval _ hp.pos,ev_ground,e]

theorem detects (q : A.Hom B) (le : A.dim ≤ B.dim) (h : TorsionSurj q) :
    A.dim = B.dim ∧ Function.Injective (pts q) := by
  have small : d A ≤ d B := Nat.mul_le_mul_left _ le
  have hh := full q h
  have same_d := same small hh
  refine ⟨Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) same_d,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨v,hv⟩ := (Cross.T A).onto (includePt ℂ A x)
  have e : (Cross.T B).exp (Cross.action (geometric_map q) v) = 0 := by
    rw [Cross.commutes,hv,Cross.natural,ev_ground,hx,map_zero]
  obtain ⟨z,hz⟩ := ((Cross.T B).period _).mp e
  obtain ⟨w,rfl⟩ := onto_lattice small hh z
  apply ExtensionPoints.inj ℂ A
  rw [map_zero,← hv,(Cross.T A).period]
  refine ⟨w,(real_iso small hh (Cross.act_eq (geometric_map q))).1 ?_⟩
  rw [← Cross.act_eq,hz]

#print axioms full
#print axioms detects
end Coleman.Detection
end
