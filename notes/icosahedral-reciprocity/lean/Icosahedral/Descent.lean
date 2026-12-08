module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Set.Finite.Basic

/-! Descent of the companion binary representation through the scalar extension.
Use the group of scalar/binary pairs for B, and the image of the first representation for H. -/
@[expose] public section
namespace Icosahedral
section
variable {B H J G D : Type*} [Group B] [Group H] [Group J] [Group G] [Group D]

/-- The second representation factors through the scalar extension seen by the first. -/
theorem companion_factor (f : B →* H) (u : B →* J)
    (s : Function.Surjective f) (k : f.ker ≤ u.ker) :
    ∃! p : H →* J, p.comp f = u := by
  let e := QuotientGroup.liftEquiv f.ker s rfl
  let p := (QuotientGroup.lift f.ker u k).comp e.symm.toMonoidHom
  have hp (b : B) : p (f b) = u b := by
    have h : e (QuotientGroup.mk b) = f b := rfl
    dsimp only [p, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← h, e.symm_apply_apply]
    rfl
  refine ⟨p, MonoidHom.ext hp, ?_⟩
  intro p' hp'
  ext x
  obtain ⟨b, rfl⟩ := s x
  exact (DFunLike.congr_fun hp' b).trans (hp b).symm

/-- Common determinant and finite image survive passage to the companion, for any source G. -/
theorem paired_lift (f : B →* H) (u : B →* J)
    (s : Function.Surjective f) (k : f.ker ≤ u.ker)
    (detH : H →* D) (detJ : J →* D) (det_eq : detJ.comp u = detH.comp f)
    (r : G →* H) (finite_r : (Set.range r).Finite) :
    ∃ r' : G →* J, (Set.range r').Finite ∧ detJ.comp r' = detH.comp r ∧
      ∀ g b, f b = r g → r' g = u b := by
  obtain ⟨p, hp, _⟩ := companion_factor f u s k
  have hpair (g : G) (b : B) (h : f b = r g) : (p.comp r) g = u b := by
    simpa only [MonoidHom.comp_apply, ← h] using DFunLike.congr_fun hp b
  refine ⟨p.comp r, ?_, ?_, hpair⟩
  · change (Set.range (p ∘ r)).Finite
    rw [Set.range_comp]
    exact finite_r.image p
  · ext g
    obtain ⟨b, hb⟩ := s (r g)
    change detJ ((p.comp r) g) = detH (r g)
    rw [hpair g b hb, ← hb]
    exact DFunLike.congr_fun det_eq b

end
end Icosahedral
