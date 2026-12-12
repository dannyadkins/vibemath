import frey_mazur.formal.Transpose
import frey_mazur.formal.Weil

set_option autoImplicit false
noncomputable section
namespace Coleman.InvariantMap
open AV AV.Power AV.Change Model
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [NumberField K] {A B : AV K}

theorem endo (u : A.geometric.EndRing) (N : ℕ)
    (h : ∀ p : ℕ, p.Prime → N < p → ∀ σ : Gal K, ∀ x : A.torsion p,
      Dual.atTor p u (act σ x) = act σ (Dual.atTor p u x)) :
    ∃ v : A.EndRing, geometric_map v = u := by
  have e (σ : Gal K) : (extension A).gal σ u = u := by
    apply Dual.separates (Uniformization.betti A) _ _ N
    intro p hp lt x
    have onto : Function.Surjective (act (A := A) (n := p) σ) := (Level.perm A p σ).surjective
    obtain ⟨x,rfl⟩ := onto x
    rw [Dual.conjugate,h p hp lt σ]
  obtain ⟨v,hv⟩ := ((extension A).fixed u).mp e
  exact ⟨v,(Pairing.inclusion_eq v).symm.trans hv⟩

theorem ground (u : A.geometric.Hom B.geometric) (N : ℕ)
    (h : ∀ p : ℕ, p.Prime → N < p → ∀ σ : Gal K, ∀ x : A.torsion p,
      Dual.atTor p u (act σ x) = act σ (Dual.atTor p u x)) :
    ∃ v : A.Hom B, ∀ x, pts v x = ev u x := by
  let w := comp (geometric_map (i₂ A B)) (comp u (geometric_map (π₁ A B)))
  obtain ⟨v,hv⟩ := endo w N (by
    intro p hp lt σ x
    unfold w
    simp only [Dual.compose,Dual.ground,AV.restrict_equivariant p _ σ,h p hp lt σ])
  refine ⟨comp (π₂ A B) (comp v (i₁ A B)),fun x => ?_⟩
  have e (y) : pts v y = pts (i₂ A B) (ev u (pts (π₁ A B) y)) := by
    rw [← ev_ground,hv]
    unfold w
    rw [ev_comp,ev_comp,ev_ground,ev_ground]
  rw [pts_comp,pts_comp,e,← pts_comp (π₁ A B),left_left,pts_ident,
    ← pts_comp,right_right,pts_ident]

#print axioms endo
#print axioms ground

variable {a : Radical.Form A} {b : Radical.Form B} {d : ℕ}

omit [NumberField K] in
theorem detect {p : ℕ} (hp : p.Prime) (gt : a.k < p)
    (y z : A.torsion p) (e : ∀ x : A.torsion p, a.e p x.val y.val = a.e p x.val z.val) :
    y = z := by
  have h : p • (y.val - z.val) = 0 := by
    rw [smul_sub,show p • y.val = 0 from y.property,show p • z.val = 0 from z.property,sub_self]
  have k := a.bounded p hp.pos _ h (by
    intro x hx
    rw [a.sub hp.pos hx y.property z.property,e ⟨x,hx⟩,sub_self])
  have co := (hp.coprime_iff_not_dvd).mpr (fun dv => gt.not_ge (Nat.le_of_dvd a.pos dv))
  obtain ⟨u,v,t⟩ : IsCoprime (p : ℤ) (a.k : ℤ) := co.isCoprime
  have f := congrArg (fun w : ℤ => w • (y.val-z.val)) t.symm
  apply Subtype.ext
  apply sub_eq_zero.mp
  simpa only [add_smul,mul_smul,natCast_zsmul,h,k,smul_zero,add_zero,one_smul] using f

def Common (a : Radical.Form A) (b : Radical.Form B) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ σ : Gal K, ∀ (x y : A.torsion p) (u v : B.torsion p),
    a.e p x.val y.val = b.e p u.val v.val →
    a.e p (act σ x).val (act σ y).val = b.e p (act σ u).val (act σ v).val

theorem descent (c : Common a b) (q : A.Hom B) (r : B.geometric.Hom A.geometric)
    (h : Transpose.Scaled a b (pts q) (ev r) d) :
    ∃ t : B.Hom A, Transpose.Scaled a b (pts q) (pts t) d := by
  have e (p : ℕ) (hp : p.Prime) (x : A.torsion p) (y : B.torsion p) :
      a.e p x.val (Dual.atTor p r y).val = b.e p (AV.restrict p q x).val (d • y).val := by
    change a.e p x.val (ev r y.val) = b.e p (pts q x.val) (d • y.val)
    rw [h _ hp.pos _ _ x.property y.property,
      b.scale hp.pos (Transpose.kill _ x.property) y.property]
  obtain ⟨v,hv⟩ := ground r a.k (by
    intro p hp gt σ y
    apply detect (a := a) hp gt
    intro x
    have onto : Function.Surjective (act (A := A) (n := p) σ) := (Level.perm A p σ).surjective
    obtain ⟨x,rfl⟩ := onto x
    have eq := c p hp σ _ _ _ _ (e p hp x y)
    have m : act σ (d • y) = d • act σ y := Subtype.ext (map_nsmul (action B σ) d y.val)
    rw [eq,m,e p hp,AV.restrict_equivariant p q σ])
  exact ⟨v,fun n hn x y hx hy => by rw [hv,h n hn x y hx hy]⟩

#print axioms detect
#print axioms descent
end Coleman.InvariantMap
end
