import frey_mazur.formal.Diagonal
import frey_mazur.formal.KernelForm

set_option autoImplicit false
noncomputable section
namespace Coleman.Eighth
open AV AV.Power AV.Power.Zarhin Isotropic Poincare KernelForm Blocks
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [CharZero K] {A B : AV K} {n : ℕ} {D : Poincare.System K}
    {C : Cone D} (E : ∀ X, Model.Betti (D.obj X)) (P : Diagonal.Closed C)
    (a : Polar C A n)

def sq : Polar C (Diagonal.Sq A) n :=
  ⟨a.pos,Diagonal.twice D a.l,Diagonal.twiceInv D a.w,P _ a.pol,Diagonal.reverse D E a.rev⟩

def join (x y : a.H) : (sq E P a).H :=
  ⟨pair x.val y.val,(Diagonal.killed D E _ _ _).mpr ⟨x.property,y.property⟩⟩

theorem full (x : (sq E P a).H) : ∃ u v : a.H, join E P a u v = x := by
  let y := pts (π₁ A A) x.val
  let z := pts (π₂ A A) x.val
  have eq : pair y z = x.val := pair_proj x.val
  have k : pts (Diagonal.twice D a.l) (pair y z) = 0 := by rw [eq]; exact x.property
  have h := (Diagonal.killed D E _ _ _).mp k
  exact ⟨⟨y,h.1⟩,⟨z,h.2⟩,Subtype.ext eq⟩

theorem join_form (x y u v : a.H) :
    (sq E P a).form (join E P a x y) (join E P a u v) = a.form x u + a.form y v := by
  obtain ⟨t,rfl⟩ := a.surj u
  obtain ⟨s,rfl⟩ := a.surj v
  let z := AV.restrict n (D.op (π₁ A A)) t + AV.restrict n (D.op (π₂ A A)) s
  have h : (sq E P a).out z = join E P a (a.out t) (a.out s) := by
    obtain ⟨u,hu⟩ := divide (D.obj A) a.pos t.val
    obtain ⟨v,hv⟩ := divide (D.obj A) a.pos s.val
    let r := pair (pts a.w u) (pts a.w v)
    have key : pts (Diagonal.twice D a.l) r = z.val := by
      unfold r
      rw [Diagonal.forward,fst_pair,snd_pair,a.rev.right,a.rev.right,hu,hv]
      rfl
    apply Subtype.ext
    change pts (Diagonal.twiceInv D a.w) z.val = pair (pts a.w t.val) (pts a.w s.val)
    rw [← key,(Diagonal.reverse D E a.rev).left,← hu,← hv,map_nsmul,map_nsmul]
    simp only [r,pair,smul_add,map_nsmul]
  let b := sq E P a
  let w := b.into (join E P a x y)
  have h₁ : AV.restrict n (π₁ A A) w = a.into x := Subtype.ext (fst_pair x.val y.val)
  have h₂ : AV.restrict n (π₂ A A) w = a.into y := Subtype.ext (snd_pair x.val y.val)
  rw [← h,Polar.eval,a.eval,a.eval]
  change D.pair (Diagonal.Sq A) n a.pos w z = _
  unfold z
  rw [map_add,← D.natural,← D.natural,h₁,h₂]

#print axioms full
#print axioms join_form

def fourth : Polar C (X A) n := sq E P (sq E P a)

def eighth : Polar C (Eight A) n := sq E P (fourth E P a)

def quad (x : Axis → a.H) : (fourth E P a).H :=
  join E P (sq E P a) (join E P a (x 0) (x 1)) (join E P a (x 2) (x 3))

theorem quad_eq (x : Axis → a.H) : (quad E P a x).val = embed a.H x := by
  change _ = toX _
  rw [toX_eq]
  rfl

theorem quad_full (x : (fourth E P a).H) : ∃ t, quad E P a t = x := by
  obtain ⟨r,s,rfl⟩ := full E P (sq E P a) x
  obtain ⟨u,v,rfl⟩ := full E P a r
  obtain ⟨w,t,rfl⟩ := full E P a s
  exact ⟨![u,v,w,t],rfl⟩

theorem quad_form (x y : Axis → a.H) :
    (fourth E P a).form (quad E P a x) (quad E P a y) = ortho a.form x y := by
  unfold fourth quad ortho
  rw [join_form,join_form,join_form,Fin.sum_univ_four,← add_assoc]

def block (t : (Axis → a.H) × (Axis → a.H)) : (eighth E P a).H :=
  join E P (fourth E P a) (quad E P a t.1) (quad E P a t.2)

theorem block_eq (t : (Axis → a.H) × (Axis → a.H)) : (block E P a t).val = duo a.H t := by
  change pair (quad E P a t.1).val (quad E P a t.2).val = _
  rw [quad_eq,quad_eq]
  rfl

theorem bij : Function.Bijective (block E P a) := by
  constructor
  · intro t u h
    apply duo_inj a.H
    rw [← block_eq E P,← block_eq E P,h]
  intro z
  obtain ⟨u,v,rfl⟩ := full E P (fourth E P a) z
  obtain ⟨x,rfl⟩ := quad_full E P a u
  obtain ⟨y,rfl⟩ := quad_full E P a v
  exact ⟨(x,y),rfl⟩

theorem size : Nat.card (eighth E P a).H = Nat.card a.H ^ 8 := by
  let _ := a.finite
  let _ := Fintype.ofFinite a.H
  rw [← Nat.card_congr (Equiv.ofBijective _ (bij E P a)),Nat.card_prod,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,← pow_add]

theorem block_form (t u : (Axis → a.H) × (Axis → a.H)) :
    (eighth E P a).form (block E P a t) (block E P a u) =
      ortho a.form t.1 u.1 + ortho a.form t.2 u.2 := by
  unfold eighth block
  rw [join_form,quad_form,quad_form]

#print axioms bij
#print axioms size
#print axioms block_form
end Coleman.Eighth
end
