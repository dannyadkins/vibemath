import frey_mazur.formal.Model
import frey_mazur.formal.Quotient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Coleman.Model
open Module AV AV.Change CategoryTheory AlgebraicGeometry
open UniformBombieriLang.UniformPoints.PointBounds

variable {K : Type} [Field K] {A Z : AV K}

/-- A retraction remains a retraction after extension of scalars. -/
theorem retract (l : Z.Hom A) (j : A.Hom Z) (h : comp l j = ident A) :
    ∃ (l' : Z.geometric.Hom A.geometric) (j' : A.geometric.Hom Z.geometric),
      comp l' j' = ident A.geometric := by
  let F := (Over.pullback (Change.j K (AlgebraicClosure K))).mapGrp
  have e : raw j ≫ raw l = 𝟙 A.G := congrArg raw h
  refine ⟨Additive.ofMul (F.map (raw l)),Additive.ofMul (F.map (raw j)),?_⟩
  apply raw_inj
  exact (F.map_comp _ _).symm.trans ((congrArg F.map e).trans (F.map_id _))

theorem rank_retract (l : Z.Hom A) (j : A.Hom Z) (h : comp l j = ident A)
    {s : ℕ} (t : Z.geometric.EndRing →+* Rect s s) (inj : Function.Injective t) :
    ∃ r : ℕ, r ≤ s^2 ∧ Nonempty (Basis (Fin r) ℤ A.geometric.EndRing) := by
  obtain ⟨l',j',h'⟩ := retract l j h
  obtain ⟨_,u,iu,_,_⟩ := retract_corner l' j' h'
  let ρ := t.toAddMonoidHom.comp u
  have iρ : Function.Injective ρ := inj.comp iu
  obtain ⟨r,⟨B⟩⟩ := matrix_basis ρ iρ
  let _ := Module.Free.of_basis B
  let _ := Module.Finite.of_basis B
  have rank := LinearMap.finrank_le_finrank_of_injective (f := ρ.toIntLinearMap) iρ
  rw [Module.finrank_eq_card_basis B,Fintype.card_fin] at rank
  refine ⟨r,rank.trans ?_,⟨B⟩⟩
  simp only [Rect,Module.finrank_matrix,Module.finrank_self,Fintype.card_fin]
  exact le_of_eq (by ring)

#print axioms rank_retract
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj

/-- A bounded field of definition from any particular integral basis. -/
theorem field_for_basis [NumberField K] {r : ℕ} (b : Basis (Fin r) ℤ A.geometric.EndRing) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : K →+* L),
      finrank ℚ L ≤ finrank ℚ K * ((3^r)^r) ∧
      (A.extendField i).dim = A.dim ∧
      Nonempty (A.geometric.EndRing ≃+* (A.extendField i).EndRing) := by
  classical
  obtain ⟨α,hα⟩ := linear_action (geoRep A) (geo_inj A) (AV.action A)
    act_one act_mul stable_action
  let ev := fun u : A.geometric.EndRing => fun x : A.Points => geoRep A u x
  have inj : Function.Injective ev :=
    fun _ _ e => geo_inj A (AddMonoidHom.ext (fun x => congrFun e x))
  obtain ⟨L,fd,gal,he,⟨equ⟩⟩ := Continuity.field_of_action b α ev inj (fun σ x => AV.action A σ x)
    act_onto point_lc hα
  let _ : NumberField L := NumberField.of_module_finite K L
  have iso := full_descent L A (by
    intro σ hs u x
    have k : α σ = 1 := α.mem_ker.mp (show σ ∈ α.ker by rw [← he]; exact hs)
    have e := hα σ u x
    rw [k] at e
    exact e)
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  let act : (L ≃ₐ[K] L) →* Module.End ℤ A.geometric.EndRing :=
    { toFun := fun s => (equ s).val.toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun u v => by rw [map_mul]; rfl }
  have faithful : Function.Injective act := by
    intro s t e
    apply equ.injective
    apply Subtype.ext
    apply LinearEquiv.ext
    exact fun x => DFunLike.congr_fun e x
  refine ⟨L,inferInstance,inferInstance,algebraMap K L,?_,dimension_extend A,iso⟩
  exact (field_degree (K := K) (F := L)).trans_le
    (Nat.mul_le_mul_left _ (finite_action_bound b act faithful))

#print axioms field_for_basis

variable {g deg : ℕ}

theorem System.family (s : System g) : Local.Family g deg :=
  family_aux s (fun _ _ hp gt => Coordinates.split_prime hp gt)

theorem System.field [NumberField K] (s : System g) (a : A.dim ≤ g)
    (hd : finrank ℚ K ≤ deg) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : K →+* L),
      finrank ℚ L ≤ enlargedDegree (8*g) deg ∧ (A.extendField i).dim ≤ g ∧
      Nonempty (A.geometric.EndRing ≃+* (A.extendField i).EndRing) := by
  obtain ⟨_,_,_,_,datas⟩ := s
  obtain ⟨_,all⟩ := datas K
  obtain ⟨Z,l,j,D,e,hZ,_⟩ := all A a
  obtain ⟨r,rank,⟨b⟩⟩ := rank_retract l j e D.t D.faithful
  have hr : r ≤ 4*(8*g)^2 := by
    refine rank.trans ?_
    unfold d
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hZ 2)
  obtain ⟨L,f,nf,i,bnd,dim,iso⟩ := field_for_basis (A := A) b
  refine ⟨L,f,nf,i,bnd.trans (Nat.mul_le_mul hd ?_),dim.le.trans a,iso⟩
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 3) hr) r).trans
    (Nat.pow_le_pow_right (pow_pos (by decide : 0 < 3) _) hr)

/-- One finite list works over the ground field and the algebraic closure. -/
theorem coleman (input : Count) (s : System g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing := by
  obtain ⟨t,ft,h⟩ := Local.coleman input (s.family (deg := enlargedDegree (8*g) deg))
  refine ⟨t,ft,?_⟩
  intro F _ _ hd A ha
  have le : deg ≤ enlargedDegree (8*g) deg :=
    Nat.le_mul_of_pos_right _ (pow_pos (pow_pos (by decide) _) _)
  obtain ⟨L,f,nf,i,dL,dim,⟨e⟩⟩ := s.field ha hd
  obtain ⟨O,ho,⟨k⟩⟩ := h L dL (A.extendField i) dim
  exact ⟨h F (hd.trans le) A ha,O,ho,⟨e.trans k⟩⟩

theorem tate (input : Count) (s : System (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  uniform_scheme_tate input s.family

#print axioms System.family
#print axioms System.field
#print axioms coleman
#print axioms tate
end Coleman.Model
end
