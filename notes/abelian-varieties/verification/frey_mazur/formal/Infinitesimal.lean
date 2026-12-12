import frey_mazur.formal.Dimension
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Field

set_option autoImplicit false
noncomputable section
namespace Coleman
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj GrpObj

namespace Inf
variable {R S : CommRingCat}

def triple (φ : R ⟶ S) : Subring (R × R × R) where
  carrier := {a | φ a.1 = φ a.2.2 ∧ φ a.2.1 = φ a.2.2}
  zero_mem' := ⟨rfl,rfl⟩
  one_mem' := ⟨rfl,rfl⟩
  add_mem' {a b} ha hb := by
    change φ (a.1+b.1) = φ (a.2.2+b.2.2) ∧ φ (a.2.1+b.2.1) = φ (a.2.2+b.2.2)
    simp only [map_add,ha.1,ha.2,hb.1,hb.2,and_self]
  mul_mem' {a b} ha hb := by
    change φ (a.1*b.1) = φ (a.2.2*b.2.2) ∧ φ (a.2.1*b.2.1) = φ (a.2.2*b.2.2)
    simp only [map_mul,ha.1,ha.2,hb.1,hb.2,and_self]
  neg_mem' {a} ha := by
    change φ (-a.1) = φ (-a.2.2) ∧ φ (-a.2.1) = φ (-a.2.2)
    simp only [map_neg,ha.1,ha.2,and_self]

abbrev T (φ : R ⟶ S) := CommRingCat.of (triple φ)

variable (φ : R ⟶ S)
def p₁ : T φ ⟶ R := CommRingCat.ofHom ((RingHom.fst R (R × R)).comp (triple φ).subtype)
def p₂ : T φ ⟶ R := CommRingCat.ofHom (((RingHom.fst R R).comp
  (RingHom.snd R (R × R))).comp (triple φ).subtype)
def p₀ : T φ ⟶ R := CommRingCat.ofHom (((RingHom.snd R R).comp
  (RingHom.snd R (R × R))).comp (triple φ).subtype)

theorem two (sq : RingHom.ker φ.hom ^ 2 = ⊥) {a b c d : R}
    (ha : φ a = φ c) (hb : φ b = φ d) : (a-c)*(b-d)=0 := by
  have h : (a-c)*(b-d) ∈ RingHom.ker φ.hom ^ 2 := by
    rw [pow_two]
    apply Ideal.mul_mem_mul
    · exact RingHom.mem_ker.mpr (by rw [map_sub,show φ.hom a = φ.hom c from ha,sub_self])
    · exact RingHom.mem_ker.mpr (by rw [map_sub,show φ.hom b = φ.hom d from hb,sub_self])
  rwa [sq,Ideal.mem_bot] at h


def sum (sq : RingHom.ker φ.hom ^ 2 = ⊥) : T φ ⟶ R := CommRingCat.ofHom (show (triple φ) →+* R from
  { toFun := fun x => x.val.1+x.val.2.1-x.val.2.2
    map_zero' := by change (0:R)+0-0=0; ring
    map_one' := by change (1:R)+1-1=1; ring
    map_add' := by
      intro x y
      change (x.val.1+y.val.1)+(x.val.2.1+y.val.2.1)-(x.val.2.2+y.val.2.2) = _
      ring
    map_mul' := by
      intro x y
      change x.val.1*y.val.1+x.val.2.1*y.val.2.1-x.val.2.2*y.val.2.2 = _
      have ha : φ x.val.1 = φ x.val.2.2 ∧ φ x.val.2.1 = φ x.val.2.2 := x.property
      have hb : φ y.val.1 = φ y.val.2.2 ∧ φ y.val.2.1 = φ y.val.2.2 := y.property
      linear_combination -(two φ sq ha.1 hb.2) - (two φ sq ha.2 hb.1) })

variable {D : CommRingCat}

def glue (x y z : D ⟶ R) (hx : x ≫ φ = z ≫ φ) (hy : y ≫ φ = z ≫ φ) : D ⟶ T φ :=
  CommRingCat.ofHom (show D →+* (triple φ) from
    { toFun := fun d => ⟨(x d,y d,z d),⟨
        ConcreteCategory.congr_hom hx d,ConcreteCategory.congr_hom hy d⟩⟩
      map_zero' := Subtype.ext (by simp)
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) })

theorem joint {x y : D ⟶ T φ} (h₁ : x ≫ p₁ φ = y ≫ p₁ φ)
    (h₂ : x ≫ p₂ φ = y ≫ p₂ φ) (h₀ : x ≫ p₀ φ = y ≫ p₀ φ) : x = y := by
  apply CommRingCat.hom_ext
  exact RingHom.ext fun d => Subtype.ext (Prod.ext (ConcreteCategory.congr_hom h₁ d)
    (Prod.ext (ConcreteCategory.congr_hom h₂ d) (ConcreteCategory.congr_hom h₀ d)))

def diag : R ⟶ T φ := glue φ (𝟙 R) (𝟙 R) (𝟙 R) rfl rfl

theorem spec_surj (sur : Function.Surjective φ) (sq : RingHom.ker φ.hom ^ 2 = ⊥) :
    Surjective (Spec.map φ) := by
  constructor
  change Function.Surjective (PrimeSpectrum.comap φ.hom)
  rw [← Set.range_eq_univ,range_comap_of_surjective _ _ sur,PrimeSpectrum.zeroLocus_eq_univ_iff]
  intro x hx
  exact show IsNilpotent x from ⟨2,by
    rw [pow_two]
    have h : x*x ∈ RingHom.ker φ.hom ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hx
    rwa [sq,Ideal.mem_bot] at h⟩

theorem surj_zero (sq : RingHom.ker φ.hom ^ 2 = ⊥) : Surjective (Spec.map (p₀ φ)) := by
  apply spec_surj _ (fun x => ⟨diag φ x,rfl⟩)
  rw [pow_two,eq_bot_iff]
  apply Ideal.mul_le.mpr
  intro x hx y hy
  have x0 : x.val.2.2 = 0 := RingHom.mem_ker.mp hx
  have y0 : y.val.2.2 = 0 := RingHom.mem_ker.mp hy
  have xh : φ x.val.1 = φ x.val.2.2 ∧ φ x.val.2.1 = φ x.val.2.2 := x.property
  have yh : φ y.val.1 = φ y.val.2.2 ∧ φ y.val.2.1 = φ y.val.2.2 := y.property
  rw [Ideal.mem_bot]
  apply Subtype.ext
  apply Prod.ext
  · exact show x.val.1*y.val.1=0 from by simpa [x0,y0] using two φ sq xh.1 yh.1
  · apply Prod.ext
    · exact show x.val.2.1*y.val.2.1=0 from by simpa [x0,y0] using two φ sq xh.2 yh.2
    · exact show x.val.2.2*y.val.2.2=0 from by rw [x0,zero_mul]
end Inf

namespace Inf
variable {R S D : CommRingCat} {K : Type} [Field K]
    {X : Over (Spec (.of K))} (φ : R ⟶ S)

theorem chart_lift {Y : Scheme} (i : Spec D ⟶ Y) [IsOpenImmersion i]
    (g : Spec R ⟶ Y) (h : Set.range g ⊆ Set.range i) :
    ∃ a : D ⟶ R, Spec.map a ≫ i = g := by
  obtain ⟨a,ha⟩ := Spec.map_surjective (IsOpenImmersion.lift i g h)
  exact ⟨a,ha ▸ IsOpenImmersion.lift_fac i g h⟩

theorem chart_unique {Y : Scheme} (i : Spec D ⟶ Y) [IsOpenImmersion i]
    {a b : D ⟶ R} (h : Spec.map a ≫ i = Spec.map b ≫ i) : a = b :=
  Spec.map_injective ((cancel_mono i).mp h)

theorem within {Y : Scheme} {U : CommRingCat} (e : Spec U ⟶ Spec R) [Surjective e]
    (f : Spec R ⟶ Y) (i : Spec D ⟶ Y) (a : D ⟶ U) (eq : e ≫ f = Spec.map a ≫ i) :
    Set.range f ⊆ Set.range i := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  exact ⟨Spec.map a y,congrArg (fun z : Spec U ⟶ Y => z y) eq.symm⟩

variable (χ : Spec R ⟶ Spec (.of K))
abbrev baseT := Over.mk (Spec.map (diag φ) ≫ χ)

def pull (p : T φ ⟶ R) (hp : diag φ ≫ p = 𝟙 R) : Over.mk χ ⟶ baseT φ χ :=
  Over.homMk (Spec.map p) (by
    change Spec.map p ≫ Spec.map (diag φ) ≫ χ = χ
    rw [← Category.assoc,← Spec.map_comp,hp,Spec.map_id,Category.id_comp])

theorem glue_over (i : Spec D ⟶ X.left)
    {a b c : D ⟶ R} (ha : a ≫ φ = c ≫ φ) (hb : b ≫ φ = c ≫ φ)
    (oa : Spec.map a ≫ i ≫ X.hom = χ)
    (ob : Spec.map b ≫ i ≫ X.hom = χ)
    (oc : Spec.map c ≫ i ≫ X.hom = χ) :
    (Spec.map (glue φ a b c ha hb) ≫ i) ≫ X.hom = (baseT φ χ).hom := by
  obtain ⟨r,hr⟩ := Spec.map_surjective (i ≫ X.hom)
  obtain ⟨s,hs⟩ := Spec.map_surjective χ
  rw [Category.assoc,← hr,← Spec.map_comp]
  change _ = Spec.map (diag φ) ≫ χ
  rw [← hs,← Spec.map_comp]
  rw [← hr,← hs,← Spec.map_comp] at oa ob oc
  apply congrArg Spec.map
  apply joint φ
  · exact Spec.map_injective oa
  · exact Spec.map_injective ob
  · exact Spec.map_injective oc

theorem glued_point (i : Spec D ⟶ X.left)
    {x y z : Over.mk χ ⟶ X} {a b c : D ⟶ R} (ha : a ≫ φ = c ≫ φ) (hb : b ≫ φ = c ≫ φ)
    (ea : Spec.map a ≫ i = x.left) (eb : Spec.map b ≫ i = y.left)
    (ec : Spec.map c ≫ i = z.left) :
    ∃ t : baseT φ χ ⟶ X,
      pull φ χ (p₁ φ) rfl ≫ t = x ∧ pull φ χ (p₂ φ) rfl ≫ t = y ∧
      pull φ χ (p₀ φ) rfl ≫ t = z ∧ t.left = Spec.map (glue φ a b c ha hb) ≫ i := by
  have ov := glue_over φ χ i ha hb
    (by rw [← Category.assoc,ea,Over.w]; rfl)
    (by rw [← Category.assoc,eb,Over.w]; rfl)
    (by rw [← Category.assoc,ec,Over.w]; rfl)
  refine ⟨Over.homMk _ ov,?_,?_,?_,rfl⟩
  · apply Over.OverMorphism.ext
    change Spec.map (p₁ φ) ≫ Spec.map (glue φ a b c ha hb) ≫ i = _
    rw [← Category.assoc,← Spec.map_comp]
    exact ea
  · apply Over.OverMorphism.ext
    change Spec.map (p₂ φ) ≫ Spec.map (glue φ a b c ha hb) ≫ i = _
    rw [← Category.assoc,← Spec.map_comp]
    exact eb
  · apply Over.OverMorphism.ext
    change Spec.map (p₀ φ) ≫ Spec.map (glue φ a b c ha hb) ≫ i = _
    rw [← Category.assoc,← Spec.map_comp]
    exact ec

end Inf

namespace Inf
variable {R S D : CommRingCat} {K : Type} [Field K]
    {X : Over (Spec (.of K))} (φ : R ⟶ S) (χ : Spec R ⟶ Spec (.of K))

theorem sum_diag (sq : RingHom.ker φ.hom ^ 2 = ⊥) : diag φ ≫ sum φ sq = 𝟙 R := by
  apply CommRingCat.hom_ext
  refine RingHom.ext fun x => ?_
  change x+x-x=x
  abel

theorem glue_pull (sq : RingHom.ker φ.hom ^ 2 = ⊥) (i : Spec D ⟶ X.left)
    {x : Over.mk χ ⟶ X} {t : baseT φ χ ⟶ X} {a b c d : D ⟶ R}
    (ha : a ≫ φ = c ≫ φ) (hb : b ≫ φ = c ≫ φ)
    (ht : t.left = Spec.map (glue φ a b c ha hb) ≫ i) (ex : Spec.map d ≫ i = x.left)
    (vs : ∀ z, a z + b z - c z = d z) :
    pull φ χ (sum φ sq) (sum_diag φ sq) ≫ t = x := by
  apply Over.OverMorphism.ext
  change Spec.map (sum φ sq) ≫ t.left = x.left
  have h : glue φ a b c ha hb ≫ sum φ sq = d :=
    CommRingCat.hom_ext (RingHom.ext vs)
  rw [ht,← Category.assoc,← Spec.map_comp,h,ex]

theorem triple_coordinates (sq : RingHom.ker φ.hom ^ 2 = ⊥)
    (i : Spec D ⟶ X.left) [IsOpenImmersion i] (t : baseT φ χ ⟶ X)
    {a b c : D ⟶ R} (ha : a ≫ φ = c ≫ φ) (hb : b ≫ φ = c ≫ φ)
    (t₁ : (pull φ χ (p₁ φ) rfl ≫ t).left = Spec.map a ≫ i)
    (t₂ : (pull φ χ (p₂ φ) rfl ≫ t).left = Spec.map b ≫ i)
    (t₀ : (pull φ χ (p₀ φ) rfl ≫ t).left = Spec.map c ≫ i) :
    t.left = Spec.map (glue φ a b c ha hb) ≫ i := by
  have := surj_zero φ sq
  obtain ⟨w,hw⟩ := chart_lift i t.left (within (Spec.map (p₀ φ)) t.left i c t₀)
  have rel {p : T φ ⟶ R} (hp : diag φ ≫ p = 𝟙 R) {d : D ⟶ R}
      (eq : (pull φ χ p hp ≫ t).left = Spec.map d ≫ i) : w ≫ p = d := by
    apply chart_unique i
    rw [Spec.map_comp,Category.assoc,hw]
    exact eq
  have he : w = glue φ a b c ha hb :=
    joint φ (rel rfl t₁) (rel rfl t₂) (rel rfl t₀)
  rw [← hw,he]

variable [GrpObj X]

theorem chart_product (sq : RingHom.ker φ.hom ^ 2 = ⊥)
    (i : Spec D ⟶ X.left) [IsOpenImmersion i] {x y : Over.mk χ ⟶ X}
    {a b c : D ⟶ R} (ha : a ≫ φ = c ≫ φ) (hb : b ≫ φ = c ≫ φ)
    (ea : Spec.map a ≫ i = x.left) (eb : Spec.map b ≫ i = y.left)
    (ec : Spec.map c ≫ i = (1 : Over.mk χ ⟶ X).left) :
    ∃ d : D ⟶ R, Spec.map d ≫ i = (x*y).left ∧ d ≫ φ = c ≫ φ ∧
      ∀ z, d z = a z + b z - c z := by
  obtain ⟨p,p₁x,p₂x,p₀x,px⟩ := glued_point φ χ i ha rfl ea ec ec
  obtain ⟨q,p₁y,p₂y,p₀y,qy⟩ := glued_point φ χ i rfl hb ec eb ec
  have h := triple_coordinates φ χ sq i (p*q) ha hb
    (by rw [MonObj.comp_mul,p₁x,p₁y,_root_.mul_one,ea])
    (by rw [MonObj.comp_mul,p₂x,p₂y,_root_.one_mul,eb])
    (by rw [MonObj.comp_mul,p₀x,p₀y,_root_.mul_one,ec])
  let s := pull φ χ (sum φ sq) (sum_diag φ sq)
  have hs : s ≫ (p*q) = x*y := by
    rw [MonObj.comp_mul,glue_pull φ χ sq i ha rfl px ea (by intro z; abel),
      glue_pull φ χ sq i rfl hb qy eb (by intro z; abel)]
  refine ⟨glue φ a b c ha hb ≫ sum φ sq,?_,?_,fun _ => rfl⟩
  · rw [Spec.map_comp,Category.assoc,← h,← hs]
    rfl
  · apply CommRingCat.hom_ext
    refine RingHom.ext fun z => ?_
    have e₁ : φ (a z) = φ (c z) := ConcreteCategory.congr_hom ha z
    have e₂ : φ (b z) = φ (c z) := ConcreteCategory.congr_hom hb z
    change φ (a z + b z - c z) = φ (c z)
    rw [map_sub,map_add,e₁,e₂,add_sub_cancel_right]

#print axioms chart_product
end Inf

namespace Inf

variable {K : Type} [Field K] {X : Over (Spec (.of K))} [GrpObj X]
    {R S D : CommRingCat} (φ : R ⟶ S) (χ : Spec R ⟶ Spec (.of K))

theorem chart_pow (sq : RingHom.ker φ.hom ^ 2 = ⊥)
    (i : Spec D ⟶ X.left) [IsOpenImmersion i] {x : Over.mk χ ⟶ X}
    {a c : D ⟶ R} (ha : a ≫ φ = c ≫ φ) (ea : Spec.map a ≫ i = x.left)
    (ec : Spec.map c ≫ i = (1 : Over.mk χ ⟶ X).left) (n : ℕ) :
    ∃ d : D ⟶ R, Spec.map d ≫ i = (x^n).left ∧ d ≫ φ = c ≫ φ ∧
      ∀ z, d z - c z = n • (a z - c z) := by
  induction n with
  | zero => exact ⟨c,by rw [pow_zero,ec],rfl,fun z => by rw [zero_smul,sub_self]⟩
  | succ n ih =>
    obtain ⟨b,eb,hb,ind⟩ := ih
    obtain ⟨d,ed,hd,e⟩ := chart_product φ χ sq i hb ha eb ea ec
    refine ⟨d,by rw [pow_succ,ed],hd,?_⟩
    intro z
    rw [e,succ_nsmul,← ind]
    abel

include χ in
theorem scalar_unit [CharZero K] {n : ℕ} (hn : 0 < n) : IsUnit (n : R) := by
  obtain ⟨a,_⟩ := Spec.map_surjective χ
  have h : IsUnit (n : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
  have u : IsUnit (a.hom (n : K)) := h.map a.hom
  simpa only [map_natCast] using u

theorem no_inf_torsion [CharZero K] {n : ℕ} (hn : 0 < n)
    (sur : Function.Surjective φ) (sq : RingHom.ker φ.hom ^ 2 = ⊥)
    (x : Over.mk χ ⟶ X) (red : Spec.map φ ≫ x.left = Spec.map φ ≫ (1 : Over.mk χ ⟶ X).left)
    (kill : x^n = 1) : x = 1 := by
  let point := (η[X].left : Spec (.of K) ⟶ X.left) (IsLocalRing.closedPoint K)
  obtain ⟨j,y,hy⟩ := X.left.affineCover.exists_eq point
  let i := X.left.affineOpenCover.f j
  have oi : IsOpenImmersion i := X.left.affineOpenCover.map_prop j
  have one : Set.range (1 : Over.mk χ ⟶ X).left ⊆ Set.range i := by
    rintro _ ⟨z,rfl⟩
    refine ⟨y,?_⟩
    change i y = (η[X].left : Spec (.of K) ⟶ X.left) (χ z)
    rw [show χ z = IsLocalRing.closedPoint K from Subsingleton.elim _ _]
    exact hy
  obtain ⟨c,ec⟩ := chart_lift i _ one
  have := spec_surj φ sur sq
  have he : Spec.map φ ≫ x.left = Spec.map (c ≫ φ) ≫ i := by
    rw [red,Spec.map_comp,Category.assoc,ec]
  obtain ⟨a,ea⟩ := chart_lift i x.left (within _ _ _ _ he)
  have ha : a ≫ φ = c ≫ φ := chart_unique i (by rw [Spec.map_comp,Category.assoc,ea,he])
  obtain ⟨d,ed,_,e⟩ := chart_pow φ χ sq i ha ea ec n
  have dc := chart_unique i (ed.trans ((congrArg Over.Hom.left kill).trans ec.symm))
  have ac : a = c := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun z => ?_
    have eq := e z
    rw [dc,sub_self,nsmul_eq_mul] at eq
    exact sub_eq_zero.mp ((scalar_unit χ hn).mul_right_inj.mp (eq.symm.trans (mul_zero _).symm))
  apply Over.OverMorphism.ext
  rw [← ea,← ec,ac]

#print axioms no_inf_torsion
end Inf

namespace AV
variable {K : Type} [Field K] (A : AV K)

theorem mult_pow {Y : Over (Spec (.of K))} (x : Y ⟶ A.G.X) (n : ℕ) :
    x ≫ (raw (n • ident A)).hom.hom = x^n := by
  let ev : A.EndRing →+ Additive (Y ⟶ A.G.X) :=
    { toFun := fun f => Additive.ofMul (x ≫ (raw f).hom.hom)
      map_zero' := congrArg Additive.ofMul (MonObj.comp_one x)
      map_add' := fun f g => congrArg Additive.ofMul (MonObj.comp_mul
        x (raw f).hom.hom (raw g).hom.hom) }
  have e : ev (ident A) = Additive.ofMul x :=
    congrArg Additive.ofMul (Category.comp_id x)
  exact congrArg Additive.toMul ((map_nsmul ev n (ident A)).trans (congrArg (n • ·) e))

theorem mult_unramified [CharZero K] {n : ℕ} (hn : 0 < n) :
    FormallyUnramified (raw (n • ident A)).hom.hom.left := by
  apply FormallyUnramified.of_hom_ext
  intro R S φ sur sq g₁ g₂ red eq
  let χ := g₁ ≫ A.G.X.hom
  have e : g₂ ≫ A.G.X.hom = χ := by
    have h := congrArg (fun v : Spec R ⟶ A.G.X.left => v ≫ A.G.X.hom) eq.symm
    simpa only [Category.assoc,Over.w] using h
  let x : Over.mk χ ⟶ A.G.X := Over.homMk g₁ rfl
  let y : Over.mk χ ⟶ A.G.X := Over.homMk g₂ e
  have kill : (x/y)^n = 1 := by
    rw [div_pow,div_eq_one,← mult_pow,← mult_pow]
    exact Over.OverMorphism.ext eq
  have rd : Spec.map φ ≫ (x/y).left = Spec.map φ ≫ (1 : Over.mk χ ⟶ A.G.X).left := by
    let t : Over.mk (Spec.map φ ≫ χ) ⟶ Over.mk χ := Over.homMk (Spec.map φ) rfl
    have he : t ≫ x = t ≫ y := Over.OverMorphism.ext red
    exact congrArg Over.Hom.left (show t ≫ (x/y) = t ≫ 1 by
      rw [GrpObj.comp_div,he,div_self',MonObj.comp_one])
  exact congrArg Over.Hom.left (show x = y from
    div_eq_one.mp (Inf.no_inf_torsion φ χ hn sur sq (x/y) rd kill))

#print axioms mult_unramified

theorem quasi_unram {X Y : Scheme} (p : X ⟶ Y) [LocallyOfFiniteType p]
    [FormallyUnramified p] : LocallyQuasiFinite p := by
  constructor
  intro U hU V hV e
  have ft := p.finiteType_appLE hU hV e
  have ur := p.formallyUnramified_appLE hU hV e
  algebraize [(p.appLE U V e).hom]
  change Algebra.QuasiFinite Γ(Y, U) Γ(X, V)
  infer_instance

theorem mult_finite [CharZero K] {n : ℕ} (hn : 0 < n) :
    IsFinite (raw (n • ident A)).hom.hom.left := by
  have := mult_unramified A hn
  have : IsProper ((raw (n • ident A)).hom.hom.left ≫ A.G.X.hom) := by
    rw [Over.w]
    infer_instance
  have := IsProper.of_comp (raw (n • ident A)).hom.hom.left A.G.X.hom
  have := quasi_unram (raw (n • ident A)).hom.hom.left
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

#print axioms mult_finite
end AV

open TopologicalSpace Order
attribute [local instance] specializationOrder in
theorem finite_onto_self {X : Scheme} [IrreducibleSpace X] (a : X ⟶ X)
    [IsFinite a] (finite : topologicalKrullDim X ≠ ⊤) : Surjective a := by
  let η₀ := genericPoint X
  have strict : StrictMono a := by
    intro x y h
    have sp : y ⤳ x := h.le
    have ne : a x ≠ a y := by
      intro he
      exact h.ne ((a.isDiscrete_preimage_singleton (a y)).eq_of_specializes sp rfl he).symm
    exact lt_of_le_of_ne (show a y ⤳ a x from sp.map a.continuous) ne
  have fix : a η₀ = η₀ := by
    have le : a η₀ ≤ η₀ := genericPoint_specializes _
    by_contra h
    have bound : height (a η₀) < ⊤ := by
      have hh : (↑(height (a η₀)) : WithBot ℕ∞) < ⊤ := by
        apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr finite)
        unfold topologicalKrullDim
        rw [krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),krullDim_eq_iSup_height]
        exact le_iSup (fun x : X => (↑(height x) : WithBot ℕ∞)) (a η₀)
      exact WithBot.coe_lt_coe.mp hh
    exact (height_strictMono (lt_of_le_of_ne le h) bound).not_ge
      (height_le_height_apply_of_strictMono a strict η₀)
  constructor
  intro y
  obtain ⟨x,_,hx⟩ := a.isClosedMap.specializingMap.closure_singleton_subset η₀
    (specializes_iff_mem_closure.mp (show a η₀ ⤳ y from fix.symm ▸ genericPoint_specializes y))
  exact ⟨x,hx⟩

#print axioms finite_onto_self

theorem reduced_unram {K : Type} [Field K] {X : Scheme} (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [FormallyUnramified f] : AlgebraicGeometry.IsReduced X := by
  have aux (R : CommRingCat) (g : Spec R ⟶ Spec (.of K)) [LocallyOfFiniteType g]
      [FormallyUnramified g] : AlgebraicGeometry.IsReduced (Spec R) := by
    obtain ⟨φ,rfl⟩ := Spec.map_surjective g
    have ft : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp (inferInstance : LocallyOfFiniteType (Spec.map φ))
    have ur : φ.hom.FormallyUnramified := HasRingHomProperty.Spec_iff.mp (inferInstance : FormallyUnramified (Spec.map φ))
    algebraize [φ.hom]
    exact (affine_isReduced_iff R).mpr (Algebra.FormallyUnramified.isReduced_of_field K R)
  refine @AlgebraicGeometry.IsReduced.of_openCover X X.affineCover ?_
  intro i
  have ft : LocallyOfFiniteType (X.affineCover.f i ≫ f) := inferInstance
  have ur : FormallyUnramified (X.affineCover.f i ≫ f) :=
    MorphismProperty.comp_mem @FormallyUnramified (X.affineCover.f i) f inferInstance inferInstance
  exact @aux _ _ ft ur

theorem geom_reduced_unram {X Y : Scheme.{0}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [FormallyUnramified f] : GeometricallyReduced f := by
  constructor
  intro k _ y Z u v hp
  have : LocallyOfFiniteType v :=
    MorphismProperty.of_isPullback hp (inferInstance : LocallyOfFiniteType f)
  have : FormallyUnramified v :=
    MorphismProperty.of_isPullback hp (inferInstance : FormallyUnramified f)
  exact reduced_unram v

#print axioms geom_reduced_unram

namespace AV
open MonoidalCategory CartesianMonoidalCategory

theorem smooth_post {X Y Z : Scheme} (f : X ⟶ Y) (e : Y ⟶ Z)
    [IsIso e] [LocallyOfFinitePresentation f] (x : X) :
    x ∈ (f ≫ e).smoothLocus ↔ x ∈ f.smoothLocus := by
  rw [Scheme.Hom.mem_smoothLocus,Scheme.Hom.mem_smoothLocus,Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallySmooth.respectsIso.cancel_left_isIso (e.stalkMap (f x)) (f.stalkMap x)

variable {K : Type} [Field K] {A B : AV K}

local instance integral_source (Z : AV K) : IsIntegral Z.G.X.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton Z.G.X.hom

set_option backward.isDefEq.respectTransparency false in
theorem generic_smooth [CharZero K] (u : A.Hom B)
    [Surjective (raw u).hom.hom.left] [LocallyOfFinitePresentation (raw u).hom.hom.left] :
    genericPoint A.G.X.left ∈ (raw u).hom.hom.left.smoothLocus := by
  let f := (raw u).hom.hom.left
  let x := genericPoint A.G.X.left
  have hm : f x = genericPoint B.G.X.left := by
    obtain ⟨t,ht⟩ := f.surjective (genericPoint B.G.X.left)
    exact (Specializes.antisymm (ht ▸ (genericPoint_specializes t).map f.continuous)
      (genericPoint_specializes _)).eq
  have := LocallyOfFiniteType.stalkMap f x
  rw [Scheme.Hom.mem_smoothLocus]
  algebraize [(f.stalkMap x).hom]
  have field : IsField (B.G.X.left.presheaf.stalk (f x)) := by
    rw [hm]
    exact Field.toIsField B.G.X.left.functionField
  let ff := field.toField
  let r : K →+* B.G.X.left.presheaf.stalk (f x) :=
    ((B.G.X.left.presheaf.germ ⊤ (f x) trivial).hom.comp B.G.X.hom.appTop.hom).comp
      (Scheme.ΓSpecIso (.of K)).inv.hom
  have ct : CharZero (B.G.X.left.presheaf.stalk (f x)) :=
    ⟨fun a b eq => Nat.cast_injective (R := K) (r.injective (by rw [map_natCast,map_natCast,eq]))⟩
  exact Algebra.FormallySmooth.of_perfectField

theorem translate_commute (f : A.G.X ⟶ B.G.X) [IsMonHom f]
    (x : 𝟙_ _ ⟶ A.G.X) :
    (GrpObj.mulRight x).hom ≫ f = f ≫ (GrpObj.mulRight (x ≫ f)).hom := by
  simp only [GrpObj.mulRight_hom,Category.assoc,IsMonHom.mul_hom, lift_map_assoc,
    comp_lift_assoc,Category.id_comp,Category.comp_id,comp_toUnit_assoc]

#print axioms generic_smooth

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem smooth_over_closure [CharZero K] [IsAlgClosed K] (u : A.Hom B)
    [Surjective (raw u).hom.hom.left] [LocallyOfFinitePresentation (raw u).hom.hom.left] :
    Smooth (raw u).hom.hom.left := by
  let f := (raw u).hom.hom
  have := LocallyOfFiniteType.jacobsonSpace A.G.X.hom
  change Smooth f.left
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff,← Set.nonempty_compl]
  intro he
  obtain ⟨x,hx,hxc⟩ :=
    nonempty_inter_closedPoints he f.left.smoothLocus.2.isClosed_compl.isLocallyClosed
  have nn : (f.left.smoothLocus : Set A.G.X.left).Nonempty := ⟨genericPoint A.G.X.left,generic_smooth u⟩
  obtain ⟨y,hy : y ∈ f.left.smoothLocus,hyc⟩ :=
    nonempty_inter_closedPoints nn f.left.smoothLocus.2.isLocallyClosed
  let a : 𝟙_ _ ⟶ A.G.X :=
    Over.homMk _ ((pointEquivClosedPoint A.G.X.hom).symm ⟨x,hxc⟩).2
  let b : 𝟙_ _ ⟶ A.G.X :=
    Over.homMk _ ((pointEquivClosedPoint A.G.X.hom).symm ⟨y,hyc⟩).2
  let c := a⁻¹ * b
  let e := (GrpObj.mulRight c).hom
  let l := (GrpObj.mulRight (c ≫ f)).hom
  have ea : a ≫ e = b := by
    have eq : a ≫ e = a*c := by
      change a ≫ lift (𝟙 _) (toUnit _ ≫ c) ≫ μ = a*c
      rw [comp_lift_assoc,Category.comp_id,comp_toUnit_assoc,toUnit_unit,Category.id_comp]
      rfl
    rw [eq]
    exact mul_inv_cancel_left a b
  have ex : e.left x = y := by
    simpa [a,b,pointEquivClosedPoint] using congr(($ea).left (IsLocalRing.closedPoint K))
  have comm : e.left ≫ f.left = f.left ≫ l.left :=
    congrArg Over.Hom.left (translate_commute f c)
  apply hx
  apply (smooth_post f.left l.left x).mp
  rw! [← comm,← Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.mem_preimage,ex]
  exact hy

#print axioms smooth_over_closure
end AV

namespace AV
variable {K : Type} [Field K] {A B : AV K}

theorem base_change_square {T : Scheme} (j : T ⟶ Spec (.of K))
    (f : A.G.X ⟶ B.G.X) :
    IsPullback (pullback.fst A.G.X.hom j) ((Over.pullback j).map f).left
      f.left (pullback.fst B.G.X.hom j) := by
  have e : ((Over.pullback j).map f).left ≫ pullback.snd B.G.X.hom j =
      pullback.snd A.G.X.hom j := Over.w ((Over.pullback j).map f)
  have e' : pullback.fst A.G.X.hom j ≫ f.left =
      ((Over.pullback j).map f).left ≫ pullback.fst B.G.X.hom j := by
    symm
    exact pullback.lift_fst _ _ _
  apply IsPullback.of_bot _ e' (IsPullback.of_hasPullback B.G.X.hom j)
  rw [e,Over.w]
  exact IsPullback.of_hasPullback _ _

set_option backward.isDefEq.respectTransparency false in
def geometric_map (u : A.Hom B) : A.geometric.Hom B.geometric :=
  let j := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  let f := (Over.pullback j).map (raw u).hom.hom
  Additive.ofMul (Grp.homMk f)

set_option backward.isDefEq.respectTransparency false in
theorem smooth_hom [CharZero K] (u : A.Hom B)
    [Surjective (raw u).hom.hom.left] [IsFinite (raw u).hom.hom.left] :
    Smooth (raw u).hom.hom.left := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have hp := base_change_square (A := A) (B := B) j (raw u).hom.hom
  have : Surjective (raw (geometric_map u)).hom.hom.left :=
    MorphismProperty.of_isPullback hp (inferInstance : Surjective (raw u).hom.hom.left)
  have : IsFinite (raw (geometric_map u)).hom.hom.left :=
    MorphismProperty.of_isPullback hp (inferInstance : IsFinite (raw u).hom.hom.left)
  have : IsLocallyNoetherian B.geometric.G.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian B.geometric.G.X.hom
  have good := smooth_over_closure (geometric_map u)
  apply MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hp.flip _ good
  exact ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩

theorem mult_cover [CharZero K] (A : AV K) (n : ℕ) (hn : 0 < n) :
    Cover (n • ident A) := by
  have : IsIntegral A.G.toMon.X.left := integral_source A
  have fin := mult_finite A hn
  have sur := finite_onto_self (raw (n • ident A)).hom.hom.left (by
    rw [dim_spec,← WithBot.coe_natCast]
    exact fun eq => (ENat.natCast_lt_top A.dim).ne (WithBot.coe_injective eq))
  have sm := smooth_hom (n • ident A)
  have ur := mult_unramified A hn
  exact ⟨⟨fin,sur⟩,inferInstance,geom_reduced_unram _⟩

open UniformBombieriLang.UniformPoints.PointBounds Module
theorem tate_of_finite_quotients (input : Count) {g d : ℕ} (data : Local.Family (3*g) d)
    (quot : ∀ (K : Type) [Field K] [NumberField K] (A : AV K), HasQuotients A) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  tate_of_quotients input data (fun _ _ _ => mult_cover) quot

#print axioms smooth_hom
#print axioms mult_cover
#print axioms tate_of_finite_quotients
end AV
end Coleman
end
