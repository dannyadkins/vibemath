import frey_mazur.formal.Values

set_option autoImplicit false
noncomputable section
namespace Coleman.Radical
open AV AV.Power Isotropic Values
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {A : AV K} {n m : ℕ}

/-- A system of skew pairings on geometric torsion with uniformly bounded
radical exponent. Values off the indicated torsion groups are immaterial. -/
structure Form (A : AV K) where
  e : ℕ → A.Points → A.Points → W
  skew : ∀ n, 0 < n → ∀ x y, n • x = 0 → n • y = 0 → e n x y = -e n y x
  add : ∀ n, 0 < n → ∀ x y z, n • x = 0 → n • y = 0 → n • z = 0 →
    e n x (y+z) = e n x y + e n x z
  change : ∀ n m, 0 < n → 0 < m → ∀ x y, (m*n) • x = 0 → n • y = 0 →
    e (m*n) x y = e n (m • x) y
  k : ℕ
  pos : 0 < k
  bounded : ∀ n, 0 < n → ∀ y, n • y = 0 → (∀ x, n • x = 0 → e n x y = 0) → k • y = 0
  gal : ∀ n, 0 < n → ∀ σ : Gal K, ∃ c : W → W,
    ∀ x y, n • x = 0 → n • y = 0 → e n (action A σ x) (action A σ y) = c (e n x y)

namespace Form
variable (a : Form A)

theorem zero (hn : 0 < n) {x : A.Points} (hx : n • x = 0) : a.e n x 0 = 0 := by
  have h := a.add n hn x 0 0 hx (smul_zero _) (smul_zero _)
  rw [zero_add] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem add_left (hn : 0 < n) {x y z : A.Points}
    (hx : n • x = 0) (hy : n • y = 0) (hz : n • z = 0) :
    a.e n (x+y) z = a.e n x z + a.e n y z := by
  rw [a.skew n hn _ _ (by rw [smul_add,hx,hy,add_zero]) hz,a.add n hn _ _ _ hz hx hy,
    a.skew n hn x z hx hz,a.skew n hn y z hy hz,neg_add]

theorem sub (hn : 0 < n) {x y z : A.Points}
    (hx : n • x = 0) (hy : n • y = 0) (hz : n • z = 0) :
    a.e n x (y-z) = a.e n x y - a.e n x z := by
  apply eq_sub_of_add_eq
  rw [← a.add n hn _ _ _ hx (by rw [smul_sub,hy,hz,sub_self]) hz,sub_add_cancel]

theorem sub_left (hn : 0 < n) {x y z : A.Points}
    (hx : n • x = 0) (hy : n • y = 0) (hz : n • z = 0) :
    a.e n (x-y) z = a.e n x z - a.e n y z := by
  apply eq_sub_of_add_eq
  rw [← a.add_left hn (by rw [smul_sub,hx,hy,sub_self]) hy hz,sub_add_cancel]

theorem scale (hn : 0 < n) {x y : A.Points} (hx : n • x = 0) (hy : n • y = 0) (s : ℕ) :
    a.e n x (s • y) = s • a.e n x y := by
  induction s with
  | zero => rw [zero_smul,zero_smul,a.zero hn hx]
  | succ s ih =>
    rw [succ_nsmul,succ_nsmul,a.add n hn _ _ _ hx (by rw [smul_comm n s,hy,smul_zero]) hy,ih]

def H : AddSubgroup A.Points where
  carrier := {y | a.k • y = 0 ∧ ∀ x, a.k • x = 0 → a.e a.k x y = 0}
  zero_mem' := ⟨smul_zero _,fun _ hx => a.zero a.pos hx⟩
  add_mem' {x y} hx hy := ⟨by rw [smul_add,hx.1,hy.1,add_zero], fun z hz => by
    rw [a.add _ a.pos _ _ _ hz hx.1 hy.1,hx.2 z hz,hy.2 z hz,add_zero]⟩
  neg_mem' {x} hx := ⟨by rw [smul_neg,hx.1,neg_zero],fun z hz => by
    rw [← zero_sub x,a.sub a.pos hz (smul_zero _) hx.1,a.zero a.pos hz,hx.2 _ hz,sub_self]⟩

variable [CharZero K]

theorem criterion (hn : 0 < n) {y : A.Points} (hy : n • y = 0) :
    y ∈ a.H ↔ ∀ x, n • x = 0 → a.e n x y = 0 := by
  have align (t : A.Points) (ht : (a.k*n) • t = 0) (ky : a.k • y = 0) :
      a.e n (a.k • t) y = a.e a.k (n • t) y := by
    rw [← a.change n _ hn a.pos t y ht hy,mul_comm a.k n]
    exact a.change _ _ a.pos hn _ _ (by rw [mul_comm];exact ht) ky
  constructor
  · intro h x hx
    obtain ⟨t,rfl⟩ := divide A a.pos x
    have ht : (a.k*n) • t = 0 := by rw [mul_comm,mul_smul,hx]
    rw [align t ht h.1]
    exact h.2 _ (by rw [← mul_smul,ht])
  intro h
  have ky := a.bounded n hn y hy h
  refine ⟨ky,fun x hx => ?_⟩
  obtain ⟨t,rfl⟩ := divide A hn x
  have ht : (a.k*n) • t = 0 := by rw [mul_smul,hx]
  rw [← align t ht ky]
  exact h _ (by rw [← mul_smul,mul_comm,ht])

theorem finite : Set.Finite (a.H : Set A.Points) := by
  refine (mult_cover A _ a.pos).1.isIsogeny.2.subset ?_
  intro x hx
  change pts (a.k • ident A) x = 0
  rw [pts_nsmul,pts_ident]
  exact hx.1

theorem stable : AV.Stable a.H := by
  intro σ y hy
  have ky : a.k • y = 0 := hy.1
  have k : a.k • action A σ y = 0 := by rw [← map_nsmul,ky,map_zero]
  apply (a.criterion a.pos k).mpr
  intro x hx
  obtain ⟨z,hz⟩ := (Level.perm A a.k σ).surjective ⟨x,hx⟩
  have eq : action A σ z.val = x := congrArg Subtype.val hz
  obtain ⟨c,hc⟩ := a.gal a.k a.pos σ
  have e := hc z.val 0 z.property (smul_zero _)
  rw [map_zero,a.zero a.pos z.property,a.zero a.pos (by
    rw [← map_nsmul,show a.k • z.val = 0 from z.property,map_zero])] at e
  rw [← eq,hc _ _ z.property ky,hy.2 z.val z.property,← e]

#print axioms criterion
#print axioms stable
#print axioms finite

structure Quotient (a : Form A) where
  obj : AV K
  q : A.Hom obj
  cover : Cover q
  ker : ∀ y, pts q y = 0 ↔ y ∈ a.H

def quotient : Quotient a := Classical.choice (by
  let _ := a.finite.fintype
  obtain ⟨T⟩ := Aff.space_of_stable a.H a.stable
  obtain ⟨B,q,hq,_,e⟩ := Aff.quotient_of_space T
  exact ⟨⟨B,q,hq,fun y => by
    simpa only [map_zero,sub_zero,eq_comm (a := (0 : B.Points))] using e 0 y⟩⟩)

#print axioms quotient
end Form
end Coleman.Radical
end
