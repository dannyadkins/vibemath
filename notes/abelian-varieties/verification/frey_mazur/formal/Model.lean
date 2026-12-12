import frey_mazur.formal.Fixed
import frey_mazur.formal.Transport
import frey_mazur.formal.Level

set_option autoImplicit false
noncomputable section
namespace Coleman.Model
open Module AV AV.Change Coleman.Blocks Coleman.Metric Coleman.Period Coleman.Reduction Coleman.Coordinates
open Coleman.Transport
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
variable {K : Type} [Field K] [CharZero K] {A : AV K} {p m r : ℕ}

/-- Use the actual geometric endomorphism ring and its conjugation on points. -/
structure Extension (A : AV K) where
  inclusion : A.EndRing →+* A.geometric.EndRing
  gal : Gal K →* RingAut A.geometric.EndRing
  inj : Function.Injective inclusion
  acts : ∀ u, geoRep A (inclusion u) = ground A u
  equiv : ∀ g u x, geoRep A (gal g u) (action A g x) = action A g (geoRep A u x)
  fixed : ∀ u, (∀ g, gal g u = u) ↔ ∃ v, inclusion v = u

def extension (A : AV K) : Extension A := Classical.choice (by
  obtain ⟨i,α,inj,a,e,h⟩ := fixed_ring A
  exact ⟨⟨i,α,inj,a,e,h⟩⟩)

abbrev d (A : AV K) := 2*A.dim

/-- Integral homology coordinates and the compatible geometric torsion points. -/
structure Betti (A : AV K) where
  t : A.geometric.EndRing →+* Rect (d A) (d A)
  faithful : Function.Injective t
  tor : Transport.Torsion t (geoRep A)

namespace Betti
variable (C : Betti A)

def matrix : Realization A := C.t.comp (extension A).inclusion

theorem faithful_matrix : Function.Injective C.matrix := C.faithful.comp (extension A).inj

def compare (hp : 0 < p) : Comparison A p C.matrix := by
  let f : Space (d A) p →+ A.torsion p :=
    (C.tor.atLevel p).codRestrict _ (fun v => (C.tor.image p hp _).mpr ⟨v,rfl⟩)
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ e => C.tor.inj p hp (congrArg Subtype.val e),?_⟩
    intro x
    obtain ⟨v,hv⟩ := (C.tor.image p hp x.val).mp x.property
    exact ⟨v,Subtype.ext hv⟩
  refine ⟨AddEquiv.ofBijective f hf,?_⟩
  intro u z
  apply Subtype.ext
  have h := C.tor.comp p hp ((extension A).inclusion u) z
  rw [(extension A).acts] at h
  exact h

include C in
theorem degreeT [NeZero m] : Nat.card (A.torsion m) = m ^ d A := by
  have e := C.compare (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [← Nat.card_congr e.point.toEquiv,Nat.card_eq_fintype_card]
  simp only [Space,Fintype.card_fun,Fintype.card_fin,ZMod.card]

end Betti

abbrev Mod (A : AV K) (p : ℕ) := Space (d A) p
abbrev Tuples (A : AV K) (p : ℕ) := Axis → Mod A p

def image (C : Betti A) (U : Set (Tuples A p)) : Set (Axis → A.Points) :=
  (fun x => C.tor.atLevel p ∘ x) '' U

omit [CharZero K] in
theorem ann (C : Betti A) (hp : 0 < p) (U : Set (Tuples A p)) :
    ∀ x ∈ image C U, p • x = 0 := by
  rintro _ ⟨z,_,rfl⟩
  exact funext fun a => (C.tor.image p hp _).mpr ⟨z a,rfl⟩

def standard [Fact p.Prime] (i : ZMod p)
    (H : Submodule (ZMod p) (Quad (Mod A p))) : Set (Tuples A p) :=
  {x | Split.mix i x ∈ H}

omit [CharZero K] in
theorem lattice_eq [Fact p.Prime] (C : Betti A) (P : Coord (d A)) (i : ZMod p)
    (H : Submodule (ZMod p) (Quad (Mod A p))) :
    over C.tor p P (image C (standard i H)) = {x ∈ ambient P | red P i x ∈ H} := by
  ext x
  have hp : 0 < p := (Fact.out : p.Prime).pos
  constructor
  · rintro ⟨z,rfl,v,hv,h⟩
    have e : v = reduce p ∘ z := funext fun a => C.tor.inj p hp (congrFun h a)
    refine ⟨⟨z,rfl⟩,?_⟩
    rw [mixed,← e]
    exact hv
  · rintro ⟨⟨z,rfl⟩,h⟩
    rw [mixed] at h
    exact ⟨z,rfl,reduce p ∘ z,h,rfl⟩

def Stable (C : Betti A) (U : Set (Tuples A p)) : Prop :=
  ∀ g : Gal K, ∀ x : Axis → A.Points, action A g ∘ x ∈ image C U ↔ x ∈ image C U

theorem stable [Fact p.Prime] (C : Betti A) (hp : 0 < p)
    (b : LinearMap.BilinForm (ZMod p) (Mod A p)) (i : ZMod p)
    {H : Submodule (ZMod p) (Quad (Mod A p))}
    (h : Local.Eligible b (Set.range (galois (C.compare hp))) H) :
    Stable C (standard i H) := by
  have maps (g : Gal K) (x : Axis → A.Points) (hx : x ∈ image C (standard i H)) :
      action A g ∘ x ∈ image C (standard i H) := by
    obtain ⟨z,hz,rfl⟩ := hx
    let s := galois (C.compare hp) g
    refine ⟨s ∘ z,?_,?_⟩
    · change Split.mix i (s ∘ z) ∈ H
      rw [Split.natural]
      exact h.1 s ⟨g,rfl⟩ _ hz
    · funext a
      exact congrArg Subtype.val (cgal (C.compare hp) g (z a))
  intro g x
  refine ⟨fun h => ?_,maps g x⟩
  have e : action A g⁻¹ ∘ (action A g ∘ x) = x := by
    funext a
    simp only [Function.comp_apply,← act_mul,inv_mul_cancel,act_one]
  exact e ▸ maps g⁻¹ _ h

#print axioms lattice_eq
#print axioms stable

/-- Analytic coordinates for a principal object. Geometric adjunction
is required to commute with conjugation. -/
structure Polar (A : AV K) extends Betti A where
  P : Coord (d A)
  dag : A.EndRing →+ A.EndRing
  adj : ∀ u, realAction P toBetti.matrix (dag u) = (realAction P toBetti.matrix u)ᵀ
  invariant : ∀ g : Gal K, ∀ u v : A.geometric.EndRing,
    realAction P t v = (realAction P t u)ᵀ →
    realAction P t ((extension A).gal g v) = (realAction P t ((extension A).gal g u))ᵀ

namespace Polar
variable (D : Polar A)

def w := realAction D.P D.toBetti.matrix

theorem orth : Orth (traceOf D.toBetti.matrix) D.dag D.w :=
  ⟨real_inj D.P D.toBetti.faithful_matrix,D.adj,real_trace _ _⟩

def Collision (p m : ℕ) (U J : Set (Tuples A p)) : Prop :=
  ∃ Z Y : Four A.geometric.EndRing,
    Transport.Arrow (geoRep A) (realAction D.P D.t) p m Z Y
      (image D.toBetti U) (image D.toBetti J)

end Polar

/-- The subgroup condition on the original product, before the split change
of variables. Equality with the perpendicular also implies additivity. -/
def ProductEligible [Fact p.Prime] (C : Betti A)
    (b : LinearMap.BilinForm (ZMod p) (Mod A p)) (U : Set (Tuples A p)) : Prop :=
  Stable C U ∧ ∀ z, z ∈ U ↔ ∀ v ∈ U,
    b (z 0) (v 0) + b (z 1) (v 1) + b (z 2) (v 2) + b (z 3) (v 3) = 0

theorem product_eligible [Fact p.Prime] (C : Betti A) (hp : 0 < p)
    (b : LinearMap.BilinForm (ZMod p) (Mod A p)) (i : ZMod p)
    (hi : i^2 = -1) (ht : (2 : ZMod p) ≠ 0)
    {H : Submodule (ZMod p) (Quad (Mod A p))}
    (h : Local.Eligible b (Set.range (galois (C.compare hp))) H) :
    ProductEligible C b (standard i H) := by
  refine ⟨stable C hp b i h,fun z => ?_⟩
  change Split.mix i z ∈ H ↔ _
  rw [h.2]
  constructor
  · intro a v hv
    rw [← Split.form i hi ht]
    exact a (Split.mix i v) hv
  · intro a v hv
    obtain ⟨w,rfl⟩ := Split.onto i hi ht v
    rw [Split.form i hi ht]
    exact a w hv

#print axioms product_eligible

/-- Conjugation and the torsion comparison give the entire orbit of marked
transports, starting with just one pair of integral matrices. -/
theorem lift_orbit {R S V G : Type} [Ring R] [Ring S] [AddCommGroup V] [Group G]
    {n : ℕ} {t : S →+* Rect n n} {ρ : S →+* AddMonoid.End V}
    (inj : Function.Injective t) (c : Transport.Torsion t ρ)
    (i : R →+* S) (α : G →* RingAut S) (a : G → V →+ V)
    (equiv : ∀ g u x, ρ (α g u) (a g x) = a g (ρ u x))
    (fix : ∀ u, (∀ g, α g u = u) → ∃ v, i v = u)
    (bij : ∀ g, Function.Bijective (a g)) (P : Coord n)
    (ros : ∀ g u v, realAction P t v = (realAction P t u)ᵀ →
      realAction P t (α g v) = (realAction P t (α g u))ᵀ)
    (hp : 0 < p) (hm : 0 < m) (b : Basis (Fin r) ℤ R)
    (H J : Set (Axis → V)) (hh : ∀ x ∈ H, p • x = 0) (hj : ∀ x ∈ J, p • x = 0)
    (s : ∀ g, ∀ x : Axis → V, a g ∘ x ∈ H ↔ x ∈ H)
    (s' : ∀ g, ∀ x : Axis → V, a g ∘ x ∈ J ↔ x ∈ J)
    (Z Y : Four S) (arrow : Transport.Arrow ρ (realAction P t) p m Z Y H J) :
    Local.Orbit (rat b) (block b (realAction P (t.comp i))) (B n) (Period.base P p) p m
      (over c p P H) (over c p P J) := by
  let geom := fun z : Tag → S => assemble (realAction P t ∘ z)
  have gi : Function.Injective geom := by
    intro z z' e
    funext k
    exact real_inj P inj (congrFun (Blocks.injective e) k)
  have ground_eq (z : Tag → R) :
      geom (i ∘ z) = ∑ k, block b (realAction P (t.comp i)) k (rat b (z k)) := by
    rw [← decompose]
    rfl
  refine Local.Orbit.make S G inferInstance inferInstance i α fix geom gi ground_eq
    (fun k => Z (dst k) (src k)) ?_
  intro g
  have h := conjugate_arrow (α g) (a g) (equiv g) (bij g).2 (s g) (s' g)
    (bij g).1 (ros g) arrow
  obtain ⟨u,um,ue⟩ := of_arrow c hp hm P hh hj h
  refine ⟨u,um,?_⟩
  rw [ue]
  rfl

theorem orbit [Fact p.Prime] (D : Polar A) (hp : 0 < p) (hm : 0 < m)
    (i : ZMod p) (b : Basis (Fin r) ℤ A.EndRing)
    (H J : Submodule (ZMod p) (Quad (Mod A p)))
    (hH : Stable D.toBetti (standard i H)) (hJ : Stable D.toBetti (standard i J))
    (h : D.Collision p m (standard i H) (standard i J)) :
    Local.Orbit (rat b) (block b D.w) (B (d A)) (Period.base D.P p) p m
      {x ∈ ambient D.P | red D.P i x ∈ H} {x ∈ ambient D.P | red D.P i x ∈ J} := by
  rw [← lattice_eq D.toBetti D.P i H,← lattice_eq D.toBetti D.P i J]
  obtain ⟨Z,Y,arrow⟩ := h
  have bij (g : Gal K) : Function.Bijective (action A g) := by
    refine ⟨?_,act_onto g⟩
    intro x y e
    have h := congrArg (action A g⁻¹) e
    simpa only [← act_mul,inv_mul_cancel,act_one] using h
  exact lift_orbit D.faithful D.tor (extension A).inclusion (extension A).gal (action A)
    (extension A).equiv (fun u => ((extension A).fixed u).mp) bij D.P D.invariant hp hm b
    _ _ (ann D.toBetti hp _) (ann D.toBetti hp _) hH hJ Z Y arrow

#print axioms orbit

open UniformBombieriLang UniformBombieriLang.UniformBounds.GeneralPosition
open UniformBombieriLang.UniformPoints.PointBounds

variable {N σ : ℕ}

/-- Mark a polarized quotient at the fixed level m. The source coordinates
are the original four copies, with the orthogonal direct sum pairing. -/
inductive Marking (D : Polar A) (m p : ℕ) [Fact p.Prime]
    (C : Coleman.Level.Chart (AlgebraicClosure K) N σ) : Prop where
  | mk (b : LinearMap.BilinForm (ZMod p) (Mod A p))
    (alt : ∀ x y, b x y = -b y x)
    (nd : ∀ x, (∀ y, b x y = 0) → x = 0)
    (adj : ∀ u x y, b (Reduction.act p D.toBetti.matrix u x) y =
      b x (Reduction.act p D.toBetti.matrix (D.dag u) y))
    (point : Set (Tuples A p) → Fin N → AlgebraicClosure K)
    (mem : ∀ U, ProductEligible D.toBetti b U → point U ∈ C.X)
    (fixed : ∀ U, ProductEligible D.toBetti b U → ∀ g : Gal K,
      (∀ y : A.torsion m, AV.act g y = y) → ∀ j, g (point U j) = point U j)
    (separate : ∀ U J, ProductEligible D.toBetti b U → ProductEligible D.toBetti b J →
      point U = point J → D.Collision p m U J) :
    Marking D m p C

def larger {Ω : Type} [Field Ω] (C : Coleman.Level.Chart Ω N σ)
    {s : ℕ} (h : σ ≤ s) : Coleman.Level.Chart Ω N s where
  size := C.size.trans h
  X := C.X
  equations := by
    obtain ⟨T,ht,e⟩ := C.equations
    exact ⟨T,fun f hf => (ht f hf).trans h,e⟩
  general := C.general


set_option maxHeartbeats 1000000 in
theorem realized [NumberField K] [Fact p.Prime]
    (D : Polar A) (b : Basis (Fin r) ℤ A.EndRing)
    {deg s coeff U : ℕ} (hd : finrank ℚ K ≤ deg)
    (C : Coleman.Level.Chart (AlgebraicClosure K) N σ) (hs : σ ≤ s)
    (hdeg : deg * (m ^ d A).factorial ≤ s)
    (hc : 4*d A ≤ coeff) (hm : 2 < m) (hU : m ≤ U) {Bnd : ℕ → ℕ}
    (cap : Coleman.Level.Capped Bnd C.X) (hu : Bnd s ≤ U)
    (hp : 0 < p) (i : ZMod p) (hi : i^2 = -1) (ht : (2 : ZMod p) ≠ 0)
    (M : Marking D m p C) :
    Local.Realized (rat b) (norm2 (traceOf D.toBetti.matrix) D.dag)
      (traceOf D.toBetti.matrix) D.dag coeff U p := by
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have : Finite (A.torsion m) := Finite.of_injective
    (D.toBetti.compare hm').point.symm (D.toBetti.compare hm').point.symm.injective
  have degbound : deg * (Nat.card (A.torsion m)).factorial ≤ s := by
    rw [D.toBetti.degreeT]
    exact hdeg
  obtain ⟨E₀,hE₀,he⟩ := Coleman.Level.bounded A m hd degbound
  let J := larger C hs
  let data : AffineData (AlgebraicClosure K) N s :=
    ⟨J.size, ∅, algebraicIndependent_empty_type, E₀, hE₀, J.X, J.equations, J.general⟩
  have hdata (x) (hx : x ∈ C.X)
      (hg : ∀ g : Gal K, (∀ y : A.torsion m, AV.act g y = y) → ∀ j, g (x j) = x j) :
      x ∈ UniformBombieriLang.UniformBounds.GeneralPosition.points (data.field : Set _) data.X :=
    ⟨hx,fun j => he (x j) (fun g h => hg g h j)⟩
  have capU : (UniformBombieriLang.UniformBounds.GeneralPosition.points
      (data.field : Set (AlgebraicClosure K)) data.X).encard ≤ U :=
    (cap s E₀ hE₀).trans (by exact_mod_cast hu)
  obtain ⟨weil,alt,nd,hdag,point,mem,fixed,sep⟩ := M
  obtain ⟨adj,pair,closed,starTrace⟩ :=
    Reduction.adjoint (t := D.toBetti.matrix) D.orth weil hdag
  let c := D.toBetti.compare hp
  let elig := fun {H} h => product_eligible D.toBetti hp weil i hi ht (H := H) h
  refine Local.Realized.build (AlgebraicClosure K) inferInstance inferInstance inferInstance
    N s data (Mod A p) (Fin (d A)) (W (d A)) inferInstance inferInstance inferInstance inferInstance
    (E p D.toBetti.matrix) inferInstance (trp (d A) p) (Reduction.act p D.toBetti.matrix)
    (phi (d A) p) adj (ambient D.P) (Period.base D.P p) (red D.P i) (B (d A)) m
    weil (Set.range (galois c)) (fun H => point (standard i H))
    alt nd pair (central c) closed (block b D.w) (scale b D.w) capU
    (kill c hp) (Reduction.mem p _) (compat p _) starTrace
    (fun _ e => funext e) Blocks.positive (spans D.P hp) (Period.finite D.P)
    hm hU (scaled D.P p) (metric b D.w D.orth hc) (Coordinates.surj D.P i hi ht)
    (Coordinates.zero D.P i) (axes D.P i b (intertwines _ _)) ?_ ?_
  · intro H hH
    exact hdata _ (mem _ (elig hH)) (fixed _ (elig hH))
  · intro H J hH hJ e
    exact orbit D hp hm' i b H J (elig hH).1 (elig hJ).1
      (sep _ _ (elig hH) (elig hJ) e)

#print axioms realized

/-- Qualitative moduli and period input at one dimension bound. The same
finite presentation works at every auxiliary prime. The fixed marking
level and the presentation are independent of the degree bound. -/
def System (g : ℕ) : Prop :=
  ∃ (m N σ : ℕ) (Bnd : ℕ → ℕ), 2 < m ∧ ∀ (K : Type) [Field K] [NumberField K],
    ∃ C : Coleman.Level.Chart (AlgebraicClosure K) N σ, Coleman.Level.Capped Bnd C.X ∧ ∀ A : AV K, A.dim ≤ g →
      ∃ (Z : AV K) (l : Z.Hom A) (j : A.Hom Z) (D : Polar Z),
        comp l j = ident A ∧ Z.dim ≤ 8*g ∧
        ∀ p : ℕ, ∀ [Fact p.Prime], m < p → Marking D m p C

set_option maxHeartbeats 600000 in
theorem family_aux {g deg : ℕ} (h : System g)
    (root : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ 1 [MOD 4] → 2 < p →
      (∃ i : ZMod p, i^2 = -1) ∧ (2 : ZMod p) ≠ 0) : Local.Family g deg := by
  obtain ⟨m,N,σ,Bnd,hm,datas⟩ := h
  let a := 2*(8*g)
  let s := max σ (deg * (m^a).factorial)
  let U := max m (Bnd s)
  refine ⟨a^2,a,4*a,U,?_⟩
  intro F _ _ degree A ha
  obtain ⟨C,cap,all⟩ := datas F
  obtain ⟨Z,l,j,D,id,hZ,level⟩ := all A ha
  obtain ⟨r,hr,⟨b⟩⟩ := rank_basis D.toBetti.matrix D.toBetti.faithful_matrix
  have dim : d Z ≤ a := Nat.mul_le_mul_left _ hZ
  refine ⟨Z,D.toBetti.matrix,l,j,id,of_basis b D.w D.orth
    (hr.trans (Nat.pow_le_pow_left dim 2)) dim ?_⟩
  intro _ p _ hp split
  have le : m ≤ U := le_max_left _ _
  have hp' : m < p := by omega
  obtain ⟨⟨i,hi⟩,ht⟩ := root p split (hm.trans hp')
  have bound : deg * (m^d Z).factorial ≤ s :=
    (Nat.mul_le_mul_left deg (Nat.factorial_le (Nat.pow_le_pow_right (by omega : 0 < m) dim))).trans
      (le_max_right _ _)
  exact realized D b degree C (le_max_left _ _) bound (Nat.mul_le_mul_left 4 dim) hm
    le cap (le_max_right _ _) (by omega) i hi ht (level p hp')

#print axioms family_aux
end Coleman.Model
end
