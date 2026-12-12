import frey_mazur.formal.Infinitesimal
import frey_mazur.formal.Metric
import Mathlib.Algebra.Module.ZMod

set_option autoImplicit false
noncomputable section
namespace Coleman.Reduction
open AV Matrix Module
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {n p : ℕ} {K R : Type} [Field K] [Ring R] {A : AV K}

abbrev Space (n p : ℕ) := Fin n → ZMod p
abbrev Operators (n p : ℕ) := Module.End (ZMod p) (Space n p)

def act (p : ℕ) (t : R →+* Rect n n) : R →+* Operators n p :=
  Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp
    ((Int.castRingHom (ZMod p)).mapMatrix.comp t)

def reduce (p : ℕ) : (Fin n → ℤ) →+ Space n p where
  toFun x i := x i
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem onto (p : ℕ) : Function.Surjective (reduce (n := n) p) := by
  intro v
  choose f hf using fun i => ZMod.intCast_surjective (v i)
  exact ⟨f,funext hf⟩

def lattice (t : R →+* Rect n n) : R →+* Module.End ℤ (Fin n → ℤ) :=
  Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp t

theorem act_reduce (p : ℕ) (t : R →+* Rect n n) (u : R) (v : Fin n → ℤ) :
    reduce p (lattice t u v) = act p t u (reduce p v) := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom (ZMod p)) (t u) v i

def trp (n p : ℕ) : Operators n p →ₗ[ZMod p] ZMod p :=
  (Matrix.traceLinearMap (Fin n) (ZMod p) (ZMod p)).comp LinearMap.toMatrix'.toLinearMap

theorem compat (p : ℕ) (t : R →+* Rect n n) (u : R) :
    trp n p (act p t u) = (tr n (t u) : ZMod p) := by
  change trace (LinearMap.toMatrix'
    (Matrix.toLin' ((Int.castRingHom (ZMod p)).mapMatrix (t u)))) = _
  rw [LinearMap.toMatrix'_toLin']
  change (∑ i, ((t u i i : ℤ) : ZMod p)) = ((∑ i, t u i i : ℤ) : ZMod p)
  rw [Int.cast_sum]

def E (p : ℕ) (t : R →+* Rect n n) : Submodule (ZMod p) (Operators n p) :=
  AddSubgroup.toZModSubmodule p (act p t).range.toAddSubgroup

theorem mem (p : ℕ) (t : R →+* Rect n n) (u : R) : act p t u ∈ E p t :=
  ⟨u,rfl⟩

#print axioms act_reduce
#print axioms compat

/-- Integral coordinates modulo p identify the torsion group. -/
structure Comparison (A : AV K) (p : ℕ) (t : A.EndRing →+* Rect n n) where
  point : Space n p ≃+ A.torsion p
  intertwine : ∀ u x, point (act p t u x) = AV.restrict p u (point x)

variable {t : A.EndRing →+* Rect n n}

def galois (c : Comparison A p t) (s : Gal K) : Operators n p :=
  AddMonoidHom.toZModLinearMap p
    { toFun := fun x => c.point.symm (AV.act s (c.point x))
      map_zero' := by
        rw [map_zero,show AV.act (A := A) (n := p) s 0 = 0 from
          Subtype.ext (map_zero (action A s)),map_zero]
      map_add' x y := by
        rw [map_add,show ∀ a b : A.torsion p, AV.act s (a+b) = AV.act s a + AV.act s b from
          fun a b => Subtype.ext (map_add (action A s) a.val b.val),map_add] }

theorem cgal (c : Comparison A p t) (s : Gal K) (x : Space n p) :
    c.point (galois c s x) = AV.act s (c.point x) := c.point.apply_symm_apply _

theorem central (c : Comparison A p t) (f : Operators n p) (hf : f ∈ E p t)
    (s : Operators n p) (hs : s ∈ Set.range (galois c)) (x : Space n p) :
    s (f x) = f (s x) := by
  obtain ⟨u,rfl⟩ := hf
  obtain ⟨σ,rfl⟩ := hs
  apply c.point.injective
  rw [cgal,c.intertwine,c.intertwine,cgal,restrict_equivariant]

theorem kill [CharZero K] (c : Comparison A p t) (hp : 0 < p)
    (x : A.EndRing) (hx : act p t x = 0) : ∃ y : A.EndRing, x = p • y := by
  apply factors_of_cover (B := A) (mult_cover A) p hp x
  intro a
  obtain ⟨v,rfl⟩ := c.point.surjective a
  have h := c.intertwine x v
  rw [hx,LinearMap.zero_apply,map_zero] at h
  exact congrArg Subtype.val h.symm

#print axioms central
#print axioms kill

def traceT (t : R →+* Rect n n) : R →+ ℤ := (tr n).comp t.toAddMonoidHom

theorem trace_adj {t : R →+* Rect n n} {dag : R →+ R} {w : R →+* Metric.Sq n}
    (H : Metric.Orth (traceT t) dag w) (x y : R) :
    tr n (t (dag x * y)) = tr n (t (x * dag y)) := by
  change traceT t (dag x * y) = traceT t (x * dag y)
  apply Int.cast_injective (α := ℝ)
  rw [← H.compare,← H.compare,map_mul,map_mul,H.adjoint,H.adjoint,
    ← trace_transpose ((w x)ᵀ * w y),transpose_mul,transpose_transpose,trace_mul_comm]

theorem adjoint {t : R →+* Rect n n} {dag : R →+ R} {w : R →+* Metric.Sq n}
    (H : Metric.Orth (traceT t) dag w)
    (weil : LinearMap.BilinForm (ZMod p) (Space n p))
    (adj : ∀ u x y, weil (act p t u x) y = weil x (act p t (dag u) y)) :
    ∃ g : Operators n p → Operators n p,
      (∀ f ∈ E p t, ∀ x y, weil (f x) y = weil x (g f y)) ∧
      (∀ f ∈ E p t, g f ∈ E p t) ∧
      (∀ f ∈ E p t, ∀ x, trp n p (g f * act p t x) = trp n p (f * act p t (dag x))) := by
  classical
  have lift (f : Operators n p) : ∃ x, f ∈ E p t → act p t x = f := by
    by_cases hf : f ∈ E p t
    · obtain ⟨x,hx⟩ := hf
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => False.elim (hf h)⟩
  choose l hl using lift
  refine ⟨fun f => act p t (dag (l f)),?_,fun _ _ => mem _ _ _,?_⟩
  · intro f hf x y
    exact (congrArg (fun v : Operators n p => weil (v x) y) (hl f hf).symm).trans
      (adj (l f) x y)
  · intro f hf x
    calc
      _ = trp n p (act p t (l f) * act p t (dag x)) := by
        rw [← map_mul,← map_mul,compat,compat,trace_adj H]
      _ = _ := by rw [hl f hf]

#print axioms adjoint
end Coleman.Reduction
end
