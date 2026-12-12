import frey_mazur.formal.Peak
import frey_mazur.formal.Periodic
import frey_mazur.formal.Continuation
import frey_mazur.formal.Denominator

set_option autoImplicit false
noncomputable section
namespace Coleman.Meromorphic
open AlgebraicGeometry CategoryTheory AV.ExtensionPoints Filter Topology Set Reading Periodic
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Strong.space Points.top
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K} (Q : GraphMap.Map A B)
    {R S : CommRingCat.{0}} (u : Spec S ⟶ B.geometric.G.X.left) [IsOpenImmersion u]
    (w : Fin (A.dim+1) → S) {z : Holomorphic.V A}

theorem meet (hz : Reading.image Q z ∈ range u)
    (v : Spec R ⟶ B.geometric.G.X.left) [IsOpenImmersion v] (x : Holomorphic.V A)
    (hx : Reading.image Q x ∈ range v) :
    ∃ h : R, ∃ t, Reading.image Q t ∈ v '' (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) ∧
      v '' (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) ⊆ range u := by
  obtain ⟨t,ht,ht'⟩ := ((Continuation.frequent Q (IsOpenImmersion.isOpen_range u) hz x).and_eventually
    ((cont Q).continuousAt.eventually ((IsOpenImmersion.isOpen_range v).mem_nhds hx))).exists
  obtain ⟨h,hh,sub⟩ := refineOpen v (IsOpenImmersion.isOpen_range u) ht' ht
  exact ⟨h,t,hh,sub⟩

theorem localData (hz : Reading.image Q z ∈ range u)
    (f : Values A ℂ → Values B ℂ) (cf : Continuous f)
    (e : ∀ x, f (Universal.cover A x) = Q.parametrization x) (y : Values A ℂ) :
    ∃ F : Fractions.Local (g := A.dim) (Universal.cover A) (domainOf f u)
      (fun j => retrieve f u (w j)), y ∈ F.W := by
  obtain ⟨x,rfl⟩ := Universal.onto A y
  obtain ⟨R,v,hv,hx,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show Reading.image Q x ∈ (⊤ : B.geometric.G.X.left.Opens) from trivial)
  obtain ⟨h,t,ht,sub⟩ := meet Q u hz v x hx
  obtain ⟨n,a,eq⟩ := Denominator.transition v u h sub w
  let b := h ^ (n+1)
  let O := v '' (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R))
  have op : IsOpen O := v.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen h).isOpen
  have char (s : Holomorphic.V A) : Reading.image Q s ∈ O ↔
      Reading.image Q s ∈ range v ∧ coord Q v b s ≠ 0 := by
    rw [← hit, show b = h ^ (n+1) from rfl,PrimeSpectrum.basicOpen_pow _ _ (by omega)]
  refine ⟨⟨domainOf f v,opened f cf v,fun j => retrieve f v (a j),retrieve f v b,
    fun j => smooth Q f e v (a j),smooth Q f e v b,?_,?_⟩,?_⟩
  · intro r _
    apply (Continuation.frequent Q op ht r).mono
    intro s hs
    change (retrieve f v b ∘ Universal.cover A) s ≠ 0
    rw [translated Q f e]
    exact ((char s).mp hs).2
  · intro r hr nz
    obtain ⟨s,rfl⟩ := Universal.onto A r
    change view B (f (Universal.cover A s)) ∈ range v at hr
    rw [e] at hr
    change (retrieve f v b ∘ Universal.cover A) s ≠ 0 at nz
    rw [translated Q f e] at nz
    have hm := (char s).mpr ⟨hr,nz⟩
    have h' : view B (f (Universal.cover A s)) ∈ O := by rw [e];exact hm
    exact ⟨sub h',eq _ h'⟩
  · change view B (f (Universal.cover A x)) ∈ range v
    rw [e]
    exact hx

theorem relation (hz : Reading.image Q z ∈ range u) :
    Fractions.Dependent A.dim (Reading.image Q ⁻¹' range u) (fun j => coord Q u (w j)) := by
  let _ := Points.compact (A := A) (F := ℂ)
  obtain ⟨f,cf,e⟩ := factor Q
  obtain ⟨d,hd,a,ha,k⟩ := Peak.dependence (Universal.covering A).continuous
    (Universal.covering A).isOpenMap (Universal.onto A)
    (fun y hy j => regular Q f e u (w j) y hy) (localData Q u w hz f cf e)
  refine ⟨d,hd,a,ha,?_⟩
  intro s hs
  have y : Universal.cover A s ∈ domainOf f u := by
    change view B (f (Universal.cover A s)) ∈ range u
    rw [e];exact hs
  specialize k _ y
  simpa only [Fractions.eval,retrieve,e,coord] using k

#print axioms meet
#print axioms localData
#print axioms relation
end Coleman.Meromorphic
end
