import SmallPoints
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Paired Frobenius evaluations. The second letter selects another
embedding of the point field, without choosing a conjugating element in
advance. The action is given on the full set of embeddings. -/
namespace SmallPoints
variable {G X A R Γ : Type*} [Group G] [MulAction G X] [Group A] [Group R] [Group Γ]
  [Fintype X] [Fintype A]

theorem fromPairs (two : double G X) (q : G →* A)
    (large : Fintype.card A < Fintype.card X - 1) {x y : X} (xy : x ≠ y)
    (θ : G →* R) (ab : ∀ g h, q g = 1 → q h = 1 → Commute (θ g) (θ h))
    (H : Subgroup Γ) (π : Γ →* R) (kernel : π.ker ≤ H)
    (E : Subgroup R) (decomp : ∀ r : R, ∃ e ∈ E, ∃ g : G, r = e * θ g)
    (eval : G → Γ)
    (fiber : ∀ g : G, g • x = x → eval g ∈ H ∧ ∃ e ∈ E, π (eval g) = e * θ g)
    (action : ∀ r : R, ∃ g : G, g • x = x ∧
        ∀ a ∈ E, r*a*r⁻¹ = π (eval g)*a*(π (eval g))⁻¹)
    (pair : ∀ a ∈ E, ∃ (r : R) (τ : G) (z : X), q τ = 1 ∧ τ • x = x ∧ τ • z = z ∧
      π (eval τ) = r*a*r⁻¹ * θ τ ∧
      ∀ σ : G, q σ = 1 → σ • z = x → π (eval (σ*τ*σ⁻¹)) = θ (σ*τ*σ⁻¹)) :
    H = ⊤ := by
  let W := H.map π
  have hit : ∀ g : G, g • x = x → π (eval g) ∈ W :=
    fun g hg => ⟨eval g,(fiber g hg).1,rfl⟩
  have geometric : E ≤ W := by
    intro a ha
    obtain ⟨r,τ,z,ht,tx,tz,first,second⟩ := pair a ha
    obtain ⟨σ,hs,sx⟩ := transitive two q large xy q
      (by intro u v hu hv;rw [hu,hv]) z x
    have fixes : (σ * τ * σ⁻¹) • x = x := by
      rw [mul_smul, inv_smul_eq_iff.mpr sx.symm, mul_smul,tz,sx]
    have u := hit _ fixes
    rw [second _ hs sx,map_mul,map_mul,map_inv,(ab σ τ hs ht).eq,mul_assoc,
      mul_inv_cancel,mul_one] at u
    have v := hit τ tx
    obtain ⟨g,hg,ag⟩ := action r
    rw [first,ag a ha] at v
    have hconj := W.mul_mem v (W.inv_mem u)
    rw [mul_assoc _ (θ τ),mul_inv_cancel,mul_one] at hconj
    have k := hit g hg
    have t := W.mul_mem (W.inv_mem k) (W.mul_mem hconj k)
    simpa only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using t
  have constants (g : G) : θ g ∈ W := by
    obtain ⟨n,hn,move⟩ := transitive two q large xy θ ab (g • x) x
    have fixes : (n*g) • x = x := by rw [mul_smul,move]
    obtain ⟨e,he,eq⟩ := (fiber (n*g) fixes).2
    have t := hit _ fixes
    rw [eq,map_mul,hn,one_mul] at t
    exact (inv_mul_cancel_left e (θ g)) ▸ W.mul_mem (W.inv_mem (geometric he)) t
  apply top_unique
  intro u _
  obtain ⟨e,he,g,eq⟩ := decomp (π u)
  have hh : π u ∈ W := eq.symm ▸ W.mul_mem (geometric he) (constants g)
  obtain ⟨v,hv,hvu⟩ := hh
  have kh : v⁻¹*u ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,hvu,inv_mul_cancel]
  simpa using H.mul_mem hv (kernel kh)

#check fromPairs
#print axioms fromPairs
end SmallPoints
