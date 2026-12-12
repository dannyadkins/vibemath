import frey_mazur.formal.Windows
import frey_mazur.formal.Rim

set_option autoImplicit false
noncomputable section
namespace Coleman.Overlap
open Grid Sampling Fractions Windows Filter Topology Metric Set
variable {g d b : ℕ} {Y : Type} [TopologicalSpace Y] {p : V g → Y}
    {U : Set Y} {w : Fin (g+1) → Y → ℂ}

theorem direct (F G : Local p U w) (a : Coeff g d) (y : Y) {C M : ℝ} (hc : 1 ≤ C)
    (le : ‖F.b y‖ < C * ‖G.b y‖) (h : ‖G.cleared a y‖ ≤ M) :
    ‖F.cleared a y‖ ≤ (C^(g+1))^d * M := by
  have c := zero_le_one.trans hc
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (C^(g+1))^d))
  unfold Local.cleared
  rw [norm_mul,norm_pow,norm_mul,norm_pow,← mul_assoc,← pow_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) le.le _) (norm_nonneg _)

def Small (D : Fin b → Window p U w) (a : Coeff g d) (M : ℝ) : Prop :=
  ∀ i y, y ∈ (D i).core → ‖(D i).F.cleared a y‖ ≤ M

def Bound (D : Fin b → Window p U w) (F : Local p U w) (C : ℝ) (x : V g) : Prop :=
  1 ≤ C ∧ ∀ d (a : Coeff g d) M, 0 < M → Small D a M →
    ‖F.cleared a (p x)‖ ≤ C ^ d * M

theorem mono (D : Fin b → Window p U w) (F : Local p U w) (c C : ℝ)
    (le : c ≤ C) (x : V g) (h : Bound D F c x) : Bound D F C x := by
  refine ⟨h.1.trans le,fun d a M hm s => (h.2 d a M hm s).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans h.1) le d) hm.le

theorem atPoint (hp : Continuous p) (D : Fin b → Window p U w)
    (cov : ∀ y, ∃ i, y ∈ (D i).core) (F : Local p U w) (x : V g) (hx : p x ∈ F.W) :
    ∃ C, ∀ᶠ z in 𝓝 x, Bound D F C z := by
  obtain ⟨i,hi⟩ := cov (p x)
  let O := p ⁻¹' (F.W ∩ (D i).core)
  have o : IsOpen O := (F.op.inter (D i).inner).preimage hp
  obtain ⟨c,hc,near⟩ := Rim.compare (a := F.b ∘ p) (b := (D i).F.b ∘ p)
    o (show x ∈ O from ⟨hx,hi⟩)
    (fun y hy => (F.den y hy.1).continuousAt)
    (fun y hy => (D i).F.den y ((D i).mem hy.2))
    ((D i).F.freq x ((D i).mem hi))
  refine ⟨c^(g+1),?_⟩
  filter_upwards [near] with z hz
  refine ⟨one_le_pow₀ hc,?_⟩
  intro d a M _ s
  exact hz (F.cleared a ∘ p) _ (fun t ht => smooth F a hp t ht.1)
    (fun t ht lt => direct F (D i).F a (p t) hc lt (s i _ ht.2))

theorem all (hp : Continuous p) (D : Fin b → Window p U w)
    (cov : ∀ y, ∃ i, y ∈ (D i).core) :
    ∃ C, 1 ≤ C ∧ ∀ i z, ‖z‖ ≤ 4 → Bound D (D i).F C ((D i).L z) := by
  have h (i : Fin b) : ∃ c, 1 ≤ c ∧
      ∀ x ∈ (D i).L '' closedBall 0 4, Bound D (D i).F c x := by
    apply Rim.global ((isCompact_closedBall _ _).image (D i).dif.continuous) _ (mono D (D i).F)
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_closedBall,dist_zero_right] at hz
    exact atPoint hp D cov _ _ ((D i).maps z hz)
  choose c _ sc using h
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro i z hz
  apply mono D (D i).F (c i) _ ((hC (mem_range_self i)).trans (le_max_right _ _))
  exact sc i _ ⟨z,by rwa [mem_closedBall,dist_zero_right],rfl⟩

#print axioms direct
#print axioms atPoint
#print axioms all
end Coleman.Overlap
end
