import EventualMirimanoff
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

namespace FermatMirimanoff
open Polynomial Filter FermatCriticalSpecialization

noncomputable abbrev quad : ℚ[X] := cyclotomic 6 ℚ
private theorem quad_form : quad = X^2-X+1 := cyclotomic_six ℚ
private theorem quad_irred : Irreducible quad := cyclotomic.irreducible_rat (by decide)
private theorem quad_monic : quad.Monic := cyclotomic.monic 6 ℚ

private theorem deriv (n : ℕ) : (sectionPoly (R := ℚ) n).derivative =
    C ((n:ℚ)+1)*(X^n-(1-X)^n) := by
  simp [sectionPoly, derivative_pow_succ, C_add]
  ring

private theorem deriv₂ (k : ℕ) : (sectionPoly (R := ℚ) (k+1)).derivative.derivative =
    C (((k:ℚ)+2)*(k+1))*(X^k+(1-X)^k) := by
  rw [deriv]
  simp [derivative_pow_succ, C_add, C_mul, C_ofNat]
  ring

private theorem deriv_dvd {g P : ℚ[X]} (h : g^2 ∣ P) : g ∣ P.derivative := by
  simpa using pow_sub_one_dvd_derivative_of_pow_dvd h

/-- Only the primitive sixth roots can be repeated roots of the section. -/
theorem repeated_factor {g : ℚ[X]} (ig : Irreducible g) {n : ℕ} (hn : 0 < n)
    (h : g^2 ∣ sectionPoly n) : g ∣ quad := by
  let : Fact (Irreducible g) := ⟨ig⟩
  let K := AdjoinRoot g
  let a := AdjoinRoot.root g
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let z := σ a
  have F := (AdjoinRoot.mk_eq_zero (f := g)).mpr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h)
  have D := (AdjoinRoot.mk_eq_zero (f := g)).mpr (deriv_dvd h)
  rw [deriv] at D
  have eqn : z^(n+1)+(1-z)^(n+1)-1 = 0 := by
    simpa [sectionPoly,z,a] using congrArg σ F
  have crit : ((n:ℂ)+1)*(z^n-(1-z)^n) = 0 := by
    simpa [z,a, C_add] using congrArg σ D
  have same := sub_eq_zero.mp ((mul_eq_zero.mp crit).resolve_left (by exact_mod_cast (by omega : n+1 ≠ 0)))
  rw [pow_succ, pow_succ (1-z), ← same] at eqn
  have hx : z^n=1 := by linear_combination eqn
  have hy := same.symm.trans hx
  have hq : z^2-z+1=0 := by
    rw [FermatUnitHeightGap.cyclotomic_identity, Complex.norm_eq_one_of_pow_eq_one hx hn.ne',
      Complex.norm_eq_one_of_pow_eq_one hy hn.ne']
    norm_num
  apply AdjoinRoot.mk_eq_zero.mp
  apply σ.injective
  simpa [quad_form,z,a] using hq

/-- The exponent of the sixth cyclotomic factor for p=n+1 prime above three. -/
def quadMultiplicity (n : ℕ) := if n%6=0 then 2 else 1

private theorem powers {K : Type*} [CommRing K] {a : K} (ha : a^2-a+1=0) :
    a^6=1 ∧ a^5=1-a ∧ a^4 = -a := by
  refine ⟨?_,?_,?_⟩
  · linear_combination (a^4+a^3-a-1)*ha
  · linear_combination (a^3+a^2-1)*ha
  · linear_combination (a^2+a)*ha

private theorem reduce_pow {K : Type*} [Monoid K] {a : K} (ha : a^6=1) (n : ℕ) :
    a^n=a^(n%6) := by
  conv_lhs => rw [← Nat.mod_add_div n 6, pow_add, pow_mul, ha, one_pow, mul_one]

/-- Exact multiplicity of the cyclotomic quadratic. -/
theorem quad_order {n : ℕ} (hn : 3 < n) (hp : (n+1).Prime) :
    quad^(quadMultiplicity n) ∣ sectionPoly n ∧
    ¬quad^(quadMultiplicity n + 1) ∣ sectionPoly n := by
  let : Fact (Irreducible quad) := ⟨quad_irred⟩
  let a := AdjoinRoot.root quad
  let y := 1-a
  have ha : a^2-a+1=0 := by
    have h := AdjoinRoot.mk_self (f := quad)
    conv at h => lhs; arg 2; rw [quad_form]
    simpa [a] using h
  have hy : y^2-y+1=0 := by dsimp [y]; linear_combination ha
  obtain ⟨a6,a5,a4⟩ := powers ha
  obtain ⟨y6,y5,y4⟩ := powers hy
  have h2 : ¬2 ∣ n+1 := fun hd => (hp.eq_one_or_self_of_dvd _ hd).elim (by omega) (by omega)
  have h3 : ¬3 ∣ n+1 := fun hd => (hp.eq_one_or_self_of_dvd _ hd).elim (by omega) (by omega)
  have hres : n%6=0 ∨ n%6=4 := by omega
  have test : quad ∣ sectionPoly n := by
    apply AdjoinRoot.mk_eq_zero.mp
    change (AdjoinRoot.mk quad) (sectionPoly n) = 0
    simp only [sectionPoly,map_sub,map_add,map_pow,map_one,AdjoinRoot.mk_X]
    change a^(n+1)+y^(n+1)-1=0
    rw [reduce_pow a6,reduce_pow y6]
    rcases hres with h | h
    · rw [show (n+1)%6=1 by omega]; simp [y]
    · rw [show (n+1)%6=5 by omega,a5,y5]; simp [y]
  have nz (t : ℕ) : ((t:AdjoinRoot quad)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
  rcases hres with h | h
  · simp only [quadMultiplicity,h,ite_true]
    have d : quad ∣ (sectionPoly (R := ℚ) n).derivative := by
      apply AdjoinRoot.mk_eq_zero.mp
      rw [deriv,map_mul,map_sub,map_pow,map_pow,map_sub,map_one,AdjoinRoot.mk_X]
      change _*(a^n-y^n)=0
      rw [reduce_pow a6, reduce_pow y6,h]; simp
    constructor
    · obtain ⟨s,hs⟩ := test
      rw [hs,derivative_mul] at d
      have dt := (dvd_add_left (dvd_mul_right quad s.derivative)).mp d
      have ds := (PerfectField.separable_of_irreducible quad_irred).dvd_of_dvd_mul_left dt
      obtain ⟨v,hv⟩ := ds
      exact ⟨v,by rw [hs,hv,pow_two,mul_assoc]⟩
    · intro bad
      have dd : quad ∣ (sectionPoly (R := ℚ) n).derivative.derivative := by
        exact deriv_dvd (by simpa using pow_sub_one_dvd_derivative_of_pow_dvd bad)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have dd' := AdjoinRoot.mk_eq_zero.mpr dd
      rw [deriv₂] at dd'
      have val : (((k:AdjoinRoot quad)+2)*(k+1))*(a^k+y^k)=0 := by
        simpa [a,y,C_add,C_mul] using dd'
      rw [reduce_pow a6,reduce_pow y6,show k%6=5 by omega,a5,y5] at val
      have one : (1-a)+(1-y)=1 := by dsimp [y]; ring
      rw [one,mul_one] at val
      exact (mul_ne_zero (by exact_mod_cast (by omega : k+2 ≠ 0)) (nz k)) val
  · simp only [quadMultiplicity,show n%6 ≠ 0 by omega,ite_false,pow_one]
    refine ⟨test,?_⟩
    intro bad
    have d := AdjoinRoot.mk_eq_zero.mpr (deriv_dvd bad)
    rw [deriv] at d
    have val : ((n:AdjoinRoot quad)+1)*(a^n-y^n)=0 := by simpa [a,y,C_add] using d
    rw [reduce_pow a6,reduce_pow y6,h,a4,y4] at val
    have lin := sub_eq_zero.mp ((mul_eq_zero.mp val).resolve_left (nz n))
    change -a = -(1-a) at lin
    have lin' : 2*a-1 = 0 := by linear_combination -lin
    have no : (3:AdjoinRoot quad) = 0 := by linear_combination 4*ha-(2*a-1)*lin'
    exact (by norm_num : (3:AdjoinRoot quad) ≠ 0) no

private theorem standard_parts :
    IsCoprime (X : ℚ[X]) (X-1) ∧ ¬(X : ℚ[X]) ∣ quad ∧ ¬(X-1 : ℚ[X]) ∣ quad := by
  have at0 {f : ℚ[X]} (h : X ∣ f) : f.eval 0 = 0 := by
    obtain ⟨s,rfl⟩ := h
    simp
  have at1 {f : ℚ[X]} (h : X-1 ∣ f) : f.eval 1 = 0 := by
    obtain ⟨s,rfl⟩ := h
    simp
  refine ⟨irreducible_X.coprime_iff_not_dvd.mpr (fun h => ?_), fun h => ?_, fun h => ?_⟩
  · simpa using at0 h
  · simpa [quad_form] using at0 h
  · simpa [quad_form] using at1 h

/-- Classical factorization and exact degree, independently of any height bound.
Every irreducible divisor of the remaining monic polynomial is nonstandard and simple. -/
theorem residual_factorization {n : ℕ} (hn : 6 < n) (hp : (n+1).Prime) :
    ∃ R : ℚ[X], R.Monic ∧ R.natDegree + 2 + 2*quadMultiplicity n = n ∧
      sectionPoly n = C ((n:ℚ)+1)*(X*(X-1)*quad^(quadMultiplicity n)*R) ∧
      ∀ g : ℚ[X], g.Monic → Irreducible g → g ∣ R → ¬g ∣ standard ∧ ¬g^2 ∣ R := by
  classical
  obtain ⟨F,hm,deg,eqn⟩ := FermatLargePointField.normalized_section n (by omega) hp
  let P := F.map (algebraMap ℤ ℚ)
  have mon : P.Monic := hm.map _
  have eqQ : sectionPoly n = C ((n:ℚ)+1)*P := by
    simpa [P,sectionPoly] using congrArg (Polynomial.map (algebraMap ℤ ℚ)) eqn
  have unit : IsUnit (C ((n:ℚ)+1)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by positivity))
  have trans {g : ℚ[X]} : g ∣ sectionPoly n ↔ g ∣ P := by rw [eqQ,unit.dvd_mul_left]
  let L : ℚ[X] := X-1
  have lm : L.Monic := by simpa [L] using monic_X_sub_C (1:ℚ)
  have li : Irreducible L := by simpa [L] using irreducible_X_sub_C (1:ℚ)
  have left : (X : ℚ[X]) ∣ sectionPoly n := by
    have h : X-C (0:ℚ) ∣ sectionPoly n := dvd_iff_isRoot.mpr (by simp [IsRoot,sectionPoly])
    simpa using h
  have right : L ∣ sectionPoly n := by
    change X-C (1:ℚ) ∣ _
    rw [dvd_iff_isRoot]
    simp [IsRoot,sectionPoly]
  obtain ⟨cop,nx,nl⟩ := standard_parts
  obtain ⟨qd,qn⟩ := quad_order (by omega) hp
  let b := quadMultiplicity n
  let A : ℚ[X] := X*L*quad^b
  have monA : A.Monic := (monic_X.mul lm).mul (quad_monic.pow b)
  have copQ : IsCoprime (X*L) (quad^b) :=
    ((irreducible_X.coprime_iff_not_dvd.mpr nx).mul_left (li.coprime_iff_not_dvd.mpr nl)).pow_right
  have divA : A ∣ P := trans.mp (copQ.mul_dvd (cop.mul_dvd left right) qd)
  obtain ⟨R,hR⟩ := divA
  have rm := monA.of_mul_monic_left (hR ▸ mon)
  have subR : R ∣ sectionPoly n := trans.mpr (hR ▸ dvd_mul_left R A)
  have degP : P.natDegree=n := (hm.natDegree_map (algebraMap ℤ ℚ)).trans deg
  have degQ : quad.natDegree=2 := by rw [natDegree_cyclotomic]; decide
  have degA : A.natDegree = 2+2*b := by
    rw [show A = X*L*quad^b from rfl,natDegree_mul (monic_X.mul lm).ne_zero (quad_monic.pow b).ne_zero,
      natDegree_mul monic_X.ne_zero lm.ne_zero,natDegree_X,natDegree_pow,degQ]
    have : L.natDegree=1 := by simpa [L] using natDegree_X_sub_C (1:ℚ)
    rw [this]; omega
  rw [hR,natDegree_mul monA.ne_zero rm.ne_zero,degA] at degP
  refine ⟨R,rm,by dsimp [b] at degP; omega,eqQ.trans (congrArg _ hR),?_⟩
  intro g mg ig dg
  have ds : g ∣ sectionPoly n := dg.trans subR
  have notStd : ¬g ∣ standard := by
    intro hs
    rw [standard,← quad_form] at hs
    change g ∣ X*L*quad at hs
    rcases ig.prime.dvd_mul.mp hs with dl | dq
    · have sq (hg : g ∣ X*L) : g^2 ∣ sectionPoly n := by
        apply trans.mpr
        rw [hR,pow_two]
        exact mul_dvd_mul (hg.trans (dvd_mul_right _ _)) dg
      have bad := repeated_factor ig (by omega) (sq dl)
      rcases ig.prime.dvd_mul.mp dl with dx | dy
      · exact nx ((ig.associated_of_dvd irreducible_X dx).symm.dvd.trans bad)
      · exact nl ((ig.associated_of_dvd li dy).symm.dvd.trans bad)
    · have same := eq_of_monic_of_associated mg quad_monic (ig.associated_of_dvd quad_irred dq)
      subst g
      apply qn
      apply trans.mpr
      obtain ⟨s,hs⟩ := dg
      refine ⟨X*L*s,?_⟩
      rw [hR,hs,pow_succ]
      dsimp [A,b]; ring
  refine ⟨notStd,fun bad => notStd ?_⟩
  have dq := repeated_factor ig (by omega) (bad.trans subR)
  exact dq.trans (by rw [standard,← quad_form]; exact dvd_mul_left _ _)

/-- Eventual Mirimanoff irreducibility, including the exact degree of the unique
residual factor, under the supplied uniform relative abc inequality. -/
theorem eventual_irreducible (abc : AbcInequalityRelative.Statement) :
    ∀ᶠ n : ℕ in atTop, (n+1).Prime →
      ∃ R : ℚ[X], R.Monic ∧ Irreducible R ∧
        R.natDegree + 2 + 2*quadMultiplicity n = n ∧
        sectionPoly n = C ((n:ℚ)+1)*(X*(X-1)*quad^(quadMultiplicity n)*R) := by
  filter_upwards [unique_nonstandard_factor abc,eventually_gt_atTop 6] with n unique hn
  intro hp
  obtain ⟨R,rm,deg,fac,good⟩ := residual_factorization hn hp
  have b : quadMultiplicity n ≤ 2 := by unfold quadMultiplicity; split <;> decide
  have nu : ¬IsUnit R := fun h => by have := natDegree_eq_zero_of_isUnit h; omega
  obtain ⟨g,mg,ig,dg⟩ := exists_monic_irreducible_factor R nu
  obtain ⟨ng,sg⟩ := good g mg ig dg
  have ds : R ∣ sectionPoly n := by
    rw [fac]
    exact dvd_mul_of_dvd_right (dvd_mul_left R _) _
  obtain ⟨s,hs⟩ := dg
  have us : IsUnit s := by
    by_contra ns
    obtain ⟨h,mh,ih,dh⟩ := exists_monic_irreducible_factor s ns
    have sr : s ∣ R := by rw [hs]; exact dvd_mul_left s g
    have gr : g ∣ R := by rw [hs]; exact dvd_mul_right g s
    have dr := dh.trans sr
    have id := unique hp g h mg ig (gr.trans ds) ng
      mh ih (dr.trans ds) (good h mh ih dr).1
    subst h
    apply sg
    rw [hs,pow_two]
    exact mul_dvd_mul_left _ dh
  have one := (mg.of_mul_monic_left (hs ▸ rm)).eq_one_of_isUnit us
  have id : R=g := by rw [hs,one,mul_one]
  exact ⟨R,rm,id.symm ▸ ig,deg,fac⟩

#print axioms residual_factorization
#print axioms eventual_irreducible

/-- A noncuspidal line point with at least one coordinate of infinite multiplicative order. -/
def NonTorsionLinePoint {K : Type} [Field K] (p : ℕ) (x : K) : Prop :=
  x^p+(1-x)^p=1 ∧ x ≠ 0 ∧ 1-x ≠ 0 ∧ ¬(IsOfFinOrder x ∧ IsOfFinOrder (1-x))

/-- The degree predicted by the two possible residues of a prime above three. -/
def lineDegree (p : ℕ) := if p%6=1 then p-7 else p-5

private theorem torsion_iff {K : Type} [Field K] [NumberField K] (x : K) :
    (IsOfFinOrder x ∧ IsOfFinOrder (1-x)) ↔ x^2-x+1=0 := by
  constructor
  · rintro ⟨hx,hy⟩
    let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
    have unit (a : K) (h : IsOfFinOrder a) : ‖σ a‖=1 := by
      obtain ⟨k,hk,eqn⟩ := isOfFinOrder_iff_pow_eq_one.mp h
      exact Complex.norm_eq_one_of_pow_eq_one (by simpa using congrArg σ eqn : (σ a)^k=1) hk.ne'
    have hy' : ‖1-σ x‖=1 := by simpa using unit (1-x) hy
    have hq := FermatUnitHeightGap.cyclotomic_identity (σ x)
    rw [unit x hx,hy'] at hq
    apply σ.injective
    simpa using hq
  · intro h
    have hy : (1-x)^2-(1-x)+1=0 := by linear_combination h
    exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨6,by decide,(powers h).1⟩,
      isOfFinOrder_iff_pow_eq_one.mpr ⟨6,by decide,(powers hy).1⟩⟩

/-- Exact minimum among number fields containing non-torsion points on X+Y=Z.
The first conjunct attains the degree and the second treats every containing field. -/
theorem eventual_line_minimum (abc : AbcInequalityRelative.Statement) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (∃ (K : Type) (_ : Field K) (_ : NumberField K) (x : K),
        NonTorsionLinePoint p x ∧ Module.finrank ℚ K = lineDegree p) ∧
      (∀ (K : Type) [Field K] [NumberField K] (x : K), NonTorsionLinePoint p x →
        lineDegree p ≤ Module.finrank ℚ K) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_irreducible abc)
  filter_upwards [eventually_ge_atTop (N+12)] with p hpN
  intro hp
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  obtain ⟨R,rm,irr,deg,fac⟩ := hN n (by omega) hp
  have dR : R.natDegree = lineDegree (n+1) := by
    unfold quadMultiplicity at deg
    unfold lineDegree
    split at deg <;> split <;> omega
  have big : 4 < R.natDegree := by unfold lineDegree at dR; split at dR <;> omega
  constructor
  · let : Fact (Irreducible R) := ⟨irr⟩
    let K := AdjoinRoot R
    let x := AdjoinRoot.root R
    have root : (AdjoinRoot.mk R) (sectionPoly n) = 0 := by
      rw [fac,map_mul,map_mul,AdjoinRoot.mk_self,mul_zero,mul_zero]
    have surv : x*(x-1)*(x^2-x+1) ≠ 0 := by
      intro bad
      have dvd : R ∣ standard := AdjoinRoot.mk_eq_zero.mp (by simpa [standard,x] using bad)
      have degS : standard.natDegree=4 := by unfold standard; compute_degree!
      have ns : standard ≠ 0 := fun h => by simp [h] at degS
      have := natDegree_le_of_dvd dvd ns
      omega
    have nt : NonTorsionLinePoint (n+1) x := by
      refine ⟨?_,fun h => surv (by rw [h]; ring),fun h => surv (by rw [← sub_eq_zero.mp h]; ring),?_⟩
      · simpa [sectionPoly,x,sub_eq_zero] using root
      · intro torsion
        rw [(torsion_iff x).mp torsion,mul_zero] at surv
        exact surv rfl
    refine ⟨K,inferInstance,inferInstance,x,nt,?_⟩
    exact finrank_quotient_span_eq_natDegree.trans dR
  · intro K _ _ x pt
    obtain ⟨eqn,hx,hy,torsion⟩ := pt
    have nq := mt (torsion_iff x).mpr torsion
    have zero : aeval x (sectionPoly (R := ℚ) n)=0 := by simpa [sectionPoly,sub_eq_zero] using eqn
    rw [fac] at zero
    simp only [map_mul,map_pow,aeval_C,aeval_X,map_sub,map_one,quad_form,map_add] at zero
    have nc : algebraMap ℚ K ((n:ℚ)+1) ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr (by positivity)
    rw [map_add,map_one] at nc
    have nx : x-1 ≠ 0 := fun h => hy (by rw [sub_eq_zero.mp h]; ring)
    have zr := (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nc)).resolve_left
      (mul_ne_zero (mul_ne_zero hx nx) (pow_ne_zero _ nq))
    rw [← dR,minpoly.eq_of_irreducible_of_monic irr zr rm]
    exact minpoly.natDegree_le x

#print axioms eventual_line_minimum

end FermatMirimanoff
