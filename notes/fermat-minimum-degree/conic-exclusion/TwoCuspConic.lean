import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace FermatTwoCuspConic
open Polynomial

/-- If both end coefficients have valuation one and the reduction is a
single central monomial, a proper integral split has two equal degrees. -/
private theorem split_degrees {p k : ℕ} [Fact p.Prime] (g h : ℤ[X]) (dg : 0<g.natDegree) (dh : 0<h.natDegree)
    (deg : (g*h).natDegree=2*k) (a : ZMod p) (ha : a≠0)
    (red : (g*h).map (Int.castRingHom (ZMod p))=C a*X^k)
    (constant : ¬(p:ℤ)^2 ∣ (g*h).coeff 0) (lead : ¬(p:ℤ)^2 ∣ (g*h).leadingCoeff) :
    g.natDegree=k ∧ h.natDegree=k := by
  let φ := Int.castRingHom (ZMod p)
  have nz : C a*X^k ≠ (0:(ZMod p)[X]) := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ X_ne_zero)
  have eqn : g.map φ*h.map φ=C a*X^k := by rwa [← Polynomial.map_mul]
  have ng := left_ne_zero_of_mul (eqn ▸ nz)
  have nh := right_ne_zero_of_mul (eqn ▸ nz)
  have tot := congrArg natDegree eqn
  rw [natDegree_mul ng nh,natDegree_C_mul ha,natDegree_X_pow] at tot
  have low := congrArg natTrailingDegree eqn
  rw [natTrailingDegree_mul ng nh,natTrailingDegree_mul_X_pow (C_ne_zero.mpr ha),
    show (C a).natTrailingDegree=0 from natTrailingDegree_eq_zero.mpr (Or.inr (by simpa using ha)),zero_add] at low
  have lg := natTrailingDegree_le_natDegree (g.map φ)
  have lh := natTrailingDegree_le_natDegree (h.map φ)
  have ends (u v : ℤ) (e : ¬(p:ℤ)^2 ∣ u*v) : φ u ≠ 0 ∨ φ v ≠ 0 := by
    by_contra! z
    apply e
    rw [pow_two]
    exact mul_dvd_mul ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z.1)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z.2)
  rw [mul_coeff_zero] at constant
  rw [leadingCoeff_mul] at lead
  have cg (q : ℤ[X]) (v : φ (q.coeff 0)≠0) : (q.map φ).natTrailingDegree=0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [coeff_map]))
  have lc (q : ℤ[X]) (v : φ q.leadingCoeff≠0) := natDegree_map_of_leadingCoeff_ne_zero φ v
  rw [natDegree_mul (fun e => by simp [e] at dg) (fun e => by simp [e] at dh)] at deg
  rcases ends _ _ constant with c|c <;> rcases ends _ _ lead with l|l
  · have := cg g c; have := lc g l; omega
  · have := cg g c; have := lc h l; omega
  · have := cg h c; have := lc g l; omega
  · have := cg h c; have := lc h l; omega

/-- A rational factor has a primitive integral representative of the same degree. -/
private theorem integral_factor (F : ℤ[X]) (q : ℚ[X]) (dvd : q ∣ F.map (Int.castRingHom ℚ)) :
    ∃ g : ℤ[X], g ∣ F ∧ g.natDegree=q.natDegree := by
  let P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) q
  obtain ⟨a,ha,eqn⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  have an : (a:ℚ)≠0 := by exact_mod_cast nonZeroDivisors.ne_zero ha
  change P.map (algebraMap ℤ ℚ)=a • q at eqn
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at eqn
  have dv : P.primPart ∣ P := ⟨C P.content,P.eq_C_content_mul_primPart.trans (mul_comm ..)⟩
  have mq : P.primPart.map (algebraMap ℤ ℚ) ∣ q := by
    have mm := Polynomial.map_dvd (algebraMap ℤ ℚ) dv
    rw [eqn] at mm
    exact (associated_unit_mul_left q _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr an))).dvd_iff_dvd_right.mp mm
  refine ⟨P.primPart,(IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ P.isPrimitive_primPart).mpr
    (mq.trans dvd),?_⟩
  rw [P.natDegree_primPart,← natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ)) (p := P)]
  rw [eqn]
  exact natDegree_C_mul (show (algebraMap ℤ ℚ) a≠0 from an)

private theorem factor_choices {p k : ℕ} [Fact p.Prime] (F : ℤ[X]) (q : ℚ[X])
    (qd : 0<q.natDegree) (dvd : q ∣ F.map (Int.castRingHom ℚ)) (hk : 0<k)
    (deg : F.natDegree=2*k) (a : ZMod p) (ha : a≠0)
    (red : F.map (Int.castRingHom (ZMod p))=C a*X^k)
    (constant : ¬(p:ℤ)^2 ∣ F.coeff 0) (lead : ¬(p:ℤ)^2 ∣ F.leadingCoeff) :
    q.natDegree=k ∨ q.natDegree=2*k := by
  obtain ⟨g,⟨h,eqn⟩,gd⟩ := integral_factor F q dvd
  have dg : 0<g.natDegree := gd ▸ qd
  have nz : g*h≠0 := fun z => by rw [eqn,z,natDegree_zero] at deg; omega
  have total := natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)
  by_cases dh : h.natDegree=0
  · exact Or.inr (by rw [← gd,← deg,eqn,total,dh,add_zero])
  · exact Or.inl (gd ▸ (split_degrees g h dg (Nat.pos_of_ne_zero dh) (eqn ▸ deg) a ha
      (eqn ▸ red) (eqn ▸ constant) (eqn ▸ lead)).1)

/-- A single central monomial of odd exponent, two first-order end
coefficients and no real root force irreducibility over the rationals. -/
theorem parity_irreducible {p k : ℕ} [Fact p.Prime] (F : ℤ[X]) (hk : Odd k)
    (deg : F.natDegree=2*k) (a : ZMod p) (ha : a≠0)
    (red : F.map (Int.castRingHom (ZMod p))=C a*X^k)
    (constant : ¬(p:ℤ)^2 ∣ F.coeff 0) (lead : ¬(p:ℤ)^2 ∣ F.leadingCoeff)
    (real : ∀ t : ℝ, aeval t F≠0) : Irreducible (F.map (Int.castRingHom ℚ)) := by
  have nz : F≠0 := fun e => real 0 (by simp [e])
  have cn := content_eq_zero_iff.not.mpr nz
  have pos : 0<F.natDegree := by obtain ⟨j,hj⟩ := hk; omega
  have irr : Irreducible F.primPart := by
    apply irreducible_iff.mpr
    constructor
    · intro u
      have h := natDegree_eq_zero_of_isUnit u
      rw [natDegree_primPart] at h; omega
    · intro g h he
      have unit (q : ℤ[X]) (d : q.natDegree=0) (dvd : q ∣ F.primPart) : IsUnit q := by
        rw [eq_C_of_natDegree_eq_zero d] at dvd ⊢
        exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp F.isPrimitive_primPart) _ dvd)
      by_cases dg : g.natDegree=0
      · exact Or.inl (unit g dg ⟨h,he⟩)
      by_cases dh : h.natDegree=0
      · exact Or.inr (unit h dh ⟨g,he.trans (mul_comm ..)⟩)
      let G := C F.content*g
      have gg : G.natDegree=g.natDegree := natDegree_C_mul cn
      have e : G*h=F := by rw [show G*h=C F.content*(g*h) by simp [G,mul_assoc],← he,← F.eq_C_content_mul_primPart]
      have split := split_degrees G h (gg ▸ Nat.pos_of_ne_zero dg) (Nat.pos_of_ne_zero dh)
        (e ▸ deg) a ha (e ▸ red) (e ▸ constant) (e ▸ lead)
      have odd : Odd (h.map (Int.castRingHom ℝ)).natDegree := by
        rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)),split.2]; exact hk
      obtain ⟨t,ht⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree odd
      have z : aeval t h=0 := by simpa [IsRoot,eval_map,aeval_def] using ht
      exact False.elim (real t (by rw [← e,map_mul,z,mul_zero]))
  have rat := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast F.isPrimitive_primPart).mp irr
  have expression := congrArg (Polynomial.map (Int.castRingHom ℚ)) F.eq_C_content_mul_primPart
  rw [Polynomial.map_mul,Polynomial.map_C] at expression
  rw [expression]
  exact (associated_unit_mul_left _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by change (F.content:ℚ)≠0; exact_mod_cast cn)))).symm.irreducible rat

/-- Divided difference of a power, evaluated also where both inputs coincide. -/
private def divided {R : Type*} [CommRing R] (a b : R) : ℕ → R
  | 0 => 1
  | n+1 => a*divided a b n+b^(n+1)

private theorem difference {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (a-b)*divided a b n=a^(n+1)-b^(n+1) := by
  induction n with
  | zero => simp [divided]
  | succ n ih =>
    rw [divided]
    linear_combination (norm := (simp only [pow_succ]; ring_nf)) a*ih

private theorem map_divided {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) (n : ℕ) :
    f (divided a b n)=divided (f a) (f b) n := by
  induction n with
  | zero => simp [divided]
  | succ n ih => simp only [divided,map_add,map_mul,map_pow,ih]

private theorem divided_same {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    divided a a n=(n+1)*a^n := by
  induction n with
  | zero => simp [divided]
  | succ n ih => rw [divided,ih]; push_cast; ring

private theorem divided_top (a b : ℤ[X]) (e : ℤ) (ad : a.natDegree≤2) (bd : b.natDegree≤2)
    (al : a.coeff 2=e) (bl : b.coeff 2=e) (n : ℕ) :
    (divided a b n).natDegree≤2*n ∧ (divided a b n).coeff (2*n)=(n+1)*e^n := by
  induction n with
  | zero => simp [divided]
  | succ n ih =>
    rw [divided]
    have ds : (a*divided a b n).natDegree≤2+2*n := natDegree_mul_le.trans (Nat.add_le_add ad ih.1)
    have bs : (b^(n+1)).natDegree≤(n+1)*2 := by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ bd
    constructor
    · exact natDegree_add_le_of_degree_le (by omega) (by omega)
    · rw [coeff_add,show 2*(n+1)=2+2*n by omega,coeff_mul_add_eq_of_natDegree_le ad ih.1,al,ih.2,
        show 2+2*n=(n+1)*2 by omega,coeff_pow_of_natDegree_le bd,bl]
      push_cast; ring

noncomputable def first (d e : ℤ) : ℤ[X] := X*(C e*X+C d)
noncomputable def second (d : ℤ) : ℤ[X] := C d*(1+X)
noncomputable def denom (d e : ℤ) : ℤ[X] := second d+C e*X^2

/-- Residual section after the two double cusps. The exponent is n+2. -/
noncomputable def residual (n : ℕ) (d e : ℤ) : ℤ[X] :=
  X^n*(C e*X+C d)^(n+2) - C e*divided (denom d e) (second d) (n+1)

theorem homogenized (n : ℕ) (d e : ℤ) :
    X^2*residual n d e = (first d e)^(n+2)+(second d)^(n+2)-(denom d e)^(n+2) := by
  have eq := difference (denom d e) (second d) (n+1)
  rw [show denom d e-second d=C e*X^2 by simp [denom]] at eq
  unfold residual first
  linear_combination (norm := (simp only [mul_pow,pow_succ]; ring_nf)) -eq

theorem pencil_coefficients (n : ℕ) (hn : 0<n) (d e : ℤ) (dn : d≠0) (en : e≠0) :
    (residual n d e).natDegree=2*n ∧
    (residual n d e).coeff 0= -e*(n+2)*d^(n+1) ∧
    (residual n d e).leadingCoeff= -d*(n+2)*e^(n+1) := by
  let A := first d e
  let B := second d
  let Q := denom d e
  let V := divided Q A (n+1)
  let R := residual n d e
  have shapes : A=C e*X^2+C d*X ∧ Q=C e*X^2+C d*X+C d := by
    dsimp [A,Q,first,denom,second]; constructor <;> ring
  have smallB : B.natDegree ≤ 1 := by
    apply natDegree_mul_le.trans; simp
  have basic (q : ℤ[X]) (qd : q.natDegree ≤ 1) :
      (C e*X^2+q).natDegree=2 ∧ (C e*X^2+q).coeff 2=e := by
    have h : q.natDegree < (C e*X^2).natDegree := by rw [natDegree_C_mul en,natDegree_X_pow]; omega
    rw [natDegree_add_eq_left_of_natDegree_lt h,natDegree_C_mul en,natDegree_X_pow,coeff_add,
      coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
    simp
  have sa := basic (C d*X) (by apply natDegree_mul_le.trans; simp)
  have sq := basic B smallB
  have atwo : A.natDegree=2 ∧ A.coeff 2=e := shapes.1 ▸ sa
  have qtwo : Q.natDegree=2 ∧ Q.coeff 2=e := by simpa only [Q,denom,B,add_comm] using sq
  have vt := divided_top Q A e qtwo.1.le atwo.1.le qtwo.2 atwo.2 (n+1)
  have top : V.coeff (2*(n+1))=(n+2)*e^(n+1) := by change (divided Q A (n+1)).coeff _=_; rw [vt.2]; push_cast; ring
  have vne : (n+2:ℤ)*e^(n+1)≠0 := mul_ne_zero (by positivity) (pow_ne_zero _ en)
  have vd : V.natDegree=2*(n+1) := natDegree_eq_of_le_of_coeff_ne_zero vt.1 (top ▸ vne)
  have eq := difference Q A (n+1)
  rw [show Q-A=C d by rw [shapes.2,shapes.1]; ring] at eq
  have main : X^2*R=B^(n+2)-C d*V := by rw [homogenized]; change A^_+B^_-Q^_=B^_-C d*V; linear_combination eq
  have dd : (C d*V).natDegree=2*(n+1) := (natDegree_C_mul dn).trans vd
  have lt : (B^(n+2)).natDegree<(C d*V).natDegree := by rw [dd,natDegree_pow]; nlinarith
  have deg := congrArg natDegree main
  have ne : R≠0 := by intro z; rw [z,mul_zero,natDegree_zero,natDegree_sub_eq_right_of_natDegree_lt lt,dd] at deg; omega
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ne,natDegree_X_pow,natDegree_sub_eq_right_of_natDegree_lt lt,dd] at deg
  have lead := congrArg leadingCoeff main
  rw [leadingCoeff_mul,leadingCoeff_X_pow,one_mul,leadingCoeff_sub_of_degree_lt' (degree_lt_degree lt),
    leadingCoeff_mul,leadingCoeff_C,show V.leadingCoeff= _ from (show V.coeff V.natDegree=(n+2)*e^(n+1) by rw [vd,top])] at lead
  refine ⟨by change R.natDegree=2*n; omega,?_,by change R.leadingCoeff=_; rw [lead]; ring⟩
  rw [coeff_zero_eq_eval_zero]
  change (evalRingHom 0) (residual n d e)=_
  simp only [residual,map_sub,map_mul,map_pow,map_divided]
  simp [denom,second,hn.ne',divided_same]
  ring

private theorem pencil_mod {n : ℕ} (hp : (n+2).Prime) (d e : ℤ) :
    (residual n d e).map (Int.castRingHom (ZMod (n+2)))=C (d:ZMod (n+2))*X^n := by
  let p := n+2
  let _ : Fact (n+2).Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod (n+2))
  let A := first d e
  let B := second d
  let Q := denom d e
  have f := congrArg (Polynomial.map φ) (homogenized n d e)
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_add,Polynomial.map_sub] at f
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ZMod (n+2))))
  apply f.trans
  change (A.map φ)^(n+2)+(B.map φ)^(n+2)-(Q.map φ)^(n+2)=_
  rw [← add_pow_char,← sub_pow_char,← Polynomial.map_add,← Polynomial.map_sub,
    show A+B-Q=C d*X by dsimp [A,B,Q,first,second,denom]; ring]
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,mul_pow,← C_pow]
  rw [show φ d=(d:ZMod (n+2)) by rfl,ZMod.pow_card]
  ring

private theorem geometric_tail (z : ℝ) (hz : 0≤z) (zu : z≤1) (N M : ℕ) (nm : N≤M+1) :
    (N:ℝ)*(1-z)*z^M ≤ 1-z^N := by
  have s : (N:ℝ)*z^M ≤ ∑ i ∈ Finset.range N, z^i := by
    simpa using Finset.sum_le_sum (s := Finset.range N) (f := fun _ => z^M) (g := fun i => z^i)
      (fun i hi => pow_le_pow_of_le_one hz zu (by have := Finset.mem_range.mp hi; omega))
  have a := mul_le_mul_of_nonneg_right s (sub_nonneg.mpr zu)
  linarith only [a,geom_sum_mul z N]

/-- An upper bound for the conic parameter at a real noncuspidal Fermat point. -/
private theorem real_ratio_ordered (n : ℕ) (hn : 2≤n) (x y : ℝ) (yx : y≤x)
    (yp : 0<y) (xu : x<1) (ferm : x^(n+2)+y^(n+2)=1) :
    ((n:ℝ)+2)*(n+1)*(1-x)*(1-y) ≤ 8*(x+y-1)^2 := by
  let p : ℝ := n+2
  have pn : 4≤p := by dsimp [p]; exact_mod_cast (by omega : 4≤n+2)
  have yu := yx.trans_lt xu
  have xhigh : 1≤2*x^(n+2) := by linarith only [ferm,pow_le_pow_left₀ yp.le yx (n+2)]
  have h := geometric_tail x (yp.le.trans yx) xu.le (n+2) (n+2) (by omega)
  push_cast at h
  have px : 0≤p*(1-x) := mul_nonneg (by linarith) (sub_nonneg.mpr xu.le)
  have u : p*(1-x)≤2*y^(n+2) := by
    change p*(1-x)*x^(n+2) ≤ _ at h
    nlinarith only [mul_nonneg px (sub_nonneg.mpr xhigh),h,ferm]
  have py : y^(n+2)≤y := pow_le_of_le_one yp.le yu.le (by omega)
  have su : 2*(1-x)≤y := by nlinarith only [u,py,mul_nonneg (sub_nonneg.mpr pn) (sub_nonneg.mpr xu.le)]
  have s2 : y^2 ≤ 4*(x+y-1)^2 := by
    nlinarith only [mul_nonneg (show 0≤2*(x+y-1)-y by linarith only [su])
      (show 0≤2*(x+y-1)+y by linarith only [su,yp])]
  have h2 := geometric_tail y yp.le yu.le (n+1) n (by omega)
  push_cast at h2
  have q : ((n:ℝ)+1)*(1-y)*y^n ≤ 1 := h2.trans (sub_le_self _ (pow_nonneg yp.le _))
  have one : 0≤((n:ℝ)+1)*(1-y) := by positivity
  change p*(n+1)*(1-x)*(1-y) ≤ _
  calc
    _ = (p*(1-x))*((n+1)*(1-y)) := by ring
    _ ≤ (2*y^(n+2))*((n+1)*(1-y)) := mul_le_mul_of_nonneg_right u one
    _ = (2*y^2)*((n+1)*(1-y)*y^n) := by rw [pow_add]; ring
    _ ≤ 2*y^2*1 := mul_le_mul_of_nonneg_left q (by positivity)
    _ ≤ _ := by linarith only [s2]

private theorem pencil_real (n : ℕ) (hn : 2≤n) (odd : Odd n) (d e : ℤ)
    (hd : 0<d) (he : 0<e) (threshold : 8*d < ((n:ℤ)+2)*(n+1)*e)
    (t : ℝ) : aeval t (residual n d e)≠0 := by
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have ep : (0:ℝ)<e := by exact_mod_cast he
  have th : 8*(d:ℝ)<((n:ℝ)+2)*(n+1)*e := by exact_mod_cast threshold
  intro z
  by_cases tn : t=0
  · subst t
    have a := (pencil_coefficients n (by omega) d e hd.ne' he.ne').2.1
    rw [aeval_def,eval₂_at_zero,a] at z
    push_cast at z
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ep.ne') (by positivity)) (pow_ne_zero _ dp.ne')) z
  let A := t*((e:ℝ)*t+d)
  let B := (d:ℝ)*(1+t)
  let Q := B+(e:ℝ)*t^2
  have qa : Q-A=d := by dsimp only [Q,A,B]; ring
  have qb : Q-B=e*t^2 := by dsimp only [Q]; ring
  have alt : A<Q := by linarith only [qa,dp]
  have blt : B<Q := by linarith only [qb,mul_pos ep (sq_pos_of_ne_zero tn)]
  have f := congrArg (aeval t : ℤ[X] →ₐ[ℤ] ℝ) (homogenized n d e)
  simp only [map_mul,map_pow,map_add,map_sub,aeval_X,z,mul_zero] at f
  have sec : (0:ℝ)=A^(n+2)+B^(n+2)-Q^(n+2) := by simpa [A,B,Q,first,second,denom] using f
  have op : Odd (n+2) := by obtain ⟨j,hj⟩ := odd; exact ⟨j+1,by omega⟩
  have qp : 0<Q := by
    by_contra! q
    linarith only [sec,op.strictMono_pow alt,op.pow_nonpos (blt.le.trans q)]
  let x := A/Q
  let y := B/Q
  have xu : x<1 := (div_lt_one qp).mpr alt
  have yu : y<1 := (div_lt_one qp).mpr blt
  have ferm : x^(n+2)+y^(n+2)=1 := by
    dsimp only [x,y]; rw [div_pow,div_pow,← add_div,div_eq_one_iff_eq (pow_ne_zero _ qp.ne')]
    linarith only [sec]
  have positive (a b : ℝ) (bu : b<1) (eq : a^(n+2)+b^(n+2)=1) : 0<a := by
    apply op.pow_pos_iff.mp
    have bpow : b^(n+2)<1 := by simpa using (op.strictMono_pow (R := ℝ) bu)
    linarith only [bpow,eq]
  have sy : x+y-1=(d:ℝ)*t/Q := by
    dsimp only [x,y]; field_simp; dsimp only [A,B,Q]; ring
  have sn : x+y-1≠0 := sy ▸ div_ne_zero (mul_ne_zero dp.ne' tn) qp.ne'
  have curve : (d:ℝ)*(1-x)*(1-y)=e*(x+y-1)^2 := by
    rw [sy]; dsimp only [x,y]; field_simp; dsimp only [A,B,Q]; ring
  have estimate : ((n:ℝ)+2)*(n+1)*(1-x)*(1-y) ≤ 8*(x+y-1)^2 := by
    rcases le_total y x with ord|ord
    · exact real_ratio_ordered n hn x y ord (positive y x xu ((add_comm ..).trans ferm)) xu ferm
    · have h := real_ratio_ordered n hn y x ord (positive x y yu ferm) yu ((add_comm ..).trans ferm)
      linarith only [h]
  have lo := mul_le_mul_of_nonneg_left estimate dp.le
  have hi := mul_lt_mul_of_pos_right th (sq_pos_of_ne_zero sn)
  nlinarith only [lo,hi,curve,mul_nonneg (sq_nonneg (x+y-1)) (show 0≤(d:ℝ) by exact dp.le),
    congrArg (fun z : ℝ => (((n:ℝ)+2)*(n+1))*z) curve]

private theorem pencil_digits (n : ℕ) [Fact (n+2).Prime] (hn : 0<n) (d e : ℤ)
    (nd : ¬((n+2:ℕ):ℤ) ∣ d) (ne : ¬((n+2:ℕ):ℤ) ∣ e) :
    let F := residual n d e
    F.natDegree=2*n ∧ ¬((n+2:ℕ):ℤ)^2 ∣ F.coeff 0 ∧ ¬((n+2:ℕ):ℤ)^2 ∣ F.leadingCoeff := by
  have ds := pencil_coefficients n hn d e (fun h => nd (h ▸ dvd_zero _)) (fun h => ne (h ▸ dvd_zero _))
  have pi : Prime ((n+2:ℕ):ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : (n+2).Prime)
  have clean (a b : ℤ) (pa : ¬((n+2:ℕ):ℤ) ∣ a) (pb : ¬((n+2:ℕ):ℤ) ∣ b) :
      ¬((n+2:ℕ):ℤ)^2 ∣ -a*(n+2)*b^(n+1) := by
    intro h
    have same : -a*(n+2)*b^(n+1) = ((n+2:ℕ):ℤ)*(-a*b^(n+1)) := by push_cast; ring
    rw [pow_two,same,mul_dvd_mul_iff_left pi.ne_zero] at h
    rcases pi.dvd_or_dvd h with z|z
    · exact pa (dvd_neg.mp z)
    · exact pb (pi.dvd_of_dvd_pow z)
  exact ⟨ds.1,ds.2.1 ▸ clean e d ne nd,ds.2.2 ▸ clean d e nd ne⟩

/-- Degree alternatives for any positive-degree rational divisor of the residual section. -/
theorem pencil_factor_choices {p : ℕ} (hp : p.Prime) (hp5 : 5≤p) (d e : ℤ)
    (pd : ¬(p:ℤ) ∣ d) (pe : ¬(p:ℤ) ∣ e) (q : ℚ[X]) (qd : 0<q.natDegree)
    (dvd : q ∣ (residual (p-2) d e).map (Int.castRingHom ℚ)) :
    q.natDegree=p-2 ∨ q.natDegree=2*(p-2) := by
  let n := p-2
  have pn : n+2=p := Nat.sub_add_cancel (by omega)
  let _ : Fact (n+2).Prime := ⟨pn ▸ hp⟩
  have hn : 0<n := by dsimp only [n]; omega
  have nd : ¬((n+2:ℕ):ℤ) ∣ d := pn ▸ pd
  have ne : ¬((n+2:ℕ):ℤ) ∣ e := pn ▸ pe
  have digits := pencil_digits n hn d e nd ne
  exact factor_choices _ _ qd dvd hn digits.1 (d:ZMod (n+2)) (mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp nd)
    (pencil_mod Fact.out d e) digits.2.1 digits.2.2

/-- Every eligible rational conic in the pencil has one irreducible residual
section of degree 2(p-2), unconditionally. Here d=2v and e=u+v for parameter u/v. -/
theorem expanded_pencil_irreducible {p : ℕ} (hp : p.Prime) (hp5 : 5≤p) (d e : ℤ) (hd : 0<d) (he : 0<e)
    (threshold : 8*d<(p:ℤ)*(p-1)*e)
    (pd : ¬(p:ℤ) ∣ d) (pe : ¬(p:ℤ) ∣ e) :
    (residual (p-2) d e).natDegree=2*(p-2) ∧ Irreducible ((residual (p-2) d e).map (Int.castRingHom ℚ)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤p by omega)
  have hn : 0<n := by omega
  have odd : Odd n := by
    have h := hp.odd_of_ne_two (by omega)
    exact (Nat.odd_add'.mp h).mpr (by decide : Even 2)
  have hn2 : 2+n-2=n := by omega
  rw [hn2]
  have ds := pencil_coefficients n hn d e hd.ne' he.ne'
  refine ⟨ds.1,?_⟩
  let _ : Fact (n+2).Prime := ⟨by simpa [Nat.add_comm] using hp⟩
  have nd : ¬((n+2:ℕ):ℤ) ∣ d := by simpa [Nat.add_comm] using pd
  have ne : ¬((n+2:ℕ):ℤ) ∣ e := by simpa [Nat.add_comm] using pe
  have digits := pencil_digits n hn d e nd ne
  have th : 8*d<((n:ℤ)+2)*(n+1)*e := by push_cast at threshold; linarith only [threshold]
  exact parity_irreducible _ odd ds.1 (d:ZMod (n+2)) (mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp nd)
    (pencil_mod Fact.out d e) digits.2.1 digits.2.2 (pencil_real n (by omega) odd d e hd he th)

theorem pencil_irreducible {p : ℕ} (hp : p.Prime) (hp5 : 5≤p) (d e : ℤ) (hd : 0<d) (he : d≤2*e)
    (pd : ¬(p:ℤ) ∣ d) (pe : ¬(p:ℤ) ∣ e) :
    (residual (p-2) d e).natDegree=2*(p-2) ∧ Irreducible ((residual (p-2) d e).map (Int.castRingHom ℚ)) := by
  have en : 0<e := by omega
  have pp : (5:ℤ)≤p := by exact_mod_cast hp5
  have lower := mul_le_mul_of_nonneg_right
    (mul_le_mul pp (show (4:ℤ)≤p-1 by omega) (by decide : (0:ℤ)≤4) (by omega)) en.le
  exact expanded_pencil_irreducible hp hp5 d e hd en (by linarith only [he,en,lower]) pd pe

private theorem parameter_root {p : ℕ} (hp : 2≤p) (d e : ℤ) (dn : d≠0) (K : Type) [Field K] [NumberField K]
    (x y : K) (hx : x≠1) (hy : y≠1)
    (conic : (d:K)*(x^2+y^2-1)+(2*e-d)*(x+y-1)^2=0) (ferm : x^p+y^p=1) :
    aeval ((x+y-1)/(1-x)) (residual (p-2) d e)=0 := by
  let n := p-2
  have pn : n+2=p := Nat.sub_add_cancel (by omega)
  let t := (x+y-1)/(1-x)
  have ux : 1-x≠0 := sub_ne_zero.mpr hx.symm
  have line : y=(1+t)*(1-x) := by
    dsimp only [t]; field_simp; ring
  let Q := (d:K)*(1+t)+(e:K)*t^2
  have inner : Q*(1-x)=d := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero_iff_left ux).mp
    rw [line] at conic
    dsimp only [Q]
    linear_combination conic/2
  have tn : t≠0 := by
    intro z
    have dz : (d:K)≠0 := by exact_mod_cast dn
    have q : Q=d := by simp [Q,z]
    rw [q] at inner
    have xx : x=0 := (mul_eq_zero.mp (show (d:K)*x=0 by linear_combination -inner)).resolve_left dz
    exact hy (by simpa [z,xx] using line)
  have a : aeval t (first d e)=Q*x := by
    simp [first]; dsimp only [Q] at *; linear_combination inner
  have b : aeval t (second d)=Q*y := by
    simp [second]; rw [line]; linear_combination -(1+t)*inner
  have q : aeval t (denom d e)=Q := by simp [denom,second,Q]
  have ident := congrArg (aeval t : ℤ[X] →ₐ[ℤ] K) (homogenized n d e)
  simp only [map_mul,map_pow,map_add,map_sub,aeval_X,a,b,q,pn,mul_pow] at ident
  have zero : aeval t (residual n d e)=0 := by
    apply (mul_eq_zero_iff_left (pow_ne_zero 2 tn)).mp
    linear_combination ident+Q^p*ferm
  exact zero

/-- For either sign of the conic parameter, every noncuspidal point
on a good member of the pencil has degree at least p-2. More precisely
the generator's minimal polynomial has degree p-2 or 2(p-2). -/
theorem parameter_degree_choices {p : ℕ} (hp : p.Prime) (hp5 : 5≤p) (d e : ℤ)
    (pd : ¬(p:ℤ) ∣ d) (pe : ¬(p:ℤ) ∣ e) (K : Type) [Field K] [NumberField K]
    (x y : K) (hx : x≠1) (hy : y≠1)
    (conic : (d:K)*(x^2+y^2-1)+(2*e-d)*(x+y-1)^2=0) (ferm : x^p+y^p=1) :
    let t := (x+y-1)/(1-x)
    (minpoly ℚ t).natDegree=p-2 ∨ (minpoly ℚ t).natDegree=2*(p-2) := by
  let n := p-2
  let t := (x+y-1)/(1-x)
  have z := parameter_root (by omega : 2≤p) d e (fun h => pd (h ▸ dvd_zero _)) K x y hx hy conic ferm
  have zr : aeval t ((residual n d e).map (algebraMap ℤ ℚ))=0 := by rw [aeval_map_algebraMap]; exact z
  exact pencil_factor_choices hp hp5 d e pd pe _ (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℚ) t))
    (minpoly.dvd ℚ t zr)

/-- The degree exclusion for points in actual number fields. No height or
rank conjecture is assumed. -/
theorem expanded_point_degree {p : ℕ} (hp : p.Prime) (hp5 : 5≤p) (d e : ℤ) (hd : 0<d) (he : 0<e)
    (threshold : 8*d<(p:ℤ)*(p-1)*e)
    (pd : ¬(p:ℤ) ∣ d) (pe : ¬(p:ℤ) ∣ e) (K : Type) [Field K] [NumberField K]
    (x y : K) (hx : x≠1) (hy : y≠1)
    (conic : (d:K)*(x^2+y^2-1)+(2*e-d)*(x+y-1)^2=0) (ferm : x^p+y^p=1) :
    2*(p-2)≤Module.finrank ℚ K := by
  obtain ⟨deg,irr⟩ := expanded_pencil_irreducible hp hp5 d e hd he threshold pd pe
  let n := p-2
  let t := (x+y-1)/(1-x)
  have zero := parameter_root (by omega : 2≤p) d e hd.ne' K x y hx hy conic ferm
  have zr : aeval t ((residual n d e).map (algebraMap ℤ ℚ))=0 := by
    rw [aeval_map_algebraMap]; exact zero
  have integral := Algebra.IsIntegral.isIntegral (R := ℚ) t
  have assoc := (minpoly.irreducible integral).associated_of_dvd irr (minpoly.dvd ℚ t zr)
  have bound := natDegree_le_of_dvd assoc.symm.dvd (minpoly.ne_zero integral)
  rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)),deg] at bound
  exact bound.trans (minpoly.natDegree_le t)

/-- The degree exclusion for points in actual number fields. No height or
rank conjecture is assumed. -/
theorem point_degree {p : ℕ} (hp : p.Prime) (hp5 : 5≤p) (d e : ℤ) (hd : 0<d) (he : d≤2*e)
    (pd : ¬(p:ℤ) ∣ d) (pe : ¬(p:ℤ) ∣ e) (K : Type) [Field K] [NumberField K]
    (x y : K) (hx : x≠1) (hy : y≠1)
    (conic : (d:K)*(x^2+y^2-1)+(2*e-d)*(x+y-1)^2=0) (ferm : x^p+y^p=1) :
    2*(p-2)≤Module.finrank ℚ K := by
  have en : 0<e := by omega
  have pp : (5:ℤ)≤p := by exact_mod_cast hp5
  have lower := mul_le_mul_of_nonneg_right
    (mul_le_mul pp (show (4:ℤ)≤p-1 by omega) (by decide : (0:ℤ)≤4) (by omega)) en.le
  exact expanded_point_degree hp hp5 d e hd en (by linarith only [he,en,lower]) pd pe K x y hx hy conic ferm

#print axioms expanded_point_degree
#print axioms expanded_pencil_irreducible
#print axioms parameter_degree_choices
#print axioms point_degree
#print axioms pencil_irreducible
#print axioms parity_irreducible
end FermatTwoCuspConic
