import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

namespace FermatCuspTangentPower
open NumberField IsDedekindDomain WithZero

/-- The nonconstant monomials of total degree at most h in x and t=y-1. -/
def terms (h : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (h+1)) ×ˢ (Finset.range (h+1))).filter fun ij => 0 < ij.1+ij.2 ∧ ij.1+ij.2 ≤ h

def tail {K : Type*} [Field K] (h : ℕ) (c : ℕ × ℕ → ℤ) (x t : K) :=
  ∑ ij ∈ terms h, (c ij : K)*x^ij.1*t^ij.2

variable {K : Type*} [Field K] [CharZero K]

private theorem integral_bound (V : Valuation K ℤᵐ⁰) (a : ℤ) : V (a:K) ≤ 1 := by
  have nat (n : ℕ) : V (n:K) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact V.map_add_le ih (by simp)
  cases a with
  | ofNat n => change V ((n:ℤ):K) ≤ 1; exact_mod_cast nat n
  | negSucc n => rw [Int.cast_negSucc,V.map_neg]; exact nat (n+1)

private theorem tail_bound (V : Valuation K ℤᵐ⁰) (x t : K) (h : ℕ) (c : ℕ × ℕ → ℤ)
    (b : ℤᵐ⁰) (hb : 1 ≤ b) (hx : V x ≤ b) (ht : V t ≤ b) : V (tail h c x t) ≤ b^h := by
  apply V.map_sum_le
  intro ij hij
  obtain ⟨_,hd⟩ := (Finset.mem_filter.mp hij).2
  simp only [map_mul,map_pow]
  calc
    _ ≤ 1*b^ij.1*b^ij.2 := by gcongr <;> first | exact zero_le | exact integral_bound V _
    _ = b^(ij.1+ij.2) := by rw [one_mul,pow_add]
    _ ≤ b^h := pow_le_pow_right₀ hb hd

private theorem tail_small (V : Valuation K ℤᵐ⁰) {x t : K} (hx : V x < 1) (ht : V t < 1)
    (h : ℕ) (c : ℕ × ℕ → ℤ) : V (tail h c x t) < 1 := by
  apply V.map_sum_lt one_ne_zero
  intro ij hij
  obtain ⟨pos,_⟩ := (Finset.mem_filter.mp hij).2
  let b := max (V x) (V t)
  have hb : b < 1 := max_lt hx ht
  simp only [map_mul,map_pow]
  calc
    _ ≤ 1*b^ij.1*b^ij.2 := by
      gcongr <;> first | exact zero_le | exact integral_bound V _ | exact le_max_left .. | exact le_max_right ..
    _ = b^(ij.1+ij.2) := by rw [one_mul,pow_add]
    _ < 1 := pow_lt_one₀ zero_le hb pos.ne'

omit [CharZero K] in
private theorem power_difference (p : ℕ) (t : K) :
    (1+t)^p-1 = ∑ i ∈ Finset.range p, t^(i+1)*((p.choose (i+1):ℕ):K) := by
  rw [add_comm (1:K) t,add_pow]
  simp only [one_pow,mul_one]
  rw [Finset.sum_range_succ']
  simp

/-- The p*t term is uniquely dominant once |t|^(p-1) < |p|. -/
private theorem fermat_value {p : ℕ} (hp : p.Prime) (V : Valuation K ℤᵐ⁰) {t : K}
    (ht : V t < 1) (nt : t ≠ 0) (deep : (V t)^(p-1) < V (p:K)) :
    V ((1+t)^p-1) = V (p:K)*V t := by
  classical
  let F (i : ℕ) := t^(i+1)*((p.choose (i+1):ℕ):K)
  have f0 : V (F 0) = V (p:K)*V t := by simp [F,mul_comm]
  rw [power_difference]
  change V (∑ i ∈ Finset.range p, F i) = _
  rw [← f0]
  apply V.map_sum_eq_of_lt (Finset.mem_range.mpr hp.pos)
  intro i hi
  have il := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  have ip : 0 < i := by have := (Finset.mem_sdiff.mp hi).2; simpa using Nat.pos_of_ne_zero (by simpa using this : i ≠ 0)
  rw [f0]
  change V (t^(i+1)*((p.choose (i+1):ℕ):K)) < _
  by_cases last : i+1=p
  · rw [last,Nat.choose_self,Nat.cast_one,mul_one,map_pow,
      show (V t)^p=(V t)^(p-1)*V t by rw [← pow_succ,Nat.sub_add_cancel hp.one_le]]
    exact mul_lt_mul_of_pos_right deep (zero_lt_iff.mpr ((map_ne_zero V).mpr nt))
  · have div := hp.dvd_choose_self (by omega : i+1 ≠ 0) (by omega : i+1<p)
    obtain ⟨s,hs⟩ := div
    have bound : V (s:K) ≤ 1 := by exact_mod_cast integral_bound V (s:ℤ)
    have coeff : V ((p.choose (i+1):ℕ):K) ≤ V (p:K) := by
      rw [hs,Nat.cast_mul,map_mul]
      exact mul_le_of_le_one_right zero_le bound
    rw [map_mul,map_pow]
    calc
      _ ≤ (V t)^(i+1)*V (p:K) := by gcongr
      _ < V t*V (p:K) := by
        apply mul_lt_mul_of_pos_right _ (zero_lt_iff.mpr ((map_ne_zero V).mpr (by exact_mod_cast hp.ne_zero)))
        rw [pow_succ]
        simpa only [one_mul] using mul_lt_mul_of_pos_right
          (pow_lt_one₀ zero_le ht ip.ne') (zero_lt_iff.mpr ((map_ne_zero V).mpr nt))
      _ = _ := mul_comm ..

private theorem cusp_bounds {p q h k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (V : Valuation K ℤᵐ⁰) (vp : V (q:K)<1) (x t G : K) (ferm : x^p+(1+t)^p=1)
    (av : (V t)^h=(V (q:K))^k*V G)
    (growth : ∀ b : ℤᵐ⁰, 1 ≤ b → V x ≤ b → V t ≤ b → V G ≤ b^h) :
    V x < 1 ∧ V t < 1 ∧ (V t)^h ≤ (V (q:K))^k := by
  have xp : x^p = 1-(1+t)^p := by linear_combination ferm
  have bound : V x ≤ max 1 (V t) := by
    apply le_of_pow_le_pow_left₀ hp.ne_zero zero_le
    rw [← map_pow,xp]
    apply (V.map_sub ..).trans (max_le ?_ ?_)
    · rw [map_one]; exact one_le_pow₀ (le_max_left ..)
    · rw [map_pow]; apply pow_le_pow_left₀ zero_le; simpa only [map_one] using V.map_add 1 t
  have tsmall : V t < 1 := by
    by_contra! big
    have hj := growth (V t) big ((max_eq_right big) ▸ bound) le_rfl
    have strict : (V (q:K))^k*(V t)^h < (V t)^h := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le vp hk.ne')
        (pow_pos (zero_lt_one.trans_le big) h)
    have contra := mul_le_mul_of_nonneg_left hj (zero_le : 0 ≤ (V (q:K))^k)
    rw [← av] at contra
    exact strict.not_ge contra
  have xsmall : V x < 1 := by
    have eq : V (x^p) = V ((1+t)^p-1) := by rw [xp,V.map_sub_swap]
    rw [power_difference] at eq
    have hs : V (x^p) < 1 := eq ▸ V.map_sum_lt one_ne_zero fun i _ => by
      rw [map_mul,map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (by exact_mod_cast integral_bound V ((p.choose (i+1):ℕ):ℤ)))
        (pow_lt_one₀ zero_le tsmall (by omega))
    rw [map_pow] at hs
    by_contra! neg
    exact hs.not_ge (one_le_pow₀ neg)
  refine ⟨xsmall,tsmall,?_⟩
  rw [av]
  exact mul_le_of_le_one_right zero_le (by simpa using growth 1 le_rfl xsmall.le tsmall.le)

private theorem cusp_value {p h k : ℕ} (hp : p.Prime) (small : h < p-1) (hk : 0 < k)
    (V : Valuation K ℤᵐ⁰) (vp : V (p:K)<1) (x t : K) (ferm : x^p+(1+t)^p=1)
    (ts : V t < 1) (th : (V t)^h ≤ (V (p:K))^k) :
    (V x)^p=V (p:K)*V t := by
  by_cases nt : t=0
  · subst t; simpa using congrArg V (show x^p=0 by simpa using ferm)
  have deep : (V t)^(p-1) < V (p:K) := calc
    _ < (V t)^h := (pow_right_strictAnti₀ (zero_lt_iff.mpr ((map_ne_zero V).mpr nt)) ts) small
    _ ≤ _ := th
    _ ≤ _ := by simpa using (pow_right_anti₀ zero_le vp.le (show 1 ≤ k by omega))
  rw [← map_pow,show x^p=1-(1+t)^p by linear_combination ferm,V.map_sub_swap]
  exact fermat_value hp V ts nt deep

/-- Integral polynomial of total degree at most h in the cusp coordinates. -/
def poly (h : ℕ) (b : ℤ) (a : ℕ × ℕ → ℤ) (x t : K) := (b:K)+tail h a x t

private theorem poly_bound (V : Valuation K ℤᵐ⁰) (x t : K) (h : ℕ) (c : ℤ) (a : ℕ × ℕ → ℤ)
    (b : ℤᵐ⁰) (hb : 1 ≤ b) (hx : V x ≤ b) (ht : V t ≤ b) : V (poly h c a x t) ≤ b^h :=
  V.map_add_le ((integral_bound V c).trans (one_le_pow₀ hb)) (tail_bound V x t h a b hb hx ht)

/-- A local identity for the whole family of perturbations of a power of the
cusp tangent, with no restrictions on the size of the coefficients. -/
theorem local_power {p h k : ℕ} (hp : p.Prime) (small : h < p-1) (hk : 0 < k)
    (V : Valuation K ℤᵐ⁰) (vp : V (p:K) < 1) (A c : ℤ) (a : ℕ × ℕ → ℤ) (x t : K)
    (vA : V (A:K)=1) (vc : V (c:K)=1) (ferm : x^p+(1+t)^p=1)
    (aux : (A:K)*t^h=(p:K)^k*((c:K)+tail h a x t)) :
    (V x)^(h*p) = (V (p:K))^(k+h) := by
  have av := congrArg V aux
  simp only [map_mul,map_pow,vA,one_mul] at av
  obtain ⟨xs,ts,th⟩ := cusp_bounds hp hk V vp x t (poly h c a x t) ferm av
    (poly_bound V x t h c a)
  have unit := (V.map_add_eq_of_lt_left (vc ▸ tail_small V xs ts h a)).trans vc
  rw [unit,mul_one] at av
  rw [Nat.mul_comm h p,pow_mul,cusp_value hp small hk V vp x t ferm ts th,mul_pow,av,pow_add,mul_comm]

/-- Convert a valuation identity valid above p into a divisibility of the
degree of the actual number field, summing over all primes above p. -/
theorem degree_of_power (K : Type*) [Field K] [NumberField K] {p D m : ℕ} (hp : p.Prime)
    (x : K) (value : ∀ V : Valuation K ℤᵐ⁰, V (p:K)<1 →
      (∀ b : ℤ, ¬(p:ℤ) ∣ b → V (b:K)=1) → (V x)^D=(V (p:K))^m) :
    D ∣ m*Module.finrank ℚ K := by
  classical
  let P : Ideal ℤ := Ideal.span {(p:ℤ)}
  have pip : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  let : P.IsPrime := (Ideal.span_singleton_prime pip.ne_zero).mpr pip
  have pnb : P ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr pip.ne_zero
  let v : HeightOneSpectrum ℤ := ⟨P,inferInstance,pnb⟩
  let : P.IsMaximal := v.isMaximal
  have base : v.intValuation (p:ℤ) = exp (-1:ℤ) := by
    rw [v.intValuation_eq_exp_neg_multiplicity pip.ne_zero]
    change exp (-(multiplicity P P : ℤ))=_
    rw [v.irreducible.multiplicity_self]; rfl
  rw [← RingOfIntegers.rank K,← Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K),
    Finset.mul_sum]
  apply Finset.dvd_sum
  intro q _
  have qnb := Ideal.ne_bot_of_liesOver_of_ne_bot pnb q.val
  let w : HeightOneSpectrum (𝓞 K) := ⟨q.val,inferInstance,qnb⟩
  let e := q.val.ramificationIdx ℤ
  let V := w.valuation K
  let : w.asIdeal.LiesOver v.asIdeal := inferInstanceAs (q.val.LiesOver P)
  have extVal (b : ℤ) : V (b:K) = (v.intValuation b)^e := by
    have h := v.intValuation_liesOver w b
    have l := w.valuation_of_algebraMap (K := K) (algebraMap ℤ (𝓞 K) b)
    exact l.trans h.symm
  have units (b : ℤ) (nd : ¬(p:ℤ) ∣ b) : V (b:K)=1 := by
    have hb : b ∉ v.asIdeal := fun bad => nd (Ideal.mem_span_singleton.mp bad)
    rw [extVal,HeightOneSpectrum.intValuation_eq_one_iff.mpr hb,one_pow]
  have atp : V (p:K) = exp (-1:ℤ)^e := by
    simpa only [Int.cast_natCast,base] using (extVal (p:ℤ))
  have vp : V (p:K) < 1 := by
    have pos := Ideal.ramificationIdx_pos_of_isDedekindDomain' q.val pnb
    rw [atp]
    exact pow_lt_one₀ zero_le (by decide : exp (-1:ℤ)<1) pos.ne'
  have eqn := congrArg WithZero.log (value V vp units)
  rw [atp,log_pow,log_pow,log_pow,log_exp] at eqn
  simp only [Int.nsmul_eq_mul] at eqn
  have ie : (D:ℤ) ∣ (m:ℤ)*e := ⟨-(V x).log,by linear_combination eqn⟩
  have de : D ∣ m*e := by exact_mod_cast ie
  rw [← Nat.mul_assoc]
  exact de.mul_right _

/-- Global cusp-tangent obstruction for any moving plane curve of degree h.
When p does not divide k+h, every point field has degree divisible by p. -/
theorem tangent_power_degree {p h k : ℕ} (hp : p.Prime) (small : h < p-1)
    (hk : 0 < k) (K : Type*) [Field K] [NumberField K] (A c : ℤ) (a : ℕ × ℕ → ℤ)
    (hA : ¬(p:ℤ) ∣ A) (hc : ¬(p:ℤ) ∣ c) (x y : K) (ferm : x^p+y^p=1)
    (aux : (A:K)*(y-1)^h=(p:K)^k*((c:K)+tail h a x (y-1))) :
    h*p ∣ (k+h)*Module.finrank ℚ K := by
  apply degree_of_power K hp x
  intro V vp unit
  exact local_power hp small hk V vp A c a x (y-1) (unit _ hA) (unit _ hc)
    (by rwa [show 1+(y-1)=y by ring]) aux

#print axioms tangent_power_degree

/-- The perturbation restricted to the tangent vanishes at the rational cusp
to order r in characteristic zero and modulo p. The cusp itself is removed. -/
theorem tangent_contact_degree_at {p q h k r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ram : (q=p ∧ s=1) ∨ (q≠p ∧ s=0)) (hh : 0 < h) (hk : 0 < k) (rh : r ≤ h)
    (rp : r < p) (depth : s*h < k*(p-1)) (sep : s*r*h < k*(p-r))
    (K : Type*) [Field K] [NumberField K] (A u c b : ℤ) (a j : ℕ × ℕ → ℤ)
    (hA : ¬(q:ℤ) ∣ A) (hu : ¬(q:ℤ) ∣ u) (hc : ¬(q:ℤ) ∣ c) (x y : K) (noncusp : x ≠ 0 ∨ r=0) (ferm : x^p+y^p=1)
    (aux : (A:K)*(y-1)^h=((q:K)^k*(u:K))*
      (x^r*poly (h-r) c a x (y-1)+(y-1)*poly (h-1) b j x (y-1))) :
    h*p-r ∣ (k+s*h)*Module.finrank ℚ K := by
  apply degree_of_power K hq x
  intro V vq units
  let t := y-1
  let E := poly (h-r) c a x t
  let J := poly (h-1) b j x t
  have av : (V t)^h=(V (q:K))^k * V (x^r*E+t*J) := by
    simpa only [map_mul,map_pow,units _ hA,units _ hu,mul_one,one_mul] using congrArg V aux
  have ff : x^p+(1+t)^p=1 := by dsimp [t]; rwa [show 1+(y-1)=y by ring]
  obtain ⟨xs,ts,th⟩ := cusp_bounds hp hk V vq x t _ ff av (by
    intro B one xb tb
    apply V.map_add_le
    · rw [map_mul,map_pow]
      calc
        _ ≤ B^r*B^(h-r) := mul_le_mul (pow_le_pow_left₀ zero_le xb _)
          (poly_bound V x t _ c a B one xb tb) zero_le zero_le
        _ = _ := by rw [← pow_add]; congr 1; omega
    · rw [map_mul]
      calc
        _ ≤ B*B^(h-1) := mul_le_mul tb (poly_bound V x t _ b j B one xb tb) zero_le zero_le
        _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hh])
  have qp : V (p:K)=(V (q:K))^s := by
    rcases ram with ⟨rfl,rfl⟩ | ⟨ne,rfl⟩
    · simp
    · rw [pow_zero]
      have nd : ¬(q:ℤ) ∣ (p:ℤ) := by
        exact_mod_cast fun h => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
      simpa using units _ nd
  have pn : 0 < V (q:K) := zero_lt_iff.mpr ((map_ne_zero V).mpr (by exact_mod_cast hq.ne_zero))
  have compare (z m : ℕ) (sm : s*m*h < k*z) : (V t)^z < (V (p:K))^m := by
    apply lt_of_pow_lt_pow_left₀ h zero_le
    calc
      _ = ((V t)^h)^z := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ ≤ ((V (q:K))^k)^z := pow_le_pow_left₀ zero_le th _
      _ < ((V (p:K))^m)^h := by
        rw [qp,← pow_mul,← pow_mul,← pow_mul]
        exact (pow_right_strictAnti₀ pn vq) (by simpa [Nat.mul_assoc] using sm)
  have deep : (V t)^(p-1) < V (p:K) := by simpa using compare (p-1) 1 (by simpa using depth)
  have nx : x ≠ 0 := by
    intro xz
    have rz := noncusp.resolve_left (fun nn => nn xz)
    have tz : t=0 := by
      by_contra tn
      have ne := mul_ne_zero ((map_ne_zero V).mpr (show (p:K) ≠ 0 by exact_mod_cast hp.ne_zero))
        ((map_ne_zero V).mpr tn)
      apply ne
      rw [← fermat_value hp V ts tn deep]
      have eqn : (1+t)^p-1=0 := by simpa [xz,zero_pow hp.ne_zero,sub_eq_zero] using ff
      rw [eqn,map_zero]
    have ev : V E=1 := (V.map_add_eq_of_lt_left (units _ hc ▸ tail_small V xs ts (h-r) a)).trans (units _ hc)
    have nz : (V (q:K))^k ≠ 0 := pow_ne_zero _ pn.ne'
    exact nz (by simpa [tz,rz,zero_pow hh.ne',ev] using av.symm)
  have nt' : t ≠ 0 := by
    intro tz
    rw [tz,add_zero,one_pow] at ff
    exact (pow_ne_zero p nx) (by linear_combination ff)
  have xv : (V x)^p = V (p:K)*V t := by
    rw [← map_pow,show x^p=1-(1+t)^p by linear_combination ff,V.map_sub_swap]
    exact fermat_value hp V ts nt' deep
  have nt : V t ≠ 0 := fun z => (pow_ne_zero p ((map_ne_zero V).mpr nx))
    (xv.trans (by rw [z,mul_zero]))
  have key := compare (p-r) r sep
  have lower : V t < (V x)^r := by
    apply lt_of_pow_lt_pow_left₀ p zero_le
    calc
      _ = (V t)^(p-r)*(V t)^r := by rw [← pow_add,Nat.sub_add_cancel rp.le]
      _ < (V (p:K))^r*(V t)^r := mul_lt_mul_of_pos_right key (pow_pos (zero_lt_iff.mpr nt) _)
      _ = ((V x)^r)^p := by rw [← mul_pow,← xv,← pow_mul,← pow_mul,Nat.mul_comm]
  have eunit : V E = 1 := (V.map_add_eq_of_lt_left (units _ hc ▸ tail_small V xs ts (h-r) a)).trans (units _ hc)
  have ju : V J ≤ 1 := by simpa [J] using poly_bound V x t (h-1) b j 1 le_rfl xs.le ts.le
  have dom : V (t*J) < V (x^r*E) := by
    rw [map_mul,map_mul,map_pow,eunit,mul_one]
    exact (mul_le_of_le_one_right zero_le ju).trans_lt lower
  rw [V.map_add_eq_of_lt_left dom,map_mul,map_pow,eunit,mul_one] at av
  have rr : r ≤ h*p := rh.trans (Nat.le_mul_of_pos_right h hp.pos)
  apply mul_right_cancel₀ (pow_ne_zero r ((map_ne_zero V).mpr nx))
  rw [← pow_add,Nat.sub_add_cancel rr,Nat.mul_comm h p,pow_mul,xv,mul_pow,av,pow_add,qp,pow_mul]
  simp only [mul_comm,mul_assoc]

#print axioms tangent_contact_degree_at

/-- If the field degree is below p, the first deformation depth at every
prime q with a surviving cusp digit must satisfy a congruence modulo p. -/
theorem small_degree_forces_depth {p q h k s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ram : (q=p ∧ s=1) ∨ (q≠p ∧ s=0)) (hh : 0 < h) (hk : 0 < k) (depth : s*h < k*(p-1))
    (K : Type*) [Field K] [NumberField K] (dsmall : Module.finrank ℚ K < p)
    (A u c : ℤ) (a : ℕ × ℕ → ℤ) (hA : ¬(q:ℤ) ∣ A) (hu : ¬(q:ℤ) ∣ u) (hc : ¬(q:ℤ) ∣ c)
    (x y : K) (nx : x ≠ 0) (ferm : x^p+y^p=1)
    (aux : (A:K)*(y-1)^h=((q:K)^k*(u:K))*poly h c a x (y-1)) : p ∣ k+s*h := by
  have z : poly (h-1) 0 (fun _ => 0) x (y-1)=0 := by simp [poly,tail]
  have div := tangent_contact_degree_at hp hq ram hh hk (r := 0) (Nat.zero_le _) hp.pos depth
    (by simp [hk,hp.pos]) K A u c 0 a (fun _ => 0) hA hu hc x y (Or.inl nx) ferm
    (by simpa [z] using aux)
  rw [Nat.sub_zero] at div
  refine (hp.dvd_mul.mp ((dvd_mul_left p h).trans div)).resolve_right ?_
  exact Nat.not_dvd_of_pos_of_lt Module.finrank_pos dsmall

#print axioms small_degree_forces_depth

/-- Combine the prime divisors of a single deformation coefficient. The gcd
of their adjusted multiplicities can force full degree even when none of
those primes forces full degree individually. -/
theorem coefficient_degree {p h r M : ℕ} (hp : p.Prime) (hh : 0 < h) (rh : r ≤ h)
    (rp : r < p) (nz : M ≠ 0) (T : Finset ℕ) (divs : T ⊆ M.primeFactors)
    (A c b : ℤ) (a j : ℕ × ℕ → ℤ)
    (units : ∀ q ∈ T, ¬(q:ℤ) ∣ A ∧ ¬(q:ℤ) ∣ c)
    (slopes : p ∈ T → h < M.factorization p*(p-1) ∧ r*h < M.factorization p*(p-r))
    (K : Type*) [Field K] [NumberField K] (x y : K) (noncusp : x ≠ 0 ∨ r=0) (ferm : x^p+y^p=1)
    (aux : (A:K)*(y-1)^h=(M:K)*
      (x^r*poly (h-r) c a x (y-1)+(y-1)*poly (h-1) b j x (y-1))) :
    h*p-r ∣ (T.gcd fun q => M.factorization q + (if q=p then h else 0))*Module.finrank ℚ K := by
  classical
  let d := Module.finrank ℚ K
  let weight (q : ℕ) := M.factorization q + (if q=p then h else 0)
  suffices result : h*p-r ∣ T.gcd (fun q => weight q*d) by
    simpa [Finset.gcd_mul_right,weight,d] using result
  apply Finset.dvd_gcd_iff.mpr
  intro q hq
  have prime := Nat.prime_of_mem_primeFactors (divs hq)
  have kpos := (prime.dvd_iff_one_le_factorization nz).mp (Nat.dvd_of_mem_primeFactors (divs hq))
  let s : ℕ := if q=p then 1 else 0
  have ram : (q=p ∧ s=1) ∨ (q≠p ∧ s=0) := by by_cases e : q=p <;> simp [s,e]
  have bounds : s*h < M.factorization q*(p-1) ∧ s*r*h < M.factorization q*(p-r) := by
    by_cases eq : q=p
    · subst q; simpa [s] using slopes hq
    · simp only [s,eq,ite_false,zero_mul]
      exact ⟨Nat.mul_pos kpos (by have := hp.two_le; omega),Nat.mul_pos kpos (by omega)⟩
  let u := ordCompl[q] M
  have coeff : (q:K)^M.factorization q*((u:ℤ):K)=(M:K) := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self M q
  have unit : ¬(q:ℤ) ∣ (u:ℤ) := by exact_mod_cast Nat.not_dvd_ordCompl prime nz
  have localDiv := tangent_contact_degree_at hp prime ram hh kpos rh rp bounds.1 bounds.2 K
    A (u:ℤ) c b a j (units q hq).1 unit (units q hq).2 x y noncusp ferm (by rwa [coeff])
  have sh : s*h=(if q=p then h else 0) := by by_cases eq : q=p <;> simp [s,eq]
  simpa only [weight,d,sh] using localDiv

#print axioms coefficient_degree

end FermatCuspTangentPower
