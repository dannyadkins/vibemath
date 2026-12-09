import TwoCuspConic
import CuspTangentPower
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.AdjoinRoot

namespace FermatTwoCuspLocal
open Polynomial WithZero FermatTwoCuspConic FermatCuspTangentPower
variable {K : Type*} [Field K] [CharZero K]

/-- At a place away from p, a Fermat point close to either cusp cannot
have both |z|<1 and |t|²<|z| in these pencil coordinates. -/
private theorem lower {p : ℕ} (hp : p.Prime) (hp5 : 5≤p) (V : Valuation K ℤᵐ⁰) (pu : V (p:K)=1)
    (t z : K) (zn : z≠0) (small : (V t)^2<V z)
    (ferm : (t+z)^p+(1+t)^p=(1+t+z)^p) : 1≤V z := by
  by_contra! zu
  have tu : V t<1 := by
    by_contra! h
    exact (small.trans zu).not_ge (one_le_pow₀ h)
  have unit : V (1+t)=1 := by
    rw [V.map_add_eq_of_lt_left (by simpa only [map_one] using tu),map_one]
  have un : 1+t≠0 := fun e => by simp [e] at unit
  let u := z/(1+t)
  have uv : V u=V z := by simp [u,map_div₀,unit]
  have uu : V u<1 := uv ▸ zu
  have nz : u≠0 := div_ne_zero zn un
  have eqn := fermat_value hp V uu nz (pu ▸ pow_lt_one₀ zero_le uu (by omega : p-1≠0))
  have id : (t+z)^p=(1+t)^p*((1+u)^p-1) := by
    rw [mul_sub,← mul_pow,mul_one,show (1+t)*(1+u)=1+t+z by dsimp [u]; field_simp]
    linear_combination ferm
  have val := congrArg V id
  rw [map_pow,map_mul,map_pow,unit,one_pow,one_mul,eqn,pu,one_mul,uv] at val
  have bd := pow_le_pow_left₀ zero_le (V.map_add t z) p
  rw [val] at bd
  rcases le_total (V t) (V z) with h|h
  · rw [max_eq_right h] at bd
    have less : (V z)^p < (V z)^1 := pow_lt_pow_right_of_lt_one₀
      (lt_of_le_of_ne zero_le ((_root_.map_ne_zero V).mpr zn).symm) zu (by omega)
    rw [pow_one] at less
    exact less.not_ge bd
  · rw [max_eq_left h] at bd
    exact small.not_ge (bd.trans (pow_le_pow_of_le_one zero_le tu.le (by omega : 2≤p)))

/-- Interchanging the two cusps sends (t,z) to (t/z,1/z).
Together the two local inequalities give the exact value |z|=1. -/
theorem balanced {p : ℕ} (hp : p.Prime) (hp5 : 5≤p) (V : Valuation K ℤᵐ⁰) (pu : V (p:K)=1)
    (t z : K) (zn : z≠0) (small : (V t)^2<V z)
    (ferm : (t+z)^p+(1+t)^p=(1+t+z)^p) : V z=1 := by
  have pos : 0<V z := lt_of_le_of_ne zero_le ((_root_.map_ne_zero V).mpr zn).symm
  have scaled : (t/z+z⁻¹)^p+(1+t/z)^p=(1+t/z+z⁻¹)^p := by
    have a : t/z+z⁻¹=(1+t)/z := by field_simp; ring
    have b : 1+t/z=(t+z)/z := by field_simp; ring
    have c : 1+t/z+z⁻¹=(1+t+z)/z := by field_simp; ring
    rw [c,a,b,div_pow,div_pow,div_pow,← add_div,add_comm ((1+t)^p),ferm]
  have sm : (V (t/z))^2 < V z⁻¹ := by
    rw [map_div₀,map_inv₀,div_pow,div_lt_iff₀ (pow_pos pos 2),pow_two (V z),← mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
    exact small
  have upper := lower hp hp5 V pu _ _ (inv_ne_zero zn) sm scaled
  rw [map_inv₀,one_le_inv₀ pos] at upper
  exact le_antisymm upper (lower hp hp5 V pu _ _ zn small ferm)

/-- A numerator prime appearing to odd order forces even point-field
degree, including in the absence of any real-root obstruction. -/
theorem degree_even {p q k : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hq : q.Prime) (qp : q≠p)
    (odd : Odd k) (u e : ℤ) (qu : ¬(q:ℤ) ∣ u) (qe : ¬(q:ℤ) ∣ e)
    (K : Type) [Field K] [NumberField K] (t : K)
    (root : aeval t (residual (p-2) ((q:ℤ)^k*u) e)=0) : 2 ∣ Module.finrank ℚ K := by
  let d : ℤ := (q:ℤ)^k*u
  have dn : d≠0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hq.ne_zero)) (fun h => qu (h ▸ dvd_zero _))
  have en : e≠0 := fun h => qe (h ▸ dvd_zero _)
  have dd : (d:K)≠0 := by exact_mod_cast dn
  have ee : (e:K)≠0 := by exact_mod_cast en
  let n := p-2
  have pn : n+2=p := Nat.sub_add_cancel (by omega)
  have tn : t≠0 := by
    intro h
    have cn := (pencil_coefficients n (by dsimp only [n]; omega) d e dn en).2.1
    change aeval t (residual n d e)=0 at root
    rw [h,aeval_def,eval₂_at_zero,cn] at root
    have castzero : ((-e*((n:ℤ)+2)*d^(n+1):ℤ):K)=0 := root
    have nonzero : -e*((n:ℤ)+2)*d^(n+1)≠0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr en) (by omega)) (pow_ne_zero _ dn)
    exact nonzero (Int.cast_eq_zero.mp castzero)
  let z := (e:K)*t^2/(d:K)
  have zn : z≠0 := div_ne_zero (mul_ne_zero ee (pow_ne_zero _ tn)) dd
  have dz : (d:K)*z=e*t^2 := mul_div_cancel₀ _ dd
  have eqn := congrArg (aeval t : ℤ[X] →ₐ[ℤ] K) (homogenized n d e)
  simp only [map_mul,map_pow,map_add,map_sub,aeval_X,pn] at eqn
  have ferm : (t+z)^p+(1+t)^p=(1+t+z)^p := by
    have a : aeval t (first d e)=(d:K)*(t+z) := by simp [first]; linear_combination -dz
    have b : aeval t (second d)=(d:K)*(1+t) := by simp [second]
    have c : aeval t (denom d e)=(d:K)*(1+t+z) := by simp [denom,second]; linear_combination -dz
    change aeval t (residual n d e)=0 at root
    simp only [root,mul_zero,a,b,c,mul_pow] at eqn
    apply (mul_left_cancel₀ (pow_ne_zero p dd))
    linear_combination -eqn
  have div : 2 ∣ k*Module.finrank ℚ K := by
    apply degree_of_power K hq t
    intro V vq units
    have nd : ¬(q:ℤ) ∣ (p:ℤ) := by exact_mod_cast (Nat.prime_dvd_prime_iff_eq hq hp).not.mpr qp
    have pp : V (p:K)=1 := by simpa only [Int.cast_natCast] using units p nd
    have v : V (d:K)=(V (q:K))^k := by
      simp only [d,Int.cast_mul,Int.cast_pow,Int.cast_natCast,map_mul,map_pow,units u qu,mul_one]
    have kn : k≠0 := by obtain ⟨j,h⟩ := odd; omega
    have dv : V (d:K)<1 := v ▸ pow_lt_one₀ zero_le vq kn
    have zv : (V (d:K))*(V z)=(V t)^2 := by
      simpa only [map_mul,map_pow,units e qe,one_mul] using congrArg V dz
    have zpos : 0<V z := lt_of_le_of_ne zero_le ((_root_.map_ne_zero V).mpr zn).symm
    have sm : (V t)^2<V z := by rw [← zv]; simpa only [one_mul] using mul_lt_mul_of_pos_right dv zpos
    rw [← zv,balanced hp hp5 V pp t z zn sm ferm,mul_one,v]
  exact (Nat.coprime_two_left.mpr odd).dvd_of_dvd_mul_left div

/-- Irreducibility in every good fiber with a numerator prime of positive
odd order. Both signs of the conic parameter are allowed. -/
theorem coefficient_irreducible {p q k : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hq : q.Prime) (qp : q≠p)
    (odd : Odd k) (u e : ℤ) (qu : ¬(q:ℤ) ∣ u) (qe : ¬(q:ℤ) ∣ e)
    (pd : ¬(p:ℤ) ∣ (q:ℤ)^k*u) (pe : ¬(p:ℤ) ∣ e) :
    Irreducible ((residual (p-2) ((q:ℤ)^k*u) e).map (Int.castRingHom ℚ)) := by
  let n := p-2
  let d := (q:ℤ)^k*u
  let F := (residual n d e).map (Int.castRingHom ℚ)
  have dn : d≠0 := fun h => pd (show (p:ℤ) ∣ d by rw [h]; exact dvd_zero _)
  have en : e≠0 := fun h => pe (h ▸ dvd_zero _)
  have hn : 0<n := by dsimp [n]; omega
  have fd : F.natDegree=2*n := (natDegree_map_eq_of_injective (f := Int.castRingHom ℚ)
    (Int.cast_injective (α := ℚ)) _).trans (pencil_coefficients n hn d e dn en).1
  have pos : 0<F.natDegree := by omega
  obtain ⟨g,ig,dvd⟩ := exists_irreducible_of_natDegree_pos pos
  let _ : Fact (Irreducible g) := ⟨ig⟩
  let L := AdjoinRoot g
  let t := AdjoinRoot.root g
  have gpos := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ig)
  have choice := pencil_factor_choices hp hp5 d e pd pe g gpos dvd
  have zr : aeval t (residual n d e)=0 := by
    have z : AdjoinRoot.mk g F=0 := AdjoinRoot.mk_eq_zero.mpr dvd
    change AdjoinRoot.mk g ((residual n d e).map (algebraMap ℤ ℚ))=0 at z
    rw [← AdjoinRoot.aeval_eq,aeval_map_algebraMap] at z
    exact z
  have even := degree_even hp hp5 hq qp odd u e qu qe L t zr
  have dim : Module.finrank ℚ L=g.natDegree := finrank_quotient_span_eq_natDegree
  have od : Odd n := by have h := hp.odd_of_ne_two (by omega); obtain ⟨j,hj⟩ := h; exact ⟨j-1,by dsimp [n]; omega⟩
  have whole : g.natDegree=2*n := choice.resolve_left (fun h => (Nat.not_even_iff_odd.mpr od) (even_iff_two_dvd.mpr (by rwa [dim,h] at even)))
  exact (associated_of_dvd_of_natDegree_le dvd (fun z => by simp [z] at pos) (by rw [whole,fd])).irreducible ig

#print axioms coefficient_irreducible
#print axioms degree_even
end FermatTwoCuspLocal
