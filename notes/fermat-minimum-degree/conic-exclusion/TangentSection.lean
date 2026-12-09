import CuspTangentPower
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.AdjoinRoot

namespace FermatTangentSection
open Polynomial FermatCuspTangentPower

/-- The section in the parameter t=y-1 for A*t^h=M*(B*x+C). -/
noncomputable def sectionPoly (p h M : ℕ) (A B C₀ : ℤ) : ℚ[X] :=
  (C (A:ℚ)*X^h-C ((M:ℚ)*C₀))^p+
    C (((M:ℚ)*B)^p)*((X+1)^p-1)

theorem section_degree {p h M : ℕ} (hp : 0 < p) (hh : 2 ≤ h)
    {A B C₀ : ℤ} (ha : A ≠ 0) : (sectionPoly p h M A B C₀).natDegree=h*p := by
  let f : ℚ[X] := C (A:ℚ)*X^h-C ((M:ℚ)*C₀)
  let g : ℚ[X] := (X+1)^p-1
  have fdeg : f.natDegree=h := by
    rw [show f=C (A:ℚ)*X^h-C ((M:ℚ)*C₀) from rfl,natDegree_sub_C,natDegree_C_mul_X_pow _ _ (by exact_mod_cast ha)]
  have gdeg : g.natDegree=p := by
    change (((X+C (1:ℚ))^p)-C 1).natDegree=p
    rw [natDegree_sub_C,natDegree_pow,natDegree_add_C,natDegree_X,mul_one]
  have big : (C (((M:ℚ)*B)^p)*g).natDegree < (f^p).natDegree := by
    rw [natDegree_pow,fdeg]
    exact (natDegree_C_mul_le ..).trans_lt (gdeg ▸ (by nlinarith : p<p*h))
  exact (natDegree_add_eq_left_of_natDegree_lt big).trans (by rw [natDegree_pow,fdeg,Nat.mul_comm])

private def xcoeff (B : ℤ) (ij : ℕ × ℕ) := if ij=(1,0) then B else 0

private theorem linear_poly {L : Type*} [Field L] [CharZero L] {h : ℕ} (hh : 0<h)
    (B C₀ : ℤ) (x t : L) : poly h C₀ (xcoeff B) x t = C₀+B*x := by
  have mem : (1,0) ∈ terms h := by simp [terms]; omega
  unfold poly tail
  congr 1
  rw [Finset.sum_eq_single_of_mem (1,0) mem]
  · simp [xcoeff]
  · intro i _ ne; simp [xcoeff,ne]

/-- Irreducibility over Q of a moving degree-hp section. Coprime adjusted
multiplicities of the deformation primes force one point of full degree. -/
theorem section_irreducible {p h M : ℕ} (hp : p.Prime) (hh : 2 ≤ h) (nz : M ≠ 0)
    {A B C₀ : ℤ} (ha : A ≠ 0) (hb : B ≠ 0) (T : Finset ℕ) (divs : T ⊆ M.primeFactors)
    (units : ∀ q ∈ T, ¬(q:ℤ) ∣ A ∧ ¬(q:ℤ) ∣ C₀)
    (deep : p ∈ T → h < M.factorization p*(p-1))
    (cop : Nat.Coprime (h*p) (T.gcd fun q => M.factorization q + (if q=p then h else 0))) :
    Irreducible (sectionPoly p h M A B C₀) := by
  classical
  let F := sectionPoly p h M A B C₀
  have deg : F.natDegree=h*p := section_degree hp.pos hh ha
  have pos : 0<F.natDegree := deg ▸ Nat.mul_pos (by omega) hp.pos
  obtain ⟨g,ig,dvd⟩ := exists_irreducible_of_natDegree_pos pos
  let : Fact (Irreducible g) := ⟨ig⟩
  let K := AdjoinRoot g
  let t := AdjoinRoot.root g
  let x : K := ((A:K)*t^h-(M:K)*C₀)/((M:K)*B)
  have nb : (M:K)*(B:K) ≠ 0 := mul_ne_zero (by exact_mod_cast nz) (by exact_mod_cast hb)
  have root : aeval t F=0 := (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_eq_zero.mpr dvd)
  have ev : ((A:K)*t^h-(M:K)*C₀)^p+((M:K)*B)^p*((t+1)^p-1)=0 := by
    simpa [F,sectionPoly] using root
  have ferm : x^p+(t+1)^p=1 := by
    apply (eq_sub_iff_add_eq).mp
    dsimp only [x]; rw [div_pow,div_eq_iff (pow_ne_zero _ nb)]
    linear_combination ev
  have aux : (A:K)*t^h=(M:K)*((C₀:K)+(B:K)*x) := by
    have xv : x*((M:K)*B)=(A:K)*t^h-(M:K)*C₀ := div_mul_cancel₀ _ nb
    linear_combination -xv
  have slopes (e : p ∈ T) : h<M.factorization p*(p-1) ∧ 0*h<M.factorization p*(p-0) := by
    have k := (hp.dvd_iff_one_le_factorization nz).mp (Nat.dvd_of_mem_primeFactors (divs e))
    exact ⟨deep e,by simpa using Nat.mul_pos k hp.pos⟩
  have z : poly (h-1) 0 (fun _ => 0) x t = 0 := by simp [poly,tail]
  have degreeDiv := coefficient_degree hp (by omega : 0<h) (r := 0) (Nat.zero_le _) hp.pos nz T
    divs A C₀ 0 (xcoeff B) (fun _ => 0) units slopes K x (t+1) (Or.inr rfl) ferm
    (by simpa [linear_poly (by omega : 0<h),z] using aux)
  rw [Nat.sub_zero] at degreeDiv
  have full := cop.dvd_of_dvd_mul_left degreeDiv
  have dim : Module.finrank ℚ K = g.natDegree := finrank_quotient_span_eq_natDegree
  apply (associated_of_dvd_of_natDegree_le dvd (fun z => by simp [z] at pos) ?_).irreducible ig
  rw [deg,← dim]
  exact Nat.le_of_dvd Module.finrank_pos full

#print axioms section_irreducible
end FermatTangentSection
