import frey_mazur.formal.Metric

set_option autoImplicit false
noncomputable section
namespace Coleman.Blocks
open Matrix Module Coleman.Metric
variable {n r : ℕ} {R S : Type} [Ring R] [Ring S]

abbrev W (n : ℕ) := Fin 4 → Fin n → ℝ
abbrev Op (n : ℕ) := Module.End ℝ (W n)
abbrev Tag := Fin 16
abbrev Axis := Fin 4
def ij : Tag ≃ Axis × Axis := (finCongr (show 16 = 4*4 by decide)).trans finProdFinEquiv.symm
def dst (k : Tag) := (ij k).1
def src (k : Tag) := (ij k).2

def B (n : ℕ) : LinearMap.BilinForm ℝ (W n) :=
  LinearMap.mk₂ ℝ (fun x y : W n => ∑ a, ∑ i, x a i * y a i)
    (by intros; simp [add_mul,Finset.sum_add_distrib])
    (by intros; simp [mul_assoc,Finset.mul_sum])
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_left_comm])

theorem Bsq (x : W n) : B n x x = ∑ a, ∑ i, x a i ^ 2 := by
  simp only [B,LinearMap.mk₂_apply,sq]

theorem positive (x : W n) (h : x ≠ 0) : 0 < B n x x := by
  obtain ⟨a,i,hi⟩ : ∃ a i, x a i ≠ 0 := by
    by_contra! e
    exact h (funext fun a => funext fun i => e a i)
  rw [Bsq]
  exact (sq_pos_of_ne_zero hi).trans_le
    ((Finset.single_le_sum (f := fun j => x a j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun b => ∑ j, x b j ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)))

def single (k : Tag) : Sq n →ₗ[ℝ] Op n :=
  LinearMap.mk₂ ℝ (fun z x a => if a = dst k then Matrix.toLin' z (x (src k)) else 0)
    (by intros; funext a; split_ifs <;> simp_all)
    (by intros; funext a; split_ifs <;> simp_all)
    (by intros; funext a; split_ifs <;> simp_all [Matrix.mulVec_add])
    (by intros; funext a; split_ifs <;> simp_all)

def assemble (v : Tag → Sq n) : Op n := ∑ k, single k (v k)

theorem entry (v : Tag → Sq n) (x : W n) (a : Axis) :
    assemble v x a = ∑ b, Matrix.toLin' (v (ij.symm (a,b))) (x b) := by
  unfold assemble
  rw [← Equiv.sum_comp ij.symm]
  simp only [Fintype.sum_prod_type,LinearMap.sum_apply,Finset.sum_apply,single,
    LinearMap.mk₂_apply,dst,src,Equiv.apply_symm_apply,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

def unit (a : Axis) (i : Fin n) : W n := Pi.single a (Pi.single i 1)

theorem column (v : Tag → Sq n) (b : Axis) (j : Fin n) (a : Axis) (i : Fin n) :
    assemble v (unit b j) a i = v (ij.symm (a,b)) i j := by
  rw [entry,Finset.sum_eq_single b]
  · simp [unit,Matrix.toLin'_apply,Matrix.mulVec_single]
  · intro c _ hc
    simp [unit, Pi.single_eq_of_ne hc]
  · simp

theorem injective : Function.Injective (assemble (n := n)) := by
  intro v w h
  funext k
  apply Matrix.ext
  intro i j
  obtain ⟨⟨a,b⟩,rfl⟩ := ij.symm.surjective k
  rw [← column v b j a i,← column w b j a i,h]

def index (n : ℕ) : Fin (4*n) ≃ Axis × Fin n := finProdFinEquiv.symm
def vectors (n : ℕ) (k : Fin (4*n)) := unit ((index n k).1) ((index n k).2)

theorem norm_unit (a : Axis) (i : Fin n) : B n (unit a i) (unit a i) = 1 := by
  rw [Bsq,Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single i]
    · simp [unit]
    · intro j _ h
      simp [unit,Pi.single_eq_of_ne h]
    · simp
  · intro b _ h
    simp [unit,Pi.single_eq_of_ne h]
  · simp

theorem column_energy (v : Tag → Sq n) (b : Axis) :
    ∑ j, B n (assemble v (unit b j)) (assemble v (unit b j)) =
      ∑ a, hs (v (ij.symm (a,b))) := by
  simp only [Bsq,column]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem total (v : Tag → Sq n) :
    ∑ j, B n (assemble v (vectors n j)) (assemble v (vectors n j)) = ∑ k, hs (v k) := by
  rw [← Equiv.sum_comp (index n).symm,← Equiv.sum_comp ij.symm]
  simp only [vectors,Fintype.sum_prod_type,Equiv.apply_symm_apply,column_energy]
  exact Finset.sum_comm

#print axioms positive
#print axioms injective
#print axioms total

variable (b : Basis (Fin r) ℤ R) (w : R →+* Sq n)

/-- Extend an action of the integral endomorphism ring to rational coordinates. -/
def extQ : RatSpace r →+ Sq n where
  toFun y := ∑ j, (y j : ℝ) • w (b j)
  map_zero' := by simp
  map_add' y z := by simp [add_smul,Finset.sum_add_distrib]

theorem extQ_rat (u : R) : extQ b w (rat b u) = w u := by
  change (∑ j, ((b.coord j u : ℚ) : ℝ) • w (b j)) = w u
  simp only [Rat.cast_intCast,Int.cast_smul_eq_zsmul,← map_zsmul,← map_sum]
  exact congrArg w (b.sum_repr u)

def block (k : Tag) : RatSpace r →+ Op n := (single k).toAddMonoidHom.comp (extQ b w)

theorem scale (k : Tag) (t : ℚ) (y : RatSpace r) :
    block b w k (t • y) = (t : ℝ) • block b w k y := by
  change single k (extQ b w (t • y)) = (t : ℝ) • single k (extQ b w y)
  rw [← map_smul]
  exact congrArg (single k) (by simp [extQ,smul_eq_mul,mul_smul,Finset.smul_sum])

theorem decompose (u : Tag → R) :
    assemble (w ∘ u) = ∑ k, block b w k (rat b (u k)) := by
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (single k) (extQ_rat b w (u k)).symm

theorem metric {T : R →+ ℤ} {dag : R →+ R} (H : Orth T dag w)
    {c : ℕ} (hc : 4*n ≤ c) :
    Local.Metric (rat b) (norm2 T dag) (B n) (block b w) c := by
  refine Local.Metric.make (4*n) (vectors n) hc (fun _ => norm_unit _ _) ?_
  intro u
  dsimp only
  rw [← decompose,total,Nat.cast_sum]
  exact Finset.sum_congr rfl (fun k _ => (cast_norm H (u k)).symm)

#print axioms extQ_rat
#print axioms metric
end Coleman.Blocks
end
