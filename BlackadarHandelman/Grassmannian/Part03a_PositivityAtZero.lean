import BlackadarHandelman.Grassmannian.Part01_AtlasAndSmoothLift
import BlackadarHandelman.Grassmannian.Part02_ChernWeil
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-!
# Strict Positivity of the Top Chern Form `c_m(1 - P)^k` on `Gr(k, k + m)`

This module proves that on every affine chart `chartPerm σ` of `Gr(k, k + m)` (for `0 < k`, `0 < m`),
the top Chern form `wedgePow (chernForm (fun Z => 1 - chartPermVal σ Z) m) k` evaluated on the
standard real orientation basis `stdBasis k m` has strictly positive real part at every point
`Z : E_chart k m`.
-/

open scoped Matrix.Norms.Elementwise Matrix BigOperators Topology ComplexOrder
open Filter Set ContinuousLinearMap BlackadarHandelman.ChernWeil

namespace BlackadarHandelman.Grassmannian

/-- Uniform abbreviation for scalar `p`-forms on a real normed space `E`, ensuring consistent
`NormedSpace ℝ E` instance synthesis (especially on `E_chart k m`). -/
abbrev Alt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) :=
  ContinuousAlternatingMap ℝ E ℂ (Fin p)

/-! ### 1. Standard Real Orientation Basis `stdBasis` -/

/-- Standard real orientation basis of `E_chart k m` (`(dx_{a,j}, dy_{a,j})` pairs). -/
def stdBasis (k m : ℕ) (idx : Fin (2 * m * k)) : E_chart k m :=
  let p := idx.val / 2
  let a := p / k
  let j := p % k
  CStarMatrix.ofMatrix fun a' j' =>
    if a'.val = a ∧ j'.val = j then
      if idx.val % 2 = 0 then (1 : ℂ) else Complex.I
    else 0

lemma stdBasis_apply (k m : ℕ) (idx : Fin (2 * m * k)) (a' : Fin m) (j' : Fin k) :
    stdBasis k m idx a' j' =
      if a'.val = (idx.val / 2) / k ∧ j'.val = (idx.val / 2) % k then
        if idx.val % 2 = 0 then (1 : ℂ) else Complex.I
      else 0 := rfl

private lemma fin_idx_bounds {k m : ℕ} (idx : Fin (2 * m * k)) :
    (idx.val / 2) / k < m ∧ (idx.val / 2) % k < k := by
  have hk : 0 < k := by
    by_contra h; have hk0 : k = 0 := by omega
    subst hk0; simp at idx; exact idx.elim0
  have hlt : idx.val / 2 < m * k := by
    have h1 : idx.val < 2 * (m * k) := by simpa [mul_assoc] using idx.isLt
    omega
  exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt _ hk⟩

private lemma pair_idx_lt {k m : ℕ} (a : Fin m) (j : Fin k) :
    2 * (a.val * k + j.val) + 1 < 2 * m * k := by
  have ha : a.val + 1 ≤ m := a.isLt; have hj : j.val < k := j.isLt
  have h1 : a.val * k + j.val < m * k := by nlinarith
  have h2 : 2 * m * k = 2 * (m * k) := by ring
  omega

/-- Linear equivalence between `E_chart k m` and `Fin (2 * m * k) → ℝ` matching `stdBasis`. -/
noncomputable def stdBasis_repr (k m : ℕ) : E_chart k m ≃ₗ[ℝ] (Fin (2 * m * k) → ℝ) where
  toFun Z idx :=
    let h := fin_idx_bounds idx
    if idx.val % 2 = 0 then (Z ⟨(idx.val / 2) / k, h.1⟩ ⟨(idx.val / 2) % k, h.2⟩).re
    else (Z ⟨(idx.val / 2) / k, h.1⟩ ⟨(idx.val / 2) % k, h.2⟩).im
  map_add' Z W := by
    ext idx; change (if idx.val % 2 = 0 then (Z _ _ + W _ _).re else (Z _ _ + W _ _).im) = _
    by_cases h : idx.val % 2 = 0 <;> simp [h]
  map_smul' r Z := by
    ext idx; change (if idx.val % 2 = 0 then ((r : ℂ) * Z _ _).re else ((r : ℂ) * Z _ _).im) = _
    by_cases h : idx.val % 2 = 0 <;> simp [h]
  invFun c := CStarMatrix.ofMatrix fun a j =>
    (c ⟨2 * (a.val * k + j.val), by have := pair_idx_lt a j; omega⟩ : ℂ) +
      (c ⟨2 * (a.val * k + j.val) + 1, pair_idx_lt a j⟩ : ℂ) * Complex.I
  left_inv Z := by
    ext a j
    have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by subst h; exact j.elim0)
    let idx0 : Fin (2 * m * k) := ⟨2 * (a.val * k + j.val), by have := pair_idx_lt a j; omega⟩
    let idx1 : Fin (2 * m * k) := ⟨2 * (a.val * k + j.val) + 1, pair_idx_lt a j⟩
    have hdiv0 : idx0.val / 2 = a.val * k + j.val := by dsimp [idx0]; omega
    have hdiv1 : idx1.val / 2 = a.val * k + j.val := by dsimp [idx1]; omega
    have hmod0 : idx0.val % 2 = 0 := by dsimp [idx0]; omega
    have hmod1 : idx1.val % 2 = 1 := by dsimp [idx1]; omega
    have hq : (a.val * k + j.val) / k = a.val := by
      rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]
    have hr : (a.val * k + j.val) % k = j.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have ha0 : (⟨idx0.val / 2 / k, (fin_idx_bounds idx0).1⟩ : Fin m) = a := by ext; simp [hdiv0, hq]
    have hj0 : (⟨idx0.val / 2 % k, (fin_idx_bounds idx0).2⟩ : Fin k) = j := by ext; simp [hdiv0, hr]
    have ha1 : (⟨idx1.val / 2 / k, (fin_idx_bounds idx1).1⟩ : Fin m) = a := by ext; simp [hdiv1, hq]
    have hj1 : (⟨idx1.val / 2 % k, (fin_idx_bounds idx1).2⟩ : Fin k) = j := by ext; simp [hdiv1, hr]
    change (((if idx0.val % 2 = 0 then (Z ⟨idx0.val / 2 / k, (fin_idx_bounds idx0).1⟩ ⟨idx0.val / 2 % k, (fin_idx_bounds idx0).2⟩).re
        else (Z ⟨idx0.val / 2 / k, (fin_idx_bounds idx0).1⟩ ⟨idx0.val / 2 % k, (fin_idx_bounds idx0).2⟩).im : ℝ) : ℂ) +
      ((if idx1.val % 2 = 0 then (Z ⟨idx1.val / 2 / k, (fin_idx_bounds idx1).1⟩ ⟨idx1.val / 2 % k, (fin_idx_bounds idx1).2⟩).re
        else (Z ⟨idx1.val / 2 / k, (fin_idx_bounds idx1).1⟩ ⟨idx1.val / 2 % k, (fin_idx_bounds idx1).2⟩).im : ℝ) : ℂ) * Complex.I) = Z a j
    rw [hmod0, hmod1, ha0, hj0, ha1, hj1]; simp [Complex.re_add_im]
  right_inv c := by
    ext idx
    have hk : 0 < k := by
      by_contra h; have hk0 : k = 0 := by omega
      subst hk0; simp at idx; exact idx.elim0
    have hdiv_mod : (idx.val / 2) / k * k + (idx.val / 2) % k = idx.val / 2 := by
      rw [mul_comm]; exact Nat.div_add_mod (idx.val / 2) k
    by_cases hev : idx.val % 2 = 0
    · have hidx : (⟨2 * ((idx.val / 2) / k * k + (idx.val / 2) % k), by have := idx.isLt; omega⟩ : Fin (2 * m * k)) = idx := by
        ext; dsimp; omega
      change (if idx.val % 2 = 0 then ((c ⟨2 * ((idx.val / 2) / k * k + (idx.val / 2) % k), _⟩ : ℂ) +
        (c ⟨2 * ((idx.val / 2) / k * k + (idx.val / 2) % k) + 1, _⟩ : ℂ) * Complex.I).re else _) = c idx
      simp [hev, hidx]
    · have hidx : (⟨2 * ((idx.val / 2) / k * k + (idx.val / 2) % k) + 1, by have := idx.isLt; omega⟩ : Fin (2 * m * k)) = idx := by
        ext; dsimp; omega
      change (if idx.val % 2 = 0 then _ else ((c ⟨2 * ((idx.val / 2) / k * k + (idx.val / 2) % k), _⟩ : ℂ) +
        (c ⟨2 * ((idx.val / 2) / k * k + (idx.val / 2) % k) + 1, _⟩ : ℂ) * Complex.I).im) = c idx
      simp [hev, hidx]

/-- `stdBasis k m` as an `ℝ`-basis of `E_chart k m`. -/
noncomputable def stdBasis_basis (k m : ℕ) : Module.Basis (Fin (2 * m * k)) ℝ (E_chart k m) :=
  Module.Basis.ofRepr ((stdBasis_repr k m).trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (2 * m * k))).symm)

lemma stdBasis_basis_apply (k m : ℕ) (idx : Fin (2 * m * k)) :
    stdBasis_basis k m idx = stdBasis k m idx := by
  ext a j
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by subst h; exact j.elim0)
  have hdiv_mod : (idx.val / 2) / k * k + (idx.val / 2) % k = idx.val / 2 := by
    rw [mul_comm]; exact Nat.div_add_mod (idx.val / 2) k
  change ((Finsupp.single idx (1 : ℝ) ⟨2 * (a.val * k + j.val), by have := pair_idx_lt a j; omega⟩ : ℝ) : ℂ) +
      ((Finsupp.single idx (1 : ℝ) ⟨2 * (a.val * k + j.val) + 1, pair_idx_lt a j⟩ : ℝ) : ℂ) * Complex.I =
    stdBasis k m idx a j
  rw [stdBasis_apply]
  by_cases ha : a.val = (idx.val / 2) / k ∧ j.val = (idx.val / 2) % k
  · have hp : a.val * k + j.val = idx.val / 2 := by rw [ha.1, ha.2, hdiv_mod]
    by_cases hev : idx.val % 2 = 0
    · have h0 : (⟨2 * (a.val * k + j.val), by have := pair_idx_lt a j; omega⟩ : Fin (2 * m * k)) = idx := by ext; dsimp; omega
      have h1 : (⟨2 * (a.val * k + j.val) + 1, pair_idx_lt a j⟩ : Fin (2 * m * k)) ≠ idx := by
        intro hc; have := congrArg Fin.val hc; dsimp at this; omega
      rw [h0, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1]; simp [ha, hev]
    · have h0 : (⟨2 * (a.val * k + j.val), by have := pair_idx_lt a j; omega⟩ : Fin (2 * m * k)) ≠ idx := by
        intro hc; have := congrArg Fin.val hc; dsimp at this; omega
      have h1 : (⟨2 * (a.val * k + j.val) + 1, pair_idx_lt a j⟩ : Fin (2 * m * k)) = idx := by ext; dsimp; omega
      rw [h1, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h0]; simp [ha, hev]
  · have hne : a.val * k + j.val ≠ idx.val / 2 := by
      intro heq; apply ha
      exact ⟨by rw [← heq, mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero],
             by rw [← heq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]⟩
    have h0 : (⟨2 * (a.val * k + j.val), by have := pair_idx_lt a j; omega⟩ : Fin (2 * m * k)) ≠ idx := by
      intro hc; have := congrArg Fin.val hc; dsimp at this; omega
    have h1 : (⟨2 * (a.val * k + j.val) + 1, pair_idx_lt a j⟩ : Fin (2 * m * k)) ≠ idx := by
      intro hc; have := congrArg Fin.val hc; dsimp at this; omega
    rw [Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1]; simp [ha]

/-! ### 2. Exterior Algebra Helpers (`wedgeList`, `wedgeSeq`, Interleaving, Determinant Pullback) -/

section ExteriorHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Construct a scalar 1-form from a continuous `ℝ`-linear functional `L : E →L[ℝ] ℂ`. -/
noncomputable def mkOneForm (L : E →L[ℝ] ℂ) : Alt E 1 :=
  { toFun := fun v => L (v 0)
    map_update_add' := fun _ i x y => by fin_cases i; simp [Function.update]
    map_update_smul' := fun _ i c x => by fin_cases i; simp [Function.update]
    map_eq_zero_of_eq' := fun _ i j _ hij => by fin_cases i; fin_cases j; exact absurd rfl hij
    cont := L.continuous.comp (continuous_apply 0) }

@[simp] lemma mkOneForm_apply (L : E →L[ℝ] ℂ) (v : Fin 1 → E) : mkOneForm L v = L (v 0) := rfl

/-- Iterated wedge product of `n` scalar 1-forms. -/
noncomputable def wedgeList : ∀ {n : ℕ}, (Fin n → Alt E 1) → Alt E n
  | 0, _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  | n + 1, u => wedgeAlt (wedgeList (fun i : Fin n => u i.castSucc)) (u (Fin.last n))

/-- `wedgeList u v = det (u_i (v_j))`. -/
lemma wedgeList_apply {n : ℕ} (u : Fin n → Alt E 1) (v : Fin n → E) :
    wedgeList u v = Matrix.det (Matrix.of fun i j : Fin n => u i (fun _ => v j)) := by
  induction n with
  | zero => simp [wedgeList, Matrix.det_isEmpty]
  | succ n ih =>
    rw [wedgeList, wedgeAlt_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin (n + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (wedgeList (fun i : Fin n => u i.castSucc) (fun i => v (σ (Fin.castAdd 1 i))) *
            u (Fin.last n) (fun j => v (σ (Fin.natAdd n j)))) =
        ∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign (σ * embedPermLeft (n := 1) τ) : ℤ) : ℂ) *
            ∏ i : Fin (n + 1), u i (fun _ => v ((σ * embedPermLeft (n := 1) τ) i)) := by
      intro σ
      rw [ih, ← Matrix.det_transpose, Matrix.det_apply, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro τ _
      rw [Fin.prod_univ_castSucc]
      simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul, map_mul,
        sign_embedPermLeft, Equiv.Perm.coe_mul, Function.comp_apply]
      have hcast : ∀ i : Fin n, embedPermLeft (n := 1) τ i.castSucc = Fin.castAdd 1 (τ i) := fun i => by
        rw [show i.castSucc = Fin.castAdd 1 i from Fin.ext rfl, embedPermLeft_castAdd]
      have hlast : embedPermLeft (n := 1) τ (Fin.last n) = Fin.last n := by
        rw [show Fin.last n = Fin.natAdd n (0 : Fin 1) from Fin.ext (by simp [Fin.last]), embedPermLeft_natAdd]
      have hu_last : u (Fin.last n) (fun j : Fin 1 => v (σ (Fin.natAdd n j))) =
          u (Fin.last n) (fun _ : Fin 1 => v (σ (Fin.last n))) := by congr 1; ext j; fin_cases j; rfl
      rw [hu_last, hlast]; simp_rw [hcast]; rw [Units.val_mul, Int.cast_mul]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    have hinner : ∀ τ : Equiv.Perm (Fin n),
        ∑ σ : Equiv.Perm (Fin (n + 1)),
          ((Equiv.Perm.sign (σ * embedPermLeft (n := 1) τ) : ℤ) : ℂ) *
            ∏ i : Fin (n + 1), u i (fun _ => v ((σ * embedPermLeft (n := 1) τ) i)) =
        ∑ σ : Equiv.Perm (Fin (n + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin (n + 1), u i (fun _ => v (σ i)) := fun τ =>
      Fintype.sum_equiv (Equiv.mulRight (embedPermLeft (n := 1) τ)) _ _ (fun _ => rfl)
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have hcancel : (((n.factorial * (1 : ℕ).factorial : ℝ)⁻¹ : ℝ) : ℂ) * (n.factorial : ℂ) = 1 := by
      simp only [Nat.factorial_one, Nat.cast_one, mul_one, Complex.ofReal_inv, Complex.ofReal_natCast]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')
    rw [hcancel, one_mul, ← Matrix.det_transpose, Matrix.det_apply]
    apply Finset.sum_congr rfl; intro σ _
    simp [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]

lemma wedgeList_perm {n : ℕ} (u : Fin n → Alt E 1) (σ : Equiv.Perm (Fin n)) :
    wedgeList (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • wedgeList u := by
  ext v
  rw [wedgeList_apply, ContinuousAlternatingMap.smul_apply, wedgeList_apply, smul_eq_mul]
  exact Matrix.det_permute σ (Matrix.of fun i j : Fin n => u i (fun _ => v j))

lemma wedgeList_eq_zero_of_eq {n : ℕ} (u : Fin n → Alt E 1)
    {i j : Fin n} (hij : i ≠ j) (heq : u i = u j) : wedgeList u = 0 := by
  ext v; rw [wedgeList_apply]
  exact Matrix.det_zero_of_row_eq hij (funext fun l => by simp [heq])

lemma wedgeList_cast {p q : ℕ} (h : p = q) (u : Fin p → Alt E 1) :
    castAlt h (wedgeList u) = wedgeList (fun i : Fin q => u (Fin.cast h.symm i)) := by
  subst h; rw [castAlt_rfl]; rfl

lemma wedgeList_append {p q : ℕ} (u : Fin p → Alt E 1) (w : Fin q → Alt E 1) :
    wedgeAlt (wedgeList u) (wedgeList w) = wedgeList (Fin.append u w) := by
  induction q with
  | zero =>
    rw [wedgeList, wedgeAlt_constOfIsEmpty_right, one_smul]
    ext v; rw [wedgeList_apply, wedgeList_apply]; congr 1; ext i j
    simp only [Matrix.of_apply]
    have hi : i = Fin.castAdd 0 i := Fin.ext rfl
    conv_rhs => rw [hi, Fin.append_left]
  | succ q ih =>
    rw [wedgeList]
    have hcast : wedgeAlt (wedgeList u) (wedgeAlt (wedgeList (fun i : Fin q => w i.castSucc)) (w (Fin.last q))) =
        castAlt (by omega : (p + q) + 1 = p + (q + 1))
          (wedgeAlt (wedgeAlt (wedgeList u) (wedgeList (fun i : Fin q => w i.castSucc))) (w (Fin.last q))) := by
      rw [wedgeAlt_assoc, castAlt_trans, castAlt_rfl]
    rw [hcast, ih, castAlt_rfl, wedgeList]
    congr 1
    · congr 1; funext i
      refine Fin.addCases (fun a => by simp [Fin.append_left, Fin.castSucc_castAdd])
        (fun b => by simp [Fin.append_right, Fin.castSucc_natAdd]) i
    · rw [show Fin.last (p.add q) = Fin.natAdd p (Fin.last q) from by ext; simp [Fin.last, Nat.add_eq],
        Fin.append_right]

/-- Iterated wedge product of `n` scalar `d`-forms. -/
noncomputable def wedgeSeq {d : ℕ} : ∀ {n : ℕ}, (Fin n → Alt E d) → Alt E (n * d)
  | 0, _ => castAlt (by simp) (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1)
  | n + 1, α => castAlt (by ring : n * d + d = (n + 1) * d)
      (wedgeAlt (wedgeSeq (fun i : Fin n => α i.castSucc)) (α (Fin.last n)))

lemma wedgeSeq_const {d : ℕ} (ω : Form E d) (n : ℕ) (x : E) :
    wedgeSeq (fun _ : Fin n => ω x) = wedgePow ω n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wedgeSeq, wedgePow, castForm, wedge, ih]

lemma wedgeSeq_smul {d : ℕ} {n : ℕ} (c : ℂ) (α : Fin n → Alt E d) :
    wedgeSeq (fun i => c • α i) = (c ^ n) • wedgeSeq α := by
  induction n with
  | zero => simp [wedgeSeq]
  | succ n ih =>
    simp only [wedgeSeq, ih, wedgeAlt_smul_left, wedgeAlt_smul_right, castAlt_smul, smul_smul, pow_succ, mul_comm]

lemma wedgeSeq_sum {ι : Type*} [Fintype ι] {d : ℕ} {n : ℕ} (α : Fin n → ι → Alt E d) :
    wedgeSeq (fun i => ∑ j : ι, α i j) = ∑ f : Fin n → ι, wedgeSeq (fun i => α i (f i)) := by
  induction n with
  | zero => simp only [wedgeSeq]; rw [Fintype.sum_unique]
  | succ n ih =>
    simp only [wedgeSeq]; rw [ih, wedgeAlt_sum_left]; simp_rw [wedgeAlt_sum_right, castAlt_sum]
    rw [← Fintype.sum_prod_type (fun p : (Fin n → ι) × ι =>
      castAlt (by ring : n * d + d = (n + 1) * d)
        (wedgeAlt (wedgeSeq (fun i : Fin n => α i.castSucc (p.1 i))) (α (Fin.last n) p.2)))]
    let e : (Fin n → ι) × ι ≃ (Fin (n + 1) → ι) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (fun i => f i.castSucc, f (Fin.last n))
        left_inv := fun ⟨f, x⟩ => Prod.ext (funext fun i => by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
        right_inv := fun f => funext fun i => Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.snoc_castSucc]) i }
    refine Fintype.sum_equiv e _ _ (fun ⟨f, x⟩ => ?_)
    dsimp [e]; congr 2
    · congr 1; funext i; rw [Fin.snoc_castSucc]
    · rw [Fin.snoc_last]

lemma wedgeSeq_one_eq_wedgeList {n : ℕ} (u : Fin n → Alt E 1) :
    castAlt (mul_one n) (wedgeSeq u) = wedgeList u := by
  induction n with
  | zero => simp [wedgeSeq, wedgeList]
  | succ n ih => simp only [wedgeSeq, wedgeList, castAlt_trans]; rw [← ih, EvenFormAlg.wedgeAlt_castAlt_left]

lemma wedgeSeq_wedgeList {k m : ℕ} (u : Fin k → Fin m → Alt E 1) :
    wedgeSeq (fun r : Fin k => wedgeList (u r)) =
      wedgeList (fun p : Fin (k * m) =>
        have hm : 0 < m := by
          by_contra h; have hm0 : m = 0 := by omega
          subst hm0; simp at p; exact p.elim0
        u ⟨p.val / m, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩ ⟨p.val % m, Nat.mod_lt _ hm⟩) := by
  induction k with
  | zero => ext v; simp [wedgeSeq, castAlt_apply, wedgeList_apply, Matrix.det_isEmpty]
  | succ k ih =>
    simp only [wedgeSeq]; rw [ih, wedgeList_append, wedgeList_cast]
    congr 1; funext p
    have hm : 0 < m := by
      by_contra h; have hm0 : m = 0 := by omega
      subst hm0; simp at p; exact p.elim0
    by_cases hlt : p.val < k * m
    · rw [show Fin.cast (by ring : (k + 1) * m = k * m + m) p = Fin.castAdd m ⟨p.val, hlt⟩ from rfl,
        Fin.append_left]; rfl
    · have hge : k * m ≤ p.val := by omega
      have hsub : p.val - k * m < m := by
        have hlt' : p.val < k * m + m := by simpa [add_mul, one_mul] using p.isLt
        omega
      rw [show Fin.cast (by ring : (k + 1) * m = k * m + m) p = Fin.natAdd (k * m) ⟨p.val - k * m, hsub⟩ from by ext; dsimp; omega,
        Fin.append_right]
      have hq : p.val / m = k := by
        have h1 := (Nat.le_div_iff_mul_le hm).mpr hge
        have h2 := Nat.div_lt_of_lt_mul (by nlinarith [p.isLt] : p.val < m * (k + 1))
        omega
      have hr : p.val % m = p.val - k * m := by have := Nat.div_add_mod p.val m; rw [hq, mul_comm] at this; omega
      congr 1 <;> ext <;> simp [Fin.last, hq, hr]

/-- `wedgeSeq (fun p => u p ∧ w p)` equals `wedgeList` of `(u 0, w 0, u 1, w 1, ...)`. -/
lemma wedgeSeq_pairs_eq_wedgeList {n : ℕ} (u w : Fin n → Alt E 1) :
    wedgeSeq (fun p : Fin n => wedgeAlt (u p) (w p)) =
      wedgeList (fun idx : Fin (n * 2) =>
        if idx.val % 2 = 0 then u ⟨idx.val / 2, by omega⟩ else w ⟨idx.val / 2, by omega⟩) := by
  have hpair : ∀ (a b : Alt E 1), wedgeAlt a b = wedgeList (fun t : Fin 2 => if t = 0 then a else b) := fun a b => by
    change wedgeAlt a b = wedgeAlt (wedgeList (fun t : Fin 1 => if t.castSucc = (0 : Fin 2) then a else b)) b
    congr 1; ext v; simp only [wedgeList_apply, Matrix.det_unique, Fin.default_eq_zero, Matrix.of_apply]
    congr 1; ext i; fin_cases i; rfl
  rw [show (fun p : Fin n => wedgeAlt (u p) (w p)) = fun p => wedgeList (fun t : Fin 2 => if t = 0 then u p else w p) from
    funext fun p => hpair (u p) (w p), wedgeSeq_wedgeList]
  congr 1; funext idx
  by_cases h : idx.val % 2 = 0
  · simp [h]
  · have h1 : idx.val % 2 = 1 := by omega
    simp [h1]

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (t + t - 1), by ring⟩
  · exact ⟨(2 * t + 1) * t, by simp; ring⟩

private lemma choose2_succ (n : ℕ) : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
  obtain ⟨a, ha⟩ := two_dvd_mul_pred n
  obtain ⟨b, hb⟩ := two_dvd_mul_pred (n + 1)
  simp only [Nat.add_sub_cancel] at hb
  rw [ha, hb, Nat.mul_div_right _ (by norm_num), Nat.mul_div_right _ (by norm_num)]
  have heq : 2 * (a + n) = 2 * b := by
    rw [mul_add, ← ha, ← hb]; cases n with | zero => simp | succ n => simp only [Nat.add_sub_cancel]; ring
  omega

private lemma choose2_mul (m k : ℕ) :
    k * (m * (m - 1) / 2) + m * m * (k * (k - 1) / 2) = m * k * (m * k - 1) / 2 := by
  obtain ⟨a, ha⟩ := two_dvd_mul_pred m
  obtain ⟨b, hb⟩ := two_dvd_mul_pred k
  obtain ⟨c, hc⟩ := two_dvd_mul_pred (m * k)
  rw [ha, hb, hc, Nat.mul_div_right _ (by norm_num), Nat.mul_div_right _ (by norm_num),
    Nat.mul_div_right _ (by norm_num)]
  have heq : 2 * (k * a + m * m * b) = 2 * c := by
    have h1 : 2 * (k * a + m * m * b) = k * (2 * a) + m * m * (2 * b) := by ring
    rw [h1, ← ha, ← hb, ← hc]
    cases m with
    | zero => simp
    | succ m =>
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have hpos : 1 ≤ (m + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos k)
        zify [hpos]; ring
  omega

/-- Interleaving identity for `n` pairs of `d`-forms:
`⋀_{i=0}^{n-1} (u_i ∧ w_i) = (-1)^{d^2 * n(n-1)/2} · (⋀_i u_i) ∧ (⋀_i w_i)`. -/
lemma wedgeSeq_interleave {d : ℕ} {n : ℕ} (u w : Fin n → Alt E d) :
    castAlt (by ring : n * (d + d) = n * d + n * d)
      (wedgeSeq (fun i => wedgeAlt (u i) (w i))) =
      ((-1 : ℂ) ^ (d * d * (n * (n - 1) / 2))) • wedgeAlt (wedgeSeq u) (wedgeSeq w) := by
  induction n with
  | zero =>
    simp only [Nat.zero_sub, mul_zero, Nat.zero_div, pow_zero, one_smul, wedgeSeq,
      castAlt_trans, EvenFormAlg.wedgeAlt_castAlt_left, EvenFormAlg.wedgeAlt_castAlt_right,
      wedgeAlt_constOfIsEmpty_left, one_smul]
  | succ n ih =>
    simp only [wedgeSeq, castAlt_trans]
    let U := wedgeSeq (fun i : Fin n => u i.castSucc)
    let W := wedgeSeq (fun i : Fin n => w i.castSucc)
    let a := u (Fin.last n); let b := w (Fin.last n)
    have ih' : wedgeSeq (fun i : Fin n => wedgeAlt (u i.castSucc) (w i.castSucc)) =
        castAlt (by ring : n * d + n * d = n * (d + d))
          (((-1 : ℂ) ^ (d * d * (n * (n - 1) / 2))) • wedgeAlt U W) := by
      rw [← ih, castAlt_trans, castAlt_rfl]
    rw [ih', EvenFormAlg.wedgeAlt_castAlt_left, castAlt_trans, wedgeAlt_smul_left, castAlt_smul]
    have hstep : castAlt (by ring : (n * d + n * d) + (d + d) = (n + 1) * d + (n + 1) * d)
        (wedgeAlt (wedgeAlt U W) (wedgeAlt a b)) =
        ((-1 : ℂ) ^ (n * d * d)) •
          wedgeAlt (castAlt (by ring : n * d + d = (n + 1) * d) (wedgeAlt U a))
                   (castAlt (by ring : n * d + d = (n + 1) * d) (wedgeAlt W b)) := by
      rw [EvenFormAlg.wedgeAlt_castAlt_left, EvenFormAlg.wedgeAlt_castAlt_right, castAlt_trans]
      have h1 : wedgeAlt (wedgeAlt U W) (wedgeAlt a b) =
          castAlt (by omega : ((n * d + n * d) + d) + d = (n * d + n * d) + (d + d))
            (wedgeAlt (wedgeAlt (wedgeAlt U W) a) b) := by symm; rw [wedgeAlt_assoc, castAlt_trans, castAlt_rfl]
      have h2 := wedgeAlt_assoc U W a
      have h3 := wedgeAlt_comm W a
      have h4 : wedgeAlt U (wedgeAlt a W) =
          castAlt (by omega : (n * d + d) + n * d = n * d + (d + n * d)) (wedgeAlt (wedgeAlt U a) W) := by
        symm; rw [wedgeAlt_assoc, castAlt_trans, castAlt_rfl]
      have h5 := wedgeAlt_assoc (wedgeAlt U a) W b
      rw [h1, h2, h3, wedgeAlt_smul_right, EvenFormAlg.wedgeAlt_castAlt_right, h4,
        castAlt_trans, castAlt_smul, castAlt_trans, wedgeAlt_smul_left,
        castAlt_smul, castAlt_trans, EvenFormAlg.wedgeAlt_castAlt_left, h5,
        castAlt_trans, castAlt_trans]
    rw [hstep, smul_smul, ← pow_add]
    congr 2
    have hexp : d * d * (n * (n - 1) / 2) + n * d * d = d * d * ((n + 1) * n / 2) := by
      rw [← choose2_succ n]; ring
    simpa [Nat.add_sub_cancel] using hexp

/-- Evaluating an alternating `n`-form on the image of a basis `b` under a linear map `L`
multiplies by `LinearMap.det L`. -/
lemma alt_map_linearMap_basis {n : ℕ} (ω : Alt E n)
    (b : Module.Basis (Fin n) ℝ E) (L : E →ₗ[ℝ] E) :
    ω (fun i => L (b i)) = ((LinearMap.det L : ℝ) : ℂ) * ω b := by
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b b L
  have hLb : ∀ i : Fin n, L (b i) = ∑ j : Fin n, M j i • b j := fun i => by
    have := LinearMap.toMatrix_mulVec_repr b b L (b i)
    have hrepr : (⇑(b.repr (b i)) : Fin n → ℝ) = Pi.single i 1 := by
      ext j; simp only [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hrepr] at this
    calc L (b i) = ∑ j : Fin n, (b.repr (L (b i)) j) • b j := (b.sum_repr (L (b i))).symm
      _ = ∑ j : Fin n, (M.mulVec (Pi.single i 1) j) • b j :=
          Finset.sum_congr rfl fun j _ => congrArg (· • b j) (congrFun this j).symm
      _ = ∑ j : Fin n, M j i • b j :=
          Finset.sum_congr rfl fun j _ => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsum : ω (fun i => L (b i)) =
      ∑ f : Fin n → Fin n, (∏ i : Fin n, M (f i) i) • ω (fun i => b (f i)) := by
    rw [show (fun i => L (b i)) = fun i => ∑ j ∈ (Finset.univ : Finset (Fin n)), M j i • b j from funext hLb]
    change ω.toMultilinearMap (fun i => ∑ j ∈ (Finset.univ : Finset (Fin n)), M j i • b j) = _
    rw [MultilinearMap.map_sum_finset]; simp only [Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun f _ => ω.toMultilinearMap.map_smul_univ (fun i => M (f i) i) (fun i => b (f i))
  rw [hsum]
  rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun f _ hne => by
    by_contra hni; simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij, hne'⟩ := hni
    exact hne (by rw [ω.map_eq_zero_of_eq _ (by simp [hij]) hne', smul_zero]))]
  have hbij : (∑ f ∈ Finset.univ.filter Function.Injective, (∏ i : Fin n, M (f i) i) • ω (fun i => b (f i))) =
      ∑ σ : Equiv.Perm (Fin n), (∏ i : Fin n, M (σ i) i) • ω (fun i => b (σ i)) :=
    Finset.sum_bij'
      (fun f hf => Equiv.ofBijective f ((Finite.injective_iff_bijective).mp (Finset.mem_filter.mp hf).2))
      (fun σ _ => (σ : Fin n → Fin n)) (fun _ _ => Finset.mem_univ _)
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩)
      (fun _ _ => rfl) (fun σ _ => Equiv.ext fun _ => rfl) (fun _ _ => rfl)
  rw [hbij]
  have hperm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, M (σ i) i) • ω (fun i => b (σ i)) =
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i : ℂ) * ω b := fun σ => by
    change (∏ i : Fin n, M (σ i) i) • ω (⇑b ∘ ⇑σ) = _
    rw [alt_map_perm ω b σ, Complex.real_smul, Units.smul_def, zsmul_eq_mul]; push_cast; ring
  simp_rw [hperm]; rw [← Finset.sum_mul]; congr 1
  rw [← LinearMap.det_toMatrix b L, Matrix.det_apply]; push_cast
  exact Finset.sum_congr rfl fun σ _ => by simp [M, Units.smul_def, zsmul_eq_mul]

/-- The real determinant of an invertible `ℂ`-linear endomorphism is strictly positive. -/
lemma det_restrictScalars_pos {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (T : V →ₗ[ℂ] V) (hinv : ∃ S : V →ₗ[ℂ] V, S.comp T = LinearMap.id) :
    0 < LinearMap.det (T.restrictScalars ℝ) := by
  have : Module.Free ℂ V := Module.Free.of_divisionRing ℂ V
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  apply Complex.normSq_pos.mpr
  obtain ⟨S, hST⟩ := hinv; intro h0
  have h1 : LinearMap.det S * LinearMap.det T = 1 := by rw [← LinearMap.det_comp, hST, LinearMap.det_id]
  rw [h0, mul_zero] at h1; exact zero_ne_one h1

end ExteriorHelpers

/-! ### 3. Exact Curvature of `Q0 k m` at `Z = 0` -/

/-- The complementary projection `Q₀(Z) = 1 - chart0Val k m Z` as a `Matrix`. -/
noncomputable def Q0 (k m : ℕ) (Z : E_chart k m) : Matrix (Fin (k + m)) (Fin (k + m)) ℂ :=
  CStarMatrix.ofMatrix.symm (1 - chart0Val k m Z)

/-- The complementary projection `Q_σ(Z) = 1 - chartPermVal σ Z` as a `Matrix`. -/
noncomputable def QPerm {k m : ℕ} (σ : Equiv.Perm (Fin (k + m))) (Z : E_chart k m) :
    Matrix (Fin (k + m)) (Fin (k + m)) ℂ :=
  CStarMatrix.ofMatrix.symm (1 - chartPermVal σ Z)

/-- Elementary `(1, 0)`-form `dZ_{a, j}` on `E_chart k m`. -/
noncomputable def dzForm {k m : ℕ} (a : Fin m) (j : Fin k) : Alt (E_chart k m) 1 := by
  haveI : FiniteDimensional ℂ (E_chart k m) := CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℝ (E_chart k m) := FiniteDimensional.trans ℝ ℂ (E_chart k m)
  exact mkOneForm (LinearMap.toContinuousLinearMap
    { toFun := fun H : E_chart k m => H a j
      map_add' := fun _ _ => rfl
      map_smul' := fun r H => by change r • (H a j) = (r : ℂ) * H a j; exact Complex.real_smul })

/-- Elementary `(0, 1)`-form `dZ̄_{a, j}` on `E_chart k m`. -/
noncomputable def dzBarForm {k m : ℕ} (a : Fin m) (j : Fin k) : Alt (E_chart k m) 1 := by
  haveI : FiniteDimensional ℂ (E_chart k m) := CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℝ (E_chart k m) := FiniteDimensional.trans ℝ ℂ (E_chart k m)
  exact mkOneForm (LinearMap.toContinuousLinearMap
    { toFun := fun H : E_chart k m => star (H a j)
      map_add' := fun H₁ H₂ => by change star (H₁ a j + H₂ a j) = _; simp
      map_smul' := fun r H => by change star ((r : ℂ) * H a j) = (r : ℂ) * star (H a j); simp [mul_comm] })

@[simp] lemma dzForm_apply {k m : ℕ} (a : Fin m) (j : Fin k) (v : Fin 1 → E_chart k m) :
    dzForm a j v = (v 0) a j := rfl

@[simp] lemma dzBarForm_apply {k m : ℕ} (a : Fin m) (j : Fin k) (v : Fin 1 → E_chart k m) :
    dzBarForm a j v = star ((v 0) a j) := rfl

lemma Q0_zero_eq (k m : ℕ) :
    Q0 k m 0 = CStarMatrix.ofMatrix.symm (fromBlocks (0 : CSM k k) 0 0 (1 : CSM m m)) := by
  unfold Q0; rw [chart0Val_zero_eq]; ext i j
  change (1 : Matrix (Fin (k + m)) (Fin (k + m)) ℂ) i j -
      (fromBlocks (1 : CSM k k) 0 0 0) i j = fromBlocks (0 : CSM k k) 0 0 (1 : CSM m m) i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · simp only [fromBlocks_apply, Fin.addCases_left]
    by_cases h : i₁ = j₁
    · subst h; simp
    · simp [show Fin.castAdd m i₁ ≠ Fin.castAdd m j₁ from fun hc => h (Fin.castAdd_injective k m hc)]
      change (1 : Matrix (Fin k) (Fin k) ℂ) i₁ j₁ = 0; simp [h]
  · simp only [fromBlocks_apply, Fin.addCases_left, Fin.addCases_right]
    simp [show Fin.castAdd m i₁ ≠ Fin.natAdd k j₂ from fun h => by have := congrArg Fin.val h; simp at this; omega]
  · simp only [fromBlocks_apply, Fin.addCases_left, Fin.addCases_right]
    simp [show Fin.natAdd k i₂ ≠ Fin.castAdd m j₁ from fun h => by have := congrArg Fin.val h; simp at this; omega]
  · simp only [fromBlocks_apply, Fin.addCases_right]
    by_cases h : i₂ = j₂
    · subst h; simp
    · simp [show Fin.natAdd k i₂ ≠ Fin.natAdd k j₂ from fun hc => h (Fin.natAdd_injective m k hc)]
      change (0 : ℂ) = (1 : Matrix (Fin m) (Fin m) ℂ) i₂ j₂; simp [h]

lemma matFormEntry_matExtDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N M : ℕ} (P : E → Matrix (Fin N) (Fin M) ℂ) (i : Fin N) (j : Fin M) (x : E) (v : Fin 1 → E) :
    matFormEntry (matExtDeriv P) i j x v = fderiv ℝ (fun y => P y i j) x (v 0) := by
  change ChernWeil.extDeriv (matFormEntry (matZeroForm P) i j) x v = _
  have h0 : matFormEntry (matZeroForm P) i j =
      fun y => (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)) (P y i j) := by
    ext y w; simp [matFormEntry_matZeroForm]
  rw [h0]; simp only [ChernWeil.extDeriv, _root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hcomp : fderiv ℝ (fun y => (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)) (P y i j)) x =
      ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap).comp
        (fderiv ℝ (fun y => P y i j) x) := by
    by_cases hd : DifferentiableAt ℝ (fun y => P y i j) x
    · exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    · rw [fderiv_zero_of_not_differentiableAt hd, ContinuousLinearMap.comp_zero]
      apply fderiv_zero_of_not_differentiableAt; intro hd'
      exact hd (((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.symm.toContinuousLinearMap.differentiableAt).comp x hd')
  rw [hcomp, Fin.sum_univ_one]; simp

private lemma fderiv_apply_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {f' : E →L[ℝ] ℂ} {x v : E} (h : HasFDerivAt f f' x) :
    fderiv ℝ f x v = f' v := congrArg (· v) h.fderiv

lemma matFormEntry_matExtDeriv_Q0_zero (k m : ℕ) (i j : Fin (k + m)) (v : Fin 1 → E_chart k m) :
    matFormEntry (matExtDeriv (Q0 k m)) i j 0 v = -(fromBlocks 0 (v 0).conjTranspose (v 0) 0) i j := by
  rw [matFormEntry_matExtDeriv_apply]
  have : FiniteDimensional ℂ (CSM (k + m) (k + m)) := CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ (CSM (k + m) (k + m)) := FiniteDimensional.trans ℝ ℂ (CSM (k + m) (k + m))
  let evalIJ : CSM (k + m) (k + m) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun r M => by simp [Complex.real_smul] }
  have hd : HasFDerivAt (chart0Val k m) (fderiv ℝ (chart0Val k m) 0) 0 :=
    ((contDiff_chart0Val k m).differentiable (by simp) 0).hasFDerivAt
  have hfull : HasFDerivAt (fun Z : E_chart k m => Q0 k m Z i j)
      ((0 : E_chart k m →L[ℝ] ℂ) - evalIJ.comp (fderiv ℝ (chart0Val k m) 0)) 0 :=
    (hasFDerivAt_const ((1 : CSM (k + m) (k + m)) i j) 0).sub (evalIJ.hasFDerivAt.comp 0 hd)
  rw [fderiv_apply_of_hasFDerivAt hfull]
  rw [zero_sub]; change -evalIJ (fderiv ℝ (chart0Val k m) 0 (v 0)) = _; rw [fderiv_chart0Val_zero]; rfl

lemma projCurv_Q0_zero_topLeft (k m : ℕ) (i₁ : Fin k) (j : Fin (k + m)) :
    matFormEntry (projCurv (Q0 k m)) (Fin.castAdd m i₁) j 0 = 0 := by
  ext v; simp only [projCurv, matFormEntry_matMulLeft, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change ∑ l : Fin (k + m), _ = 0
  apply Finset.sum_eq_zero; intro l _; rw [Q0_zero_eq]
  have h0 : (CStarMatrix.ofMatrix.symm (fromBlocks (0 : CSM k k) 0 0 (1 : CSM m m))) (Fin.castAdd m i₁) l = 0 := by
    refine Fin.addCases (fun _ => by simp) (fun _ => by simp) l
  rw [h0, zero_mul]

lemma projCurv_Q0_zero_botLeft (k m : ℕ) (a : Fin m) (j₁ : Fin k) :
    matFormEntry (projCurv (Q0 k m)) (Fin.natAdd k a) (Fin.castAdd m j₁) 0 = 0 := by
  ext v; simp only [projCurv, matFormEntry_matMulLeft, matFormEntry_matWedge, wedge,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change ∑ l : Fin (k + m), _ = 0
  apply Finset.sum_eq_zero; intro l _; rw [Q0_zero_eq]
  refine Fin.addCases (fun l₁ => by simp) (fun l₂ => ?_) l
  suffices hsum : ∑ r : Fin (k + m),
      wedgeAlt (matFormEntry (matExtDeriv (Q0 k m)) (Fin.natAdd k l₂) r 0)
               (matFormEntry (matExtDeriv (Q0 k m)) r (Fin.castAdd m j₁) 0) v = 0 by rw [hsum, mul_zero]
  apply Finset.sum_eq_zero; intro r _
  refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
  · rw [show matFormEntry (matExtDeriv (Q0 k m)) (Fin.castAdd m r₁) (Fin.castAdd m j₁) 0 = 0 from by
      ext w; rw [matFormEntry_matExtDeriv_Q0_zero]; simp, wedgeAlt_zero_right]; rfl
  · rw [show matFormEntry (matExtDeriv (Q0 k m)) (Fin.natAdd k l₂) (Fin.natAdd k r₂) 0 = 0 from by
      ext w; rw [matFormEntry_matExtDeriv_Q0_zero]; simp, wedgeAlt_zero_left]; rfl

lemma projCurv_Q0_zero_botRight (k m : ℕ) (a b : Fin m) :
    matFormEntry (projCurv (Q0 k m)) (Fin.natAdd k a) (Fin.natAdd k b) 0 =
      ∑ j : Fin k, wedgeAlt (dzForm a j) (dzBarForm b j) := by
  ext v; simp only [projCurv, matFormEntry_matMulLeft, matFormEntry_matWedge, wedge,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_add]
  have hleft : ∑ i₁ : Fin k, Q0 k m 0 (Fin.natAdd k a) (Fin.castAdd m i₁) *
      ∑ r : Fin (k + m), wedgeAlt (matFormEntry (matExtDeriv (Q0 k m)) (Fin.castAdd m i₁) r 0)
        (matFormEntry (matExtDeriv (Q0 k m)) r (Fin.natAdd k b) 0) v = 0 :=
    Finset.sum_eq_zero fun i₁ _ => by rw [Q0_zero_eq]; simp
  rw [hleft, zero_add, Finset.sum_eq_single a]
  · rw [show Q0 k m 0 (Fin.natAdd k a) (Fin.natAdd k a) = 1 from by rw [Q0_zero_eq]; simp,
      one_mul, Fin.sum_univ_add]
    have hright : ∑ r₂ : Fin m, wedgeAlt (matFormEntry (matExtDeriv (Q0 k m)) (Fin.natAdd k a) (Fin.natAdd k r₂) 0)
        (matFormEntry (matExtDeriv (Q0 k m)) (Fin.natAdd k r₂) (Fin.natAdd k b) 0) v = 0 :=
      Finset.sum_eq_zero fun r₂ _ => by
        rw [show matFormEntry (matExtDeriv (Q0 k m)) (Fin.natAdd k a) (Fin.natAdd k r₂) 0 = 0 from by
          ext w; rw [matFormEntry_matExtDeriv_Q0_zero]; simp, wedgeAlt_zero_left]; rfl
    rw [hright, add_zero]
    apply Finset.sum_congr rfl; intro j _
    rw [show matFormEntry (matExtDeriv (Q0 k m)) (Fin.natAdd k a) (Fin.castAdd m j) 0 = -dzForm a j from by
          ext w; rw [matFormEntry_matExtDeriv_Q0_zero]; simp [dzForm_apply],
        show matFormEntry (matExtDeriv (Q0 k m)) (Fin.castAdd m j) (Fin.natAdd k b) 0 = -dzBarForm b j from by
          ext w; rw [matFormEntry_matExtDeriv_Q0_zero]; simp [dzBarForm_apply],
        wedgeAlt_neg_left, wedgeAlt_neg_right, neg_neg]
  · intro l₂ _ hne; rw [Q0_zero_eq]; simp [hne.symm]
  · simp

/-- Unscaled curvature 2-form entry `α₀(a, b) = ∑_j dZ_{a,j} ∧ dZ̄_{b,j}`. -/
noncomputable def alpha0 {k m : ℕ} (a b : Fin m) : Alt (E_chart k m) 2 :=
  ∑ j : Fin k, wedgeAlt (dzForm a j) (dzBarForm b j)

private lemma prod_ofTwoForm_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {n : ℕ} (α : Fin n → Alt E 2),
      (∏ i : Fin n, EvenFormAlg.ofTwoForm (α i)).coeff n =
        castAlt (by ring : n * 2 = 2 * n) (wedgeSeq α) ∧
      ∀ d ≠ n, (∏ i : Fin n, EvenFormAlg.ofTwoForm (α i)).coeff d = 0 := by
  intro n; induction n with
  | zero => intro α; exact ⟨by simp [EvenFormAlg.one_coeff, wedgeSeq], fun d hd => by simp [EvenFormAlg.one_coeff, hd]⟩
  | succ n ih =>
    intro α; obtain ⟨ih_eq, ih_zero⟩ := ih (fun i : Fin n => α i.castSucc)
    rw [Fin.prod_univ_castSucc]
    refine ⟨?_, ?_⟩
    · rw [EvenFormAlg.mul_coeff, Finset.sum_eq_single ⟨n, by omega⟩]
      · simp only [ih_eq]
        have h1_gen : ∀ (d : ℕ) (hd : d = 1), (EvenFormAlg.ofTwoForm (α (Fin.last n))).coeff d =
            castAlt (by omega : 2 = 2 * d) (α (Fin.last n)) := fun d hd => by subst hd; simp [EvenFormAlg.ofTwoForm]
        rw [h1_gen (n + 1 - n) (by omega), EvenFormAlg.wedgeAlt_castAlt_left,
          EvenFormAlg.wedgeAlt_castAlt_right, castAlt_trans, castAlt_trans]
        simp [wedgeSeq, castAlt_trans]
      · intro i _ hne; rw [ih_zero i.val (fun h => hne (Fin.ext h)), wedgeAlt_zero_left, castAlt_zero]
      · simp
    · intro d hd; rw [EvenFormAlg.mul_coeff]; apply Finset.sum_eq_zero; intro i _
      by_cases hi : i.val = n
      · rw [show (EvenFormAlg.ofTwoForm (α (Fin.last n))).coeff (d - i.val) = 0 from by
          simp [EvenFormAlg.ofTwoForm, show d - i.val ≠ 1 by omega], wedgeAlt_zero_right, castAlt_zero]
      · rw [ih_zero i.val hi, wedgeAlt_zero_left, castAlt_zero]

private lemma prod_deg_le_one_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {n : ℕ} (f : Fin n → EvenFormAlg E),
      (∀ i, ∀ d > 1, (f i).coeff d = 0) →
      (∏ i : Fin n, f i).coeff n = (∏ i : Fin n, EvenFormAlg.ofTwoForm ((f i).coeff 1)).coeff n ∧
      ∀ d > n, (∏ i : Fin n, f i).coeff d = 0 := by
  intro n; induction n with
  | zero =>
    intro f _
    refine ⟨rfl, fun d hd => by
      have hne : d ≠ 0 := by omega
      simp [Finset.univ_eq_empty, EvenFormAlg.one_coeff, hne]⟩
  | succ n ih =>
    intro f hf; obtain ⟨ih_eq, ih_zero⟩ := ih (fun i : Fin n => f i.castSucc) (fun i => hf i.castSucc)
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    refine ⟨?_, ?_⟩
    · rw [EvenFormAlg.mul_coeff, EvenFormAlg.mul_coeff,
        Finset.sum_eq_single ⟨n, by omega⟩, Finset.sum_eq_single ⟨n, by omega⟩]
      · simp only [ih_eq]; congr 2
        exact (show ∀ d (hd : d = 1), (EvenFormAlg.ofTwoForm ((f (Fin.last n)).coeff 1)).coeff d =
          (f (Fin.last n)).coeff d from fun d hd => by subst hd; simp [EvenFormAlg.ofTwoForm]) (n + 1 - n) (by omega) |>.symm
      · intro i _ hne
        rw [(prod_ofTwoForm_coeff (fun j : Fin n => (f j.castSucc).coeff 1)).2 i.val (fun h => hne (Fin.ext h)),
          wedgeAlt_zero_left, castAlt_zero]
      · simp
      · intro i _ hne
        have hi : i.val ≠ n := fun h => hne (Fin.ext h)
        by_cases hgt : i.val > n
        · rw [ih_zero i.val hgt, wedgeAlt_zero_left, castAlt_zero]
        · rw [hf (Fin.last n) (n + 1 - i.val) (by omega), wedgeAlt_zero_right, castAlt_zero]
      · simp
    · intro d hd; rw [EvenFormAlg.mul_coeff]; apply Finset.sum_eq_zero; intro i _
      by_cases hgt : i.val > n
      · rw [ih_zero i.val hgt, wedgeAlt_zero_left, castAlt_zero]
      · rw [hf (Fin.last n) (d - i.val) (by omega), wedgeAlt_zero_right, castAlt_zero]

/-- Exact formula for `c_m(Q₀)` at `Z = 0` as the determinant of the bottom-right `m × m` curvature block. -/
lemma chernForm_Q0_zero_eq_det (k m : ℕ) :
    chernForm (Q0 k m) m 0 =
      ((Complex.I / (2 * (Real.pi : ℂ))) ^ m) •
        ∑ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) •
            castAlt (by ring : m * 2 = 2 * m) (wedgeSeq (fun a : Fin m => alpha0 (σ a) a)) := by
  let c : ℂ := Complex.I / (2 * (Real.pi : ℂ))
  let A : Matrix (Fin m) (Fin m) (EvenFormAlg (E_chart k m)) :=
    Matrix.of fun a b => EvenFormAlg.ofTwoForm (c • alpha0 a b)
  have hblock : ((1 : Matrix (Fin (k + m)) (Fin (k + m)) (EvenFormAlg (E_chart k m))) +
      curvMatAlg (Q0 k m) 0).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) (EvenFormAlg (E_chart k m))) 0 0 (1 + A) := by
    ext i j
    rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.fromBlocks_apply₁₁, Equiv.symm_symm, finSumFinEquiv_apply_left]
      rw [show curvMatAlg (Q0 k m) 0 (Fin.castAdd m i₁) (Fin.castAdd m j₁) = 0 from by
        ext r v; by_cases hr : r = 1
        · subst hr; simp [curvMatAlg, EvenFormAlg.ofTwoForm, matFormEntry_scaledCurv, projCurv_Q0_zero_topLeft]
        · simp [curvMatAlg, EvenFormAlg.ofTwoForm, hr], add_zero]
      by_cases h : i₁ = j₁ <;> simp [h]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.fromBlocks_apply₁₂, Equiv.symm_symm, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      simp [show Fin.castAdd m i₁ ≠ Fin.natAdd k j₂ from fun h => by have := congrArg Fin.val h; simp at this; omega,
        show curvMatAlg (Q0 k m) 0 (Fin.castAdd m i₁) (Fin.natAdd k j₂) = 0 from by
          ext r v; by_cases hr : r = 1
          · subst hr; simp [curvMatAlg, EvenFormAlg.ofTwoForm, matFormEntry_scaledCurv, projCurv_Q0_zero_topLeft]
          · simp [curvMatAlg, EvenFormAlg.ofTwoForm, hr]]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.fromBlocks_apply₂₁, Equiv.symm_symm, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      simp [show Fin.natAdd k i₂ ≠ Fin.castAdd m j₁ from fun h => by have := congrArg Fin.val h; simp at this; omega,
        show curvMatAlg (Q0 k m) 0 (Fin.natAdd k i₂) (Fin.castAdd m j₁) = 0 from by
          ext r v; by_cases hr : r = 1
          · subst hr; simp [curvMatAlg, EvenFormAlg.ofTwoForm, matFormEntry_scaledCurv, projCurv_Q0_zero_botLeft]
          · simp [curvMatAlg, EvenFormAlg.ofTwoForm, hr]]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.fromBlocks_apply₂₂, Equiv.symm_symm, finSumFinEquiv_apply_right]
      rw [show curvMatAlg (Q0 k m) 0 (Fin.natAdd k i₂) (Fin.natAdd k j₂) = A i₂ j₂ from by
        ext r v; by_cases hr : r = 1
        · subst hr; simp [curvMatAlg, A, EvenFormAlg.ofTwoForm, matFormEntry_scaledCurv, projCurv_Q0_zero_botRight, alpha0, c]
        · simp [curvMatAlg, A, EvenFormAlg.ofTwoForm, hr]]
      by_cases h : i₂ = j₂ <;> simp [h]
  have htot : totalChernAlg (Q0 k m) 0 = (1 + A).det := by
    rw [totalChernAlg, ← Matrix.det_reindex_self finSumFinEquiv.symm, hblock,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [chernForm, htot, Matrix.det_apply]
  have hsum_coeff : ∀ (s : Finset (Equiv.Perm (Fin m))) (g : Equiv.Perm (Fin m) → EvenFormAlg (E_chart k m)),
      (∑ σ ∈ s, Equiv.Perm.sign σ • g σ).coeff m =
        ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℂ) • (g σ).coeff m := by
    intro s g; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, EvenFormAlg.add_coeff, ih]; congr 1
      rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h | h
      · simp [h]
      · ext v; simp [h]
  rw [hsum_coeff, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro σ _
  have hdeg : ∀ a : Fin m, ∀ d > 1, ((1 + A) (σ a) a).coeff d = 0 := fun a d hd => by
    simp only [Matrix.add_apply, Matrix.one_apply, EvenFormAlg.add_coeff, A, Matrix.of_apply]
    rw [show (if σ a = a then (1 : EvenFormAlg (E_chart k m)) else 0).coeff d = 0 from by
          split_ifs <;> simp [EvenFormAlg.one_coeff, show d ≠ 0 by omega],
        show (EvenFormAlg.ofTwoForm (c • alpha0 (k := k) (σ a) a)).coeff d = 0 from by
          simp [EvenFormAlg.ofTwoForm, show d ≠ 1 by omega], add_zero]
  rw [(prod_deg_le_one_top (fun a => (1 + A) (σ a) a) hdeg).1]
  have hcoeff1 : ∀ a : Fin m, ((1 + A) (σ a) a).coeff 1 = c • alpha0 (k := k) (σ a) a := fun a => by
    simp only [Matrix.add_apply, Matrix.one_apply, EvenFormAlg.add_coeff, A, Matrix.of_apply]
    rw [show (if σ a = a then (1 : EvenFormAlg (E_chart k m)) else 0).coeff 1 = 0 from by
      split_ifs <;> simp [EvenFormAlg.one_coeff], zero_add]; simp [EvenFormAlg.ofTwoForm, castAlt_rfl]
  simp_rw [hcoeff1]
  rw [(prod_ofTwoForm_coeff (fun a : Fin m => c • alpha0 (k := k) (σ a) a)).1,
    wedgeSeq_smul, castAlt_smul, smul_smul, smul_smul, mul_comm ((Equiv.Perm.sign σ : ℤ) : ℂ) (c ^ m)]

/-! ### 4. Pure Algebraic Positivity of `c_m(Q₀)^k` at `Z = 0` -/

private noncomputable def phiForm {k m : ℕ} (J : Fin m → Fin k) : Alt (E_chart k m) m :=
  ∑ σ : Equiv.Perm (Fin m), wedgeList (fun a : Fin m => dzForm a (J (σ a)))

private noncomputable def psiForm {k m : ℕ} (J : Fin m → Fin k) : Alt (E_chart k m) m :=
  ∑ τ : Equiv.Perm (Fin m), wedgeList (fun a : Fin m => dzBarForm a (J (τ a)))

/-- Symmetrization identity: `m! · det(α₀) = (-1)^{m(m-1)/2} ∑_J Φ_J ∧ Ψ_J`. -/
private lemma m_factorial_smul_det_alpha0 (k m : ℕ) :
    ((m.factorial : ℂ)) •
      (∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) •
          castAlt (by ring : m * 2 = 2 * m) (wedgeSeq (fun a : Fin m => alpha0 (σ a) a))) =
    ((-1 : ℂ) ^ (m * (m - 1) / 2)) •
      ∑ J : Fin m → Fin k,
        castAlt (by ring : m + m = 2 * m) (wedgeAlt (phiForm J) (psiForm J)) := by
  have hσ : ∀ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        castAlt (by ring : m * 2 = 2 * m) (wedgeSeq (fun a : Fin m => alpha0 (σ a) a)) =
      ((-1 : ℂ) ^ (m * (m - 1) / 2)) •
        ∑ J : Fin m → Fin k,
          castAlt (by ring : m + m = 2 * m)
            (wedgeAlt (wedgeList (fun a : Fin m => dzForm a (J (σ⁻¹ a))))
                      (wedgeList (fun a : Fin m => dzBarForm a (J a)))) := by
    intro σ; unfold alpha0
    rw [wedgeSeq_sum, castAlt_sum, Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro J _
    have hinter := wedgeSeq_interleave (fun a : Fin m => dzForm (σ a) (J a)) (fun a : Fin m => dzBarForm a (J a))
    rw [show castAlt (by ring : m * 2 = 2 * m)
          (wedgeSeq (fun a : Fin m => wedgeAlt (dzForm (σ a) (J a)) (dzBarForm a (J a)))) =
          castAlt (by ring : m * 1 + m * 1 = 2 * m)
            (castAlt (by ring : m * (1 + 1) = m * 1 + m * 1)
              (wedgeSeq (fun a : Fin m => wedgeAlt (dzForm (σ a) (J a)) (dzBarForm a (J a))))) from by rw [castAlt_trans],
        hinter]
    simp only [one_mul, castAlt_smul]
    have hperm : wedgeList (fun a : Fin m => dzForm (σ a) (J a)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • wedgeList (fun a : Fin m => dzForm a (J (σ⁻¹ a))) := by
      rw [show (fun a : Fin m => dzForm (σ a) (J a)) = (fun a => dzForm a (J (σ⁻¹ a))) ∘ σ from funext fun a => by simp,
        wedgeList_perm]
    have hwl : castAlt (by ring : m * 1 + m * 1 = 2 * m)
        (wedgeAlt (wedgeSeq (fun a : Fin m => dzForm (σ a) (J a)))
                  (wedgeSeq (fun a : Fin m => dzBarForm a (J a)))) =
        castAlt (by ring : m + m = 2 * m)
          (wedgeAlt (wedgeList (fun a : Fin m => dzForm (σ a) (J a)))
                    (wedgeList (fun a : Fin m => dzBarForm a (J a)))) := by
      rw [← wedgeSeq_one_eq_wedgeList (fun a : Fin m => dzForm (σ a) (J a)),
        ← wedgeSeq_one_eq_wedgeList (fun a : Fin m => dzBarForm a (J a)),
        EvenFormAlg.wedgeAlt_castAlt_left, EvenFormAlg.wedgeAlt_castAlt_right, castAlt_trans, castAlt_trans]
    rw [hwl, hperm, wedgeAlt_smul_left, castAlt_smul, smul_smul, smul_smul]; congr 1
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by simpa [sq] using sign_sq_complex σ
    calc ((Equiv.Perm.sign σ : ℤ) : ℂ) * (-1 : ℂ) ^ (m * (m - 1) / 2) * ((Equiv.Perm.sign σ : ℤ) : ℂ)
        = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) * (-1 : ℂ) ^ (m * (m - 1) / 2) := by ring
      _ = (-1 : ℂ) ^ (m * (m - 1) / 2) := by rw [hsq, one_mul]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  have hσv : ∀ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (castAlt (by ring : m * 2 = 2 * m) (wedgeSeq (fun a : Fin m => alpha0 (σ a) a))) v =
      ((-1 : ℂ) ^ (m * (m - 1) / 2)) *
        ∑ J : Fin m → Fin k,
          (castAlt (by ring : m + m = 2 * m)
            (wedgeAlt (wedgeList (fun a : Fin m => dzForm a (J (σ⁻¹ a))))
                      (wedgeList (fun a : Fin m => dzBarForm a (J a))))) v := fun σ => by
    simpa [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul] using
      congrArg (fun ω => ω v) (hσ σ)
  simp_rw [hσv]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (m.factorial : ℂ), mul_assoc]; congr 1
  let F : (Fin m → Fin k) → Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → ℂ := fun J σ τ =>
    (castAlt (by ring : m + m = 2 * m)
      (wedgeAlt (wedgeList (fun a : Fin m => dzForm a (J (σ a))))
                (wedgeList (fun a : Fin m => dzBarForm a (J (τ a)))))) v
  have hreidx : (∑ σ : Equiv.Perm (Fin m), ∑ J : Fin m → Fin k, F J σ⁻¹ 1) =
      ∑ J : Fin m → Fin k, ∑ σ : Equiv.Perm (Fin m), F J σ 1 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun J _ => Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ (fun _ => rfl)
  change (m.factorial : ℂ) * (∑ σ : Equiv.Perm (Fin m), ∑ J : Fin m → Fin k, F J σ⁻¹ 1) = _
  rw [hreidx]
  have hsym : ∀ τ : Equiv.Perm (Fin m),
      (∑ J : Fin m → Fin k, ∑ σ : Equiv.Perm (Fin m), F J σ 1) =
      ∑ J : Fin m → Fin k, ∑ σ : Equiv.Perm (Fin m), F J σ τ := fun τ => by
    refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl (Fin k))) _ _ (fun J => ?_)
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
    simp [F, Equiv.arrowCongr]
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin m))).card = m.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  calc (m.factorial : ℂ) * (∑ J : Fin m → Fin k, ∑ σ : Equiv.Perm (Fin m), F J σ 1)
      = ∑ _τ : Equiv.Perm (Fin m), ∑ J : Fin m → Fin k, ∑ σ : Equiv.Perm (Fin m), F J σ 1 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = ∑ τ : Equiv.Perm (Fin m), ∑ J : Fin m → Fin k, ∑ σ : Equiv.Perm (Fin m), F J σ τ :=
        Finset.sum_congr rfl fun τ _ => hsym τ
    _ = ∑ J : Fin m → Fin k, (castAlt (by ring : m + m = 2 * m) (wedgeAlt (phiForm J) (psiForm J))) v := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro J _
        simp only [phiForm, psiForm, wedgeAlt_sum_left, wedgeAlt_sum_right, castAlt_sum,
          ContinuousAlternatingMap.sum_apply]
        rw [Finset.sum_comm]

private lemma pos_left_fin_mul {a b : ℕ} (p : Fin (a * b)) : 0 < a := by
  by_contra h; have ha0 : a = 0 := by omega
  subst ha0; simp at p; exact p.elim0

private lemma pos_right_fin_mul {a b : ℕ} (p : Fin (a * b)) : 0 < b := by
  by_contra h; have hb0 : b = 0 := by omega
  subst hb0; simp at p; exact p.elim0

private noncomputable def topHolForm (k m : ℕ) : Alt (E_chart k m) (m * k) :=
  wedgeList (fun p : Fin (m * k) =>
    have hk : 0 < k := pos_right_fin_mul p
    dzForm ⟨p.val / k, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩ ⟨p.val % k, Nat.mod_lt _ hk⟩)

private noncomputable def topAntiForm (k m : ℕ) : Alt (E_chart k m) (m * k) :=
  wedgeList (fun p : Fin (m * k) =>
    have hk : 0 < k := pos_right_fin_mul p
    dzBarForm ⟨p.val / k, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩ ⟨p.val % k, Nat.mod_lt _ hk⟩)

private def permMapOfTuple {k m : ℕ} (J : Fin k → Fin m → Fin k) (σ : Fin k → Equiv.Perm (Fin m)) :
    Fin (m * k) → Fin (m * k) := fun p =>
  have hm : 0 < m := pos_left_fin_mul p
  let r : Fin k := ⟨p.val / m, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩
  let a : Fin m := ⟨p.val % m, Nat.mod_lt _ hm⟩
  let j : Fin k := J r (σ r a)
  ⟨a.val * k + j.val, by have ha : a.val + 1 ≤ m := a.isLt; have hj := j.isLt; nlinarith⟩

private noncomputable def coeffInt {k m : ℕ} (J : Fin k → Fin m → Fin k) : ℤ :=
  ∑ σ : Fin k → Equiv.Perm (Fin m),
    if h : Function.Injective (permMapOfTuple J σ) then
      (Equiv.Perm.sign (Equiv.ofBijective (permMapOfTuple J σ) ((Finite.injective_iff_bijective).mp h)) : ℤ)
    else 0

private lemma wedgeSeq_phi_psi_eq_coeffInt {k m : ℕ} (J : Fin k → Fin m → Fin k) :
    castAlt (mul_comm k m) (wedgeSeq (fun r : Fin k => phiForm (J r))) =
      ((coeffInt J : ℂ)) • topHolForm k m ∧
    castAlt (mul_comm k m) (wedgeSeq (fun r : Fin k => psiForm (J r))) =
      ((coeffInt J : ℂ)) • topAntiForm k m := by
  have hgen : ∀ (F : Fin m → Fin k → Alt (E_chart k m) 1),
      castAlt (mul_comm k m)
        (wedgeSeq (fun r : Fin k => ∑ σ : Equiv.Perm (Fin m), wedgeList (fun a => F a (J r (σ a))))) =
      ((coeffInt J : ℂ)) • wedgeList (fun p : Fin (m * k) =>
        have hk : 0 < k := pos_right_fin_mul p
        F ⟨p.val / k, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩ ⟨p.val % k, Nat.mod_lt _ hk⟩) := by
    intro F
    let u0 : Fin (m * k) → Alt (E_chart k m) 1 := fun p =>
      have hk : 0 < k := pos_right_fin_mul p
      F ⟨p.val / k, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩ ⟨p.val % k, Nat.mod_lt _ hk⟩
    have hterm : ∀ σ : Fin k → Equiv.Perm (Fin m),
        castAlt (mul_comm k m) (wedgeSeq (fun r : Fin k => wedgeList (fun a => F a (J r (σ r a))))) =
        ((if h : Function.Injective (permMapOfTuple J σ) then
            (Equiv.Perm.sign (Equiv.ofBijective (permMapOfTuple J σ) ((Finite.injective_iff_bijective).mp h)) : ℤ)
          else 0 : ℤ) : ℂ) • wedgeList u0 := by
      intro σ
      rw [wedgeSeq_wedgeList, wedgeList_cast]
      have hcomp : (fun p : Fin (m * k) =>
          have hm : 0 < m := pos_left_fin_mul p
          F ⟨(Fin.cast (mul_comm m k) p).val % m, Nat.mod_lt _ hm⟩
            (J ⟨(Fin.cast (mul_comm m k) p).val / m, Nat.div_lt_of_lt_mul (by linarith [(Fin.cast (mul_comm m k) p).isLt])⟩
              (σ ⟨(Fin.cast (mul_comm m k) p).val / m, Nat.div_lt_of_lt_mul (by linarith [(Fin.cast (mul_comm m k) p).isLt])⟩
                ⟨(Fin.cast (mul_comm m k) p).val % m, Nat.mod_lt _ hm⟩))) = u0 ∘ permMapOfTuple J σ := by
        funext p
        have hk : 0 < k := pos_right_fin_mul p
        have hm : 0 < m := pos_left_fin_mul p
        dsimp only [Function.comp_apply, u0, permMapOfTuple]
        set r : Fin k := ⟨p.val / m, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩
        set a : Fin m := ⟨p.val % m, Nat.mod_lt _ hm⟩
        set j : Fin k := J r (σ r a)
        have hq : (a.val * k + j.val) / k = a.val := by rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]
        have hrem : (a.val * k + j.val) % k = j.val := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        congr 1
        · exact Fin.ext hq.symm
        · exact Fin.ext hrem.symm
      rw [hcomp]
      split_ifs with hinj
      · exact wedgeList_perm u0 (Equiv.ofBijective (permMapOfTuple J σ) ((Finite.injective_iff_bijective).mp hinj))
      · simp only [Function.Injective, not_forall] at hinj
        obtain ⟨p₁, p₂, heq, hne⟩ := hinj
        have h0 := wedgeList_eq_zero_of_eq (u0 ∘ permMapOfTuple J σ) hne (by simp [heq])
        have hz : ((0 : ℤ) : ℂ) • wedgeList u0 = 0 := by ext w; simp
        rw [h0, hz]
    rw [wedgeSeq_sum, castAlt_sum]
    ext v
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    unfold coeffInt; rw [Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ => by
      simpa [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using congrArg (fun ω => ω v) (hterm σ)
  exact ⟨hgen dzForm, hgen dzBarForm⟩

private lemma coeffInt_const_ne_zero (k m : ℕ) :
    coeffInt (fun (r : Fin k) (_ : Fin m) => r) ≠ 0 := by
  let g0 : Fin (m * k) → Fin (m * k) := permMapOfTuple (fun (r : Fin k) (_ : Fin m) => r) (fun _ => 1)
  have hg0_eq : ∀ σ : Fin k → Equiv.Perm (Fin m),
      permMapOfTuple (fun (r : Fin k) (_ : Fin m) => r) σ = g0 := fun _ => funext fun _ => rfl
  have hg0_inj : Function.Injective g0 := by
    intro p₁ p₂ h
    have hk : 0 < k := pos_right_fin_mul p₁
    have hm : 0 < m := pos_left_fin_mul p₁
    have hval := congrArg Fin.val h; dsimp [g0, permMapOfTuple] at hval
    have hq1 : ((p₁.val % m) * k + p₁.val / m) / k = p₁.val % m := by
      rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul (by linarith [p₁.isLt])), add_zero]
    have hq2 : ((p₂.val % m) * k + p₂.val / m) / k = p₂.val % m := by
      rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul (by linarith [p₂.isLt])), add_zero]
    have hr1 : ((p₁.val % m) * k + p₁.val / m) % k = p₁.val / m := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by linarith [p₁.isLt]))]
    have hr2 : ((p₂.val % m) * k + p₂.val / m) % k = p₂.val / m := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by linarith [p₂.isLt]))]
    have hmod : p₁.val % m = p₂.val % m := by rw [← hq1, hval, hq2]
    have hdiv : p₁.val / m = p₂.val / m := by rw [← hr1, hval, hr2]
    ext; have d1 := Nat.div_add_mod p₁.val m; have d2 := Nat.div_add_mod p₂.val m
    rw [hdiv, hmod] at d1; omega
  let π0 : Equiv.Perm (Fin (m * k)) := Equiv.ofBijective g0 ((Finite.injective_iff_bijective).mp hg0_inj)
  have hval : coeffInt (fun (r : Fin k) (_ : Fin m) => r) =
      ((Fintype.card (Fin k → Equiv.Perm (Fin m)) : ℤ)) * (Equiv.Perm.sign π0 : ℤ) := by
    unfold coeffInt
    simp only [hg0_eq, hg0_inj, ↓reduceDIte]
    change ∑ _σ : Fin k → Equiv.Perm (Fin m), (Equiv.Perm.sign π0 : ℤ) = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hval]
  refine mul_ne_zero (by exact_mod_cast (Fintype.card_pos (α := Fin k → Equiv.Perm (Fin m))).ne') ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign π0) with h | h <;> simp [h]

/-- Evaluating `(i/(2π))^{mk} (-1)^{mk(mk-1)/2} (Ω_e ∧ Ω_f)` on `stdBasis k m` yields `(1/π)^{mk}`
via `Matrix.det_blockDiagonal` on `mk` identical `2 × 2` blocks `[[1, i], [1, -i]]`. -/
private lemma topHolAnti_eval_stdBasis (k m : ℕ) :
    ((Complex.I / (2 * (Real.pi : ℂ))) ^ (m * k)) *
      ((-1 : ℂ) ^ (m * k * (m * k - 1) / 2)) *
        (castAlt (by ring : m * k + m * k = 2 * m * k)
          (wedgeAlt (topHolForm k m) (topAntiForm k m))) (stdBasis k m) =
      (((Real.pi : ℝ)⁻¹ ^ (m * k) : ℝ) : ℂ) := by
  let e : Fin (m * k) → Alt (E_chart k m) 1 := fun p =>
    have hk : 0 < k := pos_right_fin_mul p
    dzForm ⟨p.val / k, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩ ⟨p.val % k, Nat.mod_lt _ hk⟩
  let f : Fin (m * k) → Alt (E_chart k m) 1 := fun p =>
    have hk : 0 < k := pos_right_fin_mul p
    dzBarForm ⟨p.val / k, Nat.div_lt_of_lt_mul (by linarith [p.isLt])⟩ ⟨p.val % k, Nat.mod_lt _ hk⟩
  have h1 : ((-1 : ℂ) ^ (m * k * (m * k - 1) / 2)) •
      castAlt (by ring : m * k + m * k = 2 * m * k) (wedgeAlt (topHolForm k m) (topAntiForm k m)) =
      castAlt (by ring : m * k * 2 = 2 * m * k)
        (wedgeList (fun idx : Fin (m * k * 2) =>
          if idx.val % 2 = 0 then e ⟨idx.val / 2, by omega⟩ else f ⟨idx.val / 2, by omega⟩)) := by
    have hwl : castAlt (by ring : m * k + m * k = 2 * m * k) (wedgeAlt (topHolForm k m) (topAntiForm k m)) =
        castAlt (by ring : m * k * 1 + m * k * 1 = 2 * m * k) (wedgeAlt (wedgeSeq e) (wedgeSeq f)) := by
      unfold topHolForm topAntiForm
      rw [← wedgeSeq_one_eq_wedgeList e, ← wedgeSeq_one_eq_wedgeList f,
        EvenFormAlg.wedgeAlt_castAlt_left, EvenFormAlg.wedgeAlt_castAlt_right, castAlt_trans, castAlt_trans]
    rw [hwl, ← castAlt_smul, ← wedgeSeq_pairs_eq_wedgeList]
    have h' : ((-1 : ℂ) ^ (m * k * (m * k - 1) / 2)) • wedgeAlt (wedgeSeq e) (wedgeSeq f) =
        castAlt (by ring : m * k * (1 + 1) = m * k * 1 + m * k * 1)
          (wedgeSeq (fun p : Fin (m * k) => wedgeAlt (e p) (f p))) := by
      simpa [one_mul] using (wedgeSeq_interleave e f).symm
    rw [h', castAlt_trans]
  have hdet : ((-1 : ℂ) ^ (m * k * (m * k - 1) / 2)) *
      (castAlt (by ring : m * k + m * k = 2 * m * k)
        (wedgeAlt (topHolForm k m) (topAntiForm k m))) (stdBasis k m) = (-2 * Complex.I) ^ (m * k) := by
    have hev := congrArg (fun ω => ω (stdBasis k m)) h1
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hev
    rw [hev, castAlt_apply, wedgeList_apply]
    let eqv : Fin 2 × Fin (m * k) ≃ Fin (m * k * 2) :=
      { toFun := fun ⟨b, p⟩ => ⟨2 * p.val + b.val, by have := b.isLt; have := p.isLt; omega⟩
        invFun := fun idx => (⟨idx.val % 2, Nat.mod_lt _ (by norm_num)⟩, ⟨idx.val / 2, by omega⟩)
        left_inv := fun ⟨b, p⟩ => by ext <;> dsimp <;> have := b.isLt <;> omega
        right_inv := fun idx => by ext; dsimp; omega }
    rw [← Matrix.det_reindex_self eqv.symm]
    let B : Matrix (Fin 2) (Fin 2) ℂ := ![![(1 : ℂ), Complex.I], ![(1 : ℂ), -Complex.I]]
    have hmat : (Matrix.of fun i j : Fin (m * k * 2) =>
          (if i.val % 2 = 0 then e ⟨i.val / 2, by omega⟩ else f ⟨i.val / 2, by omega⟩)
            (fun _ => (stdBasis k m ∘ ⇑(finCongr (by ring : m * k * 2 = 2 * m * k))) j)).reindex eqv.symm eqv.symm =
        Matrix.blockDiagonal (fun _ : Fin (m * k) => B) := by
      ext ⟨b₁, p₁⟩ ⟨b₂, p₂⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.of_apply,
        Function.comp_apply, eqv, Equiv.coe_fn_mk]
      have hk : 0 < k := pos_right_fin_mul p₁
      have hdiv1 : (2 * p₁.val + b₁.val) / 2 = p₁.val := by have := b₁.isLt; omega
      have hdiv2 : (2 * p₂.val + b₂.val) / 2 = p₂.val := by have := b₂.isLt; omega
      have hmod1 : (2 * p₁.val + b₁.val) % 2 = b₁.val := by have := b₁.isLt; omega
      have hmod2 : (2 * p₂.val + b₂.val) % 2 = b₂.val := by have := b₂.isLt; omega
      have hp1 : (⟨(2 * p₁.val + b₁.val) / 2, by have := b₁.isLt; have := p₁.isLt; omega⟩ : Fin (m * k)) = p₁ :=
        Fin.ext hdiv1
      have hpair_iff : ∀ q : Fin (m * k), (p₁.val / k = q.val / k ∧ p₁.val % k = q.val % k) ↔ p₁ = q := fun q =>
        ⟨fun ⟨hq, hr⟩ => by ext; have d1 := Nat.div_add_mod p₁.val k; have d2 := Nat.div_add_mod q.val k; rw [hq, hr] at d1; omega,
         fun h => by subst h; exact ⟨rfl, rfl⟩⟩
      rw [hp1, Matrix.blockDiagonal_apply]
      have hstd : ∀ (q : Fin (m * k)) (b : Fin 2),
          stdBasis k m (finCongr (by ring : m * k * 2 = 2 * m * k) ⟨2 * q.val + b.val, by have := b.isLt; have := q.isLt; omega⟩)
            ⟨p₁.val / k, Nat.div_lt_of_lt_mul (by linarith [p₁.isLt])⟩ ⟨p₁.val % k, Nat.mod_lt _ hk⟩ =
          if p₁ = q then (if b = 0 then (1 : ℂ) else Complex.I) else 0 := fun q b => by
        rw [stdBasis_apply]
        have hd : (2 * q.val + b.val) / 2 = q.val := by have := b.isLt; omega
        have hm : (2 * q.val + b.val) % 2 = b.val := by have := b.isLt; omega
        change (if p₁.val / k = (2 * q.val + b.val) / 2 / k ∧ p₁.val % k = (2 * q.val + b.val) / 2 % k then
          if (2 * q.val + b.val) % 2 = 0 then (1 : ℂ) else Complex.I else 0) = _
        rw [hd, hm]
        by_cases hp : p₁ = q
        · subst hp; simp only [and_self, ↓reduceIte]; fin_cases b <;> simp
        · have hne : ¬(p₁.val / k = q.val / k ∧ p₁.val % k = q.val % k) := fun h => hp ((hpair_iff q).mp h)
          simp [hp, hne]
      fin_cases b₁
      · simp only [hmod1, ↓reduceIte]
        change stdBasis k m _ _ _ = _
        rw [hstd p₂ b₂]
        by_cases hp : p₁ = p₂
        · subst hp; fin_cases b₂ <;> simp [B]
        · simp [hp]
      · simp only [hmod1, one_ne_zero, ↓reduceIte]
        change star (stdBasis k m _ _ _) = _
        rw [hstd p₂ b₂]
        by_cases hp : p₁ = p₂
        · subst hp; fin_cases b₂ <;> simp [B]
        · simp [hp]
    rw [hmat, Matrix.det_blockDiagonal]
    have h2x2 : B.det = -2 * Complex.I := by rw [Matrix.det_fin_two]; simp [B]; ring
    simp [h2x2]
  rw [mul_assoc, hdet, ← mul_pow]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hbase : Complex.I / (2 * (Real.pi : ℂ)) * (-2 * Complex.I) = ((Real.pi : ℝ)⁻¹ : ℂ) := by
    field_simp [hpi]; ring_nf; simp [Complex.I_sq]
  rw [hbase]; push_cast; rfl

/-- **Main Algebraic Positivity Theorem at `Z = 0`**:
For all `0 < k` and `0 < m`, the top Chern form `c_m(1 - chart0Val)^k` at `Z = 0` evaluated on
`stdBasis k m` has strictly positive real part. -/
theorem chern_top_chart0_zero_pos (k m : ℕ) (_hk : 0 < k) (_hm : 0 < m) :
    0 < ((castAlt (by ring : k * (2 * m) = 2 * m * k)
      (ChernWeil.wedgePow (ChernWeil.chernForm (Q0 k m) m) k 0)) (stdBasis k m)).re := by
  let c : ℂ := Complex.I / (2 * (Real.pi : ℂ))
  let D : Alt (E_chart k m) (2 * m) :=
    ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      castAlt (by ring : m * 2 = 2 * m) (wedgeSeq (fun a : Fin m => alpha0 (σ a) a))
  have hpow : ChernWeil.wedgePow (ChernWeil.chernForm (Q0 k m) m) k 0 =
      (c ^ (m * k)) • wedgeSeq (fun _ : Fin k => D) := by
    rw [← wedgeSeq_const, chernForm_Q0_zero_eq_det k m, wedgeSeq_smul, ← pow_mul]
  have hscaled : (((m.factorial : ℂ) ^ k)) •
      castAlt (by ring : k * (2 * m) = 2 * m * k)
        (ChernWeil.wedgePow (ChernWeil.chernForm (Q0 k m) m) k 0) =
      (c ^ (m * k)) • ((-1 : ℂ) ^ (m * k * (m * k - 1) / 2)) •
        ((∑ J : Fin k → Fin m → Fin k, ((coeffInt J : ℂ) ^ 2))) •
          castAlt (by ring : m * k + m * k = 2 * m * k) (wedgeAlt (topHolForm k m) (topAntiForm k m)) := by
    rw [hpow, castAlt_smul, smul_smul, mul_comm ((m.factorial : ℂ) ^ k) (c ^ (m * k)), ← smul_smul]
    congr 1; rw [← castAlt_smul, ← wedgeSeq_smul]
    have hmD : (m.factorial : ℂ) • D = ((-1 : ℂ) ^ (m * (m - 1) / 2)) • ∑ J : Fin m → Fin k,
        castAlt (by ring : m + m = 2 * m) (wedgeAlt (phiForm J) (psiForm J)) :=
      m_factorial_smul_det_alpha0 k m
    simp_rw [hmD]
    rw [wedgeSeq_smul, ← pow_mul, mul_comm (m * (m - 1) / 2) k, castAlt_smul, wedgeSeq_sum, castAlt_sum]
    have hterm : ∀ J : Fin k → Fin m → Fin k,
        castAlt (by ring : k * (2 * m) = 2 * m * k)
          (wedgeSeq (fun r : Fin k => castAlt (by ring : m + m = 2 * m) (wedgeAlt (phiForm (J r)) (psiForm (J r))))) =
        ((-1 : ℂ) ^ (m * m * (k * (k - 1) / 2))) • ((coeffInt J : ℂ) ^ 2) •
          castAlt (by ring : m * k + m * k = 2 * m * k) (wedgeAlt (topHolForm k m) (topAntiForm k m)) := by
      intro J
      have hcast_seq : ∀ {p q : ℕ} (hpq : p = q) (n : ℕ) (α : Fin n → Alt (E_chart k m) p),
          castAlt (by rw [hpq] : n * q = n * p) (wedgeSeq (fun r => castAlt hpq (α r))) = wedgeSeq α := by
        intro p q hpq n α; subst hpq; rfl
      rw [show castAlt (by ring : k * (2 * m) = 2 * m * k)
            (wedgeSeq (fun r : Fin k => castAlt (by ring : m + m = 2 * m) (wedgeAlt (phiForm (J r)) (psiForm (J r))))) =
            castAlt (by ring : k * m + k * m = 2 * m * k)
              (castAlt (by ring : k * (m + m) = k * m + k * m)
                (wedgeSeq (fun r : Fin k => wedgeAlt (phiForm (J r)) (psiForm (J r))))) from by
            rw [← hcast_seq (by ring : m + m = 2 * m) k (fun r => wedgeAlt (phiForm (J r)) (psiForm (J r))),
              castAlt_trans, castAlt_trans],
          wedgeSeq_interleave, castAlt_smul]
      congr 1; obtain ⟨hphi, hpsi⟩ := wedgeSeq_phi_psi_eq_coeffInt J
      have hwa : castAlt (by ring : k * m + k * m = 2 * m * k)
          (wedgeAlt (wedgeSeq (fun r : Fin k => phiForm (J r))) (wedgeSeq (fun r : Fin k => psiForm (J r)))) =
          castAlt (by ring : m * k + m * k = 2 * m * k)
            (wedgeAlt (castAlt (mul_comm k m) (wedgeSeq (fun r : Fin k => phiForm (J r))))
                      (castAlt (mul_comm k m) (wedgeSeq (fun r : Fin k => psiForm (J r))))) := by
        rw [EvenFormAlg.wedgeAlt_castAlt_left, EvenFormAlg.wedgeAlt_castAlt_right, castAlt_trans, castAlt_trans]
      rw [hwa, hphi, hpsi, wedgeAlt_smul_left, wedgeAlt_smul_right, castAlt_smul, castAlt_smul, smul_smul, sq]
    simp_rw [hterm]
    rw [← Finset.smul_sum, smul_smul, ← pow_add, choose2_mul, ← Finset.sum_smul]
  have heval := congrArg (fun ω => ω (stdBasis k m)) hscaled
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at heval
  have heval' : (((m.factorial : ℝ) ^ k : ℝ) : ℂ) *
      (castAlt (by ring : k * (2 * m) = 2 * m * k)
        (ChernWeil.wedgePow (ChernWeil.chernForm (Q0 k m) m) k 0)) (stdBasis k m) =
      (((∑ J : Fin k → Fin m → Fin k, ((coeffInt J : ℝ) ^ 2)) * ((Real.pi : ℝ)⁻¹ ^ (m * k)) : ℝ) : ℂ) := by
    rw [show (((m.factorial : ℝ) ^ k : ℝ) : ℂ) = ((m.factorial : ℂ) ^ k) from by push_cast; rfl, heval]
    have hsum_cast : (∑ J : Fin k → Fin m → Fin k, ((coeffInt J : ℂ) ^ 2)) =
        (((∑ J : Fin k → Fin m → Fin k, ((coeffInt J : ℝ) ^ 2)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsum_cast]
    calc c ^ (m * k) * ((-1 : ℂ) ^ (m * k * (m * k - 1) / 2) *
            (((∑ J : Fin k → Fin m → Fin k, (coeffInt J : ℝ) ^ 2 : ℝ) : ℂ) *
              (castAlt (by ring : m * k + m * k = 2 * m * k)
                (wedgeAlt (topHolForm k m) (topAntiForm k m))) (stdBasis k m)))
        = (((∑ J : Fin k → Fin m → Fin k, (coeffInt J : ℝ) ^ 2 : ℝ) : ℂ)) *
            (c ^ (m * k) * (-1 : ℂ) ^ (m * k * (m * k - 1) / 2) *
              (castAlt (by ring : m * k + m * k = 2 * m * k)
                (wedgeAlt (topHolForm k m) (topAntiForm k m))) (stdBasis k m)) := by ring
      _ = (((∑ J : Fin k → Fin m → Fin k, (coeffInt J : ℝ) ^ 2 : ℝ) : ℂ)) *
            (((Real.pi : ℝ)⁻¹ ^ (m * k) : ℝ) : ℂ) := by rw [topHolAnti_eval_stdBasis]
      _ = _ := by push_cast; rfl
  have hre := congrArg Complex.re heval'
  simp only [Complex.re_ofReal_mul, Complex.ofReal_re] at hre
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) k
  have hpi_pos : (0 : ℝ) < (Real.pi : ℝ)⁻¹ ^ (m * k) := pow_pos (inv_pos.mpr Real.pi_pos) (m * k)
  have hsum_pos : (0 : ℝ) < ∑ J : Fin k → Fin m → Fin k, (coeffInt J : ℝ) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr (coeffInt_const_ne_zero k m)))
      (Finset.single_le_sum (f := fun J => (coeffInt J : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (fun (r : Fin k) (_ : Fin m) => r)))
  nlinarith [mul_pos hsum_pos hpi_pos]

/-! ### 5. Unitary Invariance, Holomorphic Conjugation Map, and Positivity Everywhere -/

private noncomputable def ofComplexRingHom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℂ →+* EvenFormAlg E where
  toFun := EvenFormAlg.ofComplex
  map_one' := by ext k v; simp only [EvenFormAlg.ofComplex, EvenFormAlg.one_coeff]
  map_mul' c₁ c₂ := by
    ext k v; rw [EvenFormAlg.mul_coeff]
    by_cases hk : k = 0
    · subst hk; rw [Fin.sum_univ_one]
      simp [EvenFormAlg.ofComplex, wedgeAlt_constOfIsEmpty_left, smul_eq_mul]
    · simp only [EvenFormAlg.ofComplex, hk, ↓reduceDIte, ContinuousAlternatingMap.sum_apply]
      symm; apply Finset.sum_eq_zero; intro i _
      by_cases hi : i.val = 0
      · simp [hi, hk, wedgeAlt_zero_right, castAlt_zero]
      · simp [hi, wedgeAlt_zero_left, castAlt_zero]
  map_zero' := by ext k v; by_cases hk : k = 0 <;> simp [EvenFormAlg.ofComplex, hk]
  map_add' c₁ c₂ := by
    ext k v; by_cases hk : k = 0
    · subst hk; simp [EvenFormAlg.ofComplex]
    · simp [EvenFormAlg.ofComplex, hk]

private lemma ofComplex_mul_ofTwoForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (α : Alt E 2) :
    EvenFormAlg.ofComplex c * EvenFormAlg.ofTwoForm α = EvenFormAlg.ofTwoForm (c • α) := by
  ext k v; rw [EvenFormAlg.mul_coeff]
  by_cases hk : k = 1
  · subst hk; rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_one, Nat.sub_self, EvenFormAlg.ofComplex,
      EvenFormAlg.ofTwoForm, ↓reduceDIte, one_ne_zero, zero_ne_one, wedgeAlt_zero_left,
      add_zero, castAlt_rfl, wedgeAlt_constOfIsEmpty_left, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  · simp only [EvenFormAlg.ofTwoForm, hk, ↓reduceDIte, ContinuousAlternatingMap.sum_apply]
    apply Finset.sum_eq_zero; intro i _
    by_cases hi : i.val = 0
    · simp [EvenFormAlg.ofComplex, hi, hk, wedgeAlt_zero_right, castAlt_zero]
    · simp [EvenFormAlg.ofComplex, hi, wedgeAlt_zero_left, castAlt_zero]

private lemma ofTwoForm_fin_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (s : Finset (Fin N)) (g : Fin N → Alt E 2) :
    EvenFormAlg.ofTwoForm (∑ t ∈ s, g t) = ∑ t ∈ s, EvenFormAlg.ofTwoForm (g t) := by
  induction s using Finset.induction_on with
  | empty => ext k v; by_cases hk : k = 1 <;> simp [EvenFormAlg.ofTwoForm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext k v; by_cases hk : k = 1
    · subst hk; simp [EvenFormAlg.ofTwoForm]
    · simp [EvenFormAlg.ofTwoForm, hk]

private lemma unitary_mul_collapse {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (A B : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (∑ l : Fin N, (U.1 * A * U.1ᴴ) i l * (U.1 * B * U.1ᴴ) l j) = (U.1 * (A * B) * U.1ᴴ) i j := by
  have h1 : (U.1 * A * U.1ᴴ) * (U.1 * B * U.1ᴴ) = U.1 * (A * B) * U.1ᴴ := by
    have hU'U : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    calc U.1 * A * U.1ᴴ * (U.1 * B * U.1ᴴ)
        = U.1 * A * (U.1ᴴ * U.1) * B * U.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U.1 * (A * B) * U.1ᴴ := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  exact (congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) h1)

/-- Unitary invariance of `chernForm`: conjugating a differentiable projection-valued map by a
constant unitary matrix leaves every Chern form invariant. -/
theorem chernForm_unitary_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) {P : E → Matrix (Fin N) (Fin N) ℂ}
    {x : E} (hP : ∀ a b, DifferentiableAt ℝ (fun y => P y a b) x) (r : ℕ) :
    ChernWeil.chernForm (fun y => U.1 * P y * U.1ᴴ) r x = ChernWeil.chernForm P r x := by
  have hUU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  -- Step 1: `d(U P Uᴴ) = U (dP) Uᴴ`
  have hd : ∀ i j : Fin N,
      matFormEntry (matExtDeriv (fun y => U.1 * P y * U.1ᴴ)) i j x =
        ∑ a : Fin N, ∑ b : Fin N, (U.1 i a * U.1ᴴ b j) • matFormEntry (matExtDeriv P) a b x := by
    intro i j; ext v
    rw [matFormEntry_matExtDeriv_apply]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      matFormEntry_matExtDeriv_apply]
    have hfun : (fun y => (U.1 * P y * U.1ᴴ) i j) =
        fun y => ∑ a : Fin N, ∑ b : Fin N, (U.1 i a * U.1ᴴ b j) * P y a b := by
      funext y; simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hfun]
    have hfd : HasFDerivAt (fun y => ∑ a : Fin N, ∑ b : Fin N, (U.1 i a * U.1ᴴ b j) * P y a b)
        (∑ a : Fin N, ∑ b : Fin N, (U.1 i a * U.1ᴴ b j) • fderiv ℝ (fun y => P y a b) x) x :=
      HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ =>
        (hP a b).hasFDerivAt.const_mul (U.1 i a * U.1ᴴ b j)
    rw [hfd.fderiv]; simp [smul_eq_mul]
  -- Step 2: `projCurv (U P Uᴴ) = U (projCurv P) Uᴴ`
  have hcurv : ∀ i j : Fin N,
      matFormEntry (projCurv (fun y => U.1 * P y * U.1ᴴ)) i j x =
        ∑ a : Fin N, ∑ b : Fin N, (U.1 i a * U.1ᴴ b j) • matFormEntry (projCurv P) a b x := by
    intro i j; ext v
    let dPmat : (Fin 1 → E) → Matrix (Fin N) (Fin N) ℂ := fun w =>
      Matrix.of fun a b => matFormEntry (matExtDeriv P) a b x w
    have hd_mat : ∀ a b w, matFormEntry (matExtDeriv (fun y => U.1 * P y * U.1ᴴ)) a b x w =
        (U.1 * dPmat w * U.1ᴴ) a b := fun a b w => by
      rw [hd a b]; simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, Matrix.mul_apply, dPmat, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
    have hwedge : ∀ p q : Fin N,
        matFormEntry (matWedge (matExtDeriv (fun y => U.1 * P y * U.1ᴴ))
                               (matExtDeriv (fun y => U.1 * P y * U.1ᴴ))) p q x v =
          (U.1 * (Matrix.of fun a b => matFormEntry (matWedge (matExtDeriv P) (matExtDeriv P)) a b x v) * U.1ᴴ) p q := by
      intro p q
      simp only [matFormEntry_matWedge, wedge, ContinuousAlternatingMap.sum_apply, wedgeAlt_apply, hd_mat]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hmid : ∑ σ : Equiv.Perm (Fin (1 + 1)),
            ∑ l : Fin N, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ((U.1 * dPmat (fun i => v (σ (Fin.castAdd 1 i))) * U.1ᴴ) p l *
               (U.1 * dPmat (fun j => v (σ (Fin.natAdd 1 j))) * U.1ᴴ) l q) =
          (U.1 * (∑ σ : Equiv.Perm (Fin (1 + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
            (dPmat (fun i => v (σ (Fin.castAdd 1 i))) * dPmat (fun j => v (σ (Fin.natAdd 1 j))))) * U.1ᴴ) p q := by
        simp_rw [← Finset.mul_sum, unitary_mul_collapse]
        rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
        exact Finset.sum_congr rfl fun σ _ => by simp
      rw [hmid]
      have hmat_eq : (((Nat.factorial 1 * Nat.factorial 1 : ℝ)⁻¹ : ℝ) : ℂ) •
          (∑ σ : Equiv.Perm (Fin (1 + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
            (dPmat (fun i => v (σ (Fin.castAdd 1 i))) * dPmat (fun j => v (σ (Fin.natAdd 1 j))))) =
          Matrix.of fun a b => ∑ l : Fin N,
            (((Nat.factorial 1 * Nat.factorial 1 : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ σ : Equiv.Perm (Fin (1 + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                (dPmat (fun i => v (σ (Fin.castAdd 1 i))) a l * dPmat (fun j => v (σ (Fin.natAdd 1 j))) l b) := by
        ext a b
        simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      calc (((Nat.factorial 1 * Nat.factorial 1 : ℝ)⁻¹ : ℝ) : ℂ) *
            (U.1 * (∑ σ : Equiv.Perm (Fin (1 + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
              (dPmat (fun i => v (σ (Fin.castAdd 1 i))) * dPmat (fun j => v (σ (Fin.natAdd 1 j))))) * U.1ᴴ) p q
          = (U.1 * ((((Nat.factorial 1 * Nat.factorial 1 : ℝ)⁻¹ : ℝ) : ℂ) •
              (∑ σ : Equiv.Perm (Fin (1 + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
                (dPmat (fun i => v (σ (Fin.castAdd 1 i))) * dPmat (fun j => v (σ (Fin.natAdd 1 j)))))) * U.1ᴴ) p q := by
            simp
        _ = _ := by rw [hmat_eq]; rfl
    simp only [projCurv, matFormEntry_matMulLeft, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    simp_rw [hwedge]
    rw [unitary_mul_collapse]
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  -- Step 3: `curvMatAlg (U P Uᴴ) x = U_alg * curvMatAlg P x * U_algᴴ`
  let φ := ofComplexRingHom E
  let Ua : Matrix (Fin N) (Fin N) (EvenFormAlg E) := U.1.map φ
  let UaH : Matrix (Fin N) (Fin N) (EvenFormAlg E) := U.1ᴴ.map φ
  have hUa_mul : Ua * UaH = 1 := by
    change φ.mapMatrix U.1 * φ.mapMatrix U.1ᴴ = 1; rw [← map_mul, hUU, map_one]
  have hcurv_alg : curvMatAlg (fun y => U.1 * P y * U.1ᴴ) x = Ua * curvMatAlg P x * UaH := by
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Ua, UaH, Matrix.map_apply, curvMatAlg, Matrix.of_apply, φ,
      ofComplexRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    have hsum : ∑ b : Fin N, (∑ a : Fin N, EvenFormAlg.ofComplex (U.1 i a) *
          EvenFormAlg.ofTwoForm (matFormEntry (scaledCurv P) a b x)) *
          EvenFormAlg.ofComplex (U.1ᴴ b j) =
        EvenFormAlg.ofTwoForm (∑ a : Fin N, ∑ b : Fin N,
          (U.1 i a * U.1ᴴ b j) • matFormEntry (scaledCurv P) a b x) := by
      rw [ofTwoForm_fin_sum]; simp_rw [ofTwoForm_fin_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [mul_comm _ (EvenFormAlg.ofComplex (U.1ᴴ b j)),
          ofComplex_mul_ofTwoForm, ofComplex_mul_ofTwoForm, smul_smul, mul_comm]
    rw [hsum]; congr 1
    rw [matFormEntry_scaledCurv, hcurv i j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [matFormEntry_scaledCurv, smul_smul, smul_smul, mul_comm]
  have htot : totalChernAlg (fun y => U.1 * P y * U.1ᴴ) x = totalChernAlg P x := by
    rw [totalChernAlg, totalChernAlg, hcurv_alg]
    have h1 : (1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + Ua * curvMatAlg P x * UaH =
        Ua * ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + curvMatAlg P x) * UaH := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUa_mul]
    rw [h1, Matrix.det_mul, Matrix.det_mul]
    calc Ua.det * (1 + curvMatAlg P x).det * UaH.det
        = (Ua.det * UaH.det) * (1 + curvMatAlg P x).det := by ring
      _ = (Ua * UaH).det * (1 + curvMatAlg P x).det := by rw [Matrix.det_mul]
      _ = (1 + curvMatAlg P x).det := by rw [hUa_mul, Matrix.det_one, one_mul]
  exact congrArg (fun a => a.coeff r) htot

/-- Pullback commutes with `wedgePow`. -/
lemma pullbackForm_wedgePow {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {p : ℕ} (f : E' → E) (ω : Form E p) (k : ℕ) (x : E') :
    pullbackForm f (wedgePow ω k) x = wedgePow (pullbackForm f ω) k x := by
  induction k with
  | zero => ext v; simp [pullbackForm, wedgePow, castAlt_apply]
  | succ k ih =>
    ext v; simp only [wedgePow, castForm, pullbackForm, castAlt_compContinuousLinearMap]
    rw [← pullbackForm, pullback_wedge]; simp only [wedge, ih]

/-! #### Holomorphic Conjugation-Chart Map -/

private def conjTransTop {k m : ℕ} (U : Matrix.unitaryGroup (Fin (k + m)) ℂ)
    (σ τ : Equiv.Perm (Fin (k + m))) (Z : E_chart k m) : CSM k k :=
  CStarMatrix.ofMatrix fun i j =>
    ((permMat τ).conjTranspose * CStarMatrix.ofMatrix U.1 * permMat σ * V0 Z) (Fin.castAdd m i) j

private def conjTransBot {k m : ℕ} (U : Matrix.unitaryGroup (Fin (k + m)) ℂ)
    (σ τ : Equiv.Perm (Fin (k + m))) (Z : E_chart k m) : CSM m k :=
  CStarMatrix.ofMatrix fun i j =>
    ((permMat τ).conjTranspose * CStarMatrix.ofMatrix U.1 * permMat σ * V0 Z) (Fin.natAdd k i) j

private lemma conjTrans_conj {k m : ℕ} (U : Matrix.unitaryGroup (Fin (k + m)) ℂ)
    (σ τ : Equiv.Perm (Fin (k + m))) (Z : E_chart k m) :
    (permMat τ).conjTranspose * conjGrVal U (chartPermVal σ Z) * permMat τ =
      vertStack (conjTransTop U σ τ Z) (conjTransBot U σ τ Z) * Ring.inverse (gramMat Z) *
        (vertStack (conjTransTop U σ τ Z) (conjTransBot U σ τ Z)).conjTranspose := by
  have hvs : (permMat τ).conjTranspose * CStarMatrix.ofMatrix U.1 * permMat σ * V0 Z =
      vertStack (conjTransTop U σ τ Z) (conjTransBot U σ τ Z) := by
    ext i j; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
      simp only [vertStack_apply, Fin.addCases_left, Fin.addCases_right] <;> rfl
  rw [← hvs]; unfold chartPermVal conjGrVal chart0Val
  have hσ : CStarMatrix.ofMatrix (permUnitary σ).1 = permMat σ := rfl
  have hct_mul : ∀ {l p q : ℕ} (A : CSM l p) (B : CSM p q), (A * B).conjTranspose = B.conjTranspose * A.conjTranspose :=
    fun A B => Matrix.conjTranspose_mul A B
  have hct_ct : ∀ {p q : ℕ} (A : CSM p q), A.conjTranspose.conjTranspose = A := fun A => by ext i j; exact star_star (A i j)
  have hmul_assoc : ∀ {l p q r : ℕ} (A : CSM l p) (B : CSM p q) (C : CSM q r), A * B * C = A * (B * C) :=
    fun A B C => Matrix.mul_assoc A B C
  rw [hσ, hct_mul, hct_mul, hct_mul, hct_ct]; simp only [hmul_assoc]

private lemma conjTransTop_isUnit {k m : ℕ} (U : Matrix.unitaryGroup (Fin (k + m)) ℂ)
    (σ τ : Equiv.Perm (Fin (k + m))) {Z : E_chart k m}
    (hZ : conjGr U (chartPerm σ Z) ∈ chartOpen τ) : IsUnit (conjTransTop U σ τ Z) := by
  have htop : topLeftBlock ((permMat τ).conjTranspose * conjGrVal U (chartPermVal σ Z) * permMat τ) =
      conjTransTop U σ τ Z * Ring.inverse (gramMat Z) * (conjTransTop U σ τ Z).conjTranspose := by
    rw [conjTrans_conj, vertStack_mul_mul_ct, topLeftBlock_fromBlocks]
  have hu : IsUnit (conjTransTop U σ τ Z * Ring.inverse (gramMat Z) * (conjTransTop U σ τ Z).conjTranspose) := htop ▸ hZ
  have hdet : (CStarMatrix.ofMatrix.symm (conjTransTop U σ τ Z)).det ≠ 0 := by
    intro h0; obtain ⟨v, hv⟩ := hu
    have hdet0 : (CStarMatrix.ofMatrix.symm (v : CSM k k)).det = 0 := by
      rw [hv]
      change (CStarMatrix.ofMatrix.symm (conjTransTop U σ τ Z) * CStarMatrix.ofMatrix.symm (Ring.inverse (gramMat Z)) *
        CStarMatrix.ofMatrix.symm (conjTransTop U σ τ Z).conjTranspose).det = 0
      rw [Matrix.det_mul, Matrix.det_mul, h0, zero_mul, zero_mul]
    have h1 : (CStarMatrix.ofMatrix.symm (v : CSM k k) * CStarMatrix.ofMatrix.symm (↑v⁻¹ : CSM k k)).det = 1 := by
      rw [show CStarMatrix.ofMatrix.symm (v : CSM k k) * CStarMatrix.ofMatrix.symm (↑v⁻¹ : CSM k k) = 1 from
        congrArg CStarMatrix.ofMatrix.symm v.mul_inv, Matrix.det_one]
    rw [Matrix.det_mul, hdet0, zero_mul] at h1; exact zero_ne_one h1
  obtain ⟨u, hu'⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨⟨conjTransTop U σ τ Z, CStarMatrix.ofMatrix (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ), ?_, ?_⟩, rfl⟩
  · exact CStarMatrix.ofMatrix.symm.injective (show CStarMatrix.ofMatrix.symm (conjTransTop U σ τ Z) *
      (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ) = 1 by rw [← hu']; exact u.mul_inv)
  · exact CStarMatrix.ofMatrix.symm.injective (show (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ) *
      CStarMatrix.ofMatrix.symm (conjTransTop U σ τ Z) = 1 by rw [← hu']; exact u.inv_mul)

private lemma conjTrans_eq_rat {k m : ℕ} (U : Matrix.unitaryGroup (Fin (k + m)) ℂ)
    (σ τ : Equiv.Perm (Fin (k + m))) {Z : E_chart k m}
    (hZ : conjGr U (chartPerm σ Z) ∈ chartOpen τ) :
    chartInv τ (conjGrVal U (chartPermVal σ Z)) =
      conjTransBot U σ τ Z * Ring.inverse (conjTransTop U σ τ Z) := by
  unfold chartInv; rw [conjTrans_conj, vertStack_mul_mul_ct, topLeftBlock_fromBlocks, botLeftBlock_fromBlocks]
  obtain ⟨u₁, hu₁⟩ := conjTransTop_isUnit U σ τ hZ; obtain ⟨uG, huG⟩ := isUnit_gramMat Z
  have hct_mul : ∀ (A B : CSM k k), (A * B).conjTranspose = B.conjTranspose * A.conjTranspose :=
    fun A B => Matrix.conjTranspose_mul A B
  obtain ⟨u₂, hu₂⟩ : IsUnit (conjTransTop U σ τ Z).conjTranspose :=
    ⟨⟨(conjTransTop U σ τ Z).conjTranspose, (↑u₁⁻¹ : CSM k k).conjTranspose,
      by rw [← hct_mul, ← hu₁, Units.inv_mul, ← CStarMatrix.star_eq_conjTranspose, star_one],
      by rw [← hct_mul, ← hu₁, Units.mul_inv, ← CStarMatrix.star_eq_conjTranspose, star_one]⟩, rfl⟩
  have hinv : Ring.inverse (conjTransTop U σ τ Z * Ring.inverse (gramMat Z) * (conjTransTop U σ τ Z).conjTranspose) =
      (↑u₂⁻¹ : CSM k k) * gramMat Z * (↑u₁⁻¹ : CSM k k) := by
    rw [← hu₂, ← hu₁, ← huG, Ring.inverse_unit]
    have hp : (u₁ : CSM k k) * (↑uG⁻¹ : CSM k k) * u₂ = ((u₁ * uG⁻¹ * u₂ : (CSM k k)ˣ) : CSM k k) := rfl
    rw [hp, Ring.inverse_unit]; simp [mul_assoc]
  rw [hinv, ← hu₂, ← hu₁, ← huG, Ring.inverse_unit]
  have hmul_assoc : ∀ {l p q r : ℕ} (A : CSM l p) (B : CSM p q) (C : CSM q r), A * B * C = A * (B * C) :=
    fun A B C => Matrix.mul_assoc A B C
  have hmul_one : ∀ {p q : ℕ} (A : CSM p q), A * (1 : CSM q q) = A := fun A => Matrix.mul_one A
  calc _ = conjTransBot U σ τ Z * ((↑uG⁻¹ : CSM k k) * ((u₂ : CSM k k) * (↑u₂⁻¹ : CSM k k)) * (uG : CSM k k)) * (↑u₁⁻¹ : CSM k k) := by
        simp only [hmul_assoc]
    _ = conjTransBot U σ τ Z * Ring.inverse (u₁ : CSM k k) := by
        rw [Units.mul_inv, hmul_one, Units.inv_mul, hmul_one, Ring.inverse_unit]

/-- Every unitary conjugation expressed in charts is holomorphic (`ContDiffOn ℂ ⊤`). -/
lemma contDiffOn_conjChartMap_complex {k m : ℕ} (U : Matrix.unitaryGroup (Fin (k + m)) ℂ)
    (σ τ : Equiv.Perm (Fin (k + m))) :
    ContDiffOn ℂ ⊤ (fun Z : E_chart k m => chartInv τ (conjGrVal U (chartPermVal σ Z)))
      { Z | conjGr U (chartPerm σ Z) ∈ chartOpen τ } := by
  have : FiniteDimensional ℂ (CSM (k + m) k) := CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  let P := (permMat τ).conjTranspose * CStarMatrix.ofMatrix U.1 * permMat σ
  let L₁ : CSM (k + m) k →L[ℂ] CSM k k := LinearMap.toContinuousLinearMap
    { toFun := fun M => CStarMatrix.ofMatrix fun i j => (P * M) (Fin.castAdd m i) j
      map_add' := fun M₁ M₂ => by ext i j; exact congrArg (fun X : CSM (k + m) k => X (Fin.castAdd m i) j) (Matrix.mul_add P M₁ M₂)
      map_smul' := fun c M => by ext i j; exact congrArg (fun X : CSM (k + m) k => X (Fin.castAdd m i) j) (Matrix.mul_smul P c M) }
  let L₂ : CSM (k + m) k →L[ℂ] CSM m k := LinearMap.toContinuousLinearMap
    { toFun := fun M => CStarMatrix.ofMatrix fun i j => (P * M) (Fin.natAdd k i) j
      map_add' := fun M₁ M₂ => by ext i j; exact congrArg (fun X : CSM (k + m) k => X (Fin.natAdd k i) j) (Matrix.mul_add P M₁ M₂)
      map_smul' := fun c M => by ext i j; exact congrArg (fun X : CSM (k + m) k => X (Fin.natAdd k i) j) (Matrix.mul_smul P c M) }
  have hV0 : ContDiff ℂ ⊤ (V0 (k := k) (m := m)) := by
    rw [show V0 (k := k) (m := m) = fun Z => vertStack (1 : CSM k k) 0 + botStackCLM k m k Z from by
      ext Z i j; refine Fin.addCases (fun _ => by simp [V0]) (fun _ => by simp [V0]) i]
    exact contDiff_const.add (botStackCLM k m k).contDiff
  have h1 : ContDiff ℂ ⊤ (conjTransTop U σ τ) := L₁.contDiff.comp hV0
  have h2 : ContDiff ℂ ⊤ (conjTransBot U σ τ) := L₂.contDiff.comp hV0
  have hinv : ContDiffOn ℂ ⊤ (fun Z : E_chart k m => Ring.inverse (conjTransTop U σ τ Z))
      { Z | conjGr U (chartPerm σ Z) ∈ chartOpen τ } := fun Z hZ => by
    obtain ⟨u, hu⟩ := conjTransTop_isUnit U σ τ hZ
    exact ((hu ▸ contDiffAt_ringInverse ℂ u : ContDiffAt ℂ ⊤ Ring.inverse (conjTransTop U σ τ Z)).comp Z h1.contDiffAt).contDiffWithinAt
  exact (contDiffOn_csm_mul_complex h2.contDiffOn hinv).congr fun Z hZ => conjTrans_eq_rat U σ τ hZ

private lemma chartPerm_one_eq_chart0 {k m : ℕ} (Z : E_chart k m) :
    chartPerm (1 : Equiv.Perm (Fin (k + m))) Z = chart0 k m Z := by
  apply Subtype.ext
  change permMat 1 * chart0Val k m Z * (permMat 1).conjTranspose = chart0Val k m Z
  have h1 : permMat (1 : Equiv.Perm (Fin (k + m))) = 1 := by
    ext i j; change (if i = j then (1 : ℂ) else 0) = (1 : Matrix (Fin (k + m)) (Fin (k + m)) ℂ) i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [h1, ← CStarMatrix.star_eq_conjTranspose, star_one, one_mul, mul_one]

private lemma conjGr_inv_cancel {k n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (P : Gr k n) :
    conjGr U⁻¹ (conjGr U P) = P := by
  apply Subtype.ext
  change (CStarMatrix.ofMatrix U.1).conjTranspose *
      (CStarMatrix.ofMatrix U.1 * P.1 * (CStarMatrix.ofMatrix U.1).conjTranspose) *
      (CStarMatrix.ofMatrix U.1).conjTranspose.conjTranspose = P.1
  rw [show (CStarMatrix.ofMatrix U.1).conjTranspose.conjTranspose = CStarMatrix.ofMatrix U.1 from by ext i j; exact star_star _]
  calc _ = ((CStarMatrix.ofMatrix U.1).conjTranspose * CStarMatrix.ofMatrix U.1) * P.1 *
        ((CStarMatrix.ofMatrix U.1).conjTranspose * CStarMatrix.ofMatrix U.1) := by simp only [mul_assoc]
    _ = P.1 := by rw [u_ct_mul, one_mul, mul_one]

private lemma conjGr_cancel_inv {k n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (P : Gr k n) :
    conjGr U (conjGr U⁻¹ P) = P := by simpa using conjGr_inv_cancel U⁻¹ P

private lemma contDiff_Q0 (k m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Q0 k m) := by
  let L : CSM (k + m) (k + m) →L[ℂ] Matrix (Fin (k + m)) (Fin (k + m)) ℂ :=
    (CStarMatrix.ofMatrixL : Matrix (Fin (k + m)) (Fin (k + m)) ℂ ≃L[ℂ] CSM (k + m) (k + m)).symm.toContinuousLinearMap
  exact (L.restrictScalars ℝ).contDiff.comp (contDiff_const.sub ((contDiff_chart0Val k m).of_le le_top))

private lemma contDiff_QPerm {k m : ℕ} (σ : Equiv.Perm (Fin (k + m))) :
    ContDiff ℝ (⊤ : ℕ∞) (QPerm (k := k) (m := m) σ) := by
  let L : CSM (k + m) (k + m) →L[ℂ] Matrix (Fin (k + m)) (Fin (k + m)) ℂ :=
    (CStarMatrix.ofMatrixL : Matrix (Fin (k + m)) (Fin (k + m)) ℂ ≃L[ℂ] CSM (k + m) (k + m)).symm.toContinuousLinearMap
  exact (L.restrictScalars ℝ).contDiff.comp
    (contDiff_const.sub (((contDiff_conjGrVal (permUnitary σ)).comp (contDiff_chart0Val k m)).of_le le_top))

private lemma castAlt_pullbackForm_apply {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {p q : ℕ} (hpq : p = q)
    (f : E' → E) (ω : Form E p) (x : E') (v : Fin q → E') :
    (castAlt hpq (pullbackForm f ω x)) v = (castAlt hpq (ω (f x))) (fun i => fderiv ℝ f x (v i)) := by
  rw [pullbackForm, ← castAlt_compContinuousLinearMap]; rfl

private lemma isOpen_conjChartDomain {k m : ℕ} (U : Matrix.unitaryGroup (Fin (k + m)) ℂ)
    (σ τ : Equiv.Perm (Fin (k + m))) :
    IsOpen { W : E_chart k m | conjGr U (chartPerm σ W) ∈ chartOpen τ } :=
  (isOpen_chartOpen τ).preimage ((conjGrHomeomorph U).continuous.comp
    ((conjGrHomeomorph (permUnitary σ)).continuous.comp ((contDiff_chart0Val k m).continuous.subtype_mk _)))

/-- **Positivity Everywhere on Every Chart**:
For all `0 < k`, `0 < m`, every chart permutation `σ`, and every `Z : E_chart k m`, the top Chern
form `c_m(1 - chartPermVal σ)^k` evaluated on `stdBasis k m` has strictly positive real part. -/
theorem chern_top_chartPerm_pos (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (σ : Equiv.Perm (Fin (k + m))) (Z₀ : E_chart k m) :
    0 < ((castAlt (by ring : k * (2 * m) = 2 * m * k)
      (ChernWeil.wedgePow (ChernWeil.chernForm (QPerm σ) m) k Z₀)) (stdBasis k m)).re := by
  obtain ⟨U, hU⟩ := conjGr_transitive (chartPerm σ Z₀)
  let U' : Matrix.unitaryGroup (Fin (k + m)) ℂ := U⁻¹
  have hU'_Z0 : conjGr U' (chartPerm σ Z₀) = chart0 k m 0 := by rw [← hU]; exact conjGr_inv_cancel U (chart0 k m 0)
  let g : E_chart k m → E_chart k m := fun W => chartInv 1 (conjGrVal U' (chartPermVal σ W))
  let h : E_chart k m → E_chart k m := fun Y => chartInv σ (conjGrVal U (chartPermVal 1 Y))
  let Ω : Set (E_chart k m) := { W | conjGr U' (chartPerm σ W) ∈ chartOpen 1 }
  let Ω' : Set (E_chart k m) := { Y | conjGr U (chartPerm 1 Y) ∈ chartOpen σ }
  have hΩ_open : IsOpen Ω := isOpen_conjChartDomain U' σ 1
  have hΩ'_open : IsOpen Ω' := isOpen_conjChartDomain U 1 σ
  have hZ0_mem : Z₀ ∈ Ω := by
    show conjGr U' (chartPerm σ Z₀) ∈ chartOpen 1; rw [hU'_Z0, ← chartPerm_one_eq_chart0]
    exact chartPerm_mem_chartOpen 1 0
  have h0_mem : (0 : E_chart k m) ∈ Ω' := by
    show conjGr U (chartPerm 1 0) ∈ chartOpen σ; rw [chartPerm_one_eq_chart0, hU]
    exact chartPerm_mem_chartOpen σ Z₀
  have hg_Z0 : g Z₀ = 0 := by
    have hval : conjGrVal U' (chartPermVal σ Z₀) = (chartPerm 1 0).1 := by
      rw [chartPerm_one_eq_chart0]; exact congrArg Subtype.val hU'_Z0
    simp only [g, hval]; exact chartInv_chartPerm 1 0
  have hg_hol : ContDiffOn ℂ ⊤ g Ω := contDiffOn_conjChartMap_complex U' σ 1
  have hh_hol : ContDiffOn ℂ ⊤ h Ω' := contDiffOn_conjChartMap_complex U 1 σ
  have hg_diffC : DifferentiableAt ℂ g Z₀ :=
    (hg_hol.differentiableOn (by simp)).differentiableAt (hΩ_open.mem_nhds hZ0_mem)
  have hh_diffC : DifferentiableAt ℂ h 0 :=
    (hh_hol.differentiableOn (by simp)).differentiableAt (hΩ'_open.mem_nhds h0_mem)
  have hhg_ev : (fun W => h (g W)) =ᶠ[𝓝 Z₀] id := by
    have hmem : Ω ∩ g ⁻¹' Ω' ∈ 𝓝 Z₀ :=
      Filter.inter_mem (hΩ_open.mem_nhds hZ0_mem)
        (hg_diffC.continuousAt.preimage_mem_nhds (by rw [hg_Z0]; exact hΩ'_open.mem_nhds h0_mem))
    filter_upwards [hmem] with W ⟨hW, _⟩
    have h1 : chartPerm 1 (g W) = conjGr U' (chartPerm σ W) := by
      change chartPerm 1 (chartInv 1 (conjGr U' (chartPerm σ W)).1) = _; exact chartPerm_chartInv 1 hW
    have h2 : conjGr U (chartPerm 1 (g W)) = chartPerm σ W := by rw [h1]; exact conjGr_cancel_inv U (chartPerm σ W)
    have h2' : conjGrVal U (chartPermVal 1 (g W)) = (chartPerm σ W).1 := congrArg Subtype.val h2
    simp only [h, h2', id_eq]; exact chartInv_chartPerm σ W
  have hcomp_deriv : (fderiv ℂ h 0).comp (fderiv ℂ g Z₀) = ContinuousLinearMap.id ℂ (E_chart k m) := by
    have h1 : HasFDerivAt (fun W => h (g W)) ((fderiv ℂ h (g Z₀)).comp (fderiv ℂ g Z₀)) Z₀ :=
      (hg_Z0 ▸ hh_diffC).hasFDerivAt.comp Z₀ hg_diffC.hasFDerivAt
    have h2 : HasFDerivAt (fun W => h (g W)) (ContinuousLinearMap.id ℂ (E_chart k m)) Z₀ :=
      (hasFDerivAt_id Z₀).congr_of_eventuallyEq hhg_ev
    rw [hg_Z0] at h1; exact h1.unique h2
  have hfderiv_eq : fderiv ℝ g Z₀ = (fderiv ℂ g Z₀).restrictScalars ℝ :=
    (hg_diffC.hasFDerivAt.restrictScalars ℝ).fderiv
  have hdet_pos : 0 < LinearMap.det (fderiv ℝ g Z₀).toLinearMap := by
    have : FiniteDimensional ℂ (E_chart k m) := CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
    rw [hfderiv_eq]
    exact det_restrictScalars_pos (fderiv ℂ g Z₀).toLinearMap
      ⟨(fderiv ℂ h 0).toLinearMap, congrArg ContinuousLinearMap.toLinearMap hcomp_deriv⟩
  have hQ_eq : ∀ W ∈ Ω, Q0 k m (g W) = U'.1 * QPerm σ W * U'.1ᴴ := by
    intro W hW
    have hchart : chart0Val k m (g W) = conjGrVal U' (chartPermVal σ W) := by
      have := congrArg Subtype.val (chartPerm_chartInv 1 hW); rwa [chartPerm_one_eq_chart0] at this
    unfold Q0 QPerm; rw [hchart]
    change 1 - U'.1 * CStarMatrix.ofMatrix.symm (chartPermVal σ W) * U'.1ᴴ =
      U'.1 * (1 - CStarMatrix.ofMatrix.symm (chartPermVal σ W)) * U'.1ᴴ
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U'.2]
  have hcm_pull : ChernWeil.chernForm (QPerm σ) m Z₀ =
      pullbackForm g (ChernWeil.chernForm (Q0 k m) m) Z₀ := by
    have h1 := chernForm_pullback hΩ_open isOpen_univ ((hg_hol.of_le le_top).restrict_scalars ℝ)
      (fun _ _ => Set.mem_univ _) (contDiff_Q0 k m).contDiffOn m Z₀ hZ0_mem
    have h2 := chernForm_congr_nhds hΩ_open hQ_eq m Z₀ hZ0_mem
    have hdiff_Q : ∀ a b, DifferentiableAt ℝ (fun y => QPerm σ y a b) Z₀ := fun a b =>
      ((matEntryCLM a b).contDiff.comp (contDiff_QPerm σ)).differentiable (by simp) Z₀
    rw [h1]; change ChernWeil.chernForm (QPerm σ) m Z₀ = ChernWeil.chernForm (fun x => Q0 k m (g x)) m Z₀
    rw [h2, chernForm_unitary_conj U' hdiff_Q m]
  have hpow_pull : ChernWeil.wedgePow (ChernWeil.chernForm (QPerm σ) m) k Z₀ =
      pullbackForm g (ChernWeil.wedgePow (ChernWeil.chernForm (Q0 k m) m) k) Z₀ := by
    have hpow_eq : ∀ {d : ℕ} (ω₁ ω₂ : Form (E_chart k m) d) (j : ℕ),
        ω₁ Z₀ = ω₂ Z₀ → wedgePow ω₁ j Z₀ = wedgePow ω₂ j Z₀ := by
      intro d ω₁ ω₂ j hω; induction j with
      | zero => rfl
      | succ j ih => simp only [wedgePow, castForm, wedge, ih, hω]
    rw [hpow_eq _ _ k hcm_pull, ← pullbackForm_wedgePow]
  have heval : (castAlt (by ring : k * (2 * m) = 2 * m * k)
        (ChernWeil.wedgePow (ChernWeil.chernForm (QPerm σ) m) k Z₀)) (stdBasis k m) =
      ((LinearMap.det (fderiv ℝ g Z₀).toLinearMap : ℝ) : ℂ) *
        (castAlt (by ring : k * (2 * m) = 2 * m * k)
          (ChernWeil.wedgePow (ChernWeil.chernForm (Q0 k m) m) k 0)) (stdBasis k m) := by
    rw [hpow_pull, castAlt_pullbackForm_apply, hg_Z0]
    rw [show stdBasis k m = ⇑(stdBasis_basis k m) from funext fun i => (stdBasis_basis_apply k m i).symm]
    exact alt_map_linearMap_basis _ (stdBasis_basis k m) (fderiv ℝ g Z₀).toLinearMap
  rw [heval, Complex.re_ofReal_mul]
  exact mul_pos hdet_pos (chern_top_chart0_zero_pos k m hk hm)

end BlackadarHandelman.Grassmannian
