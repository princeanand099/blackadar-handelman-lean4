import BlackadarHandelman.Structure.GrassmannianCW.Helpers
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra Matrix

namespace BlackadarHandelman
namespace GrassmannianCW

/-! ### 1. Schubert Cell Indexing and Finiteness -/

/-- For any order embedding `σ : Fin k ↪o Fin n`, we have `j ≤ σ j`. -/
lemma le_orderEmb_val {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k) : j.val ≤ (σ j).val := by
  cases k with
  | zero => exact j.elim0
  | succ k =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : (σ i.castSucc).val < (σ i.succ).val := σ.strictMono (Fin.castSucc_lt_succ)
      have hval : (i.castSucc : Fin (k + 1)).val = i.val := rfl
      change i.val + 1 ≤ (σ i.succ).val
      omega

/-- Block size `m_j = σ(j) - j` for the `j`-th coordinate of a Schubert cell. -/
def blockSize {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k) : ℕ :=
  (σ j).val - j.val

/-- Real dimension `2 * ∑ j, (σ(j) - j)` of the Schubert cell indexed by `σ`. -/
def schubertDim {k n : ℕ} (σ : Fin k ↪o Fin n) : ℕ :=
  2 * ∑ j : Fin k, blockSize σ j

/-- Schubert cells of real dimension `d` in `Gr k n`. -/
def SchubertCell (k n d : ℕ) : Type :=
  { σ : Fin k ↪o Fin n // schubertDim σ = d }

lemma schubertDim_le {k n : ℕ} (σ : Fin k ↪o Fin n) : schubertDim σ ≤ 2 * (k * n) := by
  unfold schubertDim
  have hsum : ∑ j : Fin k, blockSize σ j ≤ k * n := by
    calc ∑ j : Fin k, blockSize σ j
        ≤ ∑ _j : Fin k, n := Finset.sum_le_sum fun j _ =>
          le_trans (Nat.sub_le _ _) (le_of_lt (σ j).isLt)
      _ = k * n := by simp
  omega

lemma finite_schubertCell (k n d : ℕ) : Finite (SchubertCell k n d) := by
  have h1 : Finite (Fin k ↪o Fin n) :=
    Finite.of_injective (fun σ : Fin k ↪o Fin n => (σ : Fin k → Fin n))
      (fun σ₁ σ₂ h => by ext x; exact congrArg Fin.val (congrFun h x))
  exact Subtype.finite

lemma eventually_isEmpty_schubertCell (k n : ℕ) :
    ∀ᶠ d in Filter.atTop, IsEmpty (SchubertCell k n d) := by
  rw [Filter.eventually_atTop]
  refine ⟨2 * (k * n) + 1, fun d hd => ⟨fun σ => ?_⟩⟩
  have hle := schubertDim_le σ.1
  have heq := σ.2
  omega

/-! ### 2. Coordinate Sets `coordSet` and Embeddings `coordEmb` -/

/-- Coordinates `≤ σ(j)` excluding `{σ(0), ..., σ(j-1)}`. -/
def coordSet {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun c : Fin n => c ≤ σ j ∧ ∀ i : Fin k, i < j → c ≠ σ i)

lemma card_coordSet {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k) :
    (coordSet σ j).card = blockSize σ j + 1 := by
  let A : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => c ≤ σ j)
  let B : Finset (Fin n) := (Finset.univ.filter (fun i : Fin k => i < j)).image σ
  have hBA : B ⊆ A := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, le_of_lt (σ.strictMono hi.2)⟩
  have hdiff : coordSet σ j = A \ B := by
    ext c
    simp only [coordSet, A, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image,
      Finset.mem_univ, true_and, not_exists, not_and]
    constructor
    · rintro ⟨hle, hne⟩
      exact ⟨hle, fun i hi heq => hne i hi heq.symm⟩
    · rintro ⟨hle, hne⟩
      exact ⟨hle, fun i hi heq => hne i hi heq.symm⟩
  have hcardA : A.card = (σ j).val + 1 := by
    have hbij : A = Finset.Iic (σ j) := by
      ext c; simp [A]
    rw [hbij, Fin.card_Iic]
  have hcardB : B.card = j.val := by
    rw [Finset.card_image_of_injective _ σ.injective]
    have hbij : Finset.univ.filter (fun i : Fin k => i < j) = Finset.Iio j := by
      ext i; simp
    rw [hbij, Fin.card_Iio]
  rw [hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hBA, hcardA, hcardB, blockSize]
  have hle := le_orderEmb_val σ j
  omega

/-- Increasing enumeration of `coordSet σ j`. -/
def coordEmb {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k) :
    Fin (blockSize σ j + 1) ↪o Fin n :=
  (coordSet σ j).orderEmbOfFin (card_coordSet σ j)

lemma mem_range_coordEmb_iff {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k) (c : Fin n) :
    c ∈ Set.range (coordEmb σ j) ↔ c ≤ σ j ∧ ∀ i : Fin k, i < j → c ≠ σ i := by
  rw [coordEmb, Finset.range_orderEmbOfFin]
  simp [coordSet]

lemma coordEmb_last {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k) :
    coordEmb σ j (Fin.last (blockSize σ j)) = σ j := by
  have hmem : σ j ∈ Set.range (coordEmb σ j) := by
    rw [mem_range_coordEmb_iff]
    exact ⟨le_rfl, fun i hi h => absurd (σ.injective h) (ne_of_gt hi)⟩
  rcases hmem with ⟨a, ha⟩
  have hle : coordEmb σ j (Fin.last (blockSize σ j)) ≤ σ j :=
    ((mem_range_coordEmb_iff σ j _).mp ⟨Fin.last (blockSize σ j), rfl⟩).1
  have hge : σ j ≤ coordEmb σ j (Fin.last (blockSize σ j)) := by
    rw [← ha]
    exact (coordEmb σ j).monotone (Fin.le_last a)
  exact le_antisymm hle hge

lemma coordEmb_castSucc_lt {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k) (a : Fin (blockSize σ j)) :
    coordEmb σ j a.castSucc < σ j := by
  rw [← coordEmb_last σ j]
  exact (coordEmb σ j).strictMono (Fin.castSucc_lt_last a)

lemma sigma_not_mem_range_coordEmb_of_lt {k n : ℕ} (σ : Fin k ↪o Fin n) {i j : Fin k}
    (hij : i < j) : σ i ∉ Set.range (coordEmb σ j) := by
  rw [mem_range_coordEmb_iff]
  rintro ⟨_, hne⟩
  exact hne i hij rfl

lemma not_mem_range_coordEmb_of_gt {k n : ℕ} (σ : Fin k ↪o Fin n) {j : Fin k} {c : Fin n}
    (hc : σ j < c) : c ∉ Set.range (coordEmb σ j) := by
  rw [mem_range_coordEmb_iff]
  rintro ⟨hle, _⟩
  exact not_le_of_gt hc hle

/-! ### 3. Iterated Unitary `iterUnitary` and Schubert Projection `schubertProj` -/

/-- Embedded step unitary `T̃_j(w)` acting on `coordSet σ j`. -/
noncomputable def stepUnitary {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k)
    (w : Fin (blockSize σ j) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  embedMatrix (coordEmb σ j).toEmbedding (tStepMat w)

lemma stepUnitary_unitary {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k)
    {w : Fin (blockSize σ j) → ℂ} (hw : l2Sq w ≤ 1) :
    (stepUnitary σ j w)ᴴ * stepUnitary σ j w = 1 :=
  embedMatrix_unitary _ (tStepMat_conjTranspose_mul_self hw)

lemma continuous_stepUnitary {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k) :
    Continuous (stepUnitary σ j) :=
  (continuous_embedMatrix _).comp continuous_tStepMat

lemma stepUnitary_mulVec_sigma_apply {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k)
    (w : Fin (blockSize σ j) → ℂ) (r : Fin n) :
    (stepUnitary σ j w *ᵥ Pi.single (σ j) (1 : ℂ)) r = stepUnitary σ j w r (σ j) := by
  rw [Matrix.mulVec_single, op_smul_eq_smul, Pi.smul_apply, smul_eq_mul, one_mul]
  rfl

lemma stepUnitary_apply_sigma_sigma {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k)
    (w : Fin (blockSize σ j) → ℂ) :
    stepUnitary σ j w (σ j) (σ j) = (stepRad w : ℂ) := by
  unfold stepUnitary
  rw [← coordEmb_last σ j]
  change embedMatrix (coordEmb σ j).toEmbedding (tStepMat w)
    ((coordEmb σ j).toEmbedding (Fin.last _)) ((coordEmb σ j).toEmbedding (Fin.last _)) = _
  rw [embedMatrix_apply_mem, tStepMat_last_last]

lemma stepUnitary_apply_castSucc_sigma {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k)
    (w : Fin (blockSize σ j) → ℂ) (a : Fin (blockSize σ j)) :
    stepUnitary σ j w (coordEmb σ j a.castSucc) (σ j) = w a := by
  unfold stepUnitary
  rw [← coordEmb_last σ j]
  change embedMatrix (coordEmb σ j).toEmbedding (tStepMat w)
    ((coordEmb σ j).toEmbedding a.castSucc) ((coordEmb σ j).toEmbedding (Fin.last _)) = _
  rw [embedMatrix_apply_mem, tStepMat_castSucc_last]

lemma stepUnitary_apply_not_mem_sigma {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k)
    (w : Fin (blockSize σ j) → ℂ) {r : Fin n} (hr : r ∉ Set.range (coordEmb σ j)) :
    stepUnitary σ j w r (σ j) = 0 := by
  unfold stepUnitary
  have hne : r ≠ σ j := fun h => hr (h ▸ ⟨Fin.last _, coordEmb_last σ j⟩)
  rw [embedMatrix_apply_not_mem_left _ _ hr, ite_eq_right_iff.mpr fun h => absurd h hne]

/-- Iterated product `U_m = T̃_0 * ... * T̃_{m-1}` of step unitaries. -/
noncomputable def iterUnitary {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 1
  | m + 1 =>
    if h : m < k then iterUnitary σ w m * stepUnitary σ ⟨m, h⟩ (w ⟨m, h⟩)
    else iterUnitary σ w m

/-- Full unitary `U_k = T̃_0 * ... * T̃_{k-1}`. -/
noncomputable def fullUnitary {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  iterUnitary σ w k

lemma iterUnitary_unitary {k n : ℕ} (σ : Fin k ↪o Fin n)
    {w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ} (hw : ∀ j, l2Sq (w j) ≤ 1) (m : ℕ) :
    (iterUnitary σ w m)ᴴ * iterUnitary σ w m = 1 := by
  induction m with
  | zero => simp [iterUnitary]
  | succ m ih =>
    unfold iterUnitary
    split_ifs with h
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (iterUnitary σ w m)ᴴ,
        ih, Matrix.one_mul, stepUnitary_unitary σ ⟨m, h⟩ (hw ⟨m, h⟩)]
    · exact ih

lemma fullUnitary_unitary {k n : ℕ} (σ : Fin k ↪o Fin n)
    {w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ} (hw : ∀ j, l2Sq (w j) ≤ 1) :
    (fullUnitary σ w)ᴴ * fullUnitary σ w = 1 :=
  iterUnitary_unitary σ hw k

lemma fullUnitary_mul_conjTranspose {k n : ℕ} (σ : Fin k ↪o Fin n)
    {w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ} (hw : ∀ j, l2Sq (w j) ≤ 1) :
    fullUnitary σ w * (fullUnitary σ w)ᴴ = 1 :=
  mul_eq_one_comm.mp (fullUnitary_unitary σ hw)

lemma continuous_matrix_mul {p q r : ℕ} :
    Continuous (fun pair : Matrix (Fin p) (Fin q) ℂ × Matrix (Fin q) (Fin r) ℂ => pair.1 * pair.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply]
  refine continuous_finsetSum _ fun l _ => ?_
  have h1 : Continuous (fun pair : Matrix (Fin p) (Fin q) ℂ × Matrix (Fin q) (Fin r) ℂ => pair.1 i l) :=
    (continuous_apply l).comp ((continuous_apply i).comp continuous_fst)
  have h2 : Continuous (fun pair : Matrix (Fin p) (Fin q) ℂ × Matrix (Fin q) (Fin r) ℂ => pair.2 l j) :=
    (continuous_apply j).comp ((continuous_apply l).comp continuous_snd)
  exact h1.mul h2

lemma continuous_matrix_conjTranspose {p q : ℕ} :
    Continuous (fun A : Matrix (Fin p) (Fin q) ℂ => Aᴴ) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

lemma continuous_iterUnitary {k n : ℕ} (σ : Fin k ↪o Fin n) (m : ℕ) :
    Continuous (fun w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ => iterUnitary σ w m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    unfold iterUnitary
    split_ifs with h
    · exact continuous_matrix_mul.comp
        (ih.prodMk ((continuous_stepUnitary σ ⟨m, h⟩).comp (continuous_apply (⟨m, h⟩ : Fin k))))
    · exact ih

lemma continuous_fullUnitary {k n : ℕ} (σ : Fin k ↪o Fin n) :
    Continuous (fullUnitary σ) :=
  continuous_iterUnitary σ k

lemma iterUnitary_mulVec_apply_gt {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) (m : ℕ)
    {r : Fin n} (hr : ∀ i : Fin k, i.val < m → σ i < r) (v : Fin n → ℂ) :
    (iterUnitary σ w m *ᵥ v) r = v r := by
  induction m generalizing v with
  | zero => simp [iterUnitary]
  | succ m ih =>
    unfold iterUnitary
    split_ifs with h
    · rw [← Matrix.mulVec_mulVec]
      rw [ih (fun i hi => hr i (Nat.lt_succ_of_lt hi)) _]
      exact embedMatrix_mulVec_apply_not_mem _ _ _
        (not_mem_range_coordEmb_of_gt σ (hr ⟨m, h⟩ (Nat.lt_succ_self m)))
    · exact ih (fun i hi => hr i (Nat.lt_succ_of_lt hi)) v

lemma iterUnitary_conjTranspose_mulVec_apply_gt {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) (m : ℕ)
    {r : Fin n} (hr : ∀ i : Fin k, i.val < m → σ i < r) (v : Fin n → ℂ) :
    ((iterUnitary σ w m)ᴴ *ᵥ v) r = v r := by
  induction m generalizing v with
  | zero => simp [iterUnitary]
  | succ m ih =>
    unfold iterUnitary
    split_ifs with h
    · rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
      have hnot : r ∉ Set.range (coordEmb σ ⟨m, h⟩).toEmbedding :=
        not_mem_range_coordEmb_of_gt σ (hr ⟨m, h⟩ (Nat.lt_succ_self m))
      have h1 : ((stepUnitary σ ⟨m, h⟩ (w ⟨m, h⟩))ᴴ *ᵥ ((iterUnitary σ w m)ᴴ *ᵥ v)) r =
          ((iterUnitary σ w m)ᴴ *ᵥ v) r := by
        unfold stepUnitary
        rw [embedMatrix_conjTranspose]
        exact embedMatrix_mulVec_apply_not_mem _ _ _ hnot
      rw [h1]
      exact ih (fun i hi => hr i (Nat.lt_succ_of_lt hi)) _
    · exact ih (fun i hi => hr i (Nat.lt_succ_of_lt hi)) v

lemma iterUnitary_mulVec_sigma_eq {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) (j : Fin k) {m : ℕ} (hm : j.val < m) :
    iterUnitary σ w m *ᵥ Pi.single (σ j) (1 : ℂ) =
      iterUnitary σ w j.val *ᵥ (stepUnitary σ j (w j) *ᵥ Pi.single (σ j) 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    conv_lhs => unfold iterUnitary
    split_ifs with h
    · by_cases hmj : m = j.val
      · subst hmj
        rw [← Matrix.mulVec_mulVec]
      · have hjm : j.val < m := by omega
        rw [← Matrix.mulVec_mulVec]
        have hlt : j < ⟨m, h⟩ := hjm
        unfold stepUnitary
        rw [embedMatrix_mulVec_single_not_mem _ _ (sigma_not_mem_range_coordEmb_of_lt σ hlt)]
        exact ih hjm
    · have hjm : j.val < m := by have := j.isLt; omega
      exact ih hjm

/-- The `j`-th orthonormal basis vector `v_j = U_k e_{σ(j)}` of `schubertProj σ w`. -/
noncomputable def schubertVec {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) (j : Fin k) : Fin n → ℂ :=
  fullUnitary σ w *ᵥ Pi.single (σ j) 1

lemma schubertVec_eq_iter {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) (j : Fin k) :
    schubertVec σ w j = iterUnitary σ w j.val *ᵥ (stepUnitary σ j (w j) *ᵥ Pi.single (σ j) 1) :=
  iterUnitary_mulVec_sigma_eq σ w j j.isLt

lemma schubertVec_apply_gt {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) (j : Fin k) {c : Fin n} (hc : σ j < c) :
    schubertVec σ w j c = 0 := by
  rw [schubertVec_eq_iter]
  have hr : ∀ i : Fin k, i.val < j.val → σ i < c := fun i hi =>
    lt_trans (σ.strictMono hi) hc
  rw [iterUnitary_mulVec_apply_gt σ w j.val hr, stepUnitary_mulVec_sigma_apply,
    stepUnitary_apply_not_mem_sigma σ j (w j) (not_mem_range_coordEmb_of_gt σ hc)]

lemma schubertVec_apply_sigma {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) (j : Fin k) :
    schubertVec σ w j (σ j) = (stepRad (w j) : ℂ) := by
  rw [schubertVec_eq_iter]
  have hr : ∀ i : Fin k, i.val < j.val → σ i < σ j := fun i hi => σ.strictMono hi
  rw [iterUnitary_mulVec_apply_gt σ w j.val hr, stepUnitary_mulVec_sigma_apply,
    stepUnitary_apply_sigma_sigma]

lemma vecInner_mulVec_unitary {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1)
    (x y : Fin n → ℂ) : vecInner (U *ᵥ x) (U *ᵥ y) = vecInner x y := by
  unfold vecInner
  have h1 : ∀ a b : Fin n → ℂ, ∑ c : Fin n, star (a c) * b c = (star a) ⬝ᵥ b := fun _ _ => rfl
  rw [h1, h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
    Matrix.vecMul_one]

lemma vecInner_schubertVec {k n : ℕ} (σ : Fin k ↪o Fin n)
    {w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ} (hw : ∀ j, l2Sq (w j) ≤ 1) (i j : Fin k) :
    vecInner (schubertVec σ w i) (schubertVec σ w j) = if i = j then 1 else 0 := by
  unfold schubertVec
  rw [vecInner_mulVec_unitary (fullUnitary_unitary σ hw)]
  unfold vecInner
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro c _ hc; simp [Pi.single_eq_of_ne hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hci : c = σ i
    · subst hci
      have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp [Pi.single_eq_of_ne hne]
    · simp [Pi.single_eq_of_ne hci]

/-- Standard diagonal projection onto `span { e_{σ(0)}, ..., e_{σ(k-1)} }`. -/
noncomputable def stdProj {k n : ℕ} (σ : Fin k ↪o Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun c : Fin n => if c ∈ Set.range σ then (1 : ℂ) else 0)

lemma stdProj_mul_self {k n : ℕ} (σ : Fin k ↪o Fin n) : stdProj σ * stdProj σ = stdProj σ := by
  unfold stdProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext c; split_ifs <;> simp

lemma stdProj_conjTranspose {k n : ℕ} (σ : Fin k ↪o Fin n) : (stdProj σ)ᴴ = stdProj σ := by
  unfold stdProj
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext c
  simp only [Pi.star_apply]; split_ifs <;> simp

lemma stdProj_trace {k n : ℕ} (σ : Fin k ↪o Fin n) : Matrix.trace (stdProj σ) = (k : ℂ) := by
  unfold stdProj
  rw [Matrix.trace_diagonal]
  have hsum : ∑ c : Fin n, (if c ∈ Set.range σ then (1 : ℂ) else 0) =
      ∑ c ∈ Finset.univ.image σ, (1 : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Set.mem_range]
  rw [hsum, Finset.sum_const, Finset.card_image_of_injective _ σ.injective, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Schubert projection matrix `U_k * P_std(σ) * U_kᴴ`. -/
noncomputable def schubertProjMat {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fullUnitary σ w * stdProj σ * (fullUnitary σ w)ᴴ

lemma schubertProjMat_mul_self {k n : ℕ} (σ : Fin k ↪o Fin n)
    {w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ} (hw : ∀ j, l2Sq (w j) ≤ 1) :
    schubertProjMat σ w * schubertProjMat σ w = schubertProjMat σ w := by
  unfold schubertProjMat
  calc fullUnitary σ w * stdProj σ * (fullUnitary σ w)ᴴ *
        (fullUnitary σ w * stdProj σ * (fullUnitary σ w)ᴴ)
      = fullUnitary σ w * stdProj σ * ((fullUnitary σ w)ᴴ * fullUnitary σ w) *
        stdProj σ * (fullUnitary σ w)ᴴ := by simp only [Matrix.mul_assoc]
    _ = fullUnitary σ w * (stdProj σ * stdProj σ) * (fullUnitary σ w)ᴴ := by
        rw [fullUnitary_unitary σ hw, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = fullUnitary σ w * stdProj σ * (fullUnitary σ w)ᴴ := by rw [stdProj_mul_self]

lemma schubertProjMat_conjTranspose {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) :
    (schubertProjMat σ w)ᴴ = schubertProjMat σ w := by
  unfold schubertProjMat
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    stdProj_conjTranspose, Matrix.mul_assoc]

lemma schubertProjMat_trace {k n : ℕ} (σ : Fin k ↪o Fin n)
    {w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ} (hw : ∀ j, l2Sq (w j) ≤ 1) :
    Matrix.trace (schubertProjMat σ w) = (k : ℂ) := by
  unfold schubertProjMat
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, fullUnitary_unitary σ hw, Matrix.one_mul,
    stdProj_trace]

/-- Point in `Gr k n` associated to `w` with `∀ j, ‖w j‖₂ ≤ 1`. -/
noncomputable def schubertProj {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) (hw : ∀ j, l2Sq (w j) ≤ 1) : Gr k n :=
  grOfMat (schubertProjMat σ w) (schubertProjMat_mul_self σ hw)
    (schubertProjMat_conjTranspose σ w) (schubertProjMat_trace σ hw)

lemma schubertProjMat_mulVec_schubertVec {k n : ℕ} (σ : Fin k ↪o Fin n)
    {w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ} (hw : ∀ j, l2Sq (w j) ≤ 1) (j : Fin k) :
    schubertProjMat σ w *ᵥ schubertVec σ w j = schubertVec σ w j := by
  unfold schubertProjMat schubertVec
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (fullUnitary σ w * stdProj σ),
    fullUnitary_unitary σ hw, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  congr 1
  funext c
  rw [stdProj, Matrix.mulVec_diagonal]
  by_cases hc : c = σ j
  · subst hc; simp
  · simp [Pi.single_eq_of_ne hc]

lemma schubertProjMat_apply {k n : ℕ} (σ : Fin k ↪o Fin n)
    (w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ) (r c : Fin n) :
    schubertProjMat σ w r c = ∑ j : Fin k, schubertVec σ w j r * star (schubertVec σ w j c) := by
  unfold schubertProjMat
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have h1 : ∀ l : Fin n, (stdProj σ * (fullUnitary σ w)ᴴ) l c =
      if l ∈ Set.range σ then star (fullUnitary σ w c l) else 0 := by
    intro l
    rw [stdProj, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
    split_ifs <;> simp
  simp_rw [h1]
  have h2 : ∑ l : Fin n, fullUnitary σ w r l * (if l ∈ Set.range σ then star (fullUnitary σ w c l) else 0) =
      ∑ l ∈ Finset.univ.image σ, fullUnitary σ w r l * star (fullUnitary σ w c l) := by
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l; simp [Set.mem_range]
  rw [h2, Finset.sum_image (fun x _ y _ hxy => σ.injective hxy)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv : ∀ a : Fin n, schubertVec σ w j a = fullUnitary σ w a (σ j) := by
    intro a
    unfold schubertVec
    rw [Matrix.mulVec_single, op_smul_eq_smul, Pi.smul_apply, smul_eq_mul, one_mul]
    rfl
  rw [hv r, hv c]

/-! ### 4. Block Decomposition of `Fin d → ℝ` and Global Characteristic Map -/

/-- Cardinality identity for the block decomposition of a Schubert cell of dimension `d`. -/
lemma card_blockSigma {k n d : ℕ} (σ : SchubertCell k n d) :
    Fintype.card (Σ j : Fin k, Fin (blockSize σ.1 j) × Fin 2) = d := by
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  have h : 2 * ∑ j : Fin k, blockSize σ.1 j = d := σ.2
  calc ∑ j : Fin k, blockSize σ.1 j * 2
      = 2 * ∑ j : Fin k, blockSize σ.1 j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = d := h

/-- Equivalence between `Fin d` and the block coordinates `(j, a, re/im)`. -/
noncomputable def blockEquiv {k n d : ℕ} (σ : SchubertCell k n d) :
    (Σ j : Fin k, Fin (blockSize σ.1 j) × Fin 2) ≃ Fin d :=
  Fintype.equivFinOfCardEq (card_blockSigma σ)

/-- Split `x : Fin d → ℝ` into `k` complex vectors `z_j : Fin (blockSize σ.1 j) → ℂ`. -/
noncomputable def toBlocks {k n d : ℕ} (σ : SchubertCell k n d) (x : Fin d → ℝ) :
    ∀ j : Fin k, Fin (blockSize σ.1 j) → ℂ :=
  fun j a => ⟨x (blockEquiv σ ⟨j, a, 0⟩), x (blockEquiv σ ⟨j, a, 1⟩)⟩

/-- Reassemble `k` complex vectors into `Fin d → ℝ`. -/
noncomputable def ofBlocks {k n d : ℕ} (σ : SchubertCell k n d)
    (z : ∀ j : Fin k, Fin (blockSize σ.1 j) → ℂ) : Fin d → ℝ :=
  fun i =>
    let p := (blockEquiv σ).symm i
    if p.2.2 = 0 then (z p.1 p.2.1).re else (z p.1 p.2.1).im

lemma ofBlocks_toBlocks {k n d : ℕ} (σ : SchubertCell k n d) (x : Fin d → ℝ) :
    ofBlocks σ (toBlocks σ x) = x := by
  funext i
  unfold ofBlocks toBlocks
  dsimp only
  set p := (blockEquiv σ).symm i
  have hp : blockEquiv σ p = i := (blockEquiv σ).apply_symm_apply i
  rcases p with ⟨j, a, b⟩
  fin_cases b <;> simpa using congrArg x hp

lemma toBlocks_ofBlocks {k n d : ℕ} (σ : SchubertCell k n d)
    (z : ∀ j : Fin k, Fin (blockSize σ.1 j) → ℂ) :
    toBlocks σ (ofBlocks σ z) = z := by
  funext j a
  unfold toBlocks ofBlocks
  dsimp only
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply Complex.ext <;> simp

lemma continuous_toBlocks {k n d : ℕ} (σ : SchubertCell k n d) :
    Continuous (toBlocks σ) := by
  refine continuous_pi fun j => continuous_pi fun a => ?_
  have hre : Continuous (fun x : Fin d → ℝ => (x (blockEquiv σ ⟨j, a, 0⟩) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_apply _)
  have him : Continuous (fun x : Fin d → ℝ => (x (blockEquiv σ ⟨j, a, 1⟩) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_apply _)
  convert hre.add (him.mul (continuous_const (y := Complex.I))) using 1
  funext x
  apply Complex.ext <;> simp [toBlocks]

lemma continuous_ofBlocks {k n d : ℕ} (σ : SchubertCell k n d) :
    Continuous (ofBlocks σ) := by
  refine continuous_pi fun i => ?_
  unfold ofBlocks
  dsimp only
  split_ifs
  · exact Complex.continuous_re.comp ((continuous_apply _).comp (continuous_apply _))
  · exact Complex.continuous_im.comp ((continuous_apply _).comp (continuous_apply _))

lemma infNorm_toBlocks_le_norm {k n d : ℕ} (σ : SchubertCell k n d) (x : Fin d → ℝ) (j : Fin k) :
    infNorm (toBlocks σ x j) ≤ ‖x‖ := by
  unfold infNorm
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro a
  rw [Prod.norm_def, max_le_iff]
  exact ⟨norm_le_pi_norm x (blockEquiv σ ⟨j, a, 0⟩), norm_le_pi_norm x (blockEquiv σ ⟨j, a, 1⟩)⟩

lemma norm_le_sup_infNorm_toBlocks {k n d : ℕ} (σ : SchubertCell k n d) (x : Fin d → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ j : Fin k, infNorm (toBlocks σ x j) ≤ r) :
    ‖x‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  have hi : i = blockEquiv σ ((blockEquiv σ).symm i) := ((blockEquiv σ).apply_symm_apply i).symm
  rcases hq : (blockEquiv σ).symm i with ⟨j, a, b⟩
  rw [hi, hq]
  let f : Fin (blockSize σ.1 j) → ℝ × ℝ := fun c => ((toBlocks σ x j c).re, (toBlocks σ x j c).im)
  fin_cases b
  · calc ‖x (blockEquiv σ ⟨j, a, 0⟩)‖ = ‖(toBlocks σ x j a).re‖ := rfl
      _ ≤ ‖f a‖ := le_max_left _ _
      _ ≤ ‖f‖ := norm_le_pi_norm f a
      _ ≤ r := h j
  · calc ‖x (blockEquiv σ ⟨j, a, 1⟩)‖ = ‖(toBlocks σ x j a).im‖ := rfl
      _ ≤ ‖f a‖ := le_max_right _ _
      _ ≤ ‖f‖ := norm_le_pi_norm f a
      _ ≤ r := h j

lemma mem_ball_iff_infNorm {k n d : ℕ} (σ : SchubertCell k n d) (x : Fin d → ℝ) :
    x ∈ Metric.ball 0 1 ↔ ∀ j : Fin k, infNorm (toBlocks σ x j) < 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  constructor
  · intro hx j
    exact lt_of_le_of_lt (infNorm_toBlocks_le_norm σ x j) hx
  · intro h
    rw [pi_norm_lt_iff zero_lt_one]
    intro i
    have hi : i = blockEquiv σ ((blockEquiv σ).symm i) := ((blockEquiv σ).apply_symm_apply i).symm
    rcases hq : (blockEquiv σ).symm i with ⟨j, a, b⟩
    rw [hi, hq]
    let f : Fin (blockSize σ.1 j) → ℝ × ℝ := fun c => ((toBlocks σ x j c).re, (toBlocks σ x j c).im)
    fin_cases b
    · calc ‖x (blockEquiv σ ⟨j, a, 0⟩)‖ = ‖(toBlocks σ x j a).re‖ := rfl
        _ ≤ ‖f a‖ := le_max_left _ _
        _ ≤ ‖f‖ := norm_le_pi_norm f a
        _ < 1 := h j
    · calc ‖x (blockEquiv σ ⟨j, a, 1⟩)‖ = ‖(toBlocks σ x j a).im‖ := rfl
        _ ≤ ‖f a‖ := le_max_right _ _
        _ ≤ ‖f‖ := norm_le_pi_norm f a
        _ < 1 := h j

lemma mem_closedBall_iff_infNorm {k n d : ℕ} (σ : SchubertCell k n d) (x : Fin d → ℝ) :
    x ∈ Metric.closedBall 0 1 ↔ ∀ j : Fin k, infNorm (toBlocks σ x j) ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun hx j => (infNorm_toBlocks_le_norm σ x j).trans hx,
    fun h => norm_le_sup_infNorm_toBlocks σ x zero_le_one h⟩

lemma mem_sphere_iff_infNorm {k n d : ℕ} (σ : SchubertCell k n d) (x : Fin d → ℝ) :
    x ∈ Metric.sphere 0 1 ↔
      (∀ j : Fin k, infNorm (toBlocks σ x j) ≤ 1) ∧ ∃ j : Fin k, infNorm (toBlocks σ x j) = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro hx
    refine ⟨fun j => (infNorm_toBlocks_le_norm σ x j).trans hx.le, ?_⟩
    by_contra h
    push Not at h
    have hlt : ∀ j : Fin k, infNorm (toBlocks σ x j) < 1 := fun j =>
      lt_of_le_of_ne ((infNorm_toBlocks_le_norm σ x j).trans hx.le) (h j)
    have hball : x ∈ Metric.ball 0 1 := (mem_ball_iff_infNorm σ x).mpr hlt
    rw [Metric.mem_ball, dist_zero_right] at hball
    linarith
  · rintro ⟨hle, j₀, hj₀⟩
    exact le_antisymm (norm_le_sup_infNorm_toBlocks σ x zero_le_one hle)
      (hj₀ ▸ infNorm_toBlocks_le_norm σ x j₀)

/-- Radial clamp onto the closed unit `ℓ²`-ball, equal to the identity on `{w | l2Norm w ≤ 1}`. -/
noncomputable def clampBall {m : ℕ} (w : Fin m → ℂ) : Fin m → ℂ :=
  (1 / max 1 (l2Norm w)) • w

lemma clampBall_eq_self {m : ℕ} {w : Fin m → ℂ} (hw : l2Norm w ≤ 1) : clampBall w = w := by
  unfold clampBall
  rw [max_eq_left hw, div_one, one_smul]

lemma l2Norm_clampBall_le_one {m : ℕ} (w : Fin m → ℂ) : l2Norm (clampBall w) ≤ 1 := by
  unfold clampBall
  have hmax : 0 < max 1 (l2Norm w) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [l2Norm_smul_real, abs_of_nonneg (div_nonneg zero_le_one hmax.le)]
  rw [div_mul_eq_mul_div, one_mul, div_le_one hmax]
  exact le_max_right _ _

lemma l2Sq_clampBall_le_one {m : ℕ} (w : Fin m → ℂ) : l2Sq (clampBall w) ≤ 1 := by
  rw [← l2Norm_sq]
  have h := l2Norm_clampBall_le_one w
  nlinarith [l2Norm_nonneg (clampBall w)]

lemma continuous_clampBall {m : ℕ} : Continuous (clampBall (m := m)) := by
  unfold clampBall
  have h1 : Continuous (fun w : Fin m → ℂ => (1 : ℝ) / max 1 (l2Norm w)) :=
    continuous_const.div (continuous_const.max continuous_l2Norm) fun w =>
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  exact h1.smul continuous_id

/-- Ball-coordinate blocks extracted from `x : Fin d → ℝ` (clamped outside `closedBall 0 1`). -/
noncomputable def toWBlocks {k n d : ℕ} (σ : SchubertCell k n d) (x : Fin d → ℝ) :
    ∀ j : Fin k, Fin (blockSize σ.1 j) → ℂ :=
  fun j => clampBall (cubeToBall (toBlocks σ x j))

lemma toWBlocks_eq_cubeToBall {k n d : ℕ} (σ : SchubertCell k n d) {x : Fin d → ℝ}
    (hx : x ∈ Metric.closedBall 0 1) (j : Fin k) :
    toWBlocks σ x j = cubeToBall (toBlocks σ x j) := by
  unfold toWBlocks
  refine clampBall_eq_self ?_
  rw [l2Norm_cubeToBall]
  exact (mem_closedBall_iff_infNorm σ x).mp hx j

/-- Global characteristic map `(Fin d → ℝ) → Gr k n` for a Schubert cell `σ`. -/
noncomputable def charMapFun {k n d : ℕ} (σ : SchubertCell k n d) (x : Fin d → ℝ) : Gr k n :=
  schubertProj σ.1 (toWBlocks σ x) (fun _ => l2Sq_clampBall_le_one _)

lemma continuous_charMapFun {k n d : ℕ} (σ : SchubertCell k n d) :
    Continuous (charMapFun σ) := by
  refine Continuous.subtype_mk ?_ _
  have htoW : Continuous (toWBlocks σ) :=
    continuous_pi fun j => continuous_clampBall.comp
      (continuous_cubeToBall.comp ((continuous_apply j).comp (continuous_toBlocks σ)))
  have hU : Continuous (fun x : Fin d → ℝ => fullUnitary σ.1 (toWBlocks σ x)) :=
    (continuous_fullUnitary σ.1).comp htoW
  have hM : Continuous (fun x : Fin d → ℝ => schubertProjMat σ.1 (toWBlocks σ x)) :=
    continuous_matrix_mul.comp
      ((continuous_matrix_mul.comp (hU.prodMk continuous_const)).prodMk
        (continuous_matrix_conjTranspose.comp hU))
  exact CStarMatrix.ofMatrixL.continuous.comp hM

/-! ### 5. Subspace, Flag Dimensions, Jump Tuple, and Open Schubert Cells -/

/-- The `k`-dimensional subspace `range P ⊆ ℂⁿ` of a projection `P ∈ Gr k n`. -/
def subspaceP {k n : ℕ} (P : Gr k n) : Submodule ℂ (Fin n → ℂ) :=
  LinearMap.range (matOf P).mulVecLin

lemma mem_subspaceP_iff {k n : ℕ} (P : Gr k n) (v : Fin n → ℂ) :
    v ∈ subspaceP P ↔ matOf P *ᵥ v = v := by
  constructor
  · rintro ⟨x, rfl⟩
    change matOf P *ᵥ (matOf P *ᵥ x) = matOf P *ᵥ x
    rw [Matrix.mulVec_mulVec, matOf_mul_self]
  · intro hv
    exact ⟨v, hv⟩

lemma finrank_subspaceP {k n : ℕ} (P : Gr k n) :
    Module.finrank ℂ (subspaceP P) = k := by
  let f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := (matOf P).mulVecLin
  have hf_idem : ∀ x, f (f x) = f x := fun x => by
    change matOf P *ᵥ (matOf P *ᵥ x) = matOf P *ᵥ x
    rw [Matrix.mulVec_mulVec, matOf_mul_self]
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨y, rfl⟩, hy⟩
        rwa [hf_idem] at hy
      · rintro rfl
        exact ⟨⟨0, map_zero f⟩, map_zero f⟩
    · rw [codisjoint_iff]
      ext x
      simp only [Submodule.mem_sup, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_top,
        iff_true]
      exact ⟨f x, ⟨x, rfl⟩, x - f x, by rw [map_sub, hf_idem, sub_self], by abel⟩
  have htr_eq : LinearMap.trace ℂ (Fin n → ℂ) f = (Module.finrank ℂ (LinearMap.range f) : ℂ) := by
    let e := Submodule.prodEquivOfIsCompl (LinearMap.range f) (LinearMap.ker f) hcompl
    have hconj : e.symm.toLinearMap.comp (f.comp e.toLinearMap) =
        LinearMap.prodMap LinearMap.id (0 : LinearMap.ker f →ₗ[ℂ] LinearMap.ker f) := by
      apply LinearMap.ext
      rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
      apply e.injective
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      change f (v + w) = v + 0
      rw [map_add, LinearMap.mem_ker.mp hw, add_zero, add_zero]
      rcases hv with ⟨y, rfl⟩
      exact hf_idem y
    have htr1 : LinearMap.trace ℂ (Fin n → ℂ) f =
        LinearMap.trace ℂ (LinearMap.range f × LinearMap.ker f)
          (e.symm.toLinearMap.comp (f.comp e.toLinearMap)) := by
      rw [← LinearMap.trace_conj' f e.symm]
      rfl
    rw [htr1, hconj, LinearMap.trace_prodMap', LinearMap.trace_id, map_zero, add_zero]
  have htr_mat : LinearMap.trace ℂ (Fin n → ℂ) f = Matrix.trace (matOf P) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)) f]
    congr 1
    ext i j
    simp [f, Matrix.mulVec_single]
  have hcast : (Module.finrank ℂ (subspaceP P) : ℂ) = (k : ℂ) := by
    change (Module.finrank ℂ (LinearMap.range f) : ℂ) = (k : ℂ)
    rw [← htr_eq, htr_mat, matOf_trace]
  exact Nat.cast_injective hcast

/-- Flag subspace `ℂ^m ⊆ ℂⁿ` of vectors vanishing on coordinates `≥ m`. -/
def flagSub (n m : ℕ) : Submodule ℂ (Fin n → ℂ) where
  carrier := { v : Fin n → ℂ | ∀ c : Fin n, m ≤ c.val → v c = 0 }
  add_mem' ha hb c hc := by simp [ha c hc, hb c hc]
  zero_mem' c _ := rfl
  smul_mem' a _ hx c hc := by simp [hx c hc]

lemma flagSub_zero (n : ℕ) : flagSub n 0 = ⊥ := by
  ext v
  simp only [flagSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Nat.zero_le, forall_true_left, Submodule.mem_bot]
  exact ⟨fun h => funext h, fun h c => by rw [h]; rfl⟩

lemma flagSub_self (n : ℕ) : flagSub n n = ⊤ := by
  ext v
  simp only [flagSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
  intro c hc; omega

lemma flagSub_mono {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : flagSub n m₁ ≤ flagSub n m₂ :=
  fun _ hv c hc => hv c (le_trans h hc)

/-- Dimension of `range P ∩ ℂ^m`. -/
noncomputable def flagDim {k n : ℕ} (P : Gr k n) (m : ℕ) : ℕ :=
  Module.finrank ℂ (subspaceP P ⊓ flagSub n m : Submodule ℂ (Fin n → ℂ))

lemma flagDim_zero {k n : ℕ} (P : Gr k n) : flagDim P 0 = 0 := by
  unfold flagDim; rw [flagSub_zero, inf_bot_eq, finrank_bot]

lemma flagDim_self {k n : ℕ} (P : Gr k n) : flagDim P n = k := by
  unfold flagDim; rw [flagSub_self, inf_top_eq, finrank_subspaceP]

lemma flagDim_mono {k n : ℕ} (P : Gr k n) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    flagDim P m₁ ≤ flagDim P m₂ :=
  Submodule.finrank_mono (inf_le_inf_left _ (flagSub_mono h))

lemma flagDim_succ_le {k n : ℕ} (P : Gr k n) {m : ℕ} (hm : m < n) :
    flagDim P (m + 1) ≤ flagDim P m + 1 := by
  let S := (subspaceP P ⊓ flagSub n (m + 1) : Submodule ℂ (Fin n → ℂ))
  let ev : S →ₗ[ℂ] ℂ :=
    { toFun := fun v => v.1 ⟨m, hm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : Module.finrank ℂ (LinearMap.ker ev) = flagDim P m := by
    let e : LinearMap.ker ev ≃ₗ[ℂ] (subspaceP P ⊓ flagSub n m : Submodule ℂ (Fin n → ℂ)) :=
      { toFun := fun v => ⟨v.1.1, v.1.2.1, fun c hc => by
          by_cases hcm : c.val = m
          · have hceq : c = ⟨m, hm⟩ := Fin.ext hcm
            rw [hceq]; exact v.2
          · exact v.1.2.2 c (by omega)⟩
        invFun := fun v => ⟨⟨v.1, v.2.1, flagSub_mono (Nat.le_succ m) v.2.2⟩,
          v.2.2 ⟨m, hm⟩ le_rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  have hrg : Module.finrank ℂ (LinearMap.range ev) ≤ 1 := by
    calc Module.finrank ℂ (LinearMap.range ev) ≤ Module.finrank ℂ ℂ := Submodule.finrank_le _
      _ = 1 := Module.finrank_self ℂ
  change Module.finrank ℂ S ≤ flagDim P m + 1
  omega

/-- Set of jump indices `c ∈ Fin n` where `flagDim P (c + 1) > flagDim P c`. -/
noncomputable def jumps {k n : ℕ} (P : Gr k n) : Finset (Fin n) :=
  Finset.univ.filter (fun c : Fin n => flagDim P c.val < flagDim P (c.val + 1))

lemma card_jumps {k n : ℕ} (P : Gr k n) : (jumps P).card = k := by
  have hstep : ∀ c : Fin n,
      flagDim P (c.val + 1) - flagDim P c.val = if c ∈ jumps P then 1 else 0 := by
    intro c
    have hle := flagDim_mono P (Nat.le_succ c.val)
    have hsucc := flagDim_succ_le P c.isLt
    simp only [jumps, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> omega
  have htele : ∀ m : ℕ, m ≤ n →
      ∑ i ∈ Finset.range m, (flagDim P (i + 1) - flagDim P i) = flagDim P m := by
    intro m hm
    induction m with
    | zero => simp [flagDim_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      have hle : flagDim P m ≤ flagDim P (m + 1) := flagDim_mono P (Nat.le_add_right m 1)
      change flagDim P m + (flagDim P (m + 1) - flagDim P m) = flagDim P (m + 1)
      omega
  have hsum : ∑ c : Fin n, (flagDim P (c.val + 1) - flagDim P c.val) = k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => flagDim P (i + 1) - flagDim P i) n,
      htele n le_rfl, flagDim_self]
  calc (jumps P).card = ∑ c : Fin n, (if c ∈ jumps P then 1 else 0) := by simp
    _ = ∑ c : Fin n, (flagDim P (c.val + 1) - flagDim P c.val) := Finset.sum_congr rfl fun c _ => (hstep c).symm
    _ = k := hsum

/-- The unique jump tuple `σ : Fin k ↪o Fin n` of a point `P ∈ Gr k n`. -/
noncomputable def jumpTuple {k n : ℕ} (P : Gr k n) : Fin k ↪o Fin n :=
  (jumps P).orderEmbOfFin (card_jumps P)

/-- The open Schubert cell `e(σ) ⊆ Gr k n` of projections with jump tuple `σ`. -/
def openSchubertCell {k n : ℕ} (σ : Fin k ↪o Fin n) : Set (Gr k n) :=
  { P : Gr k n | jumpTuple P = σ }

lemma mem_jumps_iff_mem_range_jumpTuple {k n : ℕ} (P : Gr k n) (c : Fin n) :
    c ∈ jumps P ↔ c ∈ Set.range (jumpTuple P) := by
  rw [jumpTuple, Finset.range_orderEmbOfFin]
  rfl

lemma flagDim_eq_card_jumpTuple_lt {k n : ℕ} (P : Gr k n) (m : ℕ) (hm : m ≤ n) :
    flagDim P m = (Finset.univ.filter (fun j : Fin k => (jumpTuple P j).val < m)).card := by
  have htele : ∀ t : ℕ, t ≤ n →
      flagDim P t = (Finset.univ.filter (fun j : Fin k => (jumpTuple P j).val < t)).card := by
    intro t ht
    induction t with
    | zero => simp [flagDim_zero]
    | succ t ih =>
      have hlt : t < n := ht
      let c : Fin n := ⟨t, hlt⟩
      have hstep : flagDim P (t + 1) = flagDim P t + if c ∈ jumps P then 1 else 0 := by
        have hle : flagDim P t ≤ flagDim P (t + 1) := flagDim_mono P (Nat.le_add_right t 1)
        have hsucc := flagDim_succ_le P hlt
        simp only [jumps, Finset.mem_filter, Finset.mem_univ, true_and, c]
        split_ifs with h <;> omega
      change flagDim P (t + 1) = _
      rw [hstep, ih (Nat.le_of_succ_le ht)]
      by_cases hc : c ∈ jumps P
      · rw [ite_eq_left_iff.mpr fun h => absurd hc h]
        rcases (mem_jumps_iff_mem_range_jumpTuple P c).mp hc with ⟨j₀, hj₀⟩
        have hpart : Finset.univ.filter (fun j : Fin k => (jumpTuple P j).val < t + 1) =
            insert j₀ (Finset.univ.filter (fun j : Fin k => (jumpTuple P j).val < t)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            by_cases heq : (jumpTuple P j).val = t
            · left; exact (jumpTuple P).injective (hj₀.trans (Fin.ext heq).symm).symm
            · right; omega
          · rintro (rfl | hj)
            · rw [hj₀]; exact Nat.lt_succ_self t
            · exact Nat.lt_succ_of_lt hj
        have hnot : j₀ ∉ Finset.univ.filter (fun j : Fin k => (jumpTuple P j).val < t) := by
          simp [hj₀, c]
        rw [hpart, Finset.card_insert_of_notMem hnot]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hc, add_zero]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj; exact Nat.lt_succ_of_lt hj
        · intro hj
          by_cases heq : (jumpTuple P j).val = t
          · exfalso
            apply hc
            rw [mem_jumps_iff_mem_range_jumpTuple]
            exact ⟨j, Fin.ext heq⟩
          · omega
  exact htele m hm

lemma jumpTuple_le_of_flagDim_ge {k n : ℕ} (P : Gr k n) (j : Fin k) (m : ℕ) (hm : m ≤ n)
    (hdim : j.val + 1 ≤ flagDim P m) : (jumpTuple P j).val < m := by
  by_contra h
  push Not at h
  have hsub : Finset.univ.filter (fun i : Fin k => (jumpTuple P i).val < m) ⊆
      Finset.univ.filter (fun i : Fin k => i < j) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hij
    push Not at hij
    have : (jumpTuple P j).val ≤ (jumpTuple P i).val := (jumpTuple P).monotone hij
    omega
  have hcard1 : flagDim P m ≤ (Finset.univ.filter (fun i : Fin k => i < j)).card := by
    rw [flagDim_eq_card_jumpTuple_lt P m hm]
    exact Finset.card_le_card hsub
  have hcard2 : (Finset.univ.filter (fun i : Fin k => i < j)).card = j.val := by
    have : Finset.univ.filter (fun i : Fin k => i < j) = Finset.Iio j := by ext i; simp
    rw [this, Fin.card_Iio]
  omega

/-- If `v_0, ..., v_{j}` are orthonormal vectors in `subspaceP P ⊓ flagSub n m`,
then `j + 1 ≤ flagDim P m`. -/
lemma le_flagDim_of_orthonormal {k n : ℕ} (P : Gr k n) (m : ℕ) {p : ℕ}
    (v : Fin p → (Fin n → ℂ))
    (hmem : ∀ i : Fin p, v i ∈ subspaceP P ⊓ flagSub n m)
    (horth : ∀ i j : Fin p, vecInner (v i) (v j) = if i = j then 1 else 0) :
    p ≤ flagDim P m := by
  let S := (subspaceP P ⊓ flagSub n m : Submodule ℂ (Fin n → ℂ))
  let w : Fin p → S := fun i => ⟨v i, hmem i⟩
  have hli : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : ∑ j : Fin p, c j • v j = 0 := by simpa [w] using congrArg Subtype.val hc
    have hinner : vecInner (v i) (∑ j : Fin p, c j • v j) = 0 := by
      rw [h0]; simp [vecInner]
    have hlin : vecInner (v i) (∑ j : Fin p, c j • v j) =
        ∑ j : Fin p, c j * vecInner (v i) (v j) := by
      unfold vecInner
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hlin] at hinner
    simp_rw [horth i] at hinner
    simpa using hinner
  simpa [flagDim, S] using hli.fintype_card_le_finrank

lemma jumpTuple_schubertProj_le {k n : ℕ} (σ : Fin k ↪o Fin n)
    {w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ} (hw : ∀ j, l2Sq (w j) ≤ 1) (j : Fin k) :
    jumpTuple (schubertProj σ w hw) j ≤ σ j := by
  let P := schubertProj σ w hw
  have hdim : j.val + 1 ≤ flagDim P ((σ j).val + 1) := by
    refine le_flagDim_of_orthonormal P ((σ j).val + 1)
      (fun i : Fin (j.val + 1) => schubertVec σ w ⟨i.val, by omega⟩) ?_ ?_
    · intro i
      refine ⟨?_, ?_⟩
      · change schubertVec σ w ⟨i.val, by omega⟩ ∈ subspaceP P
        rw [mem_subspaceP_iff]
        change matOf (schubertProj σ w hw) *ᵥ _ = _
        unfold schubertProj; rw [matOf_grOfMat]
        exact schubertProjMat_mulVec_schubertVec σ hw ⟨i.val, by omega⟩
      · intro c hc
        have hlt : σ ⟨i.val, by omega⟩ < c := by
          have h1 : (σ ⟨i.val, by omega⟩).val ≤ (σ j).val :=
            σ.monotone (show (⟨i.val, by omega⟩ : Fin k) ≤ j by exact Nat.le_of_lt_succ i.isLt)
          exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_succ_le hc)
        exact schubertVec_apply_gt σ w ⟨i.val, by omega⟩ hlt
    · intro a b
      rw [vecInner_schubertVec σ hw]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (⟨a.val, by omega⟩ : Fin k) ≠ ⟨b.val, by omega⟩ := fun h =>
          hab (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        simp [hab, hne]
  have hlt := jumpTuple_le_of_flagDim_ge P j ((σ j).val + 1) (σ j).isLt hdim
  exact Nat.le_of_lt_succ hlt

lemma jumpTuple_schubertProj_eq_of_ball {k n : ℕ} (σ : Fin k ↪o Fin n)
    {w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ} (hw : ∀ j, l2Sq (w j) < 1) :
    jumpTuple (schubertProj σ w (fun j => (hw j).le)) = σ := by
  let P := schubertProj σ w (fun j => (hw j).le)
  have hle : ∀ j : Fin k, jumpTuple P j ≤ σ j := jumpTuple_schubertProj_le σ _
  -- Show `subspaceP P ∩ flagSub n (σ j).val` has dimension ≤ j.val, so `σ j ≤ jumpTuple P j`.
  have hge : ∀ j : Fin k, σ j ≤ jumpTuple P j := by
    intro j
    by_contra hlt
    push Not at hlt
    have hdim_ge : j.val + 1 ≤ flagDim P (σ j).val := by
      rw [flagDim_eq_card_jumpTuple_lt P (σ j).val (le_of_lt (σ j).isLt)]
      have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun i : Fin k => (jumpTuple P i).val < (σ j).val) := by
        intro i hi
        simp only [Finset.mem_Iic] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt ((jumpTuple P).monotone hi) hlt
      calc j.val + 1 = (Finset.Iic j).card := (Fin.card_Iic j).symm
        _ ≤ _ := Finset.card_le_card hsub
    -- On the other hand, every `v ∈ subspaceP P ∩ flagSub n (σ j).val` lies in `span {v_i | i < j}`.
    have hspan : (subspaceP P ⊓ flagSub n (σ j).val : Submodule ℂ (Fin n → ℂ)) ≤
        Submodule.span ℂ (Set.range (fun i : Fin j.val => schubertVec σ w ⟨i.val, lt_trans i.isLt j.isLt⟩)) := by
      intro v hv
      have hv_eq : matOf P *ᵥ v = v := (mem_subspaceP_iff P v).mp hv.1
      have hv_exp : v = ∑ l : Fin k, vecInner (schubertVec σ w l) v • schubertVec σ w l := by
        conv_lhs => rw [← hv_eq]
        have hmat : matOf P = schubertProjMat σ w := matOf_grOfMat _ _ _ _
        rw [hmat]
        funext r
        rw [Matrix.mulVec, dotProduct]
        simp_rw [schubertProjMat_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecInner]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => by ring
      -- Show `vecInner (schubertVec σ w l) v = 0` for all `l ≥ j` by descending induction on `l`.
      have hcoeff_zero : ∀ l : Fin k, j ≤ l → vecInner (schubertVec σ w l) v = 0 := by
        intro l
        -- Strong descending induction on `k - 1 - l.val`
        suffices ∀ t : ℕ, ∀ l : Fin k, k - l.val ≤ t → j ≤ l →
            vecInner (schubertVec σ w l) v = 0 from this (k - l.val) l le_rfl
        intro t
        induction t with
        | zero => intro l hl; omega
        | succ t ih =>
          intro l hlt' hjl
          have hv_at : v (σ l) = 0 := hv.2 (σ l) (σ.monotone hjl)
          rw [hv_exp, Finset.sum_apply] at hv_at
          have hterm : ∀ m : Fin k,
              (vecInner (schubertVec σ w m) v • schubertVec σ w m) (σ l) =
              if m = l then vecInner (schubertVec σ w l) v * (stepRad (w l) : ℂ) else 0 := by
            intro m
            simp only [Pi.smul_apply, smul_eq_mul]
            by_cases hml : m = l
            · subst hml; simp [schubertVec_apply_sigma]
            · rw [ite_eq_right_iff.mpr fun h => absurd h hml]
              rcases lt_or_gt_of_ne hml with hlt_m | hgt_m
              · rw [schubertVec_apply_gt σ w m (σ.strictMono hlt_m), mul_zero]
              · have hm_zero : vecInner (schubertVec σ w m) v = 0 :=
                  ih m (by omega) (le_trans hjl (le_of_lt hgt_m))
                rw [hm_zero, zero_mul]
          simp_rw [hterm] at hv_at
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv_at
          have hrad_pos : 0 < stepRad (w l) := Real.sqrt_pos.mpr (by linarith [hw l])
          have hrad_ne : (stepRad (w l) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrad_pos.ne'
          exact (mul_eq_zero.mp hv_at).resolve_right hrad_ne
      rw [hv_exp]
      refine Submodule.sum_mem _ fun l _ => ?_
      by_cases hlj : l < j
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l.val, hlj⟩, rfl⟩)
      · rw [hcoeff_zero l (not_lt.mp hlj), zero_smul]
        exact Submodule.zero_mem _
    have hdim_le : flagDim P (σ j).val ≤ j.val := by
      calc flagDim P (σ j).val
          ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : Fin j.val =>
              schubertVec σ w ⟨i.val, lt_trans i.isLt j.isLt⟩))) := Submodule.finrank_mono hspan
        _ ≤ (Set.range (fun i : Fin j.val => schubertVec σ w ⟨i.val, lt_trans i.isLt j.isLt⟩)).toFinset.card :=
          finrank_span_le_card _
        _ ≤ Fintype.card (Fin j.val) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
        _ = j.val := Fintype.card_fin j.val
    omega
  ext j
  exact le_antisymm (hle j) (hge j)

/-- On the boundary sphere `sphere 0 1`, `charMapFun σ x` lands in a strictly smaller-dimensional
Schubert cell. -/
lemma schubertDim_jumpTuple_lt_of_sphere {k n d : ℕ} (σ : SchubertCell k n d)
    {x : Fin d → ℝ} (hx : x ∈ Metric.sphere 0 1) :
    schubertDim (jumpTuple (charMapFun σ x)) < d := by
  have hcl : x ∈ Metric.closedBall 0 1 := Metric.sphere_subset_closedBall hx
  obtain ⟨hle_inf, j₀, hj₀⟩ := (mem_sphere_iff_infNorm σ x).mp hx
  let w := toWBlocks σ x
  have hw : ∀ j, l2Sq (w j) ≤ 1 := fun j => l2Sq_clampBall_le_one _
  let P := charMapFun σ x
  have hP_eq : P = schubertProj σ.1 w hw := rfl
  have hle : ∀ j : Fin k, (jumpTuple P j).val ≤ (σ.1 j).val := fun j =>
    jumpTuple_schubertProj_le σ.1 hw j
  have hw_j₀ : l2Sq (w j₀) = 1 := by
    have h1 : w j₀ = cubeToBall (toBlocks σ x j₀) := toWBlocks_eq_cubeToBall σ hcl j₀
    rw [← l2Norm_sq, h1, l2Norm_cubeToBall, hj₀]; norm_num
  have hrad_j₀ : stepRad (w j₀) = 0 := by
    unfold stepRad; rw [hw_j₀, sub_self, Real.sqrt_zero]
  have hdim_j₀ : j₀.val + 1 ≤ flagDim P (σ.1 j₀).val := by
    refine le_flagDim_of_orthonormal P (σ.1 j₀).val
      (fun i : Fin (j₀.val + 1) => schubertVec σ.1 w ⟨i.val, by omega⟩) ?_ ?_
    · intro i
      refine ⟨?_, ?_⟩
      · change schubertVec σ.1 w ⟨i.val, by omega⟩ ∈ subspaceP P
        rw [mem_subspaceP_iff, hP_eq]
        unfold schubertProj; rw [matOf_grOfMat]
        exact schubertProjMat_mulVec_schubertVec σ.1 hw ⟨i.val, by omega⟩
      · intro c hc
        by_cases hi : i.val = j₀.val
        · have heq : (⟨i.val, by omega⟩ : Fin k) = j₀ := Fin.ext hi
          rw [heq]
          by_cases hcj : c = σ.1 j₀
          · subst hcj; rw [schubertVec_apply_sigma, hrad_j₀]; simp
          · have hgt : σ.1 j₀ < c := lt_of_le_of_ne hc (Ne.symm hcj)
            exact schubertVec_apply_gt σ.1 w j₀ hgt
        · have hlt_i : (⟨i.val, by omega⟩ : Fin k) < j₀ := by
            change i.val < j₀.val; omega
          have hgt : σ.1 ⟨i.val, by omega⟩ < c := lt_of_lt_of_le (σ.1.strictMono hlt_i) hc
          exact schubertVec_apply_gt σ.1 w ⟨i.val, by omega⟩ hgt
    · intro a b
      rw [vecInner_schubertVec σ.1 hw]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (⟨a.val, by omega⟩ : Fin k) ≠ ⟨b.val, by omega⟩ := fun h =>
          hab (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        simp [hab, hne]
  have hlt_j₀ : (jumpTuple P j₀).val < (σ.1 j₀).val :=
    jumpTuple_le_of_flagDim_ge P j₀ (σ.1 j₀).val (le_of_lt (σ.1 j₀).isLt) hdim_j₀
  have hsum_lt : ∑ j : Fin k, blockSize (jumpTuple P) j < ∑ j : Fin k, blockSize σ.1 j := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
    · unfold blockSize; exact Nat.sub_le_sub_right (hle j) j.val
    · unfold blockSize
      have hge := le_orderEmb_val (jumpTuple P) j₀
      omega
  change schubertDim (jumpTuple P) < d
  have hd : schubertDim σ.1 = d := σ.2
  unfold schubertDim at hd ⊢
  omega

end GrassmannianCW
end BlackadarHandelman
