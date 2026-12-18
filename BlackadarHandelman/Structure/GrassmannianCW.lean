import BlackadarHandelman.Structure.GrassmannianCW.Schubert

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra Matrix

namespace BlackadarHandelman
namespace GrassmannianCW

/-! ### 1. Principal Submatrix Invertibility and RREF Columns on `openSchubertCell σ` -/

/-- Principal `k × k` submatrix `(P_{σ(i), σ(j)})`. -/
def subMat {k n : ℕ} (σ : Fin k ↪o Fin n) (P : Gr k n) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => matOf P (σ i) (σ j)

/-- Column submatrix `(P_{r, σ(j)})` of size `n × k`. -/
def colSubMat {k n : ℕ} (σ : Fin k ↪o Fin n) (P : Gr k n) : Matrix (Fin n) (Fin k) ℂ :=
  fun r j => matOf P r (σ j)

lemma continuous_subMat {k n : ℕ} (σ : Fin k ↪o Fin n) : Continuous (subMat σ) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (σ j)).comp ((continuous_apply (σ i)).comp continuous_matOf)

lemma continuous_colSubMat {k n : ℕ} (σ : Fin k ↪o Fin n) : Continuous (colSubMat σ) :=
  continuous_pi fun r => continuous_pi fun j =>
    (continuous_apply (σ j)).comp ((continuous_apply r).comp continuous_matOf)

/-- If `P ∈ openSchubertCell σ`, any vector `v ∈ subspaceP P` vanishing at all `σ l` with
`m ≤ (σ l).val` lies in `flagSub n m`. -/
lemma mem_flagSub_of_apply_sigma_zero {k n : ℕ} {σ : Fin k ↪o Fin n} {P : Gr k n}
    (hP : P ∈ openSchubertCell σ) {v : Fin n → ℂ} (hv : v ∈ subspaceP P)
    (m : ℕ) (hm : m ≤ n) (hzero : ∀ l : Fin k, m ≤ (σ l).val → v (σ l) = 0) :
    v ∈ flagSub n m := by
  have hjump : jumpTuple P = σ := hP
  -- Descending induction on `t = n - m` from `n` down to `m`.
  suffices ∀ t : ℕ, ∀ r : ℕ, r ≤ n → n - r ≤ t →
      (∀ l : Fin k, r ≤ (σ l).val → v (σ l) = 0) → v ∈ flagSub n r from
    this (n - m) m hm le_rfl hzero
  intro t
  induction t with
  | zero =>
    intro r hr hle _
    have hrn : r = n := by omega
    subst hrn
    rw [flagSub_self]; trivial
  | succ t ih =>
    intro r hr hle hz
    by_cases hrn : r = n
    · subst hrn; rw [flagSub_self]; trivial
    · have hrlt : r < n := lt_of_le_of_ne hr hrn
      have hv_succ : v ∈ flagSub n (r + 1) :=
        ih (r + 1) hrlt (by omega) (fun l hl => hz l (Nat.le_of_succ_le hl))
      let c : Fin n := ⟨r, hrlt⟩
      by_cases hc : c ∈ jumps P
      · rcases (mem_jumps_iff_mem_range_jumpTuple P c).mp hc with ⟨l, hl⟩
        rw [hjump] at hl
        have hvc : v c = 0 := by
          rw [← hl]
          exact hz l (by rw [hl])
        intro i hi
        by_cases hir : i.val = r
        · have heq : i = c := Fin.ext hir
          rw [heq]; exact hvc
        · exact hv_succ i (by omega)
      · have heq_dim : flagDim P (r + 1) = flagDim P r := by
          have h1 : flagDim P r ≤ flagDim P (r + 1) := flagDim_mono P (Nat.le_add_right r 1)
          have h2 : ¬ flagDim P r < flagDim P (r + 1) := by
            intro hlt
            exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hlt⟩)
          omega
        have hsub_eq : (subspaceP P ⊓ flagSub n r : Submodule ℂ (Fin n → ℂ)) =
            (subspaceP P ⊓ flagSub n (r + 1) : Submodule ℂ (Fin n → ℂ)) :=
          Submodule.eq_of_le_of_finrank_eq
            (inf_le_inf_left _ (flagSub_mono (Nat.le_add_right r 1))) heq_dim.symm
        have hv_mem : v ∈ (subspaceP P ⊓ flagSub n (r + 1) : Submodule ℂ (Fin n → ℂ)) :=
          ⟨hv, hv_succ⟩
        rw [← hsub_eq] at hv_mem
        exact hv_mem.2

/-- On `openSchubertCell σ`, the principal submatrix `subMat σ P` has nonzero determinant. -/
lemma det_subMat_ne_zero {k n : ℕ} {σ : Fin k ↪o Fin n} {P : Gr k n}
    (hP : P ∈ openSchubertCell σ) : (subMat σ P).det ≠ 0 := by
  -- First show `π_σ : subspaceP P →ₗ[ℂ] (Fin k → ℂ)` is bijective.
  let π : subspaceP P →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun v j => v.1 (σ j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext
    have h0 : v.1 ∈ flagSub n 0 :=
      mem_flagSub_of_apply_sigma_zero hP v.2 0 (Nat.zero_le n) fun l _ => congrFun hv l
    rwa [flagSub_zero, Submodule.mem_bot] at h0
  have hπ_surj : Function.Surjective π :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_subspaceP, Module.finrank_fin_fun])).mp hπ_inj
  -- Now show `subMat σ P` has trivial kernel.
  intro hdet
  have hker : ∃ x : Fin k → ℂ, x ≠ 0 ∧ subMat σ P *ᵥ x = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨x, hx_ne, hx_zero⟩ := hker
  let y : Fin n → ℂ := ∑ j : Fin k, x j • Pi.single (σ j) (1 : ℂ)
  have hy_at : ∀ r : Fin n, y r = ∑ j : Fin k, if r = σ j then x j else 0 := by
    intro r
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : r = σ j <;> simp [h]
  have hy_inner : ∀ z : Fin n → ℂ, vecInner y z = ∑ j : Fin k, star (x j) * z (σ j) := by
    intro z
    unfold vecInner
    simp_rw [hy_at, star_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hterm : ∀ r : Fin n, star (if r = σ j then x j else 0) * z r =
        if r = σ j then star (x j) * z (σ j) else 0 := by
      intro r; by_cases h : r = σ j <;> simp [h]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hMy_at : ∀ i : Fin k, (matOf P *ᵥ y) (σ i) = (subMat σ P *ᵥ x) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, subMat]
    simp_rw [hy_at, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hMy_norm : l2Sq (matOf P *ᵥ y) = 0 := by
    have h1 : (l2Sq (matOf P *ᵥ y) : ℂ) = vecInner (matOf P *ᵥ y) (matOf P *ᵥ y) :=
      (vecInner_self _).symm
    have h2 : vecInner (matOf P *ᵥ y) (matOf P *ᵥ y) = vecInner y (matOf P *ᵥ y) := by
      unfold vecInner
      have ha : ∀ a b : Fin n → ℂ, ∑ c : Fin n, star (a c) * b c = star a ⬝ᵥ b := fun _ _ => rfl
      rw [ha, ha, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        matOf_conjTranspose, matOf_mul_self, ← Matrix.dotProduct_mulVec]
    have h3 : vecInner y (matOf P *ᵥ y) = 0 := by
      rw [hy_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hMy_at i, congrFun hx_zero i, Pi.zero_apply, mul_zero]
    rw [h2, h3] at h1
    exact Complex.ofReal_eq_zero.mp h1
  have hMy : matOf P *ᵥ y = 0 := (l2Sq_eq_zero_iff _).mp hMy_norm
  obtain ⟨⟨v, hv⟩, hvx⟩ := hπ_surj x
  have hinner0 : vecInner y v = 0 := by
    have hv_eq : matOf P *ᵥ v = v := (mem_subspaceP_iff P v).mp hv
    rw [← hv_eq]
    unfold vecInner
    have ha : ∀ a b : Fin n → ℂ, ∑ c : Fin n, star (a c) * b c = star a ⬝ᵥ b := fun _ _ => rfl
    rw [ha, Matrix.dotProduct_mulVec]
    have hstar : star y ᵥ* matOf P = star (matOf P *ᵥ y) := by
      rw [Matrix.star_mulVec, matOf_conjTranspose]
    rw [hstar, hMy, star_zero, zero_dotProduct]
  rw [hy_inner] at hinner0
  have hx_sq : (l2Sq x : ℂ) = 0 := by
    rw [← vecInner_self x]
    unfold vecInner
    rw [← hinner0]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : v (σ j) = x j := congrFun hvx j
    rw [hj]
  exact hx_ne ((l2Sq_eq_zero_iff x).mp (Complex.ofReal_eq_zero.mp hx_sq))

/-- Matrix determinant is continuous. -/
lemma continuous_matrix_det {k : ℕ} :
    Continuous (fun A : Matrix (Fin k) (Fin k) ℂ => A.det) := by
  simp only [Matrix.det_apply']
  exact continuous_finsetSum _ fun τ _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (continuous_apply i).comp (continuous_apply (τ i)))

/-- Matrix adjugate is continuous. -/
lemma continuous_matrix_adjugate {k : ℕ} :
    Continuous (fun A : Matrix (Fin k) (Fin k) ℂ => A.adjugate) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.adjugate_apply]
  have hupd : Continuous (fun A : Matrix (Fin k) (Fin k) ℂ => A.updateRow j (Pi.single i 1)) := by
    refine continuous_pi fun r => continuous_pi fun c => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact continuous_const
    · exact (continuous_apply c).comp (continuous_apply r)
  exact continuous_matrix_det.comp hupd

/-- RREF column matrix `R(P) = M_{:, σ} * (M_{σ, σ})⁻¹` (defined globally via `Matrix.inv`). -/
noncomputable def rrefMat {k n : ℕ} (σ : Fin k ↪o Fin n) (P : Gr k n) :
    Matrix (Fin n) (Fin k) ℂ :=
  colSubMat σ P * (subMat σ P)⁻¹

/-- The `j`-th RREF basis column `b_j(P)` of `subspaceP P`. -/
noncomputable def rrefCol {k n : ℕ} (σ : Fin k ↪o Fin n) (P : Gr k n) (j : Fin k) : Fin n → ℂ :=
  fun r => rrefMat σ P r j

lemma continuousOn_rrefCol {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k) :
    ContinuousOn (fun P : Gr k n => rrefCol σ P j) (openSchubertCell σ) := by
  have hinv : ContinuousOn (fun P : Gr k n => (subMat σ P)⁻¹) (openSchubertCell σ) := by
    have hform : ∀ P ∈ openSchubertCell σ,
        (subMat σ P)⁻¹ = ((subMat σ P).det)⁻¹ • (subMat σ P).adjugate := fun P _ => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    refine ContinuousOn.congr ?_ hform
    have hdet_inv : ContinuousOn (fun P : Gr k n => ((subMat σ P).det)⁻¹) (openSchubertCell σ) :=
      (continuous_matrix_det.comp (continuous_subMat σ)).continuousOn.inv₀ fun P hP =>
        det_subMat_ne_zero hP
    exact hdet_inv.smul (continuous_matrix_adjugate.comp (continuous_subMat σ)).continuousOn
  refine continuousOn_pi.mpr fun r => ?_
  simp only [rrefCol, rrefMat, Matrix.mul_apply]
  refine continuousOn_finsetSum _ fun l _ => ?_
  have h1 : ContinuousOn (fun P : Gr k n => colSubMat σ P r l) (openSchubertCell σ) :=
    ((continuous_apply l).comp ((continuous_apply r).comp (continuous_colSubMat σ))).continuousOn
  have h2 : ContinuousOn (fun P : Gr k n => (subMat σ P)⁻¹ l j) (openSchubertCell σ) :=
    (continuous_apply j).comp_continuousOn ((continuous_apply l).comp_continuousOn hinv)
  exact h1.mul h2

lemma rrefCol_mem_subspaceP {k n : ℕ} {σ : Fin k ↪o Fin n} {P : Gr k n} (j : Fin k) :
    rrefCol σ P j ∈ subspaceP P := by
  rw [mem_subspaceP_iff]
  funext r
  simp only [rrefCol, rrefMat, Matrix.mul_apply, colSubMat, Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  have hmul : (matOf P * matOf P) r (σ l) = matOf P r (σ l) := by rw [matOf_mul_self]
  rw [Matrix.mul_apply] at hmul
  exact hmul

lemma rrefCol_apply_sigma {k n : ℕ} {σ : Fin k ↪o Fin n} {P : Gr k n}
    (hP : P ∈ openSchubertCell σ) (i j : Fin k) :
    rrefCol σ P j (σ i) = if i = j then 1 else 0 := by
  have hunit : IsUnit (subMat σ P).det := isUnit_iff_ne_zero.mpr (det_subMat_ne_zero hP)
  have hmul : subMat σ P * (subMat σ P)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hentry : rrefCol σ P j (σ i) = (subMat σ P * (subMat σ P)⁻¹) i j := rfl
  rw [hentry, hmul, Matrix.one_apply]

lemma rrefCol_mem_flagSub {k n : ℕ} {σ : Fin k ↪o Fin n} {P : Gr k n}
    (hP : P ∈ openSchubertCell σ) (j : Fin k) :
    rrefCol σ P j ∈ flagSub n ((σ j).val + 1) := by
  refine mem_flagSub_of_apply_sigma_zero hP (rrefCol_mem_subspaceP j) ((σ j).val + 1)
    (σ j).isLt fun l hl => ?_
  have hne : l ≠ j := by
    intro h; subst h; omega
  rw [rrefCol_apply_sigma hP l j, ite_eq_right_iff.mpr fun h => absurd h hne]

/-! ### 2. Continuous Gram–Schmidt Orthonormalization and Uniqueness -/

/-- Recursive Gram–Schmidt orthonormalization of `b : Fin k → (Fin n → ℂ)` on indices `< m`. -/
noncomputable def gsPrefix {k n : ℕ} (b : Fin k → (Fin n → ℂ)) : ℕ → (ℕ → Fin n → ℂ)
  | 0 => fun _ => 0
  | m + 1 =>
    let prev := gsPrefix b m
    fun i =>
      if i < m then prev i
      else if h : i = m ∧ m < k then
        let q := b ⟨m, h.2⟩ - ∑ l : Fin m, vecInner (prev l.val) (b ⟨m, h.2⟩) • prev l.val
        ((1 / l2Norm q : ℝ) : ℂ) • q
      else 0

/-- The `j`-th Gram–Schmidt vector of `b : Fin k → (Fin n → ℂ)`. -/
noncomputable def gsVec {k n : ℕ} (b : Fin k → (Fin n → ℂ)) (j : Fin k) : Fin n → ℂ :=
  gsPrefix b k j.val

/-- Unnormalized Gram–Schmidt residual `q_j`. -/
noncomputable def gsRaw {k n : ℕ} (b : Fin k → (Fin n → ℂ)) (j : Fin k) : Fin n → ℂ :=
  b j - ∑ l : Fin j.val, vecInner (gsPrefix b j.val l.val) (b j) • gsPrefix b j.val l.val

lemma gsPrefix_eq_of_lt {k n : ℕ} (b : Fin k → (Fin n → ℂ)) {m₁ m₂ i : ℕ}
    (hi : i < m₁) (hm : m₁ ≤ m₂) : gsPrefix b m₂ i = gsPrefix b m₁ i := by
  induction m₂ with
  | zero => omega
  | succ m₂ ih =>
    by_cases heq : m₁ = m₂ + 1
    · subst heq; rfl
    · have hle : m₁ ≤ m₂ := by omega
      have hilt : i < m₂ := lt_of_lt_of_le hi hle
      simp only [gsPrefix, hilt, ↓reduceIte]
      exact ih hle

lemma gsVec_eq_smul_gsRaw {k n : ℕ} (b : Fin k → (Fin n → ℂ)) (j : Fin k) :
    gsVec b j = ((1 / l2Norm (gsRaw b j) : ℝ) : ℂ) • gsRaw b j := by
  unfold gsVec
  rw [gsPrefix_eq_of_lt b (Nat.lt_succ_self j.val) j.isLt]
  unfold gsPrefix
  simp [j.isLt, gsRaw]

lemma gsRaw_eq_gsVec_sum {k n : ℕ} (b : Fin k → (Fin n → ℂ)) (j : Fin k) :
    gsRaw b j = b j - ∑ l : Fin j.val,
      vecInner (gsVec b ⟨l.val, lt_trans l.isLt j.isLt⟩) (b j) •
        gsVec b ⟨l.val, lt_trans l.isLt j.isLt⟩ := by
  unfold gsRaw
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : gsVec b ⟨l.val, lt_trans l.isLt j.isLt⟩ = gsPrefix b j.val l.val :=
    gsPrefix_eq_of_lt b l.isLt (le_of_lt j.isLt)
  rw [h1]

lemma vecInner_add_right {n : ℕ} (u v w : Fin n → ℂ) :
    vecInner u (v + w) = vecInner u v + vecInner u w := by
  simp only [vecInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma vecInner_sub_right {n : ℕ} (u v w : Fin n → ℂ) :
    vecInner u (v - w) = vecInner u v - vecInner u w := by
  simp only [vecInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma vecInner_smul_right {n : ℕ} (c : ℂ) (u v : Fin n → ℂ) :
    vecInner u (c • v) = c * vecInner u v := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma vecInner_smul_left {n : ℕ} (c : ℂ) (u v : Fin n → ℂ) :
    vecInner (c • u) v = star c * vecInner u v := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma vecInner_sum_right {ι : Type*} {n : ℕ} (s : Finset ι) (u : Fin n → ℂ) (f : ι → Fin n → ℂ) :
    vecInner u (∑ i ∈ s, f i) = ∑ i ∈ s, vecInner u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, vecInner_add_right, ih]

lemma vecInner_conj_symm {n : ℕ} (u v : Fin n → ℂ) : star (vecInner u v) = vecInner v u := by
  simp only [vecInner, star_sum, star_mul, star_star, mul_comm]

/-- Gram–Schmidt on `rrefCol σ P` produces a triangular orthonormal basis of `subspaceP P`
with strictly positive real pivot entries and `1 ≤ l2Norm (gsRaw ...)`. -/
lemma gs_rrefCol_props {k n : ℕ} {σ : Fin k ↪o Fin n} {P : Gr k n}
    (hP : P ∈ openSchubertCell σ) :
    ∀ m : ℕ, m ≤ k →
      (∀ i : Fin k, i.val < m → gsVec (rrefCol σ P) i ∈ subspaceP P) ∧
      (∀ i : Fin k, i.val < m → gsVec (rrefCol σ P) i ∈ flagSub n ((σ i).val + 1)) ∧
      (∀ i : Fin k, i.val < m → 1 ≤ l2Norm (gsRaw (rrefCol σ P) i)) ∧
      (∀ i : Fin k, i.val < m → gsRaw (rrefCol σ P) i (σ i) = 1) ∧
      (∀ i j : Fin k, i.val < m → j.val < m →
        vecInner (gsVec (rrefCol σ P) i) (gsVec (rrefCol σ P) j) = if i = j then 1 else 0) := by
  let b := rrefCol σ P
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨fun i hi => by omega, fun i hi => by omega, fun i hi => by omega,
      fun i hi => by omega, fun i j hi => by omega⟩
  | succ m ih =>
    intro hm
    obtain ⟨hsub, hflag, hnorm, hpiv, horth⟩ := ih (Nat.le_of_succ_le hm)
    let j₀ : Fin k := ⟨m, hm⟩
    have hq_piv : gsRaw b j₀ (σ j₀) = 1 := by
      rw [gsRaw_eq_gsVec_sum, Pi.sub_apply]
      change rrefCol σ P j₀ (σ j₀) - (∑ l : Fin j₀.val,
          vecInner (gsVec b ⟨l.val, lt_trans l.isLt j₀.isLt⟩) (b j₀) •
            gsVec b ⟨l.val, lt_trans l.isLt j₀.isLt⟩) (σ j₀) = 1
      rw [rrefCol_apply_sigma hP j₀ j₀, ite_eq_left_iff.mpr fun h => absurd rfl h,
        Finset.sum_apply]
      have hsum0 : ∑ l : Fin j₀.val,
          (vecInner (gsVec b ⟨l.val, lt_trans l.isLt j₀.isLt⟩) (b j₀) •
            gsVec b ⟨l.val, lt_trans l.isLt j₀.isLt⟩) (σ j₀) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        have hlt : (⟨l.val, lt_trans l.isLt j₀.isLt⟩ : Fin k) < j₀ := l.isLt
        have hgt : (σ ⟨l.val, lt_trans l.isLt j₀.isLt⟩).val + 1 ≤ (σ j₀).val :=
          σ.strictMono hlt
        rw [hflag ⟨l.val, lt_trans l.isLt j₀.isLt⟩ l.isLt (σ j₀) hgt, mul_zero]
      rw [hsum0, sub_zero]
    have hq_norm : 1 ≤ l2Norm (gsRaw b j₀) := by
      have h1 : ‖gsRaw b j₀ (σ j₀)‖ ≤ l2Norm (gsRaw b j₀) := norm_apply_le_l2Norm _ _
      rw [hq_piv, norm_one] at h1
      exact h1
    have hq_pos : 0 < l2Norm (gsRaw b j₀) := lt_of_lt_of_le zero_lt_one hq_norm
    have hj₀_sub : gsVec b j₀ ∈ subspaceP P := by
      rw [gsVec_eq_smul_gsRaw, gsRaw_eq_gsVec_sum]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (rrefCol_mem_subspaceP j₀) ?_)
      exact Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (hsub ⟨l.val, lt_trans l.isLt j₀.isLt⟩ l.isLt)
    have hj₀_flag : gsVec b j₀ ∈ flagSub n ((σ j₀).val + 1) := by
      rw [gsVec_eq_smul_gsRaw, gsRaw_eq_gsVec_sum]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (rrefCol_mem_flagSub hP j₀) ?_)
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
      have hle_s : (σ ⟨l.val, lt_trans l.isLt j₀.isLt⟩).val + 1 ≤ (σ j₀).val + 1 :=
        Nat.succ_le_succ (le_of_lt (σ.strictMono (show (⟨l.val, lt_trans l.isLt j₀.isLt⟩ : Fin k) < j₀ from l.isLt)))
      exact flagSub_mono hle_s (hflag ⟨l.val, lt_trans l.isLt j₀.isLt⟩ l.isLt)
    have hj₀_orth_lt : ∀ i : Fin k, i.val < m → vecInner (gsVec b i) (gsVec b j₀) = 0 := by
      intro i hi
      conv_lhs => rw [gsVec_eq_smul_gsRaw b j₀]
      rw [vecInner_smul_right, gsRaw_eq_gsVec_sum, vecInner_sub_right,
        vecInner_sum_right]
      have hsum : ∑ l : Fin j₀.val, vecInner (gsVec b i)
          (vecInner (gsVec b ⟨l.val, lt_trans l.isLt j₀.isLt⟩) (b j₀) •
            gsVec b ⟨l.val, lt_trans l.isLt j₀.isLt⟩) = vecInner (gsVec b i) (b j₀) := by
        let l₀ : Fin j₀.val := ⟨i.val, hi⟩
        rw [Finset.sum_eq_single l₀]
        · rw [vecInner_smul_right, horth i ⟨l₀.val, lt_trans l₀.isLt j₀.isLt⟩ hi hi]
          have heq : i = ⟨l₀.val, lt_trans l₀.isLt j₀.isLt⟩ := Fin.ext rfl
          simp [heq]
        · intro l _ hl
          rw [vecInner_smul_right, horth i ⟨l.val, lt_trans l.isLt j₀.isLt⟩ hi l.isLt]
          have hne : i ≠ ⟨l.val, lt_trans l.isLt j₀.isLt⟩ := fun h =>
            hl (Fin.ext (congrArg Fin.val h).symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ l₀) h
      rw [hsum, sub_self, mul_zero]
    have hj₀_self : vecInner (gsVec b j₀) (gsVec b j₀) = 1 := by
      rw [gsVec_eq_smul_gsRaw, vecInner_smul_left, vecInner_smul_right, vecInner_self]
      rw [Complex.star_def, Complex.conj_ofReal, ← l2Norm_sq (gsRaw b j₀)]
      have hne : (l2Norm (gsRaw b j₀) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
      push_cast
      field_simp [hne]
    have hj₀_val : j₀.val = m := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases him : i.val < m
      · exact hsub i him
      · have heq : i = j₀ := Fin.ext (by omega)
        subst heq; exact hj₀_sub
    · intro i hi
      by_cases him : i.val < m
      · exact hflag i him
      · have heq : i = j₀ := Fin.ext (by omega)
        subst heq; exact hj₀_flag
    · intro i hi
      by_cases him : i.val < m
      · exact hnorm i him
      · have heq : i = j₀ := Fin.ext (by omega)
        subst heq; exact hq_norm
    · intro i hi
      by_cases him : i.val < m
      · exact hpiv i him
      · have heq : i = j₀ := Fin.ext (by omega)
        subst heq; exact hq_piv
    · intro i j hi hj
      by_cases him : i.val < m
      · by_cases hjm : j.val < m
        · exact horth i j him hjm
        · have heq : j = j₀ := Fin.ext (by omega)
          subst heq
          have hne : i ≠ j₀ := fun h => by subst h; omega
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]
          exact hj₀_orth_lt i him
      · have heqi : i = j₀ := Fin.ext (by omega)
        subst heqi
        by_cases hjm : j.val < m
        · have hne : j₀ ≠ j := fun h => by subst h; omega
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]
          rw [← vecInner_conj_symm, hj₀_orth_lt j hjm, star_zero]
        · have heqj : j = j₀ := Fin.ext (by omega)
          subst heqj
          simp only [↓reduceIte]; exact hj₀_self

lemma continuousOn_gsPrefix {k n : ℕ} (σ : Fin k ↪o Fin n) (m : ℕ) (hm : m ≤ k) :
    ∀ i : ℕ, ContinuousOn (fun P : Gr k n => gsPrefix (rrefCol σ P) m i) (openSchubertCell σ) := by
  induction m with
  | zero => intro _; exact continuousOn_const
  | succ m ih =>
    intro i
    unfold gsPrefix
    by_cases him : i < m
    · simp only [him, ↓reduceIte]
      exact ih (Nat.le_of_succ_le hm) i
    · simp only [him, ↓reduceIte]
      by_cases h : i = m ∧ m < k
      · simp only [h]
        have hprev : ∀ l : Fin m, ContinuousOn (fun P : Gr k n => gsPrefix (rrefCol σ P) m l.val)
            (openSchubertCell σ) := fun l => ih (Nat.le_of_succ_le hm) l.val
        have hbj : ContinuousOn (fun P : Gr k n => rrefCol σ P ⟨m, h.2⟩) (openSchubertCell σ) :=
          continuousOn_rrefCol σ ⟨m, h.2⟩
        have hinner : ∀ l : Fin m, ContinuousOn
            (fun P : Gr k n => vecInner (gsPrefix (rrefCol σ P) m l.val) (rrefCol σ P ⟨m, h.2⟩))
            (openSchubertCell σ) := by
          intro l
          unfold vecInner
          refine continuousOn_finsetSum _ fun c _ => ?_
          have h1 : ContinuousOn (fun P : Gr k n => star (gsPrefix (rrefCol σ P) m l.val c))
              (openSchubertCell σ) :=
            (continuous_star.comp (continuous_apply c)).comp_continuousOn (hprev l)
          have h2 : ContinuousOn (fun P : Gr k n => rrefCol σ P ⟨m, h.2⟩ c) (openSchubertCell σ) :=
            (continuous_apply c).comp_continuousOn hbj
          exact h1.mul h2
        have hq : ContinuousOn (fun P : Gr k n => gsRaw (rrefCol σ P) ⟨m, h.2⟩)
            (openSchubertCell σ) := by
          unfold gsRaw
          exact hbj.sub (continuousOn_finsetSum _ fun l _ => (hinner l).smul (hprev l))
        have hq_norm_ne : ∀ P ∈ openSchubertCell σ, l2Norm (gsRaw (rrefCol σ P) ⟨m, h.2⟩) ≠ 0 := by
          intro P hP
          have h1 := (gs_rrefCol_props hP k le_rfl).2.2.1 ⟨m, h.2⟩ h.2
          linarith
        have hscale : ContinuousOn
            (fun P : Gr k n => ((1 / l2Norm (gsRaw (rrefCol σ P) ⟨m, h.2⟩) : ℝ) : ℂ))
            (openSchubertCell σ) :=
          Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_const.div (continuous_l2Norm.comp_continuousOn hq) hq_norm_ne)
        exact hscale.smul hq
      · simp only [h]
        exact continuousOn_const

lemma continuousOn_gsVec {k n : ℕ} (σ : Fin k ↪o Fin n) (j : Fin k) :
    ContinuousOn (fun P : Gr k n => gsVec (rrefCol σ P) j) (openSchubertCell σ) :=
  continuousOn_gsPrefix σ k le_rfl j.val

/-- Uniqueness of a triangular orthonormal basis of `subspaceP P` with positive real pivots. -/
lemma eq_gsVec_of_orthonormal_triangular {k n : ℕ} {σ : Fin k ↪o Fin n} {P : Gr k n}
    (hP : P ∈ openSchubertCell σ) (v : Fin k → (Fin n → ℂ))
    (hsub : ∀ j : Fin k, v j ∈ subspaceP P)
    (hflag : ∀ j : Fin k, v j ∈ flagSub n ((σ j).val + 1))
    (hpiv : ∀ j : Fin k, ∃ r : ℝ, 0 < r ∧ v j (σ j) = (r : ℂ))
    (horth : ∀ i j : Fin k, vecInner (v i) (v j) = if i = j then 1 else 0) :
    v = gsVec (rrefCol σ P) := by
  obtain ⟨g_sub, g_flag, g_norm, g_piv, g_orth⟩ := gs_rrefCol_props hP k le_rfl
  let g := gsVec (rrefCol σ P)
  -- First show `g` spans `subspaceP P`, so any `u ∈ subspaceP P` is `∑ l, ⟨g l, u⟩ • g l`.
  have hg_li : LinearIndependent ℂ (fun l : Fin k => (⟨g l, g_sub l l.isLt⟩ : subspaceP P)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : ∑ l : Fin k, c l • g l = 0 := by simpa using congrArg Subtype.val hc
    have h1 : vecInner (g i) (∑ l : Fin k, c l • g l) = 0 := by rw [h0]; simp [vecInner]
    have hgo : ∀ l : Fin k, vecInner (g i) (g l) = if i = l then 1 else 0 :=
      fun l => g_orth i l i.isLt l.isLt
    rw [vecInner_sum_right] at h1
    simp_rw [vecInner_smul_right, hgo] at h1
    simpa using h1
  have hg_span : Submodule.span ℂ (Set.range fun l : Fin k => (⟨g l, g_sub l l.isLt⟩ : subspaceP P)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hg_li, Fintype.card_fin, finrank_subspaceP]
  have hexpand : ∀ u ∈ subspaceP P, u = ∑ l : Fin k, vecInner (g l) u • g l := by
    intro u hu
    have hmem : (⟨u, hu⟩ : subspaceP P) ∈
        Submodule.span ℂ (Set.range fun l : Fin k => (⟨g l, g_sub l l.isLt⟩ : subspaceP P)) := by
      rw [hg_span]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hu_eq : u = ∑ l : Fin k, c l • g l := by simpa using (congrArg Subtype.val hc).symm
    have hc_eq : ∀ i : Fin k, c i = vecInner (g i) u := by
      intro i
      have hgo : ∀ l : Fin k, vecInner (g i) (g l) = if i = l then 1 else 0 :=
        fun l => g_orth i l i.isLt l.isLt
      rw [hu_eq, vecInner_sum_right]
      simp_rw [vecInner_smul_right, hgo]
      simp
    conv_lhs => rw [hu_eq]
    refine Finset.sum_congr rfl fun l _ => by rw [hc_eq l]
  -- Prove `v j = g j` by strong induction on `j.val`.
  suffices ∀ m : ℕ, ∀ j : Fin k, j.val < m → v j = g j by
    funext j; exact this k j j.isLt
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    by_cases hjm : j.val < m
    · exact ih j hjm
    · have hj_eq : j.val = m := by omega
      have hv_exp := hexpand (v j) (hsub j)
      -- For `l < j`, `g l = v l`, so `⟨g l, v j⟩ = ⟨v l, v j⟩ = 0`.
      have hlt_zero : ∀ l : Fin k, l < j → vecInner (g l) (v j) = 0 := by
        intro l hl
        have hgl : v l = g l := ih l (by omega)
        rw [← hgl, horth l j, ite_eq_right_iff.mpr fun h => absurd h (ne_of_lt hl)]
      -- For `l > j`, `⟨g l, v j⟩ = 0` by descending induction on `l`.
      have hgt_zero : ∀ l : Fin k, j < l → vecInner (g l) (v j) = 0 := by
        suffices ∀ t : ℕ, ∀ l : Fin k, k - l.val ≤ t → j < l → vecInner (g l) (v j) = 0 from
          fun l hl => this (k - l.val) l le_rfl hl
        intro t
        induction t with
        | zero => intro l hl; omega
        | succ t ih_t =>
          intro l hlt' hjl
          have hv_at : v j (σ l) = 0 := hflag j (σ l) (σ.strictMono hjl)
          rw [hv_exp, Finset.sum_apply] at hv_at
          have hterm : ∀ i : Fin k, (vecInner (g i) (v j) • g i) (σ l) =
              if i = l then vecInner (g l) (v j) * g l (σ l) else 0 := by
            intro i
            simp only [Pi.smul_apply, smul_eq_mul]
            by_cases hil : i = l
            · subst hil; simp
            · rw [ite_eq_right_iff.mpr fun h => absurd h hil]
              rcases lt_or_gt_of_ne hil with hilt | higt
              · change vecInner (g i) (v j) * gsVec (rrefCol σ P) i (σ l) = 0
                rw [g_flag i i.isLt (σ l) (σ.strictMono hilt), mul_zero]
              · rw [ih_t i (by omega) (lt_trans hjl higt), zero_mul]
          simp_rw [hterm] at hv_at
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv_at
          have hgl_ne : g l (σ l) ≠ 0 := by
            show gsVec (rrefCol σ P) l (σ l) ≠ 0
            rw [gsVec_eq_smul_gsRaw, Pi.smul_apply, smul_eq_mul, g_piv l l.isLt, mul_one]
            have hpos : 0 < l2Norm (gsRaw (rrefCol σ P) l) :=
              lt_of_lt_of_le zero_lt_one (g_norm l l.isLt)
            exact Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero hpos.ne')
          exact (mul_eq_zero.mp hv_at).resolve_right hgl_ne
      have hv_smul : v j = vecInner (g j) (v j) • g j := by
        conv_lhs => rw [hv_exp]
        rw [Finset.sum_eq_single j]
        · intro l _ hlj
          rcases lt_or_gt_of_ne hlj with hlt | hgt
          · rw [hlt_zero l hlt, zero_smul]
          · rw [hgt_zero l hgt, zero_smul]
        · intro h; exact absurd (Finset.mem_univ j) h
      set c := vecInner (g j) (v j)
      have hc_norm : ‖c‖ = 1 := by
        have h1 : vecInner (v j) (v j) = 1 := by simp [horth j j]
        have hgj : vecInner (g j) (g j) = 1 := by simpa using g_orth j j j.isLt j.isLt
        rw [hv_smul, vecInner_smul_left, vecInner_smul_right, hgj, mul_one, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] at h1
        have hsq : ‖c‖ ^ 2 = 1 := Complex.ofReal_eq_one.mp h1
        nlinarith [norm_nonneg c]
      obtain ⟨rv, hrv_pos, hrv_eq⟩ := hpiv j
      have hgj_pos : 0 < 1 / l2Norm (gsRaw (rrefCol σ P) j) :=
        div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one (g_norm j j.isLt))
      have hgj_eq : g j (σ j) = ((1 / l2Norm (gsRaw (rrefCol σ P) j) : ℝ) : ℂ) := by
        show gsVec (rrefCol σ P) j (σ j) = _
        rw [gsVec_eq_smul_gsRaw, Pi.smul_apply, smul_eq_mul, g_piv j j.isLt, mul_one]
      have hc_real : c = ((rv / (1 / l2Norm (gsRaw (rrefCol σ P) j)) : ℝ) : ℂ) := by
        have hat : v j (σ j) = c * g j (σ j) := by
          simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hv_smul (σ j)
        rw [hrv_eq, hgj_eq] at hat
        have hne : ((1 / l2Norm (gsRaw (rrefCol σ P) j) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hgj_pos.ne'
        rw [Complex.ofReal_div]
        exact eq_div_of_mul_eq hne hat.symm
      have hc_eq_one : c = 1 := by
        rw [hc_real] at hc_norm ⊢
        rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hrv_pos.le hgj_pos.le)] at hc_norm
        rw [hc_norm, Complex.ofReal_one]
      rw [hv_smul, hc_eq_one, one_smul]

/-! ### 3. Recursive Unitary Recovery and Inverse Characteristic Map -/

/-- Recursively recover `(U_m, w_0, ..., w_{m-1})` from an orthonormal frame `v`. -/
noncomputable def recoverState {k n : ℕ} (σ : Fin k ↪o Fin n)
    (v : Fin k → (Fin n → ℂ)) :
    ℕ → Matrix (Fin n) (Fin n) ℂ × (∀ j : Fin k, Fin (blockSize σ j) → ℂ)
  | 0 => (1, fun _ _ => 0)
  | m + 1 =>
    let st := recoverState σ v m
    if h : m < k then
      let j : Fin k := ⟨m, h⟩
      let u := st.1ᴴ *ᵥ v j
      let wj : Fin (blockSize σ j) → ℂ := fun a => u (coordEmb σ j a.castSucc)
      (st.1 * stepUnitary σ j wj, Function.update st.2 j wj)
    else st

/-- Recovered ball coordinates `w_j` from a frame `v`. -/
noncomputable def recoverW {k n : ℕ} (σ : Fin k ↪o Fin n)
    (v : Fin k → (Fin n → ℂ)) : ∀ j : Fin k, Fin (blockSize σ j) → ℂ :=
  (recoverState σ v k).2

lemma continuous_matrix_mulVec {n : ℕ} :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) => p.1 *ᵥ p.2) := by
  refine continuous_pi fun r => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum _ fun c _ => ?_
  have h1 : Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) => p.1 r c) :=
    (continuous_apply c).comp ((continuous_apply r).comp continuous_fst)
  have h2 : Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) => p.2 c) :=
    (continuous_apply c).comp continuous_snd
  exact h1.mul h2

lemma continuous_recoverState {k n : ℕ} (σ : Fin k ↪o Fin n) (m : ℕ) :
    Continuous (fun v : Fin k → (Fin n → ℂ) => recoverState σ v m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    unfold recoverState
    split_ifs with h
    · let j : Fin k := ⟨m, h⟩
      have hU : Continuous (fun v : Fin k → (Fin n → ℂ) => (recoverState σ v m).1) :=
        continuous_fst.comp ih
      have hW : Continuous (fun v : Fin k → (Fin n → ℂ) => (recoverState σ v m).2) :=
        continuous_snd.comp ih
      have hu : Continuous (fun v : Fin k → (Fin n → ℂ) => (recoverState σ v m).1ᴴ *ᵥ v j) :=
        continuous_matrix_mulVec.comp
          ((continuous_matrix_conjTranspose.comp hU).prodMk (continuous_apply j))
      have hwj : Continuous (fun v : Fin k → (Fin n → ℂ) =>
          (fun a : Fin (blockSize σ j) => ((recoverState σ v m).1ᴴ *ᵥ v j) (coordEmb σ j a.castSucc))) :=
        continuous_pi fun a => (continuous_apply _).comp hu
      have hU' : Continuous (fun v : Fin k → (Fin n → ℂ) =>
          (recoverState σ v m).1 * stepUnitary σ j (fun a => ((recoverState σ v m).1ᴴ *ᵥ v j) (coordEmb σ j a.castSucc))) :=
        continuous_matrix_mul.comp (hU.prodMk ((continuous_stepUnitary σ j).comp hwj))
      have hW' : Continuous (fun v : Fin k → (Fin n → ℂ) =>
          Function.update (recoverState σ v m).2 j (fun a => ((recoverState σ v m).1ᴴ *ᵥ v j) (coordEmb σ j a.castSucc))) := by
        refine continuous_pi fun l => ?_
        by_cases hlj : l = j
        · subst hlj; simp only [Function.update_self]; exact hwj
        · simp only [Function.update_of_ne hlj]; exact (continuous_apply l).comp hW
      exact hU'.prodMk hW'
    · exact ih

lemma continuous_recoverW {k n : ℕ} (σ : Fin k ↪o Fin n) :
    Continuous (recoverW σ) :=
  continuous_snd.comp (continuous_recoverState σ k)

/-- Inverse of the Schubert characteristic map on `openSchubertCell σ.1`. -/
noncomputable def charMapInv {k n d : ℕ} (σ : SchubertCell k n d) (P : Gr k n) : Fin d → ℝ :=
  ofBlocks σ (fun j => ballToCube (recoverW σ.1 (gsVec (rrefCol σ.1 P)) j))

lemma continuousOn_charMapInv {k n d : ℕ} (σ : SchubertCell k n d) :
    ContinuousOn (charMapInv σ) (openSchubertCell σ.1) := by
  have hgs : ContinuousOn (fun P : Gr k n => gsVec (rrefCol σ.1 P)) (openSchubertCell σ.1) :=
    continuousOn_pi.mpr fun j => continuousOn_gsVec σ.1 j
  have hrec : ContinuousOn (fun P : Gr k n => recoverW σ.1 (gsVec (rrefCol σ.1 P)))
      (openSchubertCell σ.1) :=
    (continuous_recoverW σ.1).comp_continuousOn hgs
  have hcube : ContinuousOn
      (fun P : Gr k n => fun j : Fin k => ballToCube (recoverW σ.1 (gsVec (rrefCol σ.1 P)) j))
      (openSchubertCell σ.1) :=
    continuousOn_pi.mpr fun j =>
      continuous_ballToCube.comp_continuousOn ((continuous_apply j).comp_continuousOn hrec)
  exact (continuous_ofBlocks σ).comp_continuousOn hcube

/-- Left inverse on `w`: `recoverState` applied to `schubertVec σ w` recovers `iterUnitary` and `w`. -/
lemma recoverState_schubertVec {k n : ℕ} (σ : Fin k ↪o Fin n)
    {w : ∀ j : Fin k, Fin (blockSize σ j) → ℂ} (hw : ∀ j, l2Sq (w j) ≤ 1) (m : ℕ) (hm : m ≤ k) :
    (recoverState σ (schubertVec σ w) m).1 = iterUnitary σ w m ∧
    ∀ j : Fin k, j.val < m → (recoverState σ (schubertVec σ w) m).2 j = w j := by
  induction m with
  | zero => exact ⟨rfl, fun j hj => by omega⟩
  | succ m ih =>
    obtain ⟨hU, hW⟩ := ih (Nat.le_of_succ_le hm)
    have hmk : m < k := hm
    let j₀ : Fin k := ⟨m, hmk⟩
    have hwj : (fun a : Fin (blockSize σ j₀) =>
        ((recoverState σ (schubertVec σ w) m).1ᴴ *ᵥ schubertVec σ w j₀) (coordEmb σ j₀ a.castSucc)) =
        w j₀ := by
      funext a
      rw [hU, schubertVec_eq_iter, Matrix.mulVec_mulVec, iterUnitary_unitary σ hw m,
        Matrix.one_mulVec, stepUnitary_mulVec_sigma_apply, stepUnitary_apply_castSucc_sigma]
    constructor
    · simp only [recoverState, hmk, ↓reduceDIte]
      change (recoverState σ (schubertVec σ w) m).1 * stepUnitary σ j₀ _ = iterUnitary σ w (m + 1)
      rw [hwj, hU]
      simp [iterUnitary, hmk, j₀]
    · intro j hj
      simp only [recoverState, hmk, ↓reduceDIte]
      change Function.update (recoverState σ (schubertVec σ w) m).2 j₀ _ j = w j
      rw [hwj]
      by_cases hjj : j = j₀
      · subst hjj; simp
      · rw [Function.update_of_ne hjj]
        exact hW j (by have : j.val ≠ m := fun h => hjj (Fin.ext h); omega)

/-- Right inverse on `v`: `recoverState` applied to any triangular orthonormal basis `v`
with positive real pivots produces unitary `U_k = fullUnitary σ w` sending `e_{σ j}` to `v j`
and `w` with `∀ j, l2Sq (w j) < 1`. -/
lemma recoverState_right_inv {k n : ℕ} (σ : Fin k ↪o Fin n)
    (v : Fin k → (Fin n → ℂ))
    (hflag : ∀ j : Fin k, v j ∈ flagSub n ((σ j).val + 1))
    (hpiv : ∀ j : Fin k, ∃ r : ℝ, 0 < r ∧ v j (σ j) = (r : ℂ))
    (horth : ∀ i j : Fin k, vecInner (v i) (v j) = if i = j then 1 else 0) :
    ∀ m : ℕ, m ≤ k →
      (recoverState σ v m).1 = iterUnitary σ (recoverState σ v m).2 m ∧
      (∀ j : Fin k, j.val < m → l2Sq ((recoverState σ v m).2 j) < 1) ∧
      ((recoverState σ v m).1ᴴ * (recoverState σ v m).1 = 1) ∧
      (∀ i : Fin k, i.val < m → (recoverState σ v m).1 *ᵥ Pi.single (σ i) 1 = v i) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨rfl, fun j hj => by omega, by simp [recoverState], fun i hi => by omega⟩
  | succ m ih =>
    intro hm
    obtain ⟨hU_eq, hw_lt, hU_unit, hU_vec⟩ := ih (Nat.le_of_succ_le hm)
    have hmk : m < k := hm
    let j₀ : Fin k := ⟨m, hmk⟩
    let U := (recoverState σ v m).1
    let W := (recoverState σ v m).2
    let u := Uᴴ *ᵥ v j₀
    let wj : Fin (blockSize σ j₀) → ℂ := fun a => u (coordEmb σ j₀ a.castSucc)
    let W' := Function.update W j₀ wj
    have hU_mul_conj : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_unit
    -- 1. `u` has `l2Sq u = 1`.
    have hu_sq : l2Sq u = 1 := by
      have h1 : (l2Sq u : ℂ) = vecInner u u := (vecInner_self u).symm
      have h2 : vecInner u u = vecInner (v j₀) (v j₀) := by
        exact vecInner_mulVec_unitary (by rw [Matrix.conjTranspose_conjTranspose]; exact hU_mul_conj) _ _
      rw [h2, horth j₀ j₀, ite_eq_left_iff.mpr fun h => absurd rfl h] at h1
      exact Complex.ofReal_eq_one.mp h1
    -- 2. `u` vanishes outside `Set.range (coordEmb σ j₀)`.
    have hu_supp : ∀ c : Fin n, c ∉ Set.range (coordEmb σ j₀) → u c = 0 := by
      intro c hc
      rw [mem_range_coordEmb_iff] at hc
      push Not at hc
      by_cases hle : c ≤ σ j₀
      · obtain ⟨i, hij, hci⟩ := hc hle
        subst hci
        have him : i.val < m := hij
        have h1 : u (σ i) = vecInner (Pi.single (σ i) 1) u := by
          unfold vecInner
          rw [Finset.sum_eq_single (σ i)]
          · simp
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1]
        have h2 : vecInner (Pi.single (σ i) 1) (Uᴴ *ᵥ v j₀) =
            vecInner (U *ᵥ Pi.single (σ i) 1) (v j₀) := by
          unfold vecInner
          have ha : ∀ a b : Fin n → ℂ, ∑ r : Fin n, star (a r) * b r = star a ⬝ᵥ b := fun _ _ => rfl
          rw [ha, ha, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
        rw [h2, hU_vec i him, horth i j₀, ite_eq_right_iff.mpr fun h => absurd h (ne_of_lt hij)]
      · have hgt : σ j₀ < c := not_le.mp hle
        have hr : ∀ i : Fin k, i.val < m → σ i < c := fun i hi =>
          lt_trans (σ.strictMono (show i < j₀ from hi)) hgt
        have h1 : u c = v j₀ c := by
          change ((recoverState σ v m).1ᴴ *ᵥ v j₀) c = v j₀ c
          rw [hU_eq]
          exact iterUnitary_conjTranspose_mulVec_apply_gt σ W m hr (v j₀)
        rw [h1]
        exact hflag j₀ c hgt
    -- 3. `u (σ j₀) = v j₀ (σ j₀) = r₀ > 0`.
    obtain ⟨r₀, hr₀_pos, hr₀_eq⟩ := hpiv j₀
    have hu_piv : u (σ j₀) = (r₀ : ℂ) := by
      have hr : ∀ i : Fin k, i.val < m → σ i < σ j₀ := fun i hi =>
        σ.strictMono (show i < j₀ from hi)
      have h1 : u (σ j₀) = v j₀ (σ j₀) := by
        change ((recoverState σ v m).1ᴴ *ᵥ v j₀) (σ j₀) = v j₀ (σ j₀)
        rw [hU_eq]
        exact iterUnitary_conjTranspose_mulVec_apply_gt σ W m hr (v j₀)
      rw [h1, hr₀_eq]
    -- 4. `l2Sq wj + r₀^2 = 1`, hence `l2Sq wj < 1` and `stepRad wj = r₀`.
    have hwj_sq_add : l2Sq wj + r₀ ^ 2 = 1 := by
      rw [← hu_sq]
      unfold l2Sq
      have hsum_img : ∑ c : Fin n, ‖u c‖ ^ 2 =
          ∑ c ∈ Finset.univ.image (coordEmb σ j₀), ‖u c‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
        have hc' : c ∉ Set.range (coordEmb σ j₀) := by
          rintro ⟨a, rfl⟩; exact hc (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
        rw [hu_supp c hc', norm_zero, zero_pow two_ne_zero]
      rw [hsum_img, Finset.sum_image (fun a _ b _ h => (coordEmb σ j₀).injective h),
        Fin.sum_univ_castSucc, coordEmb_last, hu_piv, Complex.norm_real,
        Real.norm_of_nonneg hr₀_pos.le]
    have hwj_lt : l2Sq wj < 1 := by nlinarith [sq_pos_of_pos hr₀_pos]
    have hstep_rad : stepRad wj = r₀ := by
      unfold stepRad
      have h1 : 1 - l2Sq wj = r₀ ^ 2 := by linarith
      rw [h1, Real.sqrt_sq hr₀_pos.le]
    -- 5. `stepUnitary σ j₀ wj *ᵥ Pi.single (σ j₀) 1 = u`.
    have hstep_vec : stepUnitary σ j₀ wj *ᵥ Pi.single (σ j₀) 1 = u := by
      funext c
      rw [stepUnitary_mulVec_sigma_apply]
      by_cases hc : c ∈ Set.range (coordEmb σ j₀)
      · rcases hc with ⟨a, rfl⟩
        refine Fin.lastCases ?_ (fun b => ?_) a
        · rw [coordEmb_last, stepUnitary_apply_sigma_sigma, hstep_rad, hu_piv]
        · rw [stepUnitary_apply_castSucc_sigma]
      · rw [stepUnitary_apply_not_mem_sigma σ j₀ wj hc, hu_supp c hc]
    -- 6. `iterUnitary σ W' m = iterUnitary σ W m` (since `W'` only changes index `j₀ = m`).
    have hiter_eq : ∀ t : ℕ, t ≤ m → iterUnitary σ W' t = iterUnitary σ W t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih_t =>
        unfold iterUnitary
        split_ifs with htk
        · have hne : (⟨t, htk⟩ : Fin k) ≠ j₀ := fun h => by
            have := congrArg Fin.val h; dsimp [j₀] at this; omega
          rw [ih_t (Nat.le_of_succ_le ht)]
          simp only [W', Function.update_of_ne hne]
        · exact ih_t (Nat.le_of_succ_le ht)
    -- Assemble all 4 claims for `m + 1`.
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [recoverState, hmk, ↓reduceDIte]
      change U * stepUnitary σ j₀ wj = iterUnitary σ W' (m + 1)
      conv_rhs => unfold iterUnitary
      simp only [hmk, ↓reduceDIte]
      rw [hiter_eq m le_rfl, ← hU_eq]
      simp only [W', j₀, Function.update_self]
      rfl
    · intro j hj
      simp only [recoverState, hmk, ↓reduceDIte]
      change l2Sq (W' j) < 1
      by_cases hjj : j = j₀
      · subst hjj; simp only [W', Function.update_self]; exact hwj_lt
      · simp only [W', Function.update_of_ne hjj]
        exact hw_lt j (by have : j.val ≠ m := fun h => hjj (Fin.ext h); omega)
    · simp only [recoverState, hmk, ↓reduceDIte]
      change (U * stepUnitary σ j₀ wj)ᴴ * (U * stepUnitary σ j₀ wj) = 1
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU_unit,
        Matrix.one_mul, stepUnitary_unitary σ j₀ hwj_lt.le]
    · intro i hi
      simp only [recoverState, hmk, ↓reduceDIte]
      change (U * stepUnitary σ j₀ wj) *ᵥ Pi.single (σ i) 1 = v i
      rw [← Matrix.mulVec_mulVec]
      by_cases hij : i = j₀
      · subst hij
        rw [hstep_vec]
        change U *ᵥ (Uᴴ *ᵥ v j₀) = v j₀
        rw [Matrix.mulVec_mulVec, hU_mul_conj, Matrix.one_mulVec]
      · have hilt : i < j₀ := by
          change i.val < m; have : i.val ≠ m := fun h => hij (Fin.ext h); omega
        unfold stepUnitary
        rw [embedMatrix_mulVec_single_not_mem _ _ (sigma_not_mem_range_coordEmb_of_lt σ hilt)]
        exact hU_vec i hilt

/-- Left inverse: `charMapInv σ (charMapFun σ x) = x` for `x ∈ Metric.ball 0 1`. -/
lemma charMapInv_charMapFun {k n d : ℕ} (σ : SchubertCell k n d) {x : Fin d → ℝ}
    (hx : x ∈ Metric.ball 0 1) : charMapInv σ (charMapFun σ x) = x := by
  have hcl : x ∈ Metric.closedBall 0 1 := Metric.ball_subset_closedBall hx
  have hw_eq : ∀ j : Fin k, toWBlocks σ x j = cubeToBall (toBlocks σ x j) :=
    toWBlocks_eq_cubeToBall σ hcl
  have hw_lt : ∀ j : Fin k, l2Sq (toWBlocks σ x j) < 1 := by
    intro j
    rw [← l2Norm_sq, hw_eq j, l2Norm_cubeToBall]
    have h1 : infNorm (toBlocks σ x j) < 1 := (mem_ball_iff_infNorm σ x).mp hx j
    nlinarith [infNorm_nonneg (toBlocks σ x j)]
  have hP_mem : charMapFun σ x ∈ openSchubertCell σ.1 :=
    jumpTuple_schubertProj_eq_of_ball σ.1 hw_lt
  -- By uniqueness of triangular orthonormal basis, `gsVec (rrefCol σ.1 (charMapFun σ x)) = schubertVec σ.1 (toWBlocks σ x)`.
  have hgs_eq : schubertVec σ.1 (toWBlocks σ x) = gsVec (rrefCol σ.1 (charMapFun σ x)) := by
    refine eq_gsVec_of_orthonormal_triangular hP_mem (schubertVec σ.1 (toWBlocks σ x)) ?_ ?_ ?_ ?_
    · intro j
      rw [mem_subspaceP_iff]
      change matOf (schubertProj σ.1 (toWBlocks σ x) _) *ᵥ _ = _
      unfold schubertProj; rw [matOf_grOfMat]
      exact schubertProjMat_mulVec_schubertVec σ.1 (fun l => (hw_lt l).le) j
    · intro j c hc
      exact schubertVec_apply_gt σ.1 (toWBlocks σ x) j hc
    · intro j
      exact ⟨stepRad (toWBlocks σ x j), Real.sqrt_pos.mpr (by linarith [hw_lt j]),
        schubertVec_apply_sigma σ.1 (toWBlocks σ x) j⟩
    · exact vecInner_schubertVec σ.1 (fun l => (hw_lt l).le)
  unfold charMapInv
  rw [← hgs_eq]
  have hrec : ∀ j : Fin k, recoverW σ.1 (schubertVec σ.1 (toWBlocks σ x)) j = toWBlocks σ x j :=
    fun j => (recoverState_schubertVec σ.1 (fun l => (hw_lt l).le) k le_rfl).2 j j.isLt
  have hblocks : (fun j : Fin k => ballToCube (recoverW σ.1 (schubertVec σ.1 (toWBlocks σ x)) j)) =
      toBlocks σ x := by
    funext j
    rw [hrec j, hw_eq j, ballToCube_cubeToBall]
  rw [hblocks, ofBlocks_toBlocks]

/-- Right inverse and target membership on `openSchubertCell σ.1`. -/
lemma charMapInv_mem_ball_and_right_inv {k n d : ℕ} (σ : SchubertCell k n d) {P : Gr k n}
    (hP : P ∈ openSchubertCell σ.1) :
    charMapInv σ P ∈ Metric.ball 0 1 ∧ charMapFun σ (charMapInv σ P) = P := by
  obtain ⟨g_sub, g_flag, g_norm, g_piv, g_orth⟩ := gs_rrefCol_props hP k le_rfl
  let g := gsVec (rrefCol σ.1 P)
  have gpiv : ∀ j : Fin k, ∃ r : ℝ, 0 < r ∧ g j (σ.1 j) = (r : ℂ) := by
    intro j
    refine ⟨1 / l2Norm (gsRaw (rrefCol σ.1 P) j),
      div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one (g_norm j j.isLt)), ?_⟩
    show gsVec (rrefCol σ.1 P) j (σ.1 j) = _
    rw [gsVec_eq_smul_gsRaw, Pi.smul_apply, smul_eq_mul, g_piv j j.isLt, mul_one]
  obtain ⟨hU_eq, hw_lt, hU_unit, hU_vec⟩ :=
    recoverState_right_inv σ.1 g (fun j => g_flag j j.isLt) gpiv
      (fun i j => g_orth i j i.isLt j.isLt) k le_rfl
  let w := recoverW σ.1 g
  have hw_lt' : ∀ j : Fin k, l2Sq (w j) < 1 := fun j => hw_lt j j.isLt
  have hmem_ball : charMapInv σ P ∈ Metric.ball 0 1 := by
    rw [mem_ball_iff_infNorm]
    intro j
    unfold charMapInv
    rw [toBlocks_ofBlocks, infNorm_ballToCube, l2Norm]
    exact Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hw_lt' j)
  refine ⟨hmem_ball, ?_⟩
  have htoW : toWBlocks σ (charMapInv σ P) = w := by
    funext j
    rw [toWBlocks_eq_cubeToBall σ (Metric.ball_subset_closedBall hmem_ball) j]
    unfold charMapInv
    rw [toBlocks_ofBlocks, cubeToBall_ballToCube]
  apply gr_ext
  change schubertProjMat σ.1 (toWBlocks σ (charMapInv σ P)) = matOf P
  rw [htoW]
  -- Both `schubertProjMat σ.1 w` and `matOf P` are orthogonal projections onto `span {g 0, ..., g (k-1)}`.
  have hvec_eq : ∀ j : Fin k, schubertVec σ.1 w j = g j := by
    intro j
    change iterUnitary σ.1 (recoverState σ.1 g k).2 k *ᵥ Pi.single (σ.1 j) 1 = g j
    rw [← hU_eq]
    exact hU_vec j j.isLt
  have hM_mul_g : ∀ j : Fin k, matOf P *ᵥ g j = g j := fun j =>
    (mem_subspaceP_iff P (g j)).mp (g_sub j j.isLt)
  -- Show `schubertProjMat σ.1 w *ᵥ x = matOf P *ᵥ x` for all `x : Fin n → ℂ`
  -- by checking on `subspaceP P` and `(subspaceP P)⊥ = ker (matOf P)`.
  have hmat_mulVec : ∀ x : Fin n → ℂ, schubertProjMat σ.1 w *ᵥ x = matOf P *ᵥ x := by
    -- First show `matOf P *ᵥ y = ∑ j, ⟨g j, y⟩ • g j` for `y ∈ subspaceP P` (via linear independence).
    have hg_li : LinearIndependent ℂ (fun l : Fin k => (⟨g l, g_sub l l.isLt⟩ : subspaceP P)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : ∑ l : Fin k, c l • g l = 0 := by simpa using congrArg Subtype.val hc
      have h1 : vecInner (g i) (∑ l : Fin k, c l • g l) = 0 := by rw [h0]; simp [vecInner]
      have hgo : ∀ l : Fin k, vecInner (g i) (g l) = if i = l then 1 else 0 :=
        fun l => g_orth i l i.isLt l.isLt
      rw [vecInner_sum_right] at h1
      simp_rw [vecInner_smul_right, hgo] at h1
      simpa using h1
    have hg_span : Submodule.span ℂ (Set.range fun l : Fin k => (⟨g l, g_sub l l.isLt⟩ : subspaceP P)) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hg_li, Fintype.card_fin, finrank_subspaceP]
    intro x
    have hPx_mem : matOf P *ᵥ x ∈ subspaceP P := ⟨x, rfl⟩
    have hmem : (⟨matOf P *ᵥ x, hPx_mem⟩ : subspaceP P) ∈
        Submodule.span ℂ (Set.range fun l : Fin k => (⟨g l, g_sub l l.isLt⟩ : subspaceP P)) := by
      rw [hg_span]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hPx_eq : matOf P *ᵥ x = ∑ l : Fin k, c l • g l := by
      simpa using (congrArg Subtype.val hc).symm
    have hc_eq : ∀ j : Fin k, c j = vecInner (g j) x := by
      intro j
      have h1 : vecInner (g j) (matOf P *ᵥ x) = c j := by
        have hgo : ∀ l : Fin k, vecInner (g j) (g l) = if j = l then 1 else 0 :=
          fun l => g_orth j l j.isLt l.isLt
        rw [hPx_eq, vecInner_sum_right]
        simp_rw [vecInner_smul_right, hgo]
        simp
      have h2 : vecInner (g j) (matOf P *ᵥ x) = vecInner (g j) x := by
        unfold vecInner
        have ha : ∀ a b : Fin n → ℂ, ∑ r : Fin n, star (a r) * b r = star a ⬝ᵥ b := fun _ _ => rfl
        rw [ha, ha, Matrix.dotProduct_mulVec]
        have hstar : star (g j) ᵥ* matOf P = star (matOf P *ᵥ g j) := by
          rw [Matrix.star_mulVec, matOf_conjTranspose]
        rw [hstar, hM_mul_g j]
      rw [← h1, h2]
    rw [hPx_eq]
    funext r
    rw [Matrix.mulVec, dotProduct]
    simp_rw [schubertProjMat_apply, hvec_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc_eq, vecInner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c' _ => by ring
  ext r c
  have hcol := congrFun (hmat_mulVec (Pi.single c 1)) r
  simpa [Matrix.mulVec_single] using hcol

/-! ### 4. Characteristic `PartialEquiv` and Finite CW Complex Structure on `Gr k n` -/

/-- Characteristic `PartialEquiv` of the Schubert cell `σ : SchubertCell k n d`. -/
noncomputable def charPartialEquiv {k n d : ℕ} (σ : SchubertCell k n d) :
    PartialEquiv (Fin d → ℝ) (Gr k n) where
  toFun := charMapFun σ
  invFun := charMapInv σ
  source := Metric.ball 0 1
  target := openSchubertCell σ.1
  map_source' := fun x hx => by
    have hcl := Metric.ball_subset_closedBall hx
    have hw_lt : ∀ j : Fin k, l2Sq (toWBlocks σ x j) < 1 := by
      intro j
      rw [← l2Norm_sq, toWBlocks_eq_cubeToBall σ hcl j, l2Norm_cubeToBall]
      have h1 := (mem_ball_iff_infNorm σ x).mp hx j
      nlinarith [infNorm_nonneg (toBlocks σ x j)]
    exact jumpTuple_schubertProj_eq_of_ball σ.1 hw_lt
  map_target' := fun P hP => (charMapInv_mem_ball_and_right_inv σ hP).1
  left_inv' := fun x hx => charMapInv_charMapFun σ hx
  right_inv' := fun P hP => (charMapInv_mem_ball_and_right_inv σ hP).2

/-- Every complex Grassmannian `Gr k n` is a CW complex via its Schubert cell decomposition. -/
@[instance_reducible]
noncomputable def cwComplexGr (k n : ℕ) : Topology.CWComplex (Set.univ : Set (Gr k n)) :=
  Topology.CWComplex.mkFinite Set.univ (SchubertCell k n) (fun _ σ => charPartialEquiv σ)
    (eventually_isEmpty_schubertCell k n)
    (finite_schubertCell k n)
    (fun _ _ => rfl)
    (fun _ σ => (continuous_charMapFun σ).continuousOn)
    (fun _ σ => continuousOn_charMapInv σ)
    (by
      rintro ⟨d₁, σ₁⟩ _ ⟨d₂, σ₂⟩ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro P ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hP_eq⟩
      have h1 : charPartialEquiv σ₁ x₁ ∈ openSchubertCell σ₁.1 :=
        (charPartialEquiv σ₁).map_source hx₁
      have h2 : charPartialEquiv σ₂ x₂ ∈ openSchubertCell σ₂.1 :=
        (charPartialEquiv σ₂).map_source hx₂
      rw [hP_eq] at h2
      have hσ : σ₁.1 = σ₂.1 := h1.symm.trans h2
      have hd : d₁ = d₂ := σ₁.2.symm.trans (congrArg schubertDim hσ |>.trans σ₂.2)
      subst hd
      exact hne (Sigma.ext rfl (heq_of_eq (Subtype.ext hσ))))
    (fun d σ x hx => by
      let τ := jumpTuple (charMapFun σ x)
      have hlt : schubertDim τ < d := schubertDim_jumpTuple_lt_of_sphere σ hx
      let cellτ : SchubertCell k n (schubertDim τ) := ⟨τ, rfl⟩
      have hmem : charMapFun σ x ∈ openSchubertCell cellτ.1 := rfl
      have hinv := charMapInv_mem_ball_and_right_inv cellτ hmem
      refine Set.mem_iUnion.mpr ⟨schubertDim τ, Set.mem_iUnion.mpr ⟨hlt,
        Set.mem_iUnion.mpr ⟨cellτ, ⟨charMapInv cellτ (charMapFun σ x),
          Metric.ball_subset_closedBall hinv.1, hinv.2⟩⟩⟩⟩)
    (by
      refine Set.eq_univ_of_forall fun P => ?_
      let τ := jumpTuple P
      let cellτ : SchubertCell k n (schubertDim τ) := ⟨τ, rfl⟩
      have hmem : P ∈ openSchubertCell cellτ.1 := rfl
      have hinv := charMapInv_mem_ball_and_right_inv cellτ hmem
      exact Set.mem_iUnion.mpr ⟨schubertDim τ, Set.mem_iUnion.mpr ⟨cellτ,
        ⟨charMapInv cellτ P, Metric.ball_subset_closedBall hinv.1, hinv.2⟩⟩⟩)

/-- Every complex Grassmannian `Gr k n` is a finite CW complex. -/
lemma finiteCWComplexGr (k n : ℕ) :
    @Topology.RelCWComplex.Finite (Gr k n) _ Set.univ ∅ (cwComplexGr k n).instRelCWComplex :=
  Topology.CWComplex.finite_mkFinite Set.univ (SchubertCell k n) (fun _ σ => charPartialEquiv σ)
    _ _ _ _ _ _ _ _

end GrassmannianCW

/-- `PUnit` is a CW complex. -/
@[instance_reducible]
noncomputable def cwComplexPUnit : Topology.CWComplex (Set.univ : Set PUnit.{1}) :=
  GrassmannianCW.cwComplexPUnit

/-- `PUnit` is a finite CW complex. -/
lemma finiteCWComplexPUnit :
    @Topology.RelCWComplex.Finite PUnit.{1} _ Set.univ ∅ cwComplexPUnit.instRelCWComplex :=
  GrassmannianCW.finiteCWComplexPUnit

/-- Every complex Grassmannian `Gr k n` is a CW complex. -/
@[instance_reducible]
noncomputable def cwComplexGr (k n : ℕ) : Topology.CWComplex (Set.univ : Set (Gr k n)) :=
  GrassmannianCW.cwComplexGr k n

/-- Every complex Grassmannian `Gr k n` is a finite CW complex. -/
lemma finiteCWComplexGr (k n : ℕ) :
    @Topology.RelCWComplex.Finite (Gr k n) _ Set.univ ∅ (cwComplexGr k n).instRelCWComplex :=
  GrassmannianCW.finiteCWComplexGr k n

end BlackadarHandelman
