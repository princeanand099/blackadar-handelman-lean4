import BlackadarHandelman.Grassmannian.Part02d_ChernTheorems
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Chern–Weil Theory on Finite-Dimensional Real Normed Spaces: Main Entry Point & Grassmannian Corollaries

This module re-exports the complete ground-up differential forms and Chern–Weil theory from:
- `Part02a_DiffForms`: scalar differential forms, wedge product, pullback, exterior derivative,
  smoothness, `d² = 0`, graded Leibniz rule, naturality under pullback.
- `Part02b_MatFormsHomotopy`: matrix-valued forms, fiber integration, Cartan homotopy formula,
  `EvenFormAlg`, and Newton's identities for matrix determinants.
- `Part02c_Curvature`: projection curvature `projCurv`, `scaledCurv`, Bianchi/projection identities,
  and closedness of `Tr(F_P^j)`.
- `Part02d_ChernTheorems`: `chernForm P r` and the five fundamental Chern–Weil theorems
  (naturality, closedness, vanishing above rank, block-diagonal multiplicativity, homotopy/transgression).

It then establishes the three Grassmannian corollaries with explicit, canonical, pullback-natural
transgression forms:
1. **Complementary projections** (`chernForm_complementary_exact`)
2. **Isometry equivalence** (`chernForm_isometry_exact`)
3. **Master Obstruction Form Identity** (`chern_obstruction_exact`)
-/

open scoped Matrix.Norms.Elementwise Matrix BigOperators Topology
open Filter Set ContinuousLinearMap

namespace BlackadarHandelman.ChernWeil

section GrassmannianCorollaries

variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-! ### Helper lemmas for constant/reindexed projections and `EvenFormAlg` -/

lemma chernForm_const {Ω : Set E} {N : ℕ}
    (_hΩ : IsOpen Ω) (C : Matrix (Fin N) (Fin N) ℂ) {r : ℕ} (hr : 1 ≤ r) :
    ∀ x ∈ Ω, chernForm (fun _ : E => C) r x = 0 := by
  intro x hx
  have hd : ∀ i j, matFormEntry (matExtDeriv (fun _ : E => C)) i j x = 0 := by
    intro i j; ext v
    have h0 : matFormEntry (matZeroForm (fun _ : E => C)) i j =
        fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (C i j) := by
      ext y w; simp [matFormEntry_matZeroForm]
    change extDeriv (matFormEntry (matZeroForm (fun _ : E => C)) i j) x v = 0
    rw [h0]; simp [extDeriv, _root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hcurv : curvMatAlg (fun _ : E => C) x = 0 := by
    ext i j k v
    by_cases hk : k = 1
    · subst hk
      simp only [curvMatAlg, Matrix.of_apply, EvenFormAlg.ofTwoForm, ↓reduceDIte, castAlt_rfl,
        Matrix.zero_apply, EvenFormAlg.zero_coeff, matFormEntry_scaledCurv, projCurv,
        matFormEntry_matMulLeft, matFormEntry_matWedge, wedge, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.sum_apply, smul_eq_mul]
      simp [hd]
    · simp [curvMatAlg, EvenFormAlg.ofTwoForm, hk]
  have htot : totalChernAlg (fun _ : E => C) x = 1 := by
    rw [totalChernAlg, hcurv, add_zero, Matrix.det_one]
  have hr0 : r ≠ 0 := by omega
  rw [chernForm, htot, EvenFormAlg.one_coeff]
  simp [hr0]

lemma chernForm_congr_nhds {Ω : Set E} {N : ℕ}
    {P Q : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (heq : ∀ x ∈ Ω, P x = Q x) (r : ℕ) :
    ∀ x ∈ Ω, chernForm P r x = chernForm Q r x := by
  intro x hx
  have hcurv : curvMatAlg P x = curvMatAlg Q x := by
    have hd : ∀ i j, matFormEntry (matExtDeriv P) i j x = matFormEntry (matExtDeriv Q) i j x := by
      intro i j
      change _root_.extDeriv (matFormEntry (matZeroForm P) i j) x =
        _root_.extDeriv (matFormEntry (matZeroForm Q) i j) x
      refine Filter.EventuallyEq.extDeriv_eq ?_
      filter_upwards [hΩ.mem_nhds hx] with y hy
      ext v; simp [matFormEntry_matZeroForm, heq y hy]
    ext i j k v
    by_cases hk : k = 1
    · subst hk
      simp only [curvMatAlg, Matrix.of_apply, EvenFormAlg.ofTwoForm, ↓reduceDIte, castAlt_rfl,
        matFormEntry_scaledCurv, projCurv, matFormEntry_matMulLeft, matFormEntry_matWedge, wedge,
        ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul,
        heq x hx, hd]
    · simp [curvMatAlg, EvenFormAlg.ofTwoForm, hk]
  rw [chernForm, chernForm, totalChernAlg, totalChernAlg, hcurv]

lemma totalChernAlg_reindex {N M : ℕ} (e : Fin N ≃ Fin M)
    (P : E → Matrix (Fin N) (Fin N) ℂ) (x : E) :
    totalChernAlg (fun y => (P y).reindex e e) x = totalChernAlg P x := by
  have hcurv : curvMatAlg (fun y => (P y).reindex e e) x = (curvMatAlg P x).reindex e e := by
    have hd : ∀ i j, matFormEntry (matExtDeriv (fun y => (P y).submatrix e.symm e.symm)) i j =
        matFormEntry (matExtDeriv P) (e.symm i) (e.symm j) := by
      intro i j
      have h0 : matFormEntry (matZeroForm (fun y => (P y).submatrix e.symm e.symm)) i j =
          matFormEntry (matZeroForm P) (e.symm i) (e.symm j) := by
        ext y v; simp [matFormEntry_matZeroForm, Matrix.submatrix_apply]
      change extDeriv (matFormEntry (matZeroForm (fun y => (P y).submatrix e.symm e.symm)) i j) = _
      rw [h0]; rfl
    ext i j k v
    by_cases hk : k = 1
    · subst hk
      simp only [curvMatAlg, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        EvenFormAlg.ofTwoForm, ↓reduceDIte, castAlt_rfl, matFormEntry_scaledCurv, projCurv,
        matFormEntry_matMulLeft, matFormEntry_matWedge, wedge, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.sum_apply, smul_eq_mul]
      congr 1
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl; intro l _
      simp only [Equiv.symm_apply_apply]
      congr 1
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl; intro m _
      rw [hd, hd]; simp
    · simp [curvMatAlg, Matrix.reindex_apply, Matrix.submatrix_apply, EvenFormAlg.ofTwoForm, hk]
  rw [totalChernAlg, totalChernAlg, hcurv]
  have h1 : (1 : Matrix (Fin M) (Fin M) (EvenFormAlg E)) =
      (1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)).reindex e e := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    · have hij' : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, hij, hij']
  rw [h1]
  have hadd : (1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)).reindex e e + (curvMatAlg P x).reindex e e =
      (1 + curvMatAlg P x).reindex e e := by
    apply Matrix.ext; intro i j; rfl
  rw [hadd, Matrix.det_reindex_self]

lemma totalChernAlg_blockDiag {N₁ N₂ : ℕ}
    (P : E → Matrix (Fin N₁) (Fin N₁) ℂ) (Q : E → Matrix (Fin N₂) (Fin N₂) ℂ) (x : E) :
    totalChernAlg (blockDiagMat P Q) x = totalChernAlg P x * totalChernAlg Q x := by
  ext r v
  rw [EvenFormAlg.mul_coeff]
  exact congrArg (· v) (chernForm_blockDiag P Q r x)

lemma contDiffOn_fromBlocks_reindex {Ω : Set E} {N₁ N₂ : ℕ}
    {A : E → Matrix (Fin N₁) (Fin N₁) ℂ} {B : E → Matrix (Fin N₁) (Fin N₂) ℂ}
    {C : E → Matrix (Fin N₂) (Fin N₁) ℂ} {D : E → Matrix (Fin N₂) (Fin N₂) ℂ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A Ω) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B Ω)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) C Ω) (hD : ContDiffOn ℝ (⊤ : ℕ∞) D Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (Matrix.fromBlocks (A x) (B x) (C x) (D x)).reindex finSumFinEquiv finSumFinEquiv) Ω := by
  let L : ((Matrix (Fin N₁) (Fin N₁) ℂ × Matrix (Fin N₁) (Fin N₂) ℂ) ×
           (Matrix (Fin N₂) (Fin N₁) ℂ × Matrix (Fin N₂) (Fin N₂) ℂ)) →L[ℝ]
      Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun q => (Matrix.fromBlocks q.1.1 q.1.2 q.2.1 q.2.2).reindex finSumFinEquiv finSumFinEquiv
        map_add' := fun q₁ q₂ => by
          ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
          cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
        map_smul' := fun c q => by
          ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
          cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp }
      1 (fun q => by
        rw [one_mul]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2 (fun i =>
          (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2 (fun j => ?_))
        change ‖(Matrix.fromBlocks q.1.1 q.1.2 q.2.1 q.2.2) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)‖ ≤ ‖q‖
        rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂
        · simp only [Matrix.fromBlocks_apply₁₁]
          exact (((norm_le_pi_norm (q.1.1 i₁) j₁).trans (norm_le_pi_norm q.1.1 i₁)).trans
            (le_max_left _ _)).trans (le_max_left _ _)
        · simp only [Matrix.fromBlocks_apply₁₂]
          exact (((norm_le_pi_norm (q.1.2 i₁) j₂).trans (norm_le_pi_norm q.1.2 i₁)).trans
            (le_max_right _ _)).trans (le_max_left _ _)
        · simp only [Matrix.fromBlocks_apply₂₁]
          exact (((norm_le_pi_norm (q.2.1 i₂) j₁).trans (norm_le_pi_norm q.2.1 i₂)).trans
            (le_max_left _ _)).trans (le_max_right _ _)
        · simp only [Matrix.fromBlocks_apply₂₂]
          exact (((norm_le_pi_norm (q.2.2 i₂) j₂).trans (norm_le_pi_norm q.2.2 i₂)).trans
            (le_max_right _ _)).trans (le_max_right _ _))
  exact L.contDiff.comp_contDiffOn ((hA.prodMk hB).prodMk (hC.prodMk hD))

lemma contDiffOn_conjTranspose {Ω : Set E} {N M : ℕ}
    {A : E → Matrix (Fin N) (Fin M) ℂ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (A x)ᴴ) Ω := by
  let L : Matrix (Fin N) (Fin M) ℂ →L[ℝ] Matrix (Fin M) (Fin N) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun B => Bᴴ
        map_add' := fun B₁ B₂ => Matrix.conjTranspose_add B₁ B₂
        map_smul' := fun r B => by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
      1 (fun B => by
        rw [one_mul]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 (fun i =>
          (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 (fun j => ?_))
        change ‖star (B j i)‖ ≤ ‖B‖
        rw [Complex.star_def, Complex.norm_conj]
        exact (norm_le_pi_norm (B j) i).trans (norm_le_pi_norm B j))
  exact L.contDiff.comp_contDiffOn hA

lemma contDiffOn_matrix_mul {Ω : Set E} {N M K : ℕ}
    {A : E → Matrix (Fin N) (Fin M) ℂ} {B : E → Matrix (Fin M) (Fin K) ℂ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A Ω) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x * B x) Ω := by
  have hbilin : IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin M) (Fin K) ℂ => p.1 * p.2) :=
    { add_left := fun A₁ A₂ B => Matrix.add_mul A₁ A₂ B
      smul_left := fun r A B => by ext i j; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc]
      add_right := fun A B₁ B₂ => Matrix.mul_add A B₁ B₂
      smul_right := fun r A B => by
        ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      bound := ⟨(M : ℝ) + 1, by positivity, fun A B => by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i =>
          (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun j => ?_))
        change ‖∑ k : Fin M, A i k * B k j‖ ≤ ((M : ℝ) + 1) * ‖A‖ * ‖B‖
        calc ‖∑ k : Fin M, A i k * B k j‖
            ≤ ∑ k : Fin M, ‖A i k * B k j‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin M, (‖A‖ * ‖B‖) := Finset.sum_le_sum (fun k _ => by
              rw [norm_mul]
              exact mul_le_mul ((norm_le_pi_norm (A i) k).trans (norm_le_pi_norm A i))
                ((norm_le_pi_norm (B k) j).trans (norm_le_pi_norm B k)) (norm_nonneg _) (norm_nonneg _))
          _ = (M : ℝ) * (‖A‖ * ‖B‖) := by simp
          _ ≤ ((M : ℝ) + 1) * ‖A‖ * ‖B‖ := by nlinarith [norm_nonneg A, norm_nonneg B]⟩ }
  exact hbilin.contDiff.comp_contDiffOn (hA.prodMk hB)

lemma contDiffOn_complex_smul_matrix {Ω : Set E} {N M : ℕ}
    {f : E → ℂ} {A : E → Matrix (Fin N) (Fin M) ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) (hA : ContDiffOn ℝ (⊤ : ℕ∞) A Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f x • A x) Ω := by
  have hbilin : IsBoundedBilinearMap ℝ (fun p : ℂ × Matrix (Fin N) (Fin M) ℂ => p.1 • p.2) :=
    { add_left := fun c₁ c₂ B => add_smul c₁ c₂ B
      smul_left := fun r c B => by ext i j; simp [Complex.real_smul, mul_assoc]
      add_right := fun c B₁ B₂ => smul_add c B₁ B₂
      smul_right := fun r c B => by ext i j; simp [Complex.real_smul]; ring
      bound := ⟨1, zero_lt_one, fun c B => by
        rw [one_mul]
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i =>
          (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun j => ?_))
        change ‖c * B i j‖ ≤ ‖c‖ * ‖B‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (B i) j).trans (norm_le_pi_norm B i)) (norm_nonneg c)⟩ }
  exact hbilin.contDiff.comp_contDiffOn (hf.prodMk hA)

lemma conjTranspose_mul_self_eq_zero {N M : ℕ} {A : Matrix (Fin N) (Fin M) ℂ}
    (h : Aᴴ * A = 0) : A = 0 := by
  ext i j
  have hjj := congrArg (fun B : Matrix (Fin M) (Fin M) ℂ => (B j j).re) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, Complex.zero_re,
    Complex.re_sum, Complex.star_def, Complex.conj_mul'] at hjj
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin N)), (0 : ℝ) ≤ (‖A k j‖ ^ 2 : ℝ) :=
    fun k _ => sq_nonneg _
  have hre : ∑ k : Fin N, (((‖A k j‖ : ℂ) ^ 2).re) = ∑ k : Fin N, (‖A k j‖ ^ 2 : ℝ) := by
    apply Finset.sum_congr rfl; intro k _
    norm_cast
  rw [hre] at hjj
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hjj i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)

/-! ### Corollary 1: Complementary Projections -/

/-- Canonical rotation homotopy connecting `blockDiagMat P Q` (at `t = 0`) to
`blockDiagMat (P + Q) 0` (at `t = 1`). -/
noncomputable def complementaryHomotopy {N : ℕ}
    (P Q : E → Matrix (Fin N) (Fin N) ℂ) :
    ℝ × E → Matrix (Fin (N + N)) (Fin (N + N)) ℂ :=
  fun tx =>
    let c : ℂ := ((Real.cos (Real.pi * tx.1 / 2) : ℝ) : ℂ)
    let s : ℂ := ((Real.sin (Real.pi * tx.1 / 2) : ℝ) : ℂ)
    (Matrix.fromBlocks
      (P tx.2 + (s * s) • Q tx.2) ((c * s) • Q tx.2)
      ((c * s) • Q tx.2)          ((c * c) • Q tx.2)).reindex finSumFinEquiv finSumFinEquiv

lemma complementaryHomotopy_isSmoothOn {Ω : Set E} {N : ℕ}
    {P Q : E → Matrix (Fin N) (Fin N) ℂ}
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (complementaryHomotopy P Q) (Set.univ ×ˢ Ω) := by
  have hP' : ContDiffOn ℝ (⊤ : ℕ∞) (fun tx : ℝ × E => P tx.2) (Set.univ ×ˢ Ω) :=
    hP.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  have hQ' : ContDiffOn ℝ (⊤ : ℕ∞) (fun tx : ℝ × E => Q tx.2) (Set.univ ×ˢ Ω) :=
    hQ.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × E => Real.pi * tx.1 / 2) :=
    (contDiff_const.mul contDiff_fst).div_const 2
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun tx : ℝ × E => ((Real.cos (Real.pi * tx.1 / 2) : ℝ) : ℂ)) (Set.univ ×ˢ Ω) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp harg)).contDiffOn
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun tx : ℝ × E => ((Real.sin (Real.pi * tx.1 / 2) : ℝ) : ℂ)) (Set.univ ×ˢ Ω) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp harg)).contDiffOn
  exact contDiffOn_fromBlocks_reindex
    (hP'.add (contDiffOn_complex_smul_matrix (hs.mul hs) hQ'))
    (contDiffOn_complex_smul_matrix (hc.mul hs) hQ')
    (contDiffOn_complex_smul_matrix (hc.mul hs) hQ')
    (contDiffOn_complex_smul_matrix (hc.mul hc) hQ')

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma complementaryHomotopy_proj {Ω : Set E} {N : ℕ}
    {P Q : E → Matrix (Fin N) (Fin N) ℂ}
    (hP : ∀ x ∈ Ω, P x * P x = P x) (hQ : ∀ x ∈ Ω, Q x * Q x = Q x)
    (hPQ : ∀ x ∈ Ω, P x + Q x = 1) :
    ∀ tx ∈ (Set.univ ×ˢ Ω : Set (ℝ × E)),
      complementaryHomotopy P Q tx * complementaryHomotopy P Q tx = complementaryHomotopy P Q tx := by
  intro tx htx
  have hx : tx.2 ∈ Ω := htx.2
  have hP2 := hP tx.2 hx
  have hQ2 := hQ tx.2 hx
  have hsum := hPQ tx.2 hx
  have hPQ0 : P tx.2 * Q tx.2 = 0 := by
    have h1 : P tx.2 * (P tx.2 + Q tx.2) = P tx.2 := by rw [hsum, Matrix.mul_one]
    rw [Matrix.mul_add, hP2] at h1
    exact add_left_cancel (h1.trans (add_zero (P tx.2)).symm)
  have hQP0 : Q tx.2 * P tx.2 = 0 := by
    have h1 : (P tx.2 + Q tx.2) * P tx.2 = P tx.2 := by rw [hsum, Matrix.one_mul]
    rw [Matrix.add_mul, hP2] at h1
    exact add_left_cancel (h1.trans (add_zero (P tx.2)).symm)
  let c : ℂ := ((Real.cos (Real.pi * tx.1 / 2) : ℝ) : ℂ)
  let s : ℂ := ((Real.sin (Real.pi * tx.1 / 2) : ℝ) : ℂ)
  have hcs : c * c + s * s = 1 := by
    dsimp only [c, s]; norm_cast
    have := Real.cos_sq_add_sin_sq (Real.pi * tx.1 / 2)
    linarith [sq (Real.cos (Real.pi * tx.1 / 2)), sq (Real.sin (Real.pi * tx.1 / 2))]
  change (Matrix.fromBlocks (P tx.2 + (s * s) • Q tx.2) ((c * s) • Q tx.2)
      ((c * s) • Q tx.2) ((c * c) • Q tx.2)).reindex finSumFinEquiv finSumFinEquiv *
      (Matrix.fromBlocks (P tx.2 + (s * s) • Q tx.2) ((c * s) • Q tx.2)
      ((c * s) • Q tx.2) ((c * c) • Q tx.2)).reindex finSumFinEquiv finSumFinEquiv =
      (Matrix.fromBlocks (P tx.2 + (s * s) • Q tx.2) ((c * s) • Q tx.2)
      ((c * s) • Q tx.2) ((c * c) • Q tx.2)).reindex finSumFinEquiv finSumFinEquiv
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  congr 1
  congr 1
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hP2, hQ2, hPQ0, hQP0, smul_zero, add_zero, zero_add, smul_smul, add_assoc]
    rw [← add_smul]
    have h1 : s * s * (s * s) + c * s * (c * s) = s * s := by
      calc s * s * (s * s) + c * s * (c * s) = (s * s) * (c * c + s * s) := by ring
        _ = s * s := by rw [hcs, mul_one]
    rw [h1]
  · simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, hPQ0, hQ2, zero_add,
      smul_smul, ← add_smul]
    have h1 : c * s * (s * s) + c * c * (c * s) = c * s := by
      calc c * s * (s * s) + c * c * (c * s) = (c * s) * (c * c + s * s) := by ring
        _ = c * s := by rw [hcs, mul_one]
    rw [h1]
  · simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hQP0, hQ2, smul_zero, zero_add,
      smul_smul, ← add_smul]
    have h1 : s * s * (c * s) + c * s * (c * c) = c * s := by
      calc s * s * (c * s) + c * s * (c * c) = (c * s) * (c * c + s * s) := by ring
        _ = c * s := by rw [hcs, mul_one]
    rw [h1]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, hQ2, smul_smul, ← add_smul]
    have h1 : c * s * (c * s) + c * c * (c * c) = c * c := by
      calc c * s * (c * s) + c * c * (c * c) = (c * c) * (c * c + s * s) := by ring
        _ = c * c := by rw [hcs, mul_one]
    rw [h1]

/-- Canonical pullback-natural transgression `(2r - 1)`-form for complementary projections `P + Q = 1`. -/
noncomputable def complementaryTransgression {N : ℕ}
    (P Q : E → Matrix (Fin N) (Fin N) ℂ) (r : ℕ) (hr : 1 ≤ r) : Form E (2 * r - 1) :=
  fun x => -(chernTransgression (complementaryHomotopy P Q) r hr x)

theorem complementaryTransgression_isSmoothOn [FiniteDimensional ℝ E] {Ω : Set E} {N : ℕ}
    {P Q : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q Ω)
    (r : ℕ) (hr : 1 ≤ r) :
    IsSmoothFormOn Ω (complementaryTransgression P Q r hr) :=
  (chernTransgression_isSmoothOn isOpen_univ (fun _ _ => trivial) hΩ
    (complementaryHomotopy_isSmoothOn hP hQ) r hr).neg

theorem complementaryTransgression_pullback {Ω' : Set E'} {Ω : Set E} {N : ℕ}
    {f : E' → E} {P Q : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω') (hmaps : MapsTo f Ω' Ω)
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q Ω)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ x ∈ Ω', pullbackForm f (complementaryTransgression P Q r hr) x =
      complementaryTransgression (P ∘ f) (Q ∘ f) r hr x := by
  intro x hx
  have h := chernTransgression_pullback isOpen_univ (fun _ _ => trivial) hΩ' hΩ
    hf hmaps (complementaryHomotopy_isSmoothOn hP hQ) r hr x hx
  have hcomp : complementaryHomotopy P Q ∘ Prod.map id f = complementaryHomotopy (P ∘ f) (Q ∘ f) := rfl
  rw [hcomp] at h
  ext v
  have hv := congrArg (· v) h
  simpa [complementaryTransgression, pullbackForm] using congrArg Neg.neg hv

/-- **Corollary 1 (Complementary Projections)**: If `P, Q` are smooth projections on `Ω` with
`P + Q = 1`, then for every `r ≥ 1`, `∑_{a+b=r} c_a(P) ∧ c_b(Q) = extDeriv (complementaryTransgression P Q r)`
on `Ω`. -/
theorem chernForm_complementary_exact [FiniteDimensional ℝ E] {Ω : Set E} {N : ℕ}
    {P Q : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q Ω)
    (hP_proj : ∀ x ∈ Ω, P x * P x = P x) (hQ_proj : ∀ x ∈ Ω, Q x * Q x = Q x)
    (hPQ : ∀ x ∈ Ω, P x + Q x = 1) {r : ℕ} (hr : 1 ≤ r) :
    ∀ x ∈ Ω,
      (∑ i : Fin (r + 1),
        castAlt (by have := i.isLt; omega : 2 * i.val + 2 * (r - i.val) = 2 * r)
          (wedge (chernForm P i.val) (chernForm Q (r - i.val)) x)) =
      castAlt (by omega : (2 * r - 1) + 1 = 2 * r)
        (extDeriv (complementaryTransgression P Q r hr) x) := by
  intro x hx
  have hex := chernForm_homotopy_exact isOpen_univ (fun _ _ => trivial) hΩ
    (complementaryHomotopy_isSmoothOn hP hQ) (complementaryHomotopy_proj hP_proj hQ_proj hPQ) r hr x hx
  have hH0 : (fun y => complementaryHomotopy P Q (0, y)) = blockDiagMat P Q := by
    funext y; simp [complementaryHomotopy, blockDiagMat]
  have hH1 : ∀ y ∈ Ω, complementaryHomotopy P Q (1, y) =
      (Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) 0 0 0).reindex finSumFinEquiv finSumFinEquiv := by
    intro y hy
    simp [complementaryHomotopy, Real.cos_pi_div_two, Real.sin_pi_div_two, hPQ y hy]
  have hc1 : chernForm (fun y => complementaryHomotopy P Q (1, y)) r x = 0 := by
    rw [chernForm_congr_nhds hΩ hH1 r x hx]
    exact chernForm_const hΩ _ hr x hx
  rw [hc1, zero_sub, hH0, chernForm_blockDiag] at hex
  have hd_neg : extDeriv (complementaryTransgression P Q r hr) x =
      -(extDeriv (chernTransgression (complementaryHomotopy P Q) r hr) x) := by
    change _root_.extDeriv (-chernTransgression (complementaryHomotopy P Q) r hr) x = _
    have := _root_.extDeriv_smul (-1 : ℝ) (chernTransgression (complementaryHomotopy P Q) r hr) (x := x)
    simpa [extDeriv] using this
  rw [hd_neg, castAlt_neg]
  exact neg_eq_iff_eq_neg.mp hex

/-! ### Corollary 2: Isometry Equivalence -/

/-- Canonical homotopy connecting `blockDiagMat (Uᴴ U) 0` (at `t = 0`) to
`blockDiagMat 0 (U Uᴴ)` (at `t = 1`). -/
noncomputable def isometryHomotopy {N₁ N₂ : ℕ}
    (U : E → Matrix (Fin N₂) (Fin N₁) ℂ) :
    ℝ × E → Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ :=
  fun tx =>
    let c : ℂ := ((Real.cos (Real.pi * tx.1 / 2) : ℝ) : ℂ)
    let s : ℂ := ((Real.sin (Real.pi * tx.1 / 2) : ℝ) : ℂ)
    (Matrix.fromBlocks
      ((c * c) • ((U tx.2)ᴴ * U tx.2)) ((c * s) • (U tx.2)ᴴ)
      ((c * s) • U tx.2)               ((s * s) • (U tx.2 * (U tx.2)ᴴ))).reindex finSumFinEquiv finSumFinEquiv

lemma isometryHomotopy_isSmoothOn {Ω : Set E} {N₁ N₂ : ℕ}
    {U : E → Matrix (Fin N₂) (Fin N₁) ℂ}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) U Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (isometryHomotopy U) (Set.univ ×ˢ Ω) := by
  have hU' : ContDiffOn ℝ (⊤ : ℕ∞) (fun tx : ℝ × E => U tx.2) (Set.univ ×ˢ Ω) :=
    hU.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  have hUh' : ContDiffOn ℝ (⊤ : ℕ∞) (fun tx : ℝ × E => (U tx.2)ᴴ) (Set.univ ×ˢ Ω) :=
    contDiffOn_conjTranspose hU'
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × E => Real.pi * tx.1 / 2) :=
    (contDiff_const.mul contDiff_fst).div_const 2
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun tx : ℝ × E => ((Real.cos (Real.pi * tx.1 / 2) : ℝ) : ℂ)) (Set.univ ×ˢ Ω) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp harg)).contDiffOn
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun tx : ℝ × E => ((Real.sin (Real.pi * tx.1 / 2) : ℝ) : ℂ)) (Set.univ ×ˢ Ω) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp harg)).contDiffOn
  exact contDiffOn_fromBlocks_reindex
    (contDiffOn_complex_smul_matrix (hc.mul hc) (contDiffOn_matrix_mul hUh' hU'))
    (contDiffOn_complex_smul_matrix (hc.mul hs) hUh')
    (contDiffOn_complex_smul_matrix (hc.mul hs) hU')
    (contDiffOn_complex_smul_matrix (hs.mul hs) (contDiffOn_matrix_mul hU' hUh'))

lemma isometry_mul_proj_eq {N₁ N₂ : ℕ} {A : Matrix (Fin N₂) (Fin N₁) ℂ}
    (hP : (Aᴴ * A) * (Aᴴ * A) = Aᴴ * A) :
    A * (Aᴴ * A) = A ∧ (Aᴴ * A) * Aᴴ = Aᴴ ∧ (A * Aᴴ) * (A * Aᴴ) = A * Aᴴ := by
  let P := Aᴴ * A
  have hPh : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hzero : (A * (1 - P))ᴴ * (A * (1 - P)) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
    calc (1 - P) * Aᴴ * (A * (1 - P))
        = (1 - P) * (Aᴴ * A) * (1 - P) := by simp only [Matrix.mul_assoc]
      _ = (1 - P) * P * (1 - P) := rfl
      _ = (P - P * P) * (1 - P) := by simp [Matrix.sub_mul]
      _ = 0 := by rw [hP, sub_self, Matrix.zero_mul]
  have hA1P : A * (1 - P) = 0 := conjTranspose_mul_self_eq_zero hzero
  have hAP : A * P = A := by
    rw [Matrix.mul_sub, Matrix.mul_one] at hA1P
    exact (sub_eq_zero.mp hA1P).symm
  have hPAh : P * Aᴴ = Aᴴ := by
    have := congrArg Matrix.conjTranspose hAP
    simpa [Matrix.conjTranspose_mul, hPh] using this
  have hQ2 : (A * Aᴴ) * (A * Aᴴ) = A * Aᴴ := by
    calc (A * Aᴴ) * (A * Aᴴ) = (A * (Aᴴ * A)) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [hAP]
  exact ⟨hAP, hPAh, hQ2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma isometryHomotopy_proj {Ω : Set E} {N₁ N₂ : ℕ}
    {U : E → Matrix (Fin N₂) (Fin N₁) ℂ}
    (hP : ∀ x ∈ Ω, ((U x)ᴴ * U x) * ((U x)ᴴ * U x) = (U x)ᴴ * U x) :
    ∀ tx ∈ (Set.univ ×ˢ Ω : Set (ℝ × E)),
      isometryHomotopy U tx * isometryHomotopy U tx = isometryHomotopy U tx := by
  intro tx htx
  have hP2 := hP tx.2 htx.2
  obtain ⟨hUP, hPUh, hQ2⟩ := isometry_mul_proj_eq hP2
  let c : ℂ := ((Real.cos (Real.pi * tx.1 / 2) : ℝ) : ℂ)
  let s : ℂ := ((Real.sin (Real.pi * tx.1 / 2) : ℝ) : ℂ)
  have hcs : c * c + s * s = 1 := by
    dsimp only [c, s]; norm_cast
    have := Real.cos_sq_add_sin_sq (Real.pi * tx.1 / 2)
    linarith [sq (Real.cos (Real.pi * tx.1 / 2)), sq (Real.sin (Real.pi * tx.1 / 2))]
  change (Matrix.fromBlocks ((c * c) • ((U tx.2)ᴴ * U tx.2)) ((c * s) • (U tx.2)ᴴ)
      ((c * s) • U tx.2) ((s * s) • (U tx.2 * (U tx.2)ᴴ))).reindex finSumFinEquiv finSumFinEquiv *
      (Matrix.fromBlocks ((c * c) • ((U tx.2)ᴴ * U tx.2)) ((c * s) • (U tx.2)ᴴ)
      ((c * s) • U tx.2) ((s * s) • (U tx.2 * (U tx.2)ᴴ))).reindex finSumFinEquiv finSumFinEquiv =
      (Matrix.fromBlocks ((c * c) • ((U tx.2)ᴴ * U tx.2)) ((c * s) • (U tx.2)ᴴ)
      ((c * s) • U tx.2) ((s * s) • (U tx.2 * (U tx.2)ᴴ))).reindex finSumFinEquiv finSumFinEquiv
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  congr 1; congr 1
  · simp only [Matrix.smul_mul, Matrix.mul_smul, hP2, smul_smul, ← add_smul]
    have h1 : c * c * (c * c) + c * s * (c * s) = c * c := by
      calc c * c * (c * c) + c * s * (c * s) = (c * c) * (c * c + s * s) := by ring
        _ = c * c := by rw [hcs, mul_one]
    rw [h1]
  · have hUhQ : (U tx.2)ᴴ * (U tx.2 * (U tx.2)ᴴ) = (U tx.2)ᴴ := by
      rw [← Matrix.mul_assoc, hPUh]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hPUh, hUhQ, smul_smul, ← add_smul]
    have h1 : c * s * (c * c) + s * s * (c * s) = c * s := by
      calc c * s * (c * c) + s * s * (c * s) = (c * s) * (c * c + s * s) := by ring
        _ = c * s := by rw [hcs, mul_one]
    rw [h1]
  · have hQU : (U tx.2 * (U tx.2)ᴴ) * U tx.2 = U tx.2 := by
      rw [Matrix.mul_assoc, hUP]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hUP, hQU, smul_smul, ← add_smul]
    have h1 : c * c * (c * s) + c * s * (s * s) = c * s := by
      calc c * c * (c * s) + c * s * (s * s) = (c * s) * (c * c + s * s) := by ring
        _ = c * s := by rw [hcs, mul_one]
    rw [h1]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, hQ2, smul_smul, ← add_smul]
    have h1 : c * s * (c * s) + s * s * (s * s) = s * s := by
      calc c * s * (c * s) + s * s * (s * s) = (s * s) * (c * c + s * s) := by ring
        _ = s * s := by rw [hcs, mul_one]
    rw [h1]

/-- Canonical pullback-natural transgression `(2r - 1)`-form for isometry equivalence `Uᴴ U ~ U Uᴴ`. -/
noncomputable def isometryTransgression {N₁ N₂ : ℕ}
    (U : E → Matrix (Fin N₂) (Fin N₁) ℂ) (r : ℕ) (hr : 1 ≤ r) : Form E (2 * r - 1) :=
  chernTransgression (isometryHomotopy U) r hr

theorem isometryTransgression_isSmoothOn [FiniteDimensional ℝ E] {Ω : Set E} {N₁ N₂ : ℕ}
    {U : E → Matrix (Fin N₂) (Fin N₁) ℂ}
    (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ (⊤ : ℕ∞) U Ω) (r : ℕ) (hr : 1 ≤ r) :
    IsSmoothFormOn Ω (isometryTransgression U r hr) :=
  chernTransgression_isSmoothOn isOpen_univ (fun _ _ => trivial) hΩ
    (isometryHomotopy_isSmoothOn hU) r hr

theorem isometryTransgression_pullback {Ω' : Set E'} {Ω : Set E} {N₁ N₂ : ℕ}
    {f : E' → E} {U : E → Matrix (Fin N₂) (Fin N₁) ℂ}
    (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω') (hmaps : MapsTo f Ω' Ω)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) U Ω) (r : ℕ) (hr : 1 ≤ r) :
    ∀ x ∈ Ω', pullbackForm f (isometryTransgression U r hr) x =
      isometryTransgression (U ∘ f) r hr x := by
  intro x hx
  have h := chernTransgression_pullback isOpen_univ (fun _ _ => trivial) hΩ' hΩ
    hf hmaps (isometryHomotopy_isSmoothOn hU) r hr x hx
  exact h

/-- **Corollary 2 (Isometry Equivalence)**: If `U : E → M_{N₂, N₁}(ℂ)` is smooth on `Ω` and
`P = Uᴴ U` is a projection on `Ω`, then for every `r ≥ 1`,
`c_r(U Uᴴ) - c_r(Uᴴ U) = extDeriv (isometryTransgression U r hr)` on `Ω`. -/
theorem chernForm_isometry_exact [FiniteDimensional ℝ E] {Ω : Set E} {N₁ N₂ : ℕ}
    {U : E → Matrix (Fin N₂) (Fin N₁) ℂ}
    (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ (⊤ : ℕ∞) U Ω)
    (hP_proj : ∀ x ∈ Ω, ((U x)ᴴ * U x) * ((U x)ᴴ * U x) = (U x)ᴴ * U x)
    {r : ℕ} (hr : 1 ≤ r) :
    ∀ x ∈ Ω,
      chernForm (fun y => U y * (U y)ᴴ) r x - chernForm (fun y => (U y)ᴴ * U y) r x =
      castAlt (by omega : (2 * r - 1) + 1 = 2 * r)
        (extDeriv (isometryTransgression U r hr) x) := by
  intro x hx
  have hex := chernForm_homotopy_exact isOpen_univ (fun _ _ => trivial) hΩ
    (isometryHomotopy_isSmoothOn hU) (isometryHomotopy_proj hP_proj) r hr x hx
  have hH0 : (fun y => isometryHomotopy U (0, y)) = blockDiagMat (fun y => (U y)ᴴ * U y) (fun _ => 0) := by
    funext y; simp [isometryHomotopy, blockDiagMat]
  have hH1 : (fun y => isometryHomotopy U (1, y)) = blockDiagMat (fun _ => 0) (fun y => U y * (U y)ᴴ) := by
    funext y; simp [isometryHomotopy, blockDiagMat, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hc0 : chernForm (fun y => isometryHomotopy U (0, y)) r x = chernForm (fun y => (U y)ᴴ * U y) r x := by
    rw [hH0, chernForm_blockDiag]
    rw [Finset.sum_eq_single ⟨r, by omega⟩]
    · have h0_gen : ∀ (m : ℕ) (hm : m = 0), chernForm (fun _ : E => (0 : Matrix (Fin N₂) (Fin N₂) ℂ)) m x =
          castAlt (by omega : 0 = 2 * m) (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1) := by
        intro m hm; subst hm; rw [chernForm_zero, castAlt_rfl]
      rw [wedge, h0_gen (r - r) (Nat.sub_self r), EvenFormAlg.wedgeAlt_castAlt_right, castAlt_trans,
        wedgeAlt_constOfIsEmpty_right, one_smul]
      ext v; rfl
    · intro i _ hne
      have hne' : i.val ≠ r := fun h => hne (Fin.ext h)
      have hpos : 1 ≤ r - i.val := by have := i.isLt; omega
      rw [wedge, chernForm_const hΩ (0 : Matrix (Fin N₂) (Fin N₂) ℂ) hpos x hx, wedgeAlt_zero_right, castAlt_zero]
    · simp
  have hc1 : chernForm (fun y => isometryHomotopy U (1, y)) r x = chernForm (fun y => U y * (U y)ᴴ) r x := by
    rw [hH1, chernForm_blockDiag]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [Nat.sub_zero, chernForm_zero, wedge, wedgeAlt_constOfIsEmpty_left, one_smul]
      ext v; rfl
    · intro i _ hne
      have hne' : i.val ≠ 0 := fun h => hne (Fin.ext h)
      have hpos : 1 ≤ i.val := by omega
      rw [wedge, chernForm_const hΩ (0 : Matrix (Fin N₁) (Fin N₁) ℂ) hpos x hx, wedgeAlt_zero_left, castAlt_zero]
    · simp
  rw [hc0, hc1] at hex
  exact hex

/-! ### Corollary 3: Master Obstruction Form Identity -/

/-- `k`-fold block-diagonal copy of an `n × n` matrix-valued map `q`, producing a
`(k * n) × (k * n)` matrix-valued map. -/
def diagCopies {n : ℕ} : (k : ℕ) → (E → Matrix (Fin n) (Fin n) ℂ) →
    E → Matrix (Fin (k * n)) (Fin (k * n)) ℂ
  | 0, _ => fun _ => 0
  | k + 1, q => fun x =>
      (blockDiagMat (diagCopies k q) q x).reindex
        (finCongr (by ring : k * n + n = (k + 1) * n))
        (finCongr (by ring : k * n + n = (k + 1) * n))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] in
lemma diagCopies_comp {n : ℕ} (k : ℕ) (q : E → Matrix (Fin n) (Fin n) ℂ) (f : E' → E) :
    diagCopies k (q ∘ f) = diagCopies k q ∘ f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp only [diagCopies, Function.comp_apply, ih]
    rfl

lemma contDiffOn_diagCopies {Ω : Set E} {n : ℕ} (k : ℕ)
    {q : E → Matrix (Fin n) (Fin n) ℂ} (hq : ContDiffOn ℝ (⊤ : ℕ∞) q Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (diagCopies k q) Ω := by
  induction k with
  | zero => exact contDiffOn_const
  | succ k ih =>
    let e := finCongr (by ring : k * n + n = (k + 1) * n)
    let L : Matrix (Fin (k * n + n)) (Fin (k * n + n)) ℂ →L[ℝ]
        Matrix (Fin ((k + 1) * n)) (Fin ((k + 1) * n)) ℂ :=
      LinearMap.mkContinuous
        { toFun := fun A => A.reindex e e
          map_add' := fun A B => by ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
          map_smul' := fun r A => by ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply] }
        1 (fun A => by
          rw [one_mul]
          refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 (fun i =>
            (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 (fun j => ?_))
          change ‖A (e.symm i) (e.symm j)‖ ≤ ‖A‖
          exact (norm_le_pi_norm (A (e.symm i)) (e.symm j)).trans (norm_le_pi_norm A (e.symm i)))
    exact L.contDiff.comp_contDiffOn (contDiffOn_blockDiagMat ih hq)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma diagCopies_add_one {n : ℕ} (k : ℕ) (q : E → Matrix (Fin n) (Fin n) ℂ) (x : E) :
    diagCopies k q x + diagCopies k (fun y => 1 - q y) x = 1 := by
  induction k with
  | zero => ext i j; exact Fin.elim0 (finCongr (Nat.zero_mul n) i)
  | succ k ih =>
    ext i j
    simp only [diagCopies, blockDiagMat, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.one_apply]
    set a := finSumFinEquiv.symm ((finCongr (by ring : k * n + n = (k + 1) * n)).symm i) with ha_def
    set b := finSumFinEquiv.symm ((finCongr (by ring : k * n + n = (k + 1) * n)).symm j) with hb_def
    cases h1 : a with
    | inl i₁ =>
      cases h2 : b with
      | inl j₁ =>
        simp only [Matrix.fromBlocks_apply₁₁]
        have := congrArg (fun M : Matrix (Fin (k * n)) (Fin (k * n)) ℂ => M i₁ j₁) ih
        simp only [Matrix.add_apply, Matrix.one_apply] at this
        rw [this]
        have heq : i₁ = j₁ ↔ i = j := by
          constructor
          · intro h; subst h
            exact (finCongr _).symm.injective (finSumFinEquiv.symm.injective ((ha_def.symm.trans h1).trans (hb_def.symm.trans h2).symm))
          · intro h; subst h; have := h1.symm.trans (ha_def.trans hb_def.symm) |>.trans h2; exact Sum.inl.inj this
        split_ifs with h₁ h₂ <;> simp_all
      | inr j₂ =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, add_zero]
        have hne : i ≠ j := fun h => by
          subst h; have := h1.symm.trans (ha_def.trans hb_def.symm) |>.trans h2; exact absurd this (by simp)
        simp [hne]
    | inr i₂ =>
      cases h2 : b with
      | inl j₁ =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, add_zero]
        have hne : i ≠ j := fun h => by
          subst h; have := h1.symm.trans (ha_def.trans hb_def.symm) |>.trans h2; exact absurd this (by simp)
        simp [hne]
      | inr j₂ =>
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.one_apply, add_sub_cancel]
        have heq : i₂ = j₂ ↔ i = j := by
          constructor
          · intro h; subst h
            exact (finCongr _).symm.injective (finSumFinEquiv.symm.injective ((ha_def.symm.trans h1).trans (hb_def.symm.trans h2).symm))
          · intro h; subst h; have := h1.symm.trans (ha_def.trans hb_def.symm) |>.trans h2; exact Sum.inr.inj this
        split_ifs with h₁ h₂ <;> simp_all

lemma totalChernAlg_diagCopies {n : ℕ} (k : ℕ) (Q : E → Matrix (Fin n) (Fin n) ℂ) (x : E) :
    totalChernAlg (diagCopies k Q) x = (totalChernAlg Q x) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    ext r
    simp only [totalChernAlg, EvenFormAlg.one_coeff]
    have hdet : ((1 : Matrix (Fin (0 * n)) (Fin (0 * n)) (EvenFormAlg E)) + curvMatAlg (diagCopies 0 Q) x).det = 1 := by
      have : IsEmpty (Fin (0 * n)) := by simp only [Nat.zero_mul]; infer_instance
      exact Matrix.det_isEmpty
    rw [hdet, EvenFormAlg.one_coeff]
  | succ k ih =>
    rw [diagCopies, totalChernAlg_reindex, totalChernAlg_blockDiag, ih, pow_succ]

/-- `k`-fold wedge power `ω^{\wedge k} : Form E (k * p)`. -/
noncomputable def wedgePow {p : ℕ} (ω : Form E p) : (k : ℕ) → Form E (k * p)
  | 0 => fun _ => castAlt (by simp) (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1)
  | k + 1 => castForm (by ring : k * p + p = (k + 1) * p) (wedge (wedgePow ω k) ω)

lemma chernForm_diagCopies_top {Ω : Set E} {n : ℕ}
    {Q : E → Matrix (Fin n) (Fin n) ℂ}
    (hvanish : ∀ x ∈ Ω, ∀ a > m, chernForm Q a x = 0) (k : ℕ) :
    ∀ x ∈ Ω, chernForm (diagCopies k Q) (m * k) x =
      castAlt (by ring : k * (2 * m) = 2 * (m * k)) (wedgePow (chernForm Q m) k x) := by
  intro x hx
  have hpow : ∀ j : ℕ,
      ((totalChernAlg Q x) ^ j).coeff (m * j) =
        castAlt (by ring : j * (2 * m) = 2 * (m * j)) (wedgePow (chernForm Q m) j x) ∧
      ∀ a > m * j, ((totalChernAlg Q x) ^ j).coeff a = 0 := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [pow_zero, mul_zero, EvenFormAlg.one_coeff, ↓reduceDIte, wedgePow, castAlt_trans]
      · intro a ha
        have ha0 : a ≠ 0 := by omega
        simp only [pow_zero, EvenFormAlg.one_coeff, ha0, ↓reduceDIte]
    | succ j ih =>
      have hm1 : m * (j + 1) = m * j + m := by ring
      have htop_van : ∀ a > m * (j + 1), ((totalChernAlg Q x) ^ (j + 1)).coeff a = 0 := by
        intro a ha
        rw [pow_succ, EvenFormAlg.mul_coeff]
        apply Finset.sum_eq_zero; intro i _
        by_cases hi : i.val > m * j
        · rw [ih.2 i.val hi, wedgeAlt_zero_left, castAlt_zero]
        · have h2 : a - i.val > m := by have := i.isLt; omega
          change castAlt _ (wedgeAlt _ (chernForm Q (a - i.val) x)) = 0
          rw [hvanish x hx (a - i.val) h2, wedgeAlt_zero_right, castAlt_zero]
      refine ⟨?_, htop_van⟩
      rw [pow_succ, EvenFormAlg.mul_coeff]
      have hsingle : ∀ i : Fin (m * (j + 1) + 1), i ≠ ⟨m * j, by omega⟩ →
          castAlt (by have := i.isLt; omega : 2 * i.val + 2 * (m * (j + 1) - i.val) = 2 * (m * (j + 1)))
            (wedgeAlt (((totalChernAlg Q x) ^ j).coeff i.val) ((totalChernAlg Q x).coeff (m * (j + 1) - i.val))) = 0 := by
        intro i hne
        have hne' : i.val ≠ m * j := fun h => hne (Fin.ext h)
        by_cases hgt : i.val > m * j
        · rw [ih.2 i.val hgt, wedgeAlt_zero_left, castAlt_zero]
        · have h2 : m * (j + 1) - i.val > m := by omega
          change castAlt _ (wedgeAlt _ (chernForm Q (m * (j + 1) - i.val) x)) = 0
          rw [hvanish x hx (m * (j + 1) - i.val) h2, wedgeAlt_zero_right, castAlt_zero]
      rw [Finset.sum_eq_single ⟨m * j, by omega⟩ (fun i _ hne => hsingle i hne) (by simp)]
      have hsub_gen : ∀ (d : ℕ) (hd : d = m), (totalChernAlg Q x).coeff d =
          castAlt (by omega : 2 * m = 2 * d) (chernForm Q m x) := by
        intro d hd; subst hd; rw [castAlt_rfl]; rfl
      have hsub := hsub_gen (m * (j + 1) - m * j) (by omega)
      rw [ih.1, hsub, EvenFormAlg.wedgeAlt_castAlt_left, EvenFormAlg.wedgeAlt_castAlt_right,
        castAlt_trans, castAlt_trans]
      simp only [wedgePow, castForm, wedge, castAlt_trans]
  rw [chernForm, totalChernAlg_diagCopies]
  exact (hpow k).1

/-- Canonical pullback-natural transgression `(2r - 1)`-form witnessing
`c_r(diagCopies k (1 - q)) - c_r(1 - U Uᴴ) = d η` via the exact telescoping identity:
`c(Q₁) - c(R) = c(Q₁)(1 - c(P₂)c(R)) + (c(P₂) - c(P₁)) c(Q₁) c(R) + (c(P₁)c(Q₁) - 1) c(R)`. -/
noncomputable def obstructionTransgression {n D k : ℕ}
    (q : E → Matrix (Fin n) (Fin n) ℂ)
    (U : E → Matrix (Fin (D * n)) (Fin (k * n)) ℂ)
    (r : ℕ) : Form E (2 * r - 1) :=
  let P₁ := diagCopies k q
  let Q₁ := diagCopies k (fun x => 1 - q x)
  let P₂ := fun x => U x * (U x)ᴴ
  let R  := fun x => 1 - U x * (U x)ᴴ
  fun x =>
    -(∑ b : Fin r,
      castAlt (by have := b.isLt; omega : 2 * (r - 1 - b.val) + (2 * (b.val + 1) - 1) = 2 * r - 1)
        (wedge (chernForm Q₁ (r - 1 - b.val)) (complementaryTransgression P₂ R (b.val + 1) (by omega)) x)) +
    (∑ a : Fin r, ∑ b : Fin (r - a.val),
      castAlt (by have := a.isLt; have := b.isLt; omega :
          (2 * (a.val + 1) - 1) + (2 * b.val + 2 * (r - 1 - a.val - b.val)) = 2 * r - 1)
        (wedge (isometryTransgression U (a.val + 1) (by omega))
          (wedge (chernForm Q₁ b.val) (chernForm R (r - 1 - a.val - b.val))) x)) +
    (∑ a : Fin r,
      castAlt (by have := a.isLt; omega : (2 * (a.val + 1) - 1) + 2 * (r - 1 - a.val) = 2 * r - 1)
        (wedge (complementaryTransgression P₁ Q₁ (a.val + 1) (by omega)) (chernForm R (r - 1 - a.val)) x))

set_option maxHeartbeats 400000 in
theorem obstructionTransgression_isSmoothOn [FiniteDimensional ℝ E] {Ω : Set E} {n D k : ℕ}
    {q : E → Matrix (Fin n) (Fin n) ℂ}
    {U : E → Matrix (Fin (D * n)) (Fin (k * n)) ℂ}
    (hΩ : IsOpen Ω) (hq : ContDiffOn ℝ (⊤ : ℕ∞) q Ω) (hU : ContDiffOn ℝ (⊤ : ℕ∞) U Ω) (r : ℕ) :
    IsSmoothFormOn Ω (obstructionTransgression q U r) := by
  let P₁ := diagCopies k q
  let Q₁ := diagCopies k (fun x => 1 - q x)
  let P₂ := fun x => U x * (U x)ᴴ
  let R  := fun x => 1 - U x * (U x)ᴴ
  have hP₁ : ContDiffOn ℝ (⊤ : ℕ∞) P₁ Ω := contDiffOn_diagCopies k hq
  have hQ₁ : ContDiffOn ℝ (⊤ : ℕ∞) Q₁ Ω := contDiffOn_diagCopies k (contDiffOn_const.sub hq)
  have hP₂ : ContDiffOn ℝ (⊤ : ℕ∞) P₂ Ω := contDiffOn_matrix_mul hU (contDiffOn_conjTranspose hU)
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) R Ω := contDiffOn_const.sub hP₂
  have h1 : IsSmoothFormOn Ω (fun x => ∑ b : Fin r,
      castAlt (by have := b.isLt; omega : 2 * (r - 1 - b.val) + (2 * (b.val + 1) - 1) = 2 * r - 1)
        (wedge (chernForm Q₁ (r - 1 - b.val)) (complementaryTransgression P₂ R (b.val + 1) (by omega)) x)) :=
    ContDiffOn.sum (fun b _ => castForm_isSmoothOn _ (wedge_isSmoothOn
      (chernForm_isSmoothOn hΩ hQ₁ _) (complementaryTransgression_isSmoothOn hΩ hP₂ hR _ (by omega))))
  have h2 : IsSmoothFormOn Ω (fun x => ∑ a : Fin r, ∑ b : Fin (r - a.val),
      castAlt (by have := a.isLt; have := b.isLt; omega :
          (2 * (a.val + 1) - 1) + (2 * b.val + 2 * (r - 1 - a.val - b.val)) = 2 * r - 1)
        (wedge (isometryTransgression U (a.val + 1) (by omega))
          (wedge (chernForm Q₁ b.val) (chernForm R (r - 1 - a.val - b.val))) x)) :=
    ContDiffOn.sum (fun a _ => ContDiffOn.sum (fun b _ => castForm_isSmoothOn _ (wedge_isSmoothOn
      (isometryTransgression_isSmoothOn hΩ hU _ (by omega))
      (wedge_isSmoothOn (chernForm_isSmoothOn hΩ hQ₁ _) (chernForm_isSmoothOn hΩ hR _)))))
  have h3 : IsSmoothFormOn Ω (fun x => ∑ a : Fin r,
      castAlt (by have := a.isLt; omega : (2 * (a.val + 1) - 1) + 2 * (r - 1 - a.val) = 2 * r - 1)
        (wedge (complementaryTransgression P₁ Q₁ (a.val + 1) (by omega)) (chernForm R (r - 1 - a.val)) x)) :=
    ContDiffOn.sum (fun a _ => castForm_isSmoothOn _ (wedge_isSmoothOn
      (complementaryTransgression_isSmoothOn hΩ hP₁ hQ₁ _ (by omega)) (chernForm_isSmoothOn hΩ hR _)))
  exact (h1.neg.add h2).add h3

theorem obstructionTransgression_pullback {Ω' : Set E'} {Ω : Set E} {n D k : ℕ}
    {f : E' → E}
    {q : E → Matrix (Fin n) (Fin n) ℂ}
    {U : E → Matrix (Fin (D * n)) (Fin (k * n)) ℂ}
    (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω') (hmaps : MapsTo f Ω' Ω)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) q Ω) (hU : ContDiffOn ℝ (⊤ : ℕ∞) U Ω) (r : ℕ) :
    ∀ x ∈ Ω', pullbackForm f (obstructionTransgression q U r) x =
      obstructionTransgression (q ∘ f) (U ∘ f) r x := by
  intro x hx
  have hP₁ : ContDiffOn ℝ (⊤ : ℕ∞) (diagCopies k q) Ω := contDiffOn_diagCopies k hq
  have hQ₁ : ContDiffOn ℝ (⊤ : ℕ∞) (diagCopies k (fun y => 1 - q y)) Ω :=
    contDiffOn_diagCopies k (contDiffOn_const.sub hq)
  have hP₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => U y * (U y)ᴴ) Ω :=
    contDiffOn_matrix_mul hU (contDiffOn_conjTranspose hU)
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => 1 - U y * (U y)ᴴ) Ω :=
    contDiffOn_const.sub hP₂
  have hcQ₁ : ∀ d, pullbackForm f (chernForm (diagCopies k (fun y => 1 - q y)) d) x =
      chernForm (diagCopies k (fun y => 1 - (q ∘ f) y)) d x := fun d => by
    have h := chernForm_pullback hΩ' hΩ hf hmaps hQ₁ d x hx
    rwa [← diagCopies_comp k (fun y => 1 - q y) f] at h
  have hcR : ∀ d, pullbackForm f (chernForm (fun y => 1 - U y * (U y)ᴴ) d) x =
      chernForm (fun y => 1 - (U ∘ f) y * ((U ∘ f) y)ᴴ) d x := fun d =>
    chernForm_pullback hΩ' hΩ hf hmaps hR d x hx
  have hγ : ∀ d (hd : 1 ≤ d), pullbackForm f (complementaryTransgression (fun y => U y * (U y)ᴴ) (fun y => 1 - U y * (U y)ᴴ) d hd) x =
      complementaryTransgression (fun y => (U ∘ f) y * ((U ∘ f) y)ᴴ) (fun y => 1 - (U ∘ f) y * ((U ∘ f) y)ᴴ) d hd x :=
    fun d hd => complementaryTransgression_pullback hΩ' hΩ hf hmaps hP₂ hR d hd x hx
  have hβ : ∀ d (hd : 1 ≤ d), pullbackForm f (isometryTransgression U d hd) x = isometryTransgression (U ∘ f) d hd x :=
    fun d hd => isometryTransgression_pullback hΩ' hΩ hf hmaps hU d hd x hx
  have hα : ∀ d (hd : 1 ≤ d), pullbackForm f (complementaryTransgression (diagCopies k q) (diagCopies k (fun y => 1 - q y)) d hd) x =
      complementaryTransgression (diagCopies k (q ∘ f)) (diagCopies k (fun y => 1 - (q ∘ f) y)) d hd x := fun d hd => by
    have h := complementaryTransgression_pullback hΩ' hΩ hf hmaps hP₁ hQ₁ d hd x hx
    rwa [← diagCopies_comp k q f, ← diagCopies_comp k (fun y => 1 - q y) f] at h
  ext v
  simp only [obstructionTransgression, pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply, castAlt_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg Neg.neg ?_) ?_) ?_
  · apply Finset.sum_congr rfl; intro b _
    have hw := congrArg (· (v ∘ finCongr (by have := b.isLt; omega)))
      (congrFun (pullback_wedge f (chernForm (diagCopies k (fun y => 1 - q y)) (r - 1 - b.val))
        (complementaryTransgression (fun y => U y * (U y)ᴴ) (fun y => 1 - U y * (U y)ᴴ) (b.val + 1) (by omega))) x)
    simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply] at hw
    rw [show (fderiv ℝ f x ∘ v) ∘ finCongr _ = fderiv ℝ f x ∘ (v ∘ finCongr _) from rfl, hw]
    simp only [wedge]
    rw [hcQ₁ (r - 1 - b.val), hγ (b.val + 1) (by omega)]
  · apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    have hw1 := congrArg (· (v ∘ finCongr (by have := a.isLt; have := b.isLt; omega)))
      (congrFun (pullback_wedge f (isometryTransgression U (a.val + 1) (by omega))
        (wedge (chernForm (diagCopies k (fun y => 1 - q y)) b.val)
          (chernForm (fun y => 1 - U y * (U y)ᴴ) (r - 1 - a.val - b.val)))) x)
    have hw2 := congrFun (pullback_wedge f (chernForm (diagCopies k (fun y => 1 - q y)) b.val)
      (chernForm (fun y => 1 - U y * (U y)ᴴ) (r - 1 - a.val - b.val))) x
    simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply] at hw1
    rw [show (fderiv ℝ f x ∘ v) ∘ finCongr _ = fderiv ℝ f x ∘ (v ∘ finCongr _) from rfl, hw1]
    simp only [wedge]
    rw [hw2]
    simp only [wedge]
    rw [hβ (a.val + 1) (by omega), hcQ₁ b.val, hcR (r - 1 - a.val - b.val)]
  · apply Finset.sum_congr rfl; intro a _
    have hw := congrArg (· (v ∘ finCongr (by have := a.isLt; omega)))
      (congrFun (pullback_wedge f (complementaryTransgression (diagCopies k q) (diagCopies k (fun y => 1 - q y)) (a.val + 1) (by omega))
        (chernForm (fun y => 1 - U y * (U y)ᴴ) (r - 1 - a.val))) x)
    simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply] at hw
    rw [show (fderiv ℝ f x ∘ v) ∘ finCongr _ = fderiv ℝ f x ∘ (v ∘ finCongr _) from rfl, hw]
    simp only [wedge]
    rw [hα (a.val + 1) (by omega), hcR (r - 1 - a.val)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma diagCopies_proj {n : ℕ} (k : ℕ) {q : E → Matrix (Fin n) (Fin n) ℂ} {x : E}
    (hq : q x * q x = q x) : diagCopies k q x * diagCopies k q x = diagCopies k q x := by
  induction k with
  | zero => ext i j; exact Fin.elim0 (finCongr (Nat.zero_mul n) i)
  | succ k ih =>
    simp only [diagCopies, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    congr 1
    simp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ih, hq]

lemma extDeriv_finset_sum {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → Form E p) (x : E)
    (hdiff : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    extDeriv (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, extDeriv (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact extDeriv_zero_form x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hda := hdiff a (Finset.mem_insert_self a s)
    have hds : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x :=
      DifferentiableAt.fun_sum (fun i hi => hdiff i (Finset.mem_insert_of_mem hi))
    change _root_.extDeriv _ x = _
    rw [_root_.extDeriv_fun_add hda hds]
    exact congrArg (extDeriv (f a) x + ·) (ih (fun i hi => hdiff i (Finset.mem_insert_of_mem hi)))

set_option maxHeartbeats 800000 in
/-- Core exactness identity: for any `r ≥ 1`,
`c_r(diagCopies k (1 - q)) - c_r(1 - U Uᴴ) = extDeriv (obstructionTransgression q U r)` on `Ω`. -/
theorem chernForm_obstruction_diff_exact [FiniteDimensional ℝ E] {Ω : Set E} {n D k : ℕ}
    {q : E → Matrix (Fin n) (Fin n) ℂ}
    {U : E → Matrix (Fin (D * n)) (Fin (k * n)) ℂ}
    (hΩ : IsOpen Ω) (hq : ContDiffOn ℝ (⊤ : ℕ∞) q Ω) (hU : ContDiffOn ℝ (⊤ : ℕ∞) U Ω)
    (hq_proj : ∀ x ∈ Ω, q x * q x = q x)
    (hUU : ∀ x ∈ Ω, (U x)ᴴ * U x = diagCopies k q x)
    {r : ℕ} (hr : 1 ≤ r) :
    ∀ x ∈ Ω,
      chernForm (diagCopies k (fun y => 1 - q y)) r x -
        chernForm (fun y => 1 - U y * (U y)ᴴ) r x =
      castAlt (by omega : (2 * r - 1) + 1 = 2 * r)
        (extDeriv (obstructionTransgression q U r) x) := by
  intro x hx
  let P₁ := diagCopies k q
  let Q₁ := diagCopies k (fun y => 1 - q y)
  let P₂ := fun y => U y * (U y)ᴴ
  let R  := fun y => 1 - U y * (U y)ᴴ
  have hP₁_s : ContDiffOn ℝ (⊤ : ℕ∞) P₁ Ω := contDiffOn_diagCopies k hq
  have hQ₁_s : ContDiffOn ℝ (⊤ : ℕ∞) Q₁ Ω := contDiffOn_diagCopies k (contDiffOn_const.sub hq)
  have hP₂_s : ContDiffOn ℝ (⊤ : ℕ∞) P₂ Ω := contDiffOn_matrix_mul hU (contDiffOn_conjTranspose hU)
  have hR_s : ContDiffOn ℝ (⊤ : ℕ∞) R Ω := contDiffOn_const.sub hP₂_s
  have hP₁_p : ∀ y ∈ Ω, P₁ y * P₁ y = P₁ y := fun y hy => diagCopies_proj k (hq_proj y hy)
  have hQ₁_p : ∀ y ∈ Ω, Q₁ y * Q₁ y = Q₁ y := fun y hy =>
    diagCopies_proj k (by simp [Matrix.sub_mul, Matrix.mul_sub, hq_proj y hy])
  have hP₁Q₁ : ∀ y ∈ Ω, P₁ y + Q₁ y = 1 := fun y _ => diagCopies_add_one k q y
  have hUU_p : ∀ y ∈ Ω, ((U y)ᴴ * U y) * ((U y)ᴴ * U y) = (U y)ᴴ * U y := fun y hy => by
    rw [hUU y hy]; exact hP₁_p y hy
  have hP₂_p : ∀ y ∈ Ω, P₂ y * P₂ y = P₂ y := fun y hy => (isometry_mul_proj_eq (hUU_p y hy)).2.2
  have hR_p : ∀ y ∈ Ω, R y * R y = R y := fun y hy => by
    have h := hP₂_p y hy; dsimp only [P₂] at h
    simp [R, Matrix.sub_mul, Matrix.mul_sub, h]
  have hP₂R : ∀ y ∈ Ω, P₂ y + R y = 1 := fun y _ => by simp [P₂, R]
  -- Total Chern elements at x in EvenFormAlg E
  let p₁ : EvenFormAlg E := totalChernAlg P₁ x
  let q₁ : EvenFormAlg E := totalChernAlg Q₁ x
  let p₂ : EvenFormAlg E := totalChernAlg P₂ x
  let r₀ : EvenFormAlg E := totalChernAlg R x
  have h0_one : ∀ (a : EvenFormAlg E), a.coeff 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 →
      ∀ (b : EvenFormAlg E), castAlt (by omega : 2 * 0 + 2 * r = 2 * r) (wedgeAlt (a.coeff 0) (b.coeff r)) = b.coeff r := by
    intro a ha b; rw [ha, wedgeAlt_constOfIsEmpty_left, one_smul]; ext v; rfl
  have h0_one_r : ∀ (a b : EvenFormAlg E), b.coeff 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 →
      castAlt (by omega : 2 * r + 2 * 0 = 2 * r) (wedgeAlt (a.coeff r) (b.coeff 0)) = a.coeff r := by
    intro a b hb; rw [hb, wedgeAlt_constOfIsEmpty_right, one_smul]; ext v; rfl
  have hp₁0 : p₁.coeff 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := chernForm_zero P₁ x
  have hq₁0 : q₁.coeff 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := chernForm_zero Q₁ x
  have hp₂0 : p₂.coeff 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := chernForm_zero P₂ x
  have hr₀0 : r₀.coeff 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := chernForm_zero R x
  have hmul0 : ∀ (a b : EvenFormAlg E),
      a.coeff 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 →
      b.coeff 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 →
      (a * b).coeff 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := by
    intro a b ha hb
    rw [EvenFormAlg.mul_coeff, Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.sub_zero, ha, hb, wedgeAlt_constOfIsEmpty_left, one_smul]
    ext v; rfl
  -- Define the three summand functions of obstructionTransgression
  let S₁ : Form E (2 * r - 1) := fun y => ∑ b : Fin r,
    castAlt (by have := b.isLt; omega : 2 * (r - 1 - b.val) + (2 * (b.val + 1) - 1) = 2 * r - 1)
      (wedge (chernForm Q₁ (r - 1 - b.val)) (complementaryTransgression P₂ R (b.val + 1) (by omega)) y)
  let S₂ : Form E (2 * r - 1) := fun y => ∑ a : Fin r, ∑ b : Fin (r - a.val),
    castAlt (by have := a.isLt; have := b.isLt; omega :
        (2 * (a.val + 1) - 1) + (2 * b.val + 2 * (r - 1 - a.val - b.val)) = 2 * r - 1)
      (wedge (isometryTransgression U (a.val + 1) (by omega))
        (wedge (chernForm Q₁ b.val) (chernForm R (r - 1 - a.val - b.val))) y)
  let S₃ : Form E (2 * r - 1) := fun y => ∑ a : Fin r,
    castAlt (by have := a.isLt; omega : (2 * (a.val + 1) - 1) + 2 * (r - 1 - a.val) = 2 * r - 1)
      (wedge (complementaryTransgression P₁ Q₁ (a.val + 1) (by omega)) (chernForm R (r - 1 - a.val)) y)
  have hS₁_s : IsSmoothFormOn Ω S₁ := ContDiffOn.sum (fun b _ => castForm_isSmoothOn _ (wedge_isSmoothOn
    (chernForm_isSmoothOn hΩ hQ₁_s _) (complementaryTransgression_isSmoothOn hΩ hP₂_s hR_s _ (by omega))))
  have hS₂_s : IsSmoothFormOn Ω S₂ := ContDiffOn.sum (fun a _ => ContDiffOn.sum (fun b _ =>
    castForm_isSmoothOn _ (wedge_isSmoothOn (isometryTransgression_isSmoothOn hΩ hU _ (by omega))
      (wedge_isSmoothOn (chernForm_isSmoothOn hΩ hQ₁_s _) (chernForm_isSmoothOn hΩ hR_s _)))))
  have hS₃_s : IsSmoothFormOn Ω S₃ := ContDiffOn.sum (fun a _ => castForm_isSmoothOn _ (wedge_isSmoothOn
    (complementaryTransgression_isSmoothOn hΩ hP₁_s hQ₁_s _ (by omega)) (chernForm_isSmoothOn hΩ hR_s _)))
  have hobs_eq : obstructionTransgression q U r = fun y => (-S₁ y + S₂ y) + S₃ y := rfl
  -- Compute extDeriv of S₁, S₂, S₃ at x!
  have hdS₁ : castAlt (by omega : (2 * r - 1) + 1 = 2 * r) (extDeriv S₁ x) =
      (q₁ * (p₂ * r₀)).coeff r - q₁.coeff r := by
    have hd := extDeriv_finset_sum Finset.univ (fun b : Fin r =>
      castForm (by have := b.isLt; omega : 2 * (r - 1 - b.val) + (2 * (b.val + 1) - 1) = 2 * r - 1)
        (wedge (chernForm Q₁ (r - 1 - b.val)) (complementaryTransgression P₂ R (b.val + 1) (by omega)))) x
      (fun b _ => ((castForm_isSmoothOn _ (wedge_isSmoothOn (chernForm_isSmoothOn hΩ hQ₁_s _)
        (complementaryTransgression_isSmoothOn hΩ hP₂_s hR_s _ (by omega)))).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
    change castAlt _ (extDeriv (fun y => ∑ i : Fin r, castForm _ _ y) x) = _
    rw [hd, castAlt_sum]
    have hterm : ∀ b : Fin r,
        castAlt (by omega : (2 * r - 1) + 1 = 2 * r)
          (extDeriv (castForm (by have := b.isLt; omega : 2 * (r - 1 - b.val) + (2 * (b.val + 1) - 1) = 2 * r - 1)
            (wedge (chernForm Q₁ (r - 1 - b.val)) (complementaryTransgression P₂ R (b.val + 1) (by omega)))) x) =
        castAlt (by have := b.isLt; omega : 2 * (r - 1 - b.val) + 2 * (b.val + 1) = 2 * r)
          (wedgeAlt (q₁.coeff (r - 1 - b.val)) ((p₂ * r₀).coeff (b.val + 1))) := by
      intro b
      rw [extDeriv_castForm (Ω := Ω) _ x hx,
        extDeriv_wedge_on hΩ (chernForm_isSmoothOn hΩ hQ₁_s _) (complementaryTransgression_isSmoothOn hΩ hP₂_s hR_s _ (by omega)) x hx]
      simp only [wedge, extDeriv_chernForm hΩ hQ₁_s hQ₁_p _ x hx]
      have heven : (-1 : ℂ) ^ (2 * (r - 1 - b.val)) = 1 := by rw [pow_mul]; norm_num
      simp only [wedgeAlt_zero_left, castAlt_zero, zero_add, heven, one_smul, castAlt_trans]
      have hcomp := chernForm_complementary_exact hΩ hP₂_s hR_s hP₂_p hR_p hP₂R (by omega : 1 ≤ b.val + 1) x hx
      have hmul_b : (p₂ * r₀).coeff (b.val + 1) =
          castAlt (by omega : (2 * (b.val + 1) - 1) + 1 = 2 * (b.val + 1))
            (extDeriv (complementaryTransgression P₂ R (b.val + 1) (by omega)) x) := by
        rw [EvenFormAlg.mul_coeff]; exact hcomp
      rw [hmul_b, EvenFormAlg.wedgeAlt_castAlt_right, castAlt_trans]
      rfl
    simp_rw [hterm]
    -- Compare with (q₁ * (p₂ * r₀)).coeff r = ∑ i : Fin (r + 1), ...
    rw [EvenFormAlg.mul_coeff, Fin.sum_univ_castSucc]
    simp only [Fin.val_last]
    have hlast : castAlt (by omega : 2 * r + 2 * (r - r) = 2 * r) (wedgeAlt (q₁.coeff r) ((p₂ * r₀).coeff (r - r))) =
        q₁.coeff r := by
      have hgen : ∀ (m : ℕ) (hm : m = 0), castAlt (by omega : 2 * r + 2 * m = 2 * r)
          (wedgeAlt (q₁.coeff r) ((p₂ * r₀).coeff m)) = q₁.coeff r := by
        intro m hm; subst hm; exact h0_one_r q₁ (p₂ * r₀) (hmul0 p₂ r₀ hp₂0 hr₀0)
      exact hgen (r - r) (Nat.sub_self r)
    rw [hlast, add_sub_cancel_right]
    -- Reindex Fin r via Fin.revPerm (b ↦ r - 1 - b)
    refine Fintype.sum_equiv Fin.revPerm _ _ (fun b => ?_)
    have hrev : (Fin.revPerm b).val = r - 1 - b.val := by simp [Fin.revPerm, Fin.val_rev]; omega
    have hsub : r - (Fin.revPerm b).val = b.val + 1 := by omega
    have hcoeff : ∀ (m : ℕ) (hm : m = b.val + 1), (p₂ * r₀).coeff m =
        castAlt (by omega : 2 * (b.val + 1) = 2 * m) ((p₂ * r₀).coeff (b.val + 1)) := by
      intro m hm; subst hm; rw [castAlt_rfl]
    have hqcoeff : ∀ (m : ℕ) (hm : m = r - 1 - b.val), q₁.coeff m =
        castAlt (by omega : 2 * (r - 1 - b.val) = 2 * m) (q₁.coeff (r - 1 - b.val)) := by
      intro m hm; subst hm; rw [castAlt_rfl]
    simp only [Fin.val_castSucc]
    rw [hqcoeff (Fin.revPerm b).val hrev, hcoeff (r - (Fin.revPerm b).val) hsub,
      EvenFormAlg.wedgeAlt_castAlt_left, EvenFormAlg.wedgeAlt_castAlt_right,
      castAlt_trans, castAlt_trans]
  have hdS₂ : castAlt (by omega : (2 * r - 1) + 1 = 2 * r) (extDeriv S₂ x) =
      ((p₂ - p₁) * (q₁ * r₀)).coeff r := by
    have hd_out := extDeriv_finset_sum Finset.univ (fun a : Fin r => fun y => ∑ b : Fin (r - a.val),
      castAlt (by have := a.isLt; have := b.isLt; omega :
          (2 * (a.val + 1) - 1) + (2 * b.val + 2 * (r - 1 - a.val - b.val)) = 2 * r - 1)
        (wedge (isometryTransgression U (a.val + 1) (by omega))
          (wedge (chernForm Q₁ b.val) (chernForm R (r - 1 - a.val - b.val))) y)) x
      (fun a _ => by
        have hs : IsSmoothFormOn Ω (fun y => ∑ b : Fin (r - a.val),
            castAlt (by have := a.isLt; have := b.isLt; omega :
                (2 * (a.val + 1) - 1) + (2 * b.val + 2 * (r - 1 - a.val - b.val)) = 2 * r - 1)
              (wedge (isometryTransgression U (a.val + 1) (by omega))
                (wedge (chernForm Q₁ b.val) (chernForm R (r - 1 - a.val - b.val))) y)) :=
          ContDiffOn.sum (fun b _ => castForm_isSmoothOn _ (wedge_isSmoothOn
            (isometryTransgression_isSmoothOn hΩ hU _ (by omega))
            (wedge_isSmoothOn (chernForm_isSmoothOn hΩ hQ₁_s _) (chernForm_isSmoothOn hΩ hR_s _))))
        exact (hs.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
    change castAlt _ (extDeriv (fun y => ∑ a : Fin r, _) x) = _
    rw [hd_out, castAlt_sum]
    have hterm_a : ∀ a : Fin r,
        castAlt (by omega : (2 * r - 1) + 1 = 2 * r)
          (extDeriv (fun y => ∑ b : Fin (r - a.val),
            castAlt (by have := a.isLt; have := b.isLt; omega :
                (2 * (a.val + 1) - 1) + (2 * b.val + 2 * (r - 1 - a.val - b.val)) = 2 * r - 1)
              (wedge (isometryTransgression U (a.val + 1) (by omega))
                (wedge (chernForm Q₁ b.val) (chernForm R (r - 1 - a.val - b.val))) y)) x) =
        castAlt (by have := a.isLt; omega : 2 * (a.val + 1) + 2 * (r - 1 - a.val) = 2 * r)
          (wedgeAlt ((p₂ - p₁).coeff (a.val + 1)) ((q₁ * r₀).coeff (r - 1 - a.val))) := by
      intro a
      have hd_in := extDeriv_finset_sum Finset.univ (fun b : Fin (r - a.val) =>
        castForm (by have := a.isLt; have := b.isLt; omega :
            (2 * (a.val + 1) - 1) + (2 * b.val + 2 * (r - 1 - a.val - b.val)) = 2 * r - 1)
          (wedge (isometryTransgression U (a.val + 1) (by omega))
            (wedge (chernForm Q₁ b.val) (chernForm R (r - 1 - a.val - b.val))))) x
        (fun b _ => ((castForm_isSmoothOn _ (wedge_isSmoothOn (isometryTransgression_isSmoothOn hΩ hU _ (by omega))
          (wedge_isSmoothOn (chernForm_isSmoothOn hΩ hQ₁_s _) (chernForm_isSmoothOn hΩ hR_s _)))).contDiffAt
          (hΩ.mem_nhds hx)).differentiableAt (by simp))
      change castAlt _ (extDeriv (fun y => ∑ i : Fin (r - a.val), castForm _ _ y) x) = _
      rw [hd_in, castAlt_sum]
      have hterm_b : ∀ b : Fin (r - a.val),
          castAlt (by omega : (2 * r - 1) + 1 = 2 * r)
            (extDeriv (castForm (by have := a.isLt; have := b.isLt; omega :
                (2 * (a.val + 1) - 1) + (2 * b.val + 2 * (r - 1 - a.val - b.val)) = 2 * r - 1)
              (wedge (isometryTransgression U (a.val + 1) (by omega))
                (wedge (chernForm Q₁ b.val) (chernForm R (r - 1 - a.val - b.val))))) x) =
          castAlt (by have := a.isLt; have := b.isLt; omega : 2 * (a.val + 1) + (2 * b.val + 2 * (r - 1 - a.val - b.val)) = 2 * r)
            (wedgeAlt ((p₂ - p₁).coeff (a.val + 1))
              (wedgeAlt (q₁.coeff b.val) (r₀.coeff (r - 1 - a.val - b.val)))) := by
        intro b
        rw [extDeriv_castForm (Ω := Ω) _ x hx,
          extDeriv_wedge_on hΩ (isometryTransgression_isSmoothOn hΩ hU _ (by omega))
            (wedge_isSmoothOn (chernForm_isSmoothOn hΩ hQ₁_s _) (chernForm_isSmoothOn hΩ hR_s _)) x hx]
        have hd_qr : extDeriv (wedge (chernForm Q₁ b.val) (chernForm R (r - 1 - a.val - b.val))) x = 0 := by
          rw [extDeriv_wedge_on hΩ (chernForm_isSmoothOn hΩ hQ₁_s _) (chernForm_isSmoothOn hΩ hR_s _) x hx]
          simp only [wedge, extDeriv_chernForm hΩ hQ₁_s hQ₁_p _ x hx, extDeriv_chernForm hΩ hR_s hR_p _ x hx,
            wedgeAlt_zero_left, wedgeAlt_zero_right, castAlt_zero, zero_add]
          ext v; simp
        simp only [wedge, hd_qr, wedgeAlt_zero_right, castAlt_trans]
        have h0 : ((-1 : ℂ) ^ (2 * (a.val + 1) - 1)) •
            (0 : ContinuousAlternatingMap ℝ E ℂ (Fin ((2 * (a.val + 1) - 1) + (2 * b.val + 2 * (r - 1 - a.val - b.val) + 1)))) = 0 := by
          ext v; simp
        rw [h0, add_zero]
        have hiso := chernForm_isometry_exact hΩ hU hUU_p (by omega : 1 ≤ a.val + 1) x hx
        have hc_eq : chernForm (fun y => (U y)ᴴ * U y) (a.val + 1) x = p₁.coeff (a.val + 1) :=
          chernForm_congr_nhds hΩ hUU (a.val + 1) x hx
        rw [hc_eq] at hiso
        have hdiff_a : (p₂ - p₁).coeff (a.val + 1) =
            castAlt (by omega : (2 * (a.val + 1) - 1) + 1 = 2 * (a.val + 1))
              (extDeriv (isometryTransgression U (a.val + 1) (by omega)) x) := by
          rw [sub_eq_add_neg, EvenFormAlg.add_coeff, EvenFormAlg.neg_coeff, ← sub_eq_add_neg]
          exact hiso
        rw [hdiff_a, EvenFormAlg.wedgeAlt_castAlt_left, castAlt_trans]
        rfl
      simp_rw [hterm_b]
      rw [EvenFormAlg.mul_coeff, wedgeAlt_sum_right, castAlt_sum]
      refine Fintype.sum_equiv (finCongr (by have := a.isLt; omega : r - a.val = r - 1 - a.val + 1)) _ _ (fun b => ?_)
      simp only [EvenFormAlg.wedgeAlt_castAlt_right, castAlt_trans]
      rfl
    simp_rw [hterm_a]
    rw [EvenFormAlg.mul_coeff, Fin.sum_univ_succ]
    have h0 : (p₂ - p₁).coeff 0 = 0 := by
      rw [sub_eq_add_neg, EvenFormAlg.add_coeff, EvenFormAlg.neg_coeff, hp₂0, hp₁0, add_neg_cancel]
    have h0_term : castAlt (by have := (0 : Fin (r + 1)).isLt; omega :
        2 * (0 : Fin (r + 1)).val + 2 * (r - (0 : Fin (r + 1)).val) = 2 * r)
        (wedgeAlt ((p₂ - p₁).coeff (0 : Fin (r + 1)).val) ((q₁ * r₀).coeff (r - (0 : Fin (r + 1)).val))) = 0 := by
      have h0' : (p₂ - p₁).coeff (0 : Fin (r + 1)).val = 0 := h0
      rw [h0', wedgeAlt_zero_left, castAlt_zero]
    rw [h0_term, zero_add]
    apply Finset.sum_congr rfl; intro a _
    simp only [Fin.val_succ]
    have hsub : r - (a.val + 1) = r - 1 - a.val := by omega
    have hcoeff : ∀ (m : ℕ) (hm : m = r - 1 - a.val), (q₁ * r₀).coeff m =
        castAlt (by omega : 2 * (r - 1 - a.val) = 2 * m) ((q₁ * r₀).coeff (r - 1 - a.val)) := by
      intro m hm; subst hm; rw [castAlt_rfl]
    rw [hcoeff (r - (a.val + 1)) hsub, EvenFormAlg.wedgeAlt_castAlt_right, castAlt_trans]
  have hdS₃ : castAlt (by omega : (2 * r - 1) + 1 = 2 * r) (extDeriv S₃ x) =
      ((p₁ * q₁) * r₀).coeff r - r₀.coeff r := by
    have hd := extDeriv_finset_sum Finset.univ (fun a : Fin r =>
      castForm (by have := a.isLt; omega : (2 * (a.val + 1) - 1) + 2 * (r - 1 - a.val) = 2 * r - 1)
        (wedge (complementaryTransgression P₁ Q₁ (a.val + 1) (by omega)) (chernForm R (r - 1 - a.val)))) x
      (fun a _ => ((castForm_isSmoothOn _ (wedge_isSmoothOn
        (complementaryTransgression_isSmoothOn hΩ hP₁_s hQ₁_s _ (by omega)) (chernForm_isSmoothOn hΩ hR_s _))).contDiffAt
        (hΩ.mem_nhds hx)).differentiableAt (by simp))
    change castAlt _ (extDeriv (fun y => ∑ i : Fin r, castForm _ _ y) x) = _
    rw [hd, castAlt_sum]
    have hterm : ∀ a : Fin r,
        castAlt (by omega : (2 * r - 1) + 1 = 2 * r)
          (extDeriv (castForm (by have := a.isLt; omega : (2 * (a.val + 1) - 1) + 2 * (r - 1 - a.val) = 2 * r - 1)
            (wedge (complementaryTransgression P₁ Q₁ (a.val + 1) (by omega)) (chernForm R (r - 1 - a.val)))) x) =
        castAlt (by have := a.isLt; omega : 2 * (a.val + 1) + 2 * (r - 1 - a.val) = 2 * r)
          (wedgeAlt ((p₁ * q₁).coeff (a.val + 1)) (r₀.coeff (r - 1 - a.val))) := by
      intro a
      rw [extDeriv_castForm (Ω := Ω) _ x hx,
        extDeriv_wedge_on hΩ (complementaryTransgression_isSmoothOn hΩ hP₁_s hQ₁_s _ (by omega)) (chernForm_isSmoothOn hΩ hR_s _) x hx]
      simp only [wedge, extDeriv_chernForm hΩ hR_s hR_p _ x hx]
      have h0 : ((-1 : ℂ) ^ (2 * (a.val + 1) - 1)) •
          (0 : ContinuousAlternatingMap ℝ E ℂ (Fin ((2 * (a.val + 1) - 1) + (2 * (r - 1 - a.val) + 1)))) = 0 := by
        ext v; simp
      simp only [wedgeAlt_zero_right, h0, add_zero, castAlt_trans]
      have hcomp := chernForm_complementary_exact hΩ hP₁_s hQ₁_s hP₁_p hQ₁_p hP₁Q₁ (by omega : 1 ≤ a.val + 1) x hx
      have hmul_a : (p₁ * q₁).coeff (a.val + 1) =
          castAlt (by omega : (2 * (a.val + 1) - 1) + 1 = 2 * (a.val + 1))
            (extDeriv (complementaryTransgression P₁ Q₁ (a.val + 1) (by omega)) x) := by
        rw [EvenFormAlg.mul_coeff]; exact hcomp
      rw [hmul_a, EvenFormAlg.wedgeAlt_castAlt_left, castAlt_trans]
      rfl
    simp_rw [hterm]
    rw [EvenFormAlg.mul_coeff, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero]
    rw [h0_one (p₁ * q₁) (hmul0 p₁ q₁ hp₁0 hq₁0) r₀, add_sub_cancel_left]
    apply Finset.sum_congr rfl; intro a _
    simp only [Fin.val_succ]
    have hsub : r - (a.val + 1) = r - 1 - a.val := by omega
    have hcoeff : ∀ (m : ℕ) (hm : m = r - 1 - a.val), r₀.coeff m =
        castAlt (by omega : 2 * (r - 1 - a.val) = 2 * m) (r₀.coeff (r - 1 - a.val)) := by
      intro m hm; subst hm; rw [castAlt_rfl]
    rw [hcoeff (r - (a.val + 1)) hsub, EvenFormAlg.wedgeAlt_castAlt_right, castAlt_trans]
  -- Combine extDeriv (-S₁ + S₂ + S₃) = -dS₁ + dS₂ + dS₃
  have hS₁_d : DifferentiableAt ℝ S₁ x := (hS₁_s.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hS₂_d : DifferentiableAt ℝ S₂ x := (hS₂_s.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hS₃_d : DifferentiableAt ℝ S₃ x := (hS₃_s.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hd_obs : extDeriv (obstructionTransgression q U r) x =
      -extDeriv S₁ x + extDeriv S₂ x + extDeriv S₃ x := by
    rw [hobs_eq]
    change _root_.extDeriv (fun y => (-S₁ y + S₂ y) + S₃ y) x = _
    rw [_root_.extDeriv_fun_add (hS₁_d.fun_neg.fun_add hS₂_d) hS₃_d, _root_.extDeriv_fun_add hS₁_d.fun_neg hS₂_d]
    have hneg : _root_.extDeriv (fun y => -S₁ y) x = -extDeriv S₁ x := by
      change _root_.extDeriv (-S₁) x = -extDeriv S₁ x
      have := _root_.extDeriv_smul (-1 : ℝ) S₁ (x := x)
      simpa [extDeriv] using this
    rw [hneg]; rfl
  rw [hd_obs, castAlt_add, castAlt_add, castAlt_neg, hdS₁, hdS₂, hdS₃]
  -- Algebraic telescoping in EvenFormAlg E (a CommRing!)
  have htele : -(q₁ * (p₂ * r₀) - q₁) + (p₂ - p₁) * (q₁ * r₀) + ((p₁ * q₁) * r₀ - r₀) = q₁ - r₀ := by
    ring
  have htele_r := congrArg (fun a : EvenFormAlg E => a.coeff r) htele
  simp only [sub_eq_add_neg, EvenFormAlg.add_coeff, EvenFormAlg.neg_coeff] at htele_r ⊢
  exact htele_r.symm

/-- **Corollary 3 (Master Obstruction Form Identity)**:
Given a smooth Hermitian projection `q : E → M_n(ℂ)` on open `Ω` whose complement `Q = 1 - q` has
`rank(Q) ≤ m`, a smooth partial isometry `U : E → M_{D*n, k*n}(ℂ)` with `Uᴴ U = diag_k(q)`, and
`R = 1 - U Uᴴ` with `rank(R) < m * k` everywhere on `Ω`, the canonical pullback-natural
`(2 * m * k - 1)`-form `η = obstructionTransgression q U (m * k)` is smooth on `Ω` and satisfies
`(chernForm Q m)^{\wedge k} = extDeriv η` on `Ω`. -/
theorem chern_obstruction_exact [FiniteDimensional ℝ E] {Ω : Set E} {n D m k : ℕ}
    {q : E → Matrix (Fin n) (Fin n) ℂ}
    {U : E → Matrix (Fin (D * n)) (Fin (k * n)) ℂ}
    (hΩ : IsOpen Ω) (hq : ContDiffOn ℝ (⊤ : ℕ∞) q Ω) (hU : ContDiffOn ℝ (⊤ : ℕ∞) U Ω)
    (hq_proj : ∀ x ∈ Ω, q x * q x = q x)
    (hq_herm : ∀ x ∈ Ω, (q x).IsHermitian)
    (hQ_rank : ∀ x ∈ Ω, ∃ rQ ≤ m, Matrix.trace (1 - q x) = (rQ : ℂ))
    (hUU : ∀ x ∈ Ω, (U x)ᴴ * U x = diagCopies k q x)
    (hR_rank : ∀ x ∈ Ω, ∃ rR < m * k, Matrix.trace (1 - U x * (U x)ᴴ) = (rR : ℂ))
    (hmk : 1 ≤ m * k) :
    ∀ x ∈ Ω,
      castAlt (by ring : k * (2 * m) = 2 * (m * k))
        (wedgePow (chernForm (fun y => 1 - q y) m) k x) =
      castAlt (by omega : (2 * (m * k) - 1) + 1 = 2 * (m * k))
        (extDeriv (obstructionTransgression q U (m * k)) x) := by
  intro x hx
  have hdiff := chernForm_obstruction_diff_exact hΩ hq hU hq_proj hUU hmk x hx
  -- 1. Show chernForm (1 - U Uᴴ) (m * k) x = 0 since rank(1 - U Uᴴ) < m * k
  have hR_van : chernForm (fun y => 1 - U y * (U y)ᴴ) (m * k) x = 0 := by
    obtain ⟨rR, hrR_lt, hrR_tr⟩ := hR_rank x hx
    have hP₂_s : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => U y * (U y)ᴴ) Ω :=
      contDiffOn_matrix_mul hU (contDiffOn_conjTranspose hU)
    have hR_s : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => 1 - U y * (U y)ᴴ) Ω := contDiffOn_const.sub hP₂_s
    have hUU_p : ∀ y ∈ Ω, ((U y)ᴴ * U y) * ((U y)ᴴ * U y) = (U y)ᴴ * U y := fun y hy => by
      rw [hUU y hy]; exact diagCopies_proj k (hq_proj y hy)
    have hR_p : ∀ y ∈ Ω, (1 - U y * (U y)ᴴ) * (1 - U y * (U y)ᴴ) = 1 - U y * (U y)ᴴ := fun y hy => by
      simp [Matrix.sub_mul, Matrix.mul_sub, (isometry_mul_proj_eq (hUU_p y hy)).2.2]
    have hR_herm : (1 - U x * (U x)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact chernForm_eq_zero_of_rank_lt hΩ hR_s hR_p hx hR_herm hrR_tr hrR_lt
  -- 2. Show chernForm (diagCopies k (1 - q)) (m * k) x = wedgePow (chernForm (1 - q) m) k x
  have hQ_van : ∀ y ∈ Ω, ∀ a > m, chernForm (fun z => 1 - q z) a y = 0 := by
    intro y hy a ha
    obtain ⟨rQ, hrQ_le, hrQ_tr⟩ := hQ_rank y hy
    have hQ_s : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => 1 - q z) Ω := contDiffOn_const.sub hq
    have hQ_p : ∀ z ∈ Ω, (1 - q z) * (1 - q z) = 1 - q z := fun z hz => by
      simp [Matrix.sub_mul, Matrix.mul_sub, hq_proj z hz]
    have hQ_herm : (1 - q y).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (hq_herm y hy).eq]
    exact chernForm_eq_zero_of_rank_lt hΩ hQ_s hQ_p hy hQ_herm hrQ_tr (by omega)
  have htop := chernForm_diagCopies_top hQ_van k x hx
  rw [hR_van, sub_zero, htop] at hdiff
  exact hdiff

end GrassmannianCorollaries

end BlackadarHandelman.ChernWeil

