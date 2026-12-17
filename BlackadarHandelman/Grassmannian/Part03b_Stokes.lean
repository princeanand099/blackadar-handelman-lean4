import BlackadarHandelman.Grassmannian.Part01_AtlasAndSmoothLift
import BlackadarHandelman.Grassmannian.Part02_ChernWeil
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Stokes' Theorem on `Gr(k, k+m)`

Proves `stokes_contradiction_of_exact_pos` on `Gr(k, k+m)` (`0 < k`, `0 < m`) from first
principles: `det_restrictScalars_nonneg`, `pullbackForm_top_apply`, Euclidean Stokes
(`integral_extDeriv_compactSupport_eq_zero`), smooth partition of unity via `ContDiffBump`
and `instCompactSpaceGr`, and change of variables on chart overlaps.
-/

open scoped Topology BigOperators ComplexOrder
open Filter Set MeasureTheory

namespace BlackadarHandelman.Grassmannian

/-! ### 1. Real Determinant of a `ℂ`-Linear Endomorphism is Non-Negative -/

private lemma det_mulLeft_complex_restrictScalars (μ : ℂ) :
    0 ≤ ((LinearMap.mulLeft ℂ μ).restrictScalars ℝ).det := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI ((LinearMap.mulLeft ℂ μ).restrictScalars ℝ) 0 0 = μ.re := by simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI ((LinearMap.mulLeft ℂ μ).restrictScalars ℝ) 1 1 = μ.re := by simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI ((LinearMap.mulLeft ℂ μ).restrictScalars ℝ) 0 1 = -μ.im := by simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI ((LinearMap.mulLeft ℂ μ).restrictScalars ℝ) 1 0 = μ.im := by simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [h00, h11, h01, h10]
  nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]

private lemma det_prod_blockUpper {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (f : (A × B) →ₗ[ℝ] (A × B))
    (h21 : ∀ a : A, (f (a, 0)).2 = 0) :
    f.det =
      (LinearMap.fst ℝ A B ∘ₗ f ∘ₗ LinearMap.inl ℝ A B).det *
      (LinearMap.snd ℝ A B ∘ₗ f ∘ₗ LinearMap.inr ℝ A B).det := by
  let bA := Module.finBasis ℝ A
  let bB := Module.finBasis ℝ B
  let b := bA.prod bB
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix bA, ← LinearMap.det_toMatrix bB]
  let M := LinearMap.toMatrix b b f
  let M11 := LinearMap.toMatrix bA bA (LinearMap.fst ℝ A B ∘ₗ f ∘ₗ LinearMap.inl ℝ A B)
  let M12 : Matrix (Fin (Module.finrank ℝ A)) (Fin (Module.finrank ℝ B)) ℝ :=
    fun i j => M (Sum.inl i) (Sum.inr j)
  let M22 := LinearMap.toMatrix bB bB (LinearMap.snd ℝ A B ∘ₗ f ∘ₗ LinearMap.inr ℝ A B)
  have hM : M = Matrix.fromBlocks M11 M12 0 M22 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [M, M11, b, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
          Module.Basis.prod_repr_inl]
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        simp [M, b, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
          Module.Basis.prod_repr_inr, h21 (bA j)]
      | inr j =>
        simp [M, M22, b, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
          Module.Basis.prod_repr_inr]
  change M.det = M11.det * M22.det
  rw [hM, Matrix.det_fromBlocks_zero₂₁]

private lemma det_restrictScalars_nonneg_fin :
    ∀ (n : ℕ) (L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)), 0 ≤ (L.restrictScalars ℝ).det
  | 0, L => by
    rw [LinearMap.det_eq_one_of_subsingleton]
    exact zero_le_one
  | n + 1, L => by
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue L
    obtain ⟨v, hv_mem, hv0⟩ := hμ.exists_hasEigenvector
    have hLv : L v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    let S : Submodule ℂ (Fin (n + 1) → ℂ) := Submodule.span ℂ {v}
    obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S
    have hS_dim : Module.finrank ℂ S = 1 := finrank_span_singleton hv0
    have hW_dim : Module.finrank ℂ W = n := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hSW
      rw [hS_dim, Module.finrank_fin_fun] at hsum
      omega
    let fS : ℂ →ₗ[ℂ] S :=
      { toFun := fun c => ⟨c • v, Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton v))⟩
        map_add' := fun c₁ c₂ => Subtype.ext (add_smul c₁ c₂ v)
        map_smul' := fun c₁ c₂ => Subtype.ext (mul_smul c₁ c₂ v) }
    let eS : ℂ ≃ₗ[ℂ] S := LinearEquiv.ofBijective fS
      ⟨fun c₁ c₂ h => by
        have h' : c₁ • v = c₂ • v := congrArg Subtype.val h
        have h'' : (c₁ - c₂) • v = 0 := by rw [sub_smul, h', sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h'').resolve_right hv0),
       fun ⟨w, hw⟩ => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
        exact ⟨c, Subtype.ext hc⟩⟩
    let eW : (Fin n → ℂ) ≃ₗ[ℂ] W := (Module.finBasisOfFinrankEq ℂ W hW_dim).equivFun.symm
    let e : (ℂ × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) :=
      (eS.prodCongr eW).trans (Submodule.prodEquivOfIsCompl S W hSW)
    let M : (ℂ × (Fin n → ℂ)) →ₗ[ℂ] (ℂ × (Fin n → ℂ)) :=
      e.symm.toLinearMap ∘ₗ L ∘ₗ e.toLinearMap
    have hdet_eq : (L.restrictScalars ℝ).det = (M.restrictScalars ℝ).det := by
      have hconj : (M.restrictScalars ℝ) =
          (e.symm.restrictScalars ℝ).toLinearMap ∘ₗ (L.restrictScalars ℝ) ∘ₗ
            (e.symm.restrictScalars ℝ).symm.toLinearMap :=
        LinearMap.ext fun _ => rfl
      rw [hconj, LinearMap.det_conj]
    rw [hdet_eq]
    have he_fst : ∀ c : ℂ, e (c, 0) = c • v := fun c => by
      change (eS c : Fin (n + 1) → ℂ) + (eW 0 : Fin (n + 1) → ℂ) = c • v
      rw [map_zero, ZeroMemClass.coe_zero, add_zero]
      rfl
    have hM_inl : ∀ c : ℂ, M (c, 0) = (μ * c, 0) := by
      intro c
      apply e.injective
      have hMe : e (M (c, 0)) = L (e (c, 0)) := by simp [M]
      rw [hMe, he_fst c, he_fst (μ * c), map_smul, hLv, smul_smul, mul_comm]
    have h21 : ∀ c : ℂ, ((M.restrictScalars ℝ) (c, 0)).2 = 0 := fun c => by
      change (M (c, 0)).2 = 0; rw [hM_inl c]
    rw [det_prod_blockUpper (M.restrictScalars ℝ) h21]
    have h11_eq :
        LinearMap.fst ℝ ℂ (Fin n → ℂ) ∘ₗ M.restrictScalars ℝ ∘ₗ LinearMap.inl ℝ ℂ (Fin n → ℂ) =
        (LinearMap.mulLeft ℂ μ).restrictScalars ℝ :=
      LinearMap.ext fun c => by
        change (M (c, 0)).1 = μ * c
        rw [hM_inl c]
    have h22_eq :
        LinearMap.snd ℝ ℂ (Fin n → ℂ) ∘ₗ M.restrictScalars ℝ ∘ₗ LinearMap.inr ℝ ℂ (Fin n → ℂ) =
        (LinearMap.snd ℂ ℂ (Fin n → ℂ) ∘ₗ M ∘ₗ LinearMap.inr ℂ ℂ (Fin n → ℂ)).restrictScalars ℝ :=
      LinearMap.ext fun _ => rfl
    rw [h11_eq, h22_eq]
    exact mul_nonneg (det_mulLeft_complex_restrictScalars μ)
      (det_restrictScalars_nonneg_fin n
        (LinearMap.snd ℂ ℂ (Fin n → ℂ) ∘ₗ M ∘ₗ LinearMap.inr ℂ ℂ (Fin n → ℂ)))

/-- The real determinant of any `ℂ`-linear endomorphism of a finite-dimensional `ℂ`-vector space
is non-negative. -/
theorem det_restrictScalars_nonneg {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] (L : V →ₗ[ℂ] V) :
    0 ≤ (L.restrictScalars ℝ).det := by
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  let M : (Fin (Module.finrank ℂ V) → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    e.toLinearMap ∘ₗ L ∘ₗ e.symm.toLinearMap
  have hconj : M.restrictScalars ℝ =
      (e.restrictScalars ℝ).toLinearMap ∘ₗ (L.restrictScalars ℝ) ∘ₗ
        (e.restrictScalars ℝ).symm.toLinearMap :=
    LinearMap.ext fun _ => rfl
  have hdet : (L.restrictScalars ℝ).det = (M.restrictScalars ℝ).det := by
    rw [hconj, LinearMap.det_conj]
  rw [hdet]
  exact det_restrictScalars_nonneg_fin (Module.finrank ℂ V) M

/-! ### 2. Top-Degree Form Pullback Formula -/

private lemma alt_apply_eq_basis_det_mul {V : Type*} {d : ℕ}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin d) ℝ V)
    (α : ContinuousAlternatingMap ℝ V ℂ (Fin d)) (v : Fin d → V) :
    α v = (b.det v : ℂ) * α b := by
  let αRe : AlternatingMap ℝ V ℝ (Fin d) := Complex.reCLM.toLinearMap.compAlternatingMap α.toAlternatingMap
  let αIm : AlternatingMap ℝ V ℝ (Fin d) := Complex.imCLM.toLinearMap.compAlternatingMap α.toAlternatingMap
  have hRe : αRe v = αRe b * b.det v := by
    have := congrArg (fun f : AlternatingMap ℝ V ℝ (Fin d) => f v) (αRe.eq_smul_basis_det b)
    simpa [smul_eq_mul] using this
  have hIm : αIm v = αIm b * b.det v := by
    have := congrArg (fun f : AlternatingMap ℝ V ℝ (Fin d) => f v) (αIm.eq_smul_basis_det b)
    simpa [smul_eq_mul] using this
  apply Complex.ext
  · change αRe v = ((b.det v : ℂ) * α b).re
    rw [hRe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
    rfl
  · change αIm v = ((b.det v : ℂ) * α b).im
    rw [hIm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_comm]
    rfl

/-- Pullback of a top-degree form scales its value on a basis by the Jacobian determinant. -/
theorem pullbackForm_top_apply {V : Type*} {d : ℕ}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin d) ℝ V)
    (ω : ChernWeil.Form V d) (f : V → V) (x : V) :
    (ChernWeil.pullbackForm f ω x) b =
      (((fderiv ℝ f x).toLinearMap.det : ℝ) : ℂ) * ω (f x) b := by
  change ω (f x) ((fderiv ℝ f x).toLinearMap ∘ b) = _
  rw [alt_apply_eq_basis_det_mul b (ω (f x)) ((fderiv ℝ f x).toLinearMap ∘ b)]
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]

/-! ### 3. Euclidean Stokes' Theorem on `Fin (n + 1) → ℝ` -/

private lemma integral_deriv_eq_zero_of_compactSupport
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    ∫ t : ℝ, deriv φ t = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hnegM_le : -M ≤ M := by linarith
  have hzero_out : ∀ t : ℝ, M - 1 < |t| → φ t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have : R ≤ M - 1 := by simp [M]
    linarith
  have hderiv_zero_out : ∀ t : ℝ, t ∉ Set.Ioc (-M) M → deriv φ t = 0 := by
    intro t ht
    have hgt : M - 1 < |t| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle | hgt'
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hev : φ =ᶠ[𝓝 t] 0 := by
      have hopen : IsOpen { s : ℝ | M - 1 < |s| } :=
        isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with s hs
      exact hzero_out s hs
    simpa using hev.deriv_eq
  have hEq : ∫ t : ℝ, deriv φ t = ∫ t in Set.Ioc (-M) M, deriv φ t := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hderiv_zero_out]
  rw [hEq, ← intervalIntegral.integral_of_le hnegM_le]
  have hdiff : ∀ t ∈ Set.uIcc (-M) M, DifferentiableAt ℝ φ t :=
    fun t _ => hφ.differentiable (by simp) t
  have hint : IntervalIntegrable (deriv φ) volume (-M) M :=
    (hφ.continuous_deriv (by simp)).intervalIntegrable (-M) M
  rw [intervalIntegral.integral_deriv_eq_sub hdiff hint]
  have hM0 : φ M = 0 := hzero_out M (by rw [abs_of_pos hM_pos]; linarith)
  have hnegM0 : φ (-M) = 0 := hzero_out (-M) (by rw [abs_neg, abs_of_pos hM_pos]; linarith)
  rw [hM0, hnegM0, sub_self]

private lemma hasCompactSupport_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : HasCompactSupport f) :
    HasCompactSupport (fderiv ℝ f) := by
  refine HasCompactSupport.of_support_subset_isCompact hf ?_
  intro x hx
  by_contra hnot
  have hev : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have : fderiv ℝ f x = 0 := by simpa using hev.fderiv_eq
  exact hx this

private lemma integral_partial_fderiv_eq_zero {n : ℕ}
    (g : (Fin (n + 1) → ℝ) → ℂ)
    (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_supp : HasCompactSupport g)
    (i : Fin (n + 1)) :
    ∫ x : Fin (n + 1) → ℝ, fderiv ℝ g x (Pi.single i 1) = 0 := by
  have hfderiv_cont : Continuous (fderiv ℝ g) := hg_smooth.continuous_fderiv (by simp)
  have hfderiv_supp : HasCompactSupport (fderiv ℝ g) := hasCompactSupport_fderiv hg_supp
  have hderiv_eq : ∀ x : Fin (n + 1) → ℝ,
      fderiv ℝ g x (Pi.single i 1) = deriv (fun t : ℝ => g (Function.update x i t)) (x i) := by
    intro x
    have h1 : HasFDerivAt g (fderiv ℝ g x) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]
      exact (hg_smooth.differentiable (by simp) x).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
      have heq : (fun t : ℝ => Function.update x i t) =
          fun t => x + (t - x i) • Pi.single i (1 : ℝ) := by
        ext t j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      rw [heq]
      simpa using ((hasDerivAt_id (x i)).sub_const (x i)).smul_const (Pi.single i (1 : ℝ)) |>.const_add x
    exact (h1.comp_hasDerivAt (x i) hline).deriv.symm
  let e_pi : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp : MeasurePreserving e_pi.symm volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  rw [← hmp.integral_comp']
  have hcont_symm : Continuous (e_pi.symm : ℝ × (Fin n → ℝ) → (Fin (n + 1) → ℝ)) := by
    refine continuous_pi fun j => ?_
    change Continuous (fun p : ℝ × (Fin n → ℝ) => i.insertNth (α := fun _ => ℝ) p.1 p.2 j)
    by_cases hj : j = i
    · subst hj; simpa [Fin.insertNth_apply_same] using continuous_fst
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [Fin.insertNth_apply_succAbove]; exact (continuous_apply k).comp continuous_snd
  have hint_prod : Integrable
      (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ g (e_pi.symm p) (Pi.single i 1))
      (volume.prod volume) := by
    let ev : ((Fin (n + 1) → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))
    have hev_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => ev (fderiv ℝ g (e_pi.symm p))) :=
      ev.continuous.comp (hfderiv_cont.comp hcont_symm)
    have hsupp_prod : HasCompactSupport (fun p : ℝ × (Fin n → ℝ) => ev (fderiv ℝ g (e_pi.symm p))) := by
      have hcont_fwd : Continuous (e_pi : (Fin (n + 1) → ℝ) → ℝ × (Fin n → ℝ)) :=
        Continuous.prodMk (continuous_apply i) (continuous_pi fun k => continuous_apply (i.succAbove k))
      have hK : IsCompact (e_pi '' tsupport (fderiv ℝ g)) := hfderiv_supp.image hcont_fwd
      refine HasCompactSupport.of_support_subset_isCompact hK fun p hp => ?_
      refine ⟨e_pi.symm p, ?_, e_pi.apply_symm_apply p⟩
      by_contra hnot
      have h0 : fderiv ℝ g (e_pi.symm p) = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hp (by simp [ev, h0])
    exact hev_cont.integrable_of_hasCompactSupport hsupp_prod
  change ∫ p : ℝ × (Fin n → ℝ), _ ∂(volume.prod volume) = 0
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  have heq_t : ∀ t : ℝ,
      fderiv ℝ g (e_pi.symm (t, y)) (Pi.single i 1) =
        deriv (fun s : ℝ => g (i.insertNth (α := fun _ => ℝ) s y)) t := by
    intro t
    have h1 := hderiv_eq (i.insertNth (α := fun _ => ℝ) t y)
    have h2 : (i.insertNth (α := fun _ => ℝ) t y) i = t := Fin.insertNth_apply_same (α := fun _ => ℝ) i t y
    have h3 : (fun s => g (Function.update (i.insertNth (α := fun _ => ℝ) t y) i s)) =
        (fun s => g (i.insertNth (α := fun _ => ℝ) s y)) := by
      funext s; congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp [Fin.insertNth_apply_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.insertNth_apply_succAbove]
    change fderiv ℝ g (i.insertNth (α := fun _ => ℝ) t y) (Pi.single i 1) = _
    rw [h1, h2, h3]
  simp_rw [heq_t]
  have hline_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s y) := by
    refine contDiff_pi.2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simp only [Fin.insertNth_apply_same]; exact contDiff_id
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa [Fin.insertNth_apply_succAbove] using contDiff_const
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => g (i.insertNth (α := fun _ => ℝ) s y)) :=
    hg_smooth.comp hline_smooth
  have hφ_supp : HasCompactSupport (fun s : ℝ => g (i.insertNth (α := fun _ => ℝ) s y)) := by
    obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : Fin (n + 1) → ℝ)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun s hs => ?_
    have hmem : i.insertNth (α := fun _ => ℝ) s y ∈ Metric.closedBall (0 : Fin (n + 1) → ℝ) R :=
      hR (subset_tsupport g hs)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hle : ‖s‖ ≤ R := by
      calc ‖s‖ = ‖i.insertNth (α := fun _ => ℝ) s y i‖ := by rw [Fin.insertNth_apply_same]
        _ ≤ ‖i.insertNth (α := fun _ => ℝ) s y‖ := norm_le_pi_norm (i.insertNth (α := fun _ => ℝ) s y) i
        _ ≤ R := hmem
    rw [Real.norm_eq_abs] at hle
    exact abs_le.mp hle
  exact integral_deriv_eq_zero_of_compactSupport hφ_smooth hφ_supp

/-- Euclidean Stokes' theorem for smooth compactly supported `n`-forms on `Fin (n + 1) → ℝ`. -/
theorem integral_extDeriv_compactSupport_eq_zero {n : ℕ}
    (α : ChernWeil.Form (Fin (n + 1) → ℝ) n)
    (hα_smooth : ContDiff ℝ (⊤ : ℕ∞) α)
    (hα_supp : HasCompactSupport α) :
    ∫ x : Fin (n + 1) → ℝ, (ChernWeil.extDeriv α x) (fun i => Pi.single i 1) = 0 := by
  let std : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun i => Pi.single i 1
  let g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℂ := fun i x => α x (i.removeNth std)
  have hg_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i) := fun i =>
    (ContinuousAlternatingMap.apply ℝ (Fin (n + 1) → ℝ) ℂ (i.removeNth std)).contDiff.comp hα_smooth
  have hg_supp : ∀ i, HasCompactSupport (g i) := fun i =>
    hα_supp.comp_left (map_zero (ContinuousAlternatingMap.apply ℝ (Fin (n + 1) → ℝ) ℂ (i.removeNth std)))
  have hfderiv_g : ∀ i x,
      (fderiv ℝ α x (Pi.single i 1)) (i.removeNth std) = fderiv ℝ (g i) x (Pi.single i 1) := by
    intro i x
    let L : ContinuousAlternatingMap ℝ (Fin (n + 1) → ℝ) ℂ (Fin n) →L[ℝ] ℂ :=
      ContinuousAlternatingMap.apply ℝ (Fin (n + 1) → ℝ) ℂ (i.removeNth std)
    have h1 : HasFDerivAt (g i) (L.comp (fderiv ℝ α x)) x :=
      L.hasFDerivAt.comp x (hα_smooth.differentiable (by simp) x).hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hterm : ∀ x : Fin (n + 1) → ℝ,
      (ChernWeil.extDeriv α x) (fun i => Pi.single i 1) =
        ∑ i : Fin (n + 1), ((-1 : ℝ) ^ (i : ℕ)) • fderiv ℝ (g i) x (Pi.single i 1) := by
    intro x
    change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ α x) std = _
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hfderiv_g i x, zsmul_eq_mul, Complex.real_smul]
    push_cast
    rfl
  simp_rw [hterm]
  have hint_term : ∀ i : Fin (n + 1),
      Integrable (fun x : Fin (n + 1) → ℝ =>
        ((-1 : ℝ) ^ (i : ℕ)) • fderiv ℝ (g i) x (Pi.single i 1)) volume := by
    intro i
    let ev : ((Fin (n + 1) → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))
    have hcont : Continuous (fun x => ((-1 : ℝ) ^ (i : ℕ)) • ev (fderiv ℝ (g i) x)) :=
      (continuous_const_smul ((-1 : ℝ) ^ (i : ℕ))).comp
        (ev.continuous.comp ((hg_smooth i).continuous_fderiv (by simp)))
    have hsupp : HasCompactSupport (fun x => ((-1 : ℝ) ^ (i : ℕ)) • ev (fderiv ℝ (g i) x)) :=
      ((hasCompactSupport_fderiv (hg_supp i)).comp_left (map_zero ev)).comp_left (smul_zero _)
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint_term i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MeasureTheory.integral_smul, integral_partial_fderiv_eq_zero (g i) (hg_smooth i) (hg_supp i) i,
    smul_zero]

/-! ### 4. Smooth Partition of Unity on `Gr(k, k+m)` -/

private lemma continuous_chartPerm {k m : ℕ} (σ : Equiv.Perm (Fin (k + m))) :
    Continuous (chartPerm (k := k) (m := m) σ) := by
  refine Continuous.subtype_mk ?_ _
  exact (contDiff_conjGrVal (permUnitary σ)).continuous.comp (contDiff_chart0Val k m).continuous

private lemma continuousOn_chartInv {k m : ℕ} (σ : Equiv.Perm (Fin (k + m))) :
    ContinuousOn (fun P : Gr k (k + m) => chartInv σ P.1) (chartOpen σ) := by
  intro P hP
  have hconj : Continuous (fun Q : Gr k (k + m) => (permMat σ).conjTranspose * Q.1 * permMat σ) := by
    have heq : (fun Q : Gr k (k + m) => (permMat σ).conjTranspose * Q.1 * permMat σ) =
        fun Q => conjGrVal (permUnitary σ)⁻¹ Q.1 := by
      funext Q
      change (permMat σ).conjTranspose * Q.1 * permMat σ =
        CStarMatrix.ofMatrix ((permUnitary σ)⁻¹).1 * Q.1 *
          (CStarMatrix.ofMatrix ((permUnitary σ)⁻¹).1).conjTranspose
      have h1 : CStarMatrix.ofMatrix ((permUnitary σ)⁻¹).1 = (permMat σ).conjTranspose := rfl
      rw [h1]
      have h2 : (permMat σ).conjTranspose.conjTranspose = permMat σ := by
        ext i j; exact star_star _
      rw [h2]
    rw [heq]
    exact (contDiff_conjGrVal (permUnitary σ)⁻¹).continuous.comp continuous_subtype_val
  have hbot : Continuous (fun Q : Gr k (k + m) =>
      botLeftBlock ((permMat σ).conjTranspose * Q.1 * permMat σ)) := by
    have : FiniteDimensional ℂ (CSM (k + m) (k + m)) :=
      CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
    let L : CSM (k + m) (k + m) →L[ℂ] CSM m k :=
      LinearMap.toContinuousLinearMap
        { toFun := botLeftBlock, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact L.continuous.comp hconj
  have htop : Continuous (fun Q : Gr k (k + m) =>
      topLeftBlock ((permMat σ).conjTranspose * Q.1 * permMat σ)) :=
    (topLeftCLM k m).continuous.comp hconj
  obtain ⟨u, hu⟩ := hP
  have hinv_u : ContinuousAt Ring.inverse (u : CSM k k) :=
    (contDiffAt_ringInverse ℂ (n := (⊤ : ℕ∞)) u).continuousAt
  have hinv_at : ContinuousAt (fun Q : Gr k (k + m) =>
      Ring.inverse (topLeftBlock ((permMat σ).conjTranspose * Q.1 * permMat σ))) P :=
    (hu ▸ hinv_u : ContinuousAt Ring.inverse _).comp htop.continuousAt
  exact ((csm_bilin_mul m k k).continuous.continuousAt.comp
    (hbot.continuousAt.prodMk hinv_at)).continuousWithinAt

private lemma exists_chart_radius_coord {k m n : ℕ} (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m) :
    ∃ R : ℝ, 0 < R ∧ ∀ P : Gr k (k + m), ∃ σ : Equiv.Perm (Fin (k + m)),
      P ∈ chartOpen σ ∧ ‖e.symm (chartInv σ P.1)‖ < R := by
  let U : (Equiv.Perm (Fin (k + m)) × ℕ) → Set (Gr k (k + m)) :=
    fun p => { P ∈ chartOpen p.1 | ‖e.symm (chartInv p.1 P.1)‖ < (p.2 : ℝ) }
  have hU_open : ∀ p, IsOpen (U p) := fun p => by
    have hcont : ContinuousOn (fun P : Gr k (k + m) => ‖e.symm (chartInv p.1 P.1)‖) (chartOpen p.1) :=
      continuous_norm.comp_continuousOn (e.symm.continuous.comp_continuousOn (continuousOn_chartInv p.1))
    exact hcont.isOpen_inter_preimage (isOpen_chartOpen p.1) isOpen_Iio
  have hcover : (Set.univ : Set (Gr k (k + m))) ⊆ ⋃ p, U p := fun P _ => by
    obtain ⟨σ, hσ⟩ := chartOpen_cover P
    obtain ⟨N, hN⟩ := exists_nat_gt ‖e.symm (chartInv σ P.1)‖
    exact Set.mem_iUnion.mpr ⟨(σ, N), hσ, hN⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hcover
  let R : ℝ := max 1 ((t.sup Prod.snd : ℕ) : ℝ)
  refine ⟨R, by positivity, fun P => ?_⟩
  have hP : P ∈ ⋃ p ∈ t, U p := ht (Set.mem_univ P)
  simp only [Set.mem_iUnion, exists_prop] at hP
  obtain ⟨⟨σ, N⟩, hmem, hσ, hN⟩ := hP
  refine ⟨σ, hσ, lt_of_lt_of_le hN ?_⟩
  have hle : N ≤ t.sup Prod.snd := Finset.le_sup (f := Prod.snd) hmem
  exact le_trans (Nat.cast_le.mpr hle) (le_max_right 1 _)

private noncomputable def coordBump {n : ℕ} (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : Fin (n + 1) → ℝ) :=
  { rIn := R, rOut := R + 1, rIn_pos := hR, rIn_lt_rOut := by linarith }

private noncomputable def bumpGr {k m n : ℕ} (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R) (σ : Equiv.Perm (Fin (k + m))) (P : Gr k (k + m)) : ℝ :=
  open Classical in
  if P ∈ chartOpen σ then (coordBump (n := n) R hR) (e.symm (chartInv σ P.1)) else 0

private lemma bumpGr_nonneg {k m n : ℕ} (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R) (σ : Equiv.Perm (Fin (k + m))) (P : Gr k (k + m)) :
    0 ≤ bumpGr e R hR σ P := by
  classical
  unfold bumpGr
  split_ifs
  · exact (coordBump (n := n) R hR).nonneg
  · exact le_rfl

private lemma one_le_sum_bumpGr {k m n : ℕ} (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R)
    (hcov : ∀ P : Gr k (k + m), ∃ σ, P ∈ chartOpen σ ∧ ‖e.symm (chartInv σ P.1)‖ < R)
    (P : Gr k (k + m)) :
    1 ≤ ∑ σ : Equiv.Perm (Fin (k + m)), bumpGr e R hR σ P := by
  classical
  obtain ⟨σ, hσ, hlt⟩ := hcov P
  have h1 : bumpGr e R hR σ P = 1 := by
    unfold bumpGr
    simp only [hσ, ↓reduceIte]
    refine (coordBump (n := n) R hR).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hlt.le
  calc (1 : ℝ) = bumpGr e R hR σ P := h1.symm
    _ ≤ ∑ τ : Equiv.Perm (Fin (k + m)), bumpGr e R hR τ P :=
        Finset.single_le_sum (fun τ _ => bumpGr_nonneg e R hR τ P) (Finset.mem_univ σ)

private lemma contDiff_bumpGr_comp_chartPerm {k m n : ℕ} (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R) (σ τ : Equiv.Perm (Fin (k + m))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin (n + 1) → ℝ => bumpGr e R hR σ (chartPerm τ (e x))) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : chartPerm τ (e x) ∈ chartOpen σ
  · have hU_open : IsOpen { y : Fin (n + 1) → ℝ | chartPerm τ (e y) ∈ chartOpen σ } :=
      (isOpen_chartOpen σ).preimage ((continuous_chartPerm τ).comp e.continuous)
    have htrans_on : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y : Fin (n + 1) → ℝ => e.symm (chartInv σ (chartPermVal τ (e y))))
        { y | chartPerm τ (e y) ∈ chartOpen σ } :=
      e.symm.contDiff.comp_contDiffOn
        (((contDiffOn_transitionMap τ σ).of_le le_top).comp e.contDiff.contDiffOn (fun _ hy => hy))
    have htrans : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y : Fin (n + 1) → ℝ => e.symm (chartInv σ (chartPermVal τ (e y)))) x :=
      htrans_on.contDiffAt (hU_open.mem_nhds hx)
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y : Fin (n + 1) → ℝ => (coordBump (n := n) R hR) (e.symm (chartInv σ (chartPermVal τ (e y))))) x :=
      ((coordBump (n := n) R hR).contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp x htrans
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hx] with y hy
    unfold bumpGr
    simp only [hy, ↓reduceIte]
    rfl
  · let K : Set (Gr k (k + m)) :=
      (fun y => chartPerm σ (e y)) '' Metric.closedBall (0 : Fin (n + 1) → ℝ) (R + 1)
    have hK_closed : IsClosed K :=
      ((isCompact_closedBall (0 : Fin (n + 1) → ℝ) (R + 1)).image
        ((continuous_chartPerm σ).comp e.continuous)).isClosed
    have hx_notK : chartPerm τ (e x) ∉ K := by
      rintro ⟨y, _, hy⟩
      exact hx (hy ▸ chartPerm_mem_chartOpen σ (e y))
    have hV_open : IsOpen ((fun y => chartPerm τ (e y)) ⁻¹' Kᶜ) :=
      hK_closed.isOpen_compl.preimage ((continuous_chartPerm τ).comp e.continuous)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hV_open.mem_nhds hx_notK] with y hy
    unfold bumpGr
    split_ifs with hyσ
    · have hnot : e.symm (chartInv σ (chartPerm τ (e y)).1) ∉
          Metric.closedBall (0 : Fin (n + 1) → ℝ) (R + 1) := by
        intro hmem
        refine hy ⟨e.symm (chartInv σ (chartPerm τ (e y)).1), hmem, ?_⟩
        dsimp only
        rw [e.apply_symm_apply, chartPerm_chartInv σ hyσ]
      have hnot_ball : e.symm (chartInv σ (chartPerm τ (e y)).1) ∉
          Metric.ball (0 : Fin (n + 1) → ℝ) (R + 1) :=
        fun hb => hnot (Metric.ball_subset_closedBall hb)
      have hnot_supp : e.symm (chartInv σ (chartPerm τ (e y)).1) ∉
          Function.support (coordBump (n := n) R hR) := by
        rwa [(coordBump (n := n) R hR).support_eq]
      exact Function.notMem_support.mp hnot_supp
    · rfl

private noncomputable def pouGr {k m n : ℕ} (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R) (σ : Equiv.Perm (Fin (k + m))) (P : Gr k (k + m)) : ℝ :=
  bumpGr e R hR σ P / ∑ τ : Equiv.Perm (Fin (k + m)), bumpGr e R hR τ P

private lemma pouGr_nonneg {k m n : ℕ} (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R)
    (hcov : ∀ P : Gr k (k + m), ∃ σ, P ∈ chartOpen σ ∧ ‖e.symm (chartInv σ P.1)‖ < R)
    (σ : Equiv.Perm (Fin (k + m))) (P : Gr k (k + m)) :
    0 ≤ pouGr e R hR σ P :=
  div_nonneg (bumpGr_nonneg e R hR σ P) (le_trans zero_le_one (one_le_sum_bumpGr e R hR hcov P))

private lemma sum_pouGr {k m n : ℕ} (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R)
    (hcov : ∀ P : Gr k (k + m), ∃ σ, P ∈ chartOpen σ ∧ ‖e.symm (chartInv σ P.1)‖ < R)
    (P : Gr k (k + m)) :
    ∑ σ : Equiv.Perm (Fin (k + m)), pouGr e R hR σ P = 1 := by
  have hpos : 0 < ∑ τ : Equiv.Perm (Fin (k + m)), bumpGr e R hR τ P :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_bumpGr e R hR hcov P)
  simp only [pouGr, ← Finset.sum_div]
  exact div_self hpos.ne'

private lemma contDiff_pouGr_comp_chartPerm {k m n : ℕ} (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R)
    (hcov : ∀ P : Gr k (k + m), ∃ σ, P ∈ chartOpen σ ∧ ‖e.symm (chartInv σ P.1)‖ < R)
    (σ τ : Equiv.Perm (Fin (k + m))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin (n + 1) → ℝ => pouGr e R hR σ (chartPerm τ (e x))) := by
  refine (contDiff_bumpGr_comp_chartPerm e R hR σ τ).div ?_ (fun x => ?_)
  · exact ContDiff.sum fun ρ _ => contDiff_bumpGr_comp_chartPerm e R hR ρ τ
  · exact (lt_of_lt_of_le zero_lt_one (one_le_sum_bumpGr e R hR hcov (chartPerm τ (e x)))).ne'

private lemma tsupport_pouGr_comp_chartPerm_subset {k m n : ℕ} (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R) (σ τ : Equiv.Perm (Fin (k + m))) :
    tsupport (fun x : Fin (n + 1) → ℝ => pouGr e R hR σ (chartPerm τ (e x))) ⊆
      { x : Fin (n + 1) → ℝ | chartPerm τ (e x) ∈ chartOpen σ } := by
  classical
  let K : Set (Gr k (k + m)) :=
    (fun y => chartPerm σ (e y)) '' Metric.closedBall (0 : Fin (n + 1) → ℝ) (R + 1)
  have hK_closed : IsClosed K :=
    ((isCompact_closedBall (0 : Fin (n + 1) → ℝ) (R + 1)).image
      ((continuous_chartPerm σ).comp e.continuous)).isClosed
  have hpre_closed : IsClosed ((fun x => chartPerm τ (e x)) ⁻¹' K) :=
    hK_closed.preimage ((continuous_chartPerm τ).comp e.continuous)
  have hsupp_sub : Function.support (fun x => pouGr e R hR σ (chartPerm τ (e x))) ⊆
      (fun x => chartPerm τ (e x)) ⁻¹' K := by
    intro x hx
    have hb_ne : bumpGr e R hR σ (chartPerm τ (e x)) ≠ 0 := by
      intro h0; exact hx (by simp [pouGr, h0])
    have hmem_open : chartPerm τ (e x) ∈ chartOpen σ := by
      by_contra hnot
      exact hb_ne (by simp [bumpGr, hnot])
    have hmem_ball : e.symm (chartInv σ (chartPerm τ (e x)).1) ∈
        Metric.closedBall (0 : Fin (n + 1) → ℝ) (R + 1) := by
      have hne : (coordBump (n := n) R hR) (e.symm (chartInv σ (chartPerm τ (e x)).1)) ≠ 0 := by
        simpa [bumpGr, hmem_open] using hb_ne
      have : e.symm (chartInv σ (chartPerm τ (e x)).1) ∈ Function.support (coordBump (n := n) R hR) := hne
      rw [(coordBump (n := n) R hR).support_eq] at this
      exact Metric.ball_subset_closedBall this
    refine ⟨e.symm (chartInv σ (chartPerm τ (e x)).1), hmem_ball, ?_⟩
    dsimp only
    rw [e.apply_symm_apply, chartPerm_chartInv σ hmem_open]
  have hK_sub : (fun x => chartPerm τ (e x)) ⁻¹' K ⊆
      { x | chartPerm τ (e x) ∈ chartOpen σ } := by
    rintro x ⟨y, _, hy⟩
    dsimp only at hy
    change chartPerm τ (e x) ∈ chartOpen σ
    rw [← hy]
    exact chartPerm_mem_chartOpen σ (e y)
  exact (closure_minimal hsupp_sub hpre_closed).trans hK_sub

private lemma hasCompactSupport_pouGr_self {k m n : ℕ} (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R) (σ : Equiv.Perm (Fin (k + m))) :
    HasCompactSupport (fun x : Fin (n + 1) → ℝ => pouGr e R hR σ (chartPerm σ (e x))) := by
  classical
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin (n + 1) → ℝ) (R + 1)) fun x hx => ?_
  have hb_ne : bumpGr e R hR σ (chartPerm σ (e x)) ≠ 0 := by
    intro h0; exact hx (by simp [pouGr, h0])
  have hne : (coordBump (n := n) R hR) x ≠ 0 := by
    simpa [bumpGr, chartPerm_mem_chartOpen σ (e x), chartInv_chartPerm σ (e x), e.symm_apply_apply] using hb_ne
  have hmem : x ∈ Function.support (coordBump (n := n) R hR) := hne
  rw [(coordBump (n := n) R hR).support_eq] at hmem
  exact Metric.ball_subset_closedBall hmem

/-! ### 5. Helper Lemmas for `extDeriv` and Coordinate Change of Variables -/

private lemma extDeriv_finsetSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {p : ℕ} (ω : ι → ChernWeil.Form E p)
    (hω : ∀ i ∈ s, Differentiable ℝ (ω i)) (x : E) :
    ChernWeil.extDeriv (fun y => ∑ i ∈ s, ω i y) x =
      ∑ i ∈ s, ChernWeil.extDeriv (ω i) x := by
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (fun y => ∑ i ∈ s, ω i y) x) =
    ∑ i ∈ s, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (ω i) x)
  rw [fderiv_fun_sum (fun i hi => hω i hi x)]
  exact map_sum (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ (n := p)) _ s

private lemma pullbackForm_smul {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {p : ℕ}
    (f : E' → E) (c : E → ℝ) (ω : ChernWeil.Form E p) (x : E') :
    ChernWeil.pullbackForm f (fun y => c y • ω y) x =
      c (f x) • ChernWeil.pullbackForm f ω x := by
  ext v
  simp [ChernWeil.pullbackForm]

private lemma extDeriv_eq_zero_outside_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (ω : ChernWeil.Form E p) {x : E} (hx : x ∉ tsupport ω) :
    ChernWeil.extDeriv ω x = 0 := by
  have hev : ω =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport ω).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  change _root_.extDeriv ω x = 0
  rw [hev.extDeriv_eq]
  change ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (fun _ : E => (0 : ContinuousAlternatingMap ℝ E ℂ (Fin p))) x) = 0
  rw [fderiv_const_apply]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ (n := p))

private lemma tsupport_smul_form_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (c : E → ℝ) (ω : ChernWeil.Form E p) :
    tsupport (fun x => c x • ω x) ⊆ tsupport c :=
  closure_minimal (fun x hx => subset_tsupport _ fun h0 =>
    hx (show c x • ω x = 0 by rw [h0]; exact zero_smul ℝ (ω x))) (isClosed_tsupport _)

private lemma change_of_vars_coord {k m n : ℕ} (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (σ τ : Equiv.Perm (Fin (k + m)))
    (g : (Fin (n + 1) → ℝ) → ℂ)
    (hg_zero : ∀ y, chartPerm τ (e y) ∉ chartOpen σ → g y = 0) :
    ∫ y : Fin (n + 1) → ℝ, g y =
      ∫ x in { x : Fin (n + 1) → ℝ | chartPerm σ (e x) ∈ chartOpen τ },
        (((fderiv ℝ (fun z => e.symm (chartInv τ (chartPermVal σ (e z)))) x).toLinearMap.det : ℝ) : ℂ) *
          g (e.symm (chartInv τ (chartPermVal σ (e x)))) := by
  let Uστ : Set (Fin (n + 1) → ℝ) := { x | chartPerm σ (e x) ∈ chartOpen τ }
  let Uτσ : Set (Fin (n + 1) → ℝ) := { y | chartPerm τ (e y) ∈ chartOpen σ }
  let T : E_chart k m → E_chart k m := fun Z => chartInv τ (chartPermVal σ Z)
  let Tc : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => e.symm (T (e x))
  have hUστ_open : IsOpen Uστ := (isOpen_chartOpen τ).preimage ((continuous_chartPerm σ).comp e.continuous)
  have hTc_maps : Set.MapsTo Tc Uστ Uτσ := by
    intro x hx
    change chartPerm τ (e (e.symm (chartInv τ (chartPermVal σ (e x))))) ∈ chartOpen σ
    rw [e.apply_symm_apply]
    have hval : chartPermVal σ (e x) = (chartPerm σ (e x)).1 := rfl
    rw [hval, chartPerm_chartInv τ hx]
    exact chartPerm_mem_chartOpen σ (e x)
  have hTc_inj : Set.InjOn Tc Uστ := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have h1 : chartInv τ (chartPerm σ (e x₁)).1 = chartInv τ (chartPerm σ (e x₂)).1 :=
      e.symm.injective hEq
    have h2 : chartPerm σ (e x₁) = chartPerm σ (e x₂) := by
      rw [← chartPerm_chartInv τ hx₁, ← chartPerm_chartInv τ hx₂, h1]
    have h3 : e x₁ = e x₂ := by
      have := congrArg (fun P : Gr k (k + m) => chartInv σ P.1) h2
      simpa [chartInv_chartPerm] using this
    exact e.injective h3
  have hTc_image : Tc '' Uστ = Uτσ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hTc_maps hx
    · intro hy
      let x := e.symm (chartInv σ (chartPermVal τ (e y)))
      have hx : x ∈ Uστ := by
        change chartPerm σ (e x) ∈ chartOpen τ
        simp only [x, e.apply_symm_apply]
        have hval : chartPermVal τ (e y) = (chartPerm τ (e y)).1 := rfl
        rw [hval, chartPerm_chartInv σ hy]
        exact chartPerm_mem_chartOpen τ (e y)
      refine ⟨x, hx, ?_⟩
      change e.symm (chartInv τ (chartPermVal σ (e x))) = y
      simp only [x, e.apply_symm_apply]
      have hval1 : chartPermVal τ (e y) = (chartPerm τ (e y)).1 := rfl
      have hval2 : chartPermVal σ (chartInv σ (chartPerm τ (e y)).1) =
          (chartPerm σ (chartInv σ (chartPerm τ (e y)).1)).1 := rfl
      rw [hval1, hval2, chartPerm_chartInv σ hy, chartInv_chartPerm τ (e y), e.symm_apply_apply]
  have hTc_diff : ∀ x ∈ Uστ, HasFDerivWithinAt Tc (fderiv ℝ Tc x) Uστ x := by
    intro x hx
    have hT_open : IsOpen { Z : E_chart k m | chartPerm σ Z ∈ chartOpen τ } :=
      (isOpen_chartOpen τ).preimage (continuous_chartPerm σ)
    have hT_diff : DifferentiableAt ℝ T (e x) :=
      ((contDiffOn_transitionMap σ τ).contDiffAt (hT_open.mem_nhds hx)).differentiableAt (by simp)
    have hTc_at : DifferentiableAt ℝ Tc x :=
      e.symm.differentiableAt.comp x (hT_diff.comp x e.differentiableAt)
    exact hTc_at.hasFDerivAt.hasFDerivWithinAt
  have hdet_nonneg : ∀ x ∈ Uστ, 0 ≤ (fderiv ℝ Tc x).det := by
    intro x hx
    have hT_open : IsOpen { Z : E_chart k m | chartPerm σ Z ∈ chartOpen τ } :=
      (isOpen_chartOpen τ).preimage (continuous_chartPerm σ)
    have hT_cdiff : DifferentiableAt ℂ T (e x) :=
      (differentiableOn_transitionMap σ τ).differentiableAt (hT_open.mem_nhds hx)
    have hT_rdiff : DifferentiableAt ℝ T (e x) := hT_cdiff.restrictScalars ℝ
    have hfderiv_Tc : fderiv ℝ Tc x =
        e.symm.toContinuousLinearMap.comp ((fderiv ℝ T (e x)).comp e.toContinuousLinearMap) := by
      have h1 : HasFDerivAt (fun z => T (e z)) ((fderiv ℝ T (e x)).comp e.toContinuousLinearMap) x :=
        hT_rdiff.hasFDerivAt.comp x e.hasFDerivAt
      exact (e.symm.hasFDerivAt.comp x h1).fderiv
    change 0 ≤ (fderiv ℝ Tc x).toLinearMap.det
    rw [hfderiv_Tc]
    have hconj : (e.symm.toContinuousLinearMap.comp ((fderiv ℝ T (e x)).comp e.toContinuousLinearMap)).toLinearMap =
        e.symm.toLinearEquiv.toLinearMap ∘ₗ (fderiv ℝ T (e x)).toLinearMap ∘ₗ
          e.symm.toLinearEquiv.symm.toLinearMap :=
      LinearMap.ext fun _ => rfl
    rw [hconj, LinearMap.det_conj]
    have hrest : fderiv ℝ T (e x) = (fderiv ℂ T (e x)).restrictScalars ℝ :=
      hT_cdiff.fderiv_restrictScalars ℝ
    rw [hrest]
    have : FiniteDimensional ℂ (E_chart k m) := CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
    exact det_restrictScalars_nonneg (fderiv ℂ T (e x)).toLinearMap
  have hzero_compl : ∀ y ∈ Uτσᶜ, g y = 0 := fun y hy => hg_zero y hy
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl]
  rw [← hTc_image]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hUστ_open.measurableSet hTc_diff hTc_inj g]
  refine MeasureTheory.setIntegral_congr_fun hUστ_open.measurableSet fun x hx => ?_
  rw [abs_of_nonneg (hdet_nonneg x hx), Complex.real_smul]

/-! ### 6. Main Theorem: Stokes Contradiction for Exact Positive Top-Degree Forms -/

private lemma stokes_pair_change_of_vars {k m n : ℕ}
    (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R)
    (hcov : ∀ P : Gr k (k + m), ∃ σ, P ∈ chartOpen σ ∧ ‖e.symm (chartInv σ P.1)‖ < R)
    (η : Equiv.Perm (Fin (k + m)) → ChernWeil.Form (E_chart k m) n)
    (hη_smooth : ∀ σ, ContDiff ℝ (⊤ : ℕ∞) (η σ))
    (hη_compat : ∀ σ τ Z, chartPerm τ Z ∈ chartOpen σ →
      η τ Z = ChernWeil.pullbackForm (fun W => chartInv σ (chartPermVal τ W)) (η σ) Z)
    (σ τ : Equiv.Perm (Fin (k + m))) :
    ∫ x : Fin (n + 1) → ℝ,
      (pouGr e R hR σ (chartPerm σ (e x)) : ℂ) *
        (ChernWeil.extDeriv (fun z => pouGr e R hR τ (chartPerm σ (e z)) • ChernWeil.pullbackForm e (η σ) z) x)
          (fun i => Pi.single i 1) =
    ∫ y : Fin (n + 1) → ℝ,
      (pouGr e R hR σ (chartPerm τ (e y)) : ℂ) *
        (ChernWeil.extDeriv (fun z => pouGr e R hR τ (chartPerm τ (e z)) • ChernWeil.pullbackForm e (η τ) z) y)
          (fun i => Pi.single i 1) := by
  let std : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun i => Pi.single i 1
  let ψ : Equiv.Perm (Fin (k + m)) → Equiv.Perm (Fin (k + m)) → (Fin (n + 1) → ℝ) → ℝ :=
    fun ρ₁ ρ₂ x => pouGr e R hR ρ₁ (chartPerm ρ₂ (e x))
  let η' : Equiv.Perm (Fin (k + m)) → ChernWeil.Form (Fin (n + 1) → ℝ) n :=
    fun ρ => ChernWeil.pullbackForm e (η ρ)
  let α₁ : ChernWeil.Form (Fin (n + 1) → ℝ) n := fun z => ψ τ σ z • η' σ z
  let α₂ : ChernWeil.Form (Fin (n + 1) → ℝ) n := fun z => ψ τ τ z • η' τ z
  let Uστ : Set (Fin (n + 1) → ℝ) := { x | chartPerm σ (e x) ∈ chartOpen τ }
  let Uτσ : Set (Fin (n + 1) → ℝ) := { y | chartPerm τ (e y) ∈ chartOpen σ }
  let Tc : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun x => e.symm (chartInv τ (chartPermVal σ (e x)))
  have hUστ_open : IsOpen Uστ :=
    (isOpen_chartOpen τ).preimage ((continuous_chartPerm σ).comp e.continuous)
  have hUτσ_open : IsOpen Uτσ :=
    (isOpen_chartOpen σ).preimage ((continuous_chartPerm τ).comp e.continuous)
  have hη'_smooth : ∀ ρ, ContDiff ℝ (⊤ : ℕ∞) (η' ρ) := fun ρ =>
    contDiffOn_univ.mp (ChernWeil.pullback_isSmoothOn (Ω' := Set.univ) (Ω := Set.univ)
      isOpen_univ e.contDiff.contDiffOn (mapsTo_univ _ _) (hη_smooth ρ).contDiffOn)
  have hα₂_smooth : ContDiff ℝ (⊤ : ℕ∞) α₂ :=
    (contDiff_pouGr_comp_chartPerm e R hR hcov τ τ).smul (hη'_smooth τ)
  have hTc_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Tc Uστ :=
    e.symm.contDiff.comp_contDiffOn
      (((contDiffOn_transitionMap σ τ).of_le le_top).comp e.contDiff.contDiffOn (fun _ hx => hx))
  have hTc_maps : Set.MapsTo Tc Uστ Uτσ := by
    intro x hx
    change chartPerm τ (e (Tc x)) ∈ chartOpen σ
    simp only [Tc, e.apply_symm_apply]
    have hval : chartPermVal σ (e x) = (chartPerm σ (e x)).1 := rfl
    rw [hval, chartPerm_chartInv τ hx]
    exact chartPerm_mem_chartOpen σ (e x)
  have hα_compat : ∀ x ∈ Uστ, α₁ x = ChernWeil.pullbackForm Tc α₂ x := by
    intro x hx
    have hchart_eq : chartPerm τ (e (Tc x)) = chartPerm σ (e x) := by
      simp only [Tc, e.apply_symm_apply]
      have hval : chartPermVal σ (e x) = (chartPerm σ (e x)).1 := rfl
      rw [hval, chartPerm_chartInv τ hx]
    have hψ_eq : ψ τ τ (Tc x) = ψ τ σ x := by simp only [ψ, hchart_eq]
    have hη'_eq : η' σ x = ChernWeil.pullbackForm Tc (η' τ) x := by
      have hT_open : IsOpen { Z : E_chart k m | chartPerm σ Z ∈ chartOpen τ } :=
        (isOpen_chartOpen τ).preimage (continuous_chartPerm σ)
      have hT_diff : DifferentiableAt ℝ (fun W => chartInv τ (chartPermVal σ W)) (e x) :=
        ((contDiffOn_transitionMap σ τ).contDiffAt (hT_open.mem_nhds hx)).differentiableAt (by simp)
      have h1 : η' σ x = ChernWeil.pullbackForm e
          (ChernWeil.pullbackForm (fun W => chartInv τ (chartPermVal σ W)) (η τ)) x := by
        ext v
        change η σ (e x) (fun i => fderiv ℝ e x (v i)) = _
        rw [hη_compat τ σ (e x) hx]
        rfl
      have h2 : ChernWeil.pullbackForm e
          (ChernWeil.pullbackForm (fun W => chartInv τ (chartPermVal σ W)) (η τ)) x =
          ChernWeil.pullbackForm ((fun W => chartInv τ (chartPermVal σ W)) ∘ e) (η τ) x :=
        (ChernWeil.pullback_comp (η τ) e.differentiableAt hT_diff).symm
      have hTc_eq_comp : e ∘ Tc = (fun W => chartInv τ (chartPermVal σ W)) ∘ e := by
        ext z; simp [Tc]
      have hTc_diff : DifferentiableAt ℝ Tc x :=
        e.symm.differentiableAt.comp x (hT_diff.comp x e.differentiableAt)
      have h3 : ChernWeil.pullbackForm Tc (η' τ) x =
          ChernWeil.pullbackForm (e ∘ Tc) (η τ) x :=
        (ChernWeil.pullback_comp (η τ) hTc_diff e.differentiableAt).symm
      rw [h1, h2, h3, hTc_eq_comp]
    change ψ τ σ x • η' σ x = ChernWeil.pullbackForm Tc (fun z => ψ τ τ z • η' τ z) x
    rw [pullbackForm_smul, hψ_eq, ← hη'_eq]
  have hdα_compat : ∀ x ∈ Uστ,
      ChernWeil.extDeriv α₁ x = ChernWeil.pullbackForm Tc (ChernWeil.extDeriv α₂) x := by
    intro x hx
    have hev : α₁ =ᶠ[𝓝 x] ChernWeil.pullbackForm Tc α₂ := by
      filter_upwards [hUστ_open.mem_nhds hx] with z hz
      exact hα_compat z hz
    have h1 : ChernWeil.extDeriv α₁ x = ChernWeil.extDeriv (ChernWeil.pullbackForm Tc α₂) x :=
      hev.extDeriv_eq
    rw [h1]
    exact ChernWeil.extDeriv_pullback hUστ_open hUτσ_open hTc_smooth hTc_maps
      hα₂_smooth.contDiffOn x hx
  have hdα₁_zero : ∀ x, x ∉ Uστ → ChernWeil.extDeriv α₁ x = 0 := by
    intro x hx
    apply extDeriv_eq_zero_outside_tsupport α₁
    intro hmem
    exact hx (tsupport_pouGr_comp_chartPerm_subset e R hR τ σ (tsupport_smul_form_subset (ψ τ σ) (η' σ) hmem))
  let g : (Fin (n + 1) → ℝ) → ℂ := fun y => (ψ σ τ y : ℂ) * (ChernWeil.extDeriv α₂ y) std
  have hg_zero : ∀ y, chartPerm τ (e y) ∉ chartOpen σ → g y = 0 := by
    intro y hy
    have hψ0 : ψ σ τ y = 0 := image_eq_zero_of_notMem_tsupport
      (fun hm => hy (tsupport_pouGr_comp_chartPerm_subset e R hR σ τ hm))
    simp [g, hψ0]
  have hch := change_of_vars_coord e σ τ g hg_zero
  change ∫ x : Fin (n + 1) → ℝ, (ψ σ σ x : ℂ) * (ChernWeil.extDeriv α₁ x) std =
    ∫ y : Fin (n + 1) → ℝ, g y
  have hL_set : ∫ x : Fin (n + 1) → ℝ, (ψ σ σ x : ℂ) * (ChernWeil.extDeriv α₁ x) std =
      ∫ x in Uστ, (ψ σ σ x : ℂ) * (ChernWeil.extDeriv α₁ x) std := by
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [hdα₁_zero x hx]
    simp
  rw [hL_set, hch]
  refine MeasureTheory.setIntegral_congr_fun hUστ_open.measurableSet fun x hx => ?_
  have hchart_eq : chartPerm τ (e (Tc x)) = chartPerm σ (e x) := by
    simp only [Tc, e.apply_symm_apply]
    have hval : chartPermVal σ (e x) = (chartPerm σ (e x)).1 := rfl
    rw [hval, chartPerm_chartInv τ hx]
  have hψ_eq : ψ σ τ (Tc x) = ψ σ σ x := by simp only [ψ, hchart_eq]
  rw [hdα_compat x hx]
  let bPi : Module.Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ) := Pi.basisFun ℝ (Fin (n + 1))
  have hbPi_eq : (bPi : Fin (n + 1) → (Fin (n + 1) → ℝ)) = std := by
    ext i j; simp [bPi, std]
  have hpb := pullbackForm_top_apply bPi (ChernWeil.extDeriv α₂) Tc x
  rw [hbPi_eq] at hpb
  rw [hpb]
  change (ψ σ σ x : ℂ) * ((((fderiv ℝ Tc x).toLinearMap.det : ℝ) : ℂ) * (ChernWeil.extDeriv α₂ (Tc x)) std) =
    (((fderiv ℝ Tc x).toLinearMap.det : ℝ) : ℂ) * ((ψ σ τ (Tc x) : ℂ) * (ChernWeil.extDeriv α₂ (Tc x)) std)
  rw [hψ_eq]
  ring

private lemma integrable_pou_extDeriv {k m n : ℕ}
    (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m) (R : ℝ) (hR : 0 < R)
    (hcov : ∀ P : Gr k (k + m), ∃ σ, P ∈ chartOpen σ ∧ ‖e.symm (chartInv σ P.1)‖ < R)
    (η : Equiv.Perm (Fin (k + m)) → ChernWeil.Form (E_chart k m) n)
    (hη_smooth : ∀ σ, ContDiff ℝ (⊤ : ℕ∞) (η σ))
    (ρ₁ ρ₂ ρ₃ : Equiv.Perm (Fin (k + m)))
    (hself : ρ₁ = ρ₃ ∨ ρ₂ = ρ₃) :
    Integrable (fun x : Fin (n + 1) → ℝ =>
      (pouGr e R hR ρ₁ (chartPerm ρ₃ (e x)) : ℂ) *
        (ChernWeil.extDeriv (fun z => pouGr e R hR ρ₂ (chartPerm ρ₃ (e z)) • ChernWeil.pullbackForm e (η ρ₃) z) x)
          (fun i => Pi.single i 1)) volume := by
  have hη'_smooth : ContDiff ℝ (⊤ : ℕ∞) (ChernWeil.pullbackForm e (η ρ₃)) :=
    contDiffOn_univ.mp (ChernWeil.pullback_isSmoothOn (Ω' := Set.univ) (Ω := Set.univ)
      isOpen_univ e.contDiff.contDiffOn (mapsTo_univ _ _) (hη_smooth ρ₃).contDiffOn)
  have hd : ContDiff ℝ (⊤ : ℕ∞) (ChernWeil.extDeriv
      (fun z => pouGr e R hR ρ₂ (chartPerm ρ₃ (e z)) • ChernWeil.pullbackForm e (η ρ₃) z)) :=
    contDiffOn_univ.mp (ChernWeil.extDeriv_isSmoothOn isOpen_univ
      ((contDiff_pouGr_comp_chartPerm e R hR hcov ρ₂ ρ₃).smul hη'_smooth).contDiffOn)
  have hcont : Continuous (fun x =>
      (pouGr e R hR ρ₁ (chartPerm ρ₃ (e x)) : ℂ) *
        (ChernWeil.extDeriv (fun z => pouGr e R hR ρ₂ (chartPerm ρ₃ (e z)) • ChernWeil.pullbackForm e (η ρ₃) z) x)
          (fun i => Pi.single i 1)) :=
    (Complex.continuous_ofReal.comp (contDiff_pouGr_comp_chartPerm e R hR hcov ρ₁ ρ₃).continuous).mul
      ((ContinuousAlternatingMap.apply ℝ (Fin (n + 1) → ℝ) ℂ (fun i => Pi.single i 1)).continuous.comp hd.continuous)
  rcases hself with rfl | rfl
  · exact hcont.integrable_of_hasCompactSupport
      (((hasCompactSupport_pouGr_self e R hR ρ₁).comp_left Complex.ofReal_zero).mul_right)
  · refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_pouGr_self e R hR ρ₂) fun y hy => ?_)
    by_contra hnot
    have hnot_α : y ∉ tsupport
        (fun z => pouGr e R hR ρ₂ (chartPerm ρ₂ (e z)) • ChernWeil.pullbackForm e (η ρ₂) z) :=
      fun hm => hnot (tsupport_smul_form_subset (fun z => pouGr e R hR ρ₂ (chartPerm ρ₂ (e z))) _ hm)
    have hd0 := extDeriv_eq_zero_outside_tsupport
      (fun z => pouGr e R hR ρ₂ (chartPerm ρ₂ (e z)) • ChernWeil.pullbackForm e (η ρ₂) z) hnot_α
    exact hy (by simp [hd0])

private lemma stokes_split_sum_left {k m n : ℕ}
    (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R)
    (hcov : ∀ P : Gr k (k + m), ∃ σ, P ∈ chartOpen σ ∧ ‖e.symm (chartInv σ P.1)‖ < R)
    (η : Equiv.Perm (Fin (k + m)) → ChernWeil.Form (E_chart k m) n)
    (hη_smooth : ∀ σ, ContDiff ℝ (⊤ : ℕ∞) (η σ))
    (σ : Equiv.Perm (Fin (k + m))) :
    (∫ x : Fin (n + 1) → ℝ,
      (pouGr e R hR σ (chartPerm σ (e x)) : ℂ) *
        (ChernWeil.extDeriv (ChernWeil.pullbackForm e (η σ)) x) (fun i => Pi.single i 1)) =
    ∑ τ : Equiv.Perm (Fin (k + m)),
      ∫ x : Fin (n + 1) → ℝ,
        (pouGr e R hR σ (chartPerm σ (e x)) : ℂ) *
          (ChernWeil.extDeriv (fun z => pouGr e R hR τ (chartPerm σ (e z)) • ChernWeil.pullbackForm e (η σ) z) x)
            (fun i => Pi.single i 1) := by
  have hη'_smooth : ContDiff ℝ (⊤ : ℕ∞) (ChernWeil.pullbackForm e (η σ)) :=
    contDiffOn_univ.mp (ChernWeil.pullback_isSmoothOn (Ω' := Set.univ) (Ω := Set.univ)
      isOpen_univ e.contDiff.contDiffOn (mapsTo_univ _ _) (hη_smooth σ).contDiffOn)
  have hfun : ChernWeil.pullbackForm e (η σ) = fun y => ∑ τ : Equiv.Perm (Fin (k + m)),
      pouGr e R hR τ (chartPerm σ (e y)) • ChernWeil.pullbackForm e (η σ) y := by
    funext y
    rw [← Finset.sum_smul, sum_pouGr e R hR hcov, one_smul]
  have heq : (fun x : Fin (n + 1) → ℝ =>
      (pouGr e R hR σ (chartPerm σ (e x)) : ℂ) *
        (ChernWeil.extDeriv (ChernWeil.pullbackForm e (η σ)) x) (fun i => Pi.single i 1)) =
      fun x => ∑ τ : Equiv.Perm (Fin (k + m)),
        (pouGr e R hR σ (chartPerm σ (e x)) : ℂ) *
          (ChernWeil.extDeriv (fun z => pouGr e R hR τ (chartPerm σ (e z)) • ChernWeil.pullbackForm e (η σ) z) x)
            (fun i => Pi.single i 1) := by
    funext x
    have hd : ChernWeil.extDeriv (ChernWeil.pullbackForm e (η σ)) x =
        ∑ τ : Equiv.Perm (Fin (k + m)),
          ChernWeil.extDeriv (fun z => pouGr e R hR τ (chartPerm σ (e z)) • ChernWeil.pullbackForm e (η σ) z) x := by
      conv_lhs => rw [hfun]
      exact extDeriv_finsetSum Finset.univ
        (fun τ z => pouGr e R hR τ (chartPerm σ (e z)) • ChernWeil.pullbackForm e (η σ) z)
        (fun τ _ => ((contDiff_pouGr_comp_chartPerm e R hR hcov τ σ).smul hη'_smooth).differentiable (by simp)) x
    rw [hd, ContinuousAlternatingMap.sum_apply, Finset.mul_sum]
  rw [heq]
  exact MeasureTheory.integral_finsetSum Finset.univ
    (fun τ _ => integrable_pou_extDeriv e R hR hcov η hη_smooth σ τ σ (Or.inl rfl))

private lemma stokes_sum_right_eq_zero {k m n : ℕ}
    (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R)
    (hcov : ∀ P : Gr k (k + m), ∃ σ, P ∈ chartOpen σ ∧ ‖e.symm (chartInv σ P.1)‖ < R)
    (η : Equiv.Perm (Fin (k + m)) → ChernWeil.Form (E_chart k m) n)
    (hη_smooth : ∀ σ, ContDiff ℝ (⊤ : ℕ∞) (η σ))
    (τ : Equiv.Perm (Fin (k + m))) :
    (∑ σ : Equiv.Perm (Fin (k + m)),
      ∫ y : Fin (n + 1) → ℝ,
        (pouGr e R hR σ (chartPerm τ (e y)) : ℂ) *
          (ChernWeil.extDeriv (fun z => pouGr e R hR τ (chartPerm τ (e z)) • ChernWeil.pullbackForm e (η τ) z) y)
            (fun i => Pi.single i 1)) = 0 := by
  rw [← MeasureTheory.integral_finsetSum Finset.univ
    (fun σ _ => integrable_pou_extDeriv e R hR hcov η hη_smooth σ τ τ (Or.inr rfl))]
  have hsum_y : (fun y : Fin (n + 1) → ℝ => ∑ σ : Equiv.Perm (Fin (k + m)),
      (pouGr e R hR σ (chartPerm τ (e y)) : ℂ) *
        (ChernWeil.extDeriv (fun z => pouGr e R hR τ (chartPerm τ (e z)) • ChernWeil.pullbackForm e (η τ) z) y)
          (fun i => Pi.single i 1)) =
      fun y => (ChernWeil.extDeriv (fun z => pouGr e R hR τ (chartPerm τ (e z)) • ChernWeil.pullbackForm e (η τ) z) y)
        (fun i => Pi.single i 1) := by
    funext y
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_pouGr e R hR hcov, Complex.ofReal_one, one_mul]
  rw [hsum_y]
  have hη'_smooth : ContDiff ℝ (⊤ : ℕ∞) (ChernWeil.pullbackForm e (η τ)) :=
    contDiffOn_univ.mp (ChernWeil.pullback_isSmoothOn (Ω' := Set.univ) (Ω := Set.univ)
      isOpen_univ e.contDiff.contDiffOn (mapsTo_univ _ _) (hη_smooth τ).contDiffOn)
  have hα_supp : HasCompactSupport
      (fun z => pouGr e R hR τ (chartPerm τ (e z)) • ChernWeil.pullbackForm e (η τ) z) :=
    HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_pouGr_self e R hR τ)
      (fun z hz => tsupport_smul_form_subset (fun w => pouGr e R hR τ (chartPerm τ (e w))) _ (subset_tsupport _ hz))
  exact integral_extDeriv_compactSupport_eq_zero
    (fun z => pouGr e R hR τ (chartPerm τ (e z)) • ChernWeil.pullbackForm e (η τ) z)
    ((contDiff_pouGr_comp_chartPerm e R hR hcov τ τ).smul hη'_smooth)
    hα_supp

private lemma stokes_global_integral_eq_zero {k m n : ℕ}
    (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m) (R : ℝ) (hR : 0 < R)
    (hcov : ∀ P : Gr k (k + m), ∃ σ, P ∈ chartOpen σ ∧ ‖e.symm (chartInv σ P.1)‖ < R)
    (η : Equiv.Perm (Fin (k + m)) → ChernWeil.Form (E_chart k m) n)
    (hη_smooth : ∀ σ, ContDiff ℝ (⊤ : ℕ∞) (η σ))
    (hη_compat : ∀ σ τ Z, chartPerm τ Z ∈ chartOpen σ →
      η τ Z = ChernWeil.pullbackForm (fun W => chartInv σ (chartPermVal τ W)) (η σ) Z) :
    (∑ σ : Equiv.Perm (Fin (k + m)),
      ∫ x : Fin (n + 1) → ℝ,
        (pouGr e R hR σ (chartPerm σ (e x)) : ℂ) *
          (ChernWeil.extDeriv (ChernWeil.pullbackForm e (η σ)) x) (fun i => Pi.single i 1)) = 0 := by
  rw [Finset.sum_congr rfl fun σ _ => stokes_split_sum_left e R hR hcov η hη_smooth σ,
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
      stokes_pair_change_of_vars e R hR hcov η hη_smooth hη_compat σ τ,
    Finset.sum_comm]
  exact Finset.sum_eq_zero fun τ _ => stokes_sum_right_eq_zero e R hR hcov η hη_smooth τ

private lemma stokes_global_integral_re_pos {k m n : ℕ}
    (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E_chart k m)
    (R : ℝ) (hR : 0 < R)
    (hcov : ∀ P : Gr k (k + m), ∃ σ, P ∈ chartOpen σ ∧ ‖e.symm (chartInv σ P.1)‖ < R)
    (η : Equiv.Perm (Fin (k + m)) → ChernWeil.Form (E_chart k m) n)
    (hη_smooth : ∀ σ, ContDiff ℝ (⊤ : ℕ∞) (η σ))
    (hpos' : ∀ σ x, 0 < ((ChernWeil.extDeriv (ChernWeil.pullbackForm e (η σ)) x)
      (fun i => Pi.single i 1)).re) :
    0 < (∑ σ : Equiv.Perm (Fin (k + m)),
      ∫ x : Fin (n + 1) → ℝ,
        (pouGr e R hR σ (chartPerm σ (e x)) : ℂ) *
          (ChernWeil.extDeriv (ChernWeil.pullbackForm e (η σ)) x) (fun i => Pi.single i 1)).re := by
  let std : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun i => Pi.single i 1
  let ψ : Equiv.Perm (Fin (k + m)) → (Fin (n + 1) → ℝ) → ℝ :=
    fun σ x => pouGr e R hR σ (chartPerm σ (e x))
  let η' : Equiv.Perm (Fin (k + m)) → ChernWeil.Form (Fin (n + 1) → ℝ) n :=
    fun σ => ChernWeil.pullbackForm e (η σ)
  have hη'_smooth : ∀ σ, ContDiff ℝ (⊤ : ℕ∞) (η' σ) := fun σ =>
    contDiffOn_univ.mp (ChernWeil.pullback_isSmoothOn (Ω' := Set.univ) (Ω := Set.univ)
      isOpen_univ e.contDiff.contDiffOn (mapsTo_univ _ _) (hη_smooth σ).contDiffOn)
  have hψ_smooth : ∀ σ, ContDiff ℝ (⊤ : ℕ∞) (ψ σ) :=
    fun σ => contDiff_pouGr_comp_chartPerm e R hR hcov σ σ
  have hψ_nonneg : ∀ σ x, 0 ≤ ψ σ x :=
    fun σ x => pouGr_nonneg e R hR hcov σ (chartPerm σ (e x))
  have hψ_supp : ∀ σ, HasCompactSupport (ψ σ) := fun σ =>
    hasCompactSupport_pouGr_self e R hR σ
  let F : Equiv.Perm (Fin (k + m)) → (Fin (n + 1) → ℝ) → ℝ :=
    fun σ x => ψ σ x * ((ChernWeil.extDeriv (η' σ) x) std).re
  have hF_nonneg : ∀ σ x, 0 ≤ F σ x := fun σ x =>
    mul_nonneg (hψ_nonneg σ x) (hpos' σ x).le
  have hF_cont : ∀ σ, Continuous (F σ) := fun σ => by
    have hd : ContDiff ℝ (⊤ : ℕ∞) (ChernWeil.extDeriv (η' σ)) :=
      contDiffOn_univ.mp (ChernWeil.extDeriv_isSmoothOn isOpen_univ (hη'_smooth σ).contDiffOn)
    have h2 : Continuous (fun x => ((ChernWeil.extDeriv (η' σ) x) std).re) :=
      Complex.continuous_re.comp
        ((ContinuousAlternatingMap.apply ℝ (Fin (n + 1) → ℝ) ℂ std).continuous.comp hd.continuous)
    exact (hψ_smooth σ).continuous.mul h2
  have hF_int : ∀ σ, Integrable (F σ) volume := fun σ =>
    (hF_cont σ).integrable_of_hasCompactSupport ((hψ_supp σ).mul_right)
  have hIre : (∑ σ : Equiv.Perm (Fin (k + m)),
        ∫ x : Fin (n + 1) → ℝ, (ψ σ x : ℂ) * (ChernWeil.extDeriv (η' σ) x) std).re =
      ∑ σ : Equiv.Perm (Fin (k + m)), ∫ x : Fin (n + 1) → ℝ, F σ x := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hint_c : Integrable (fun x => (ψ σ x : ℂ) * (ChernWeil.extDeriv (η' σ) x) std) volume := by
      have hd : ContDiff ℝ (⊤ : ℕ∞) (ChernWeil.extDeriv (η' σ)) :=
        contDiffOn_univ.mp (ChernWeil.extDeriv_isSmoothOn isOpen_univ (hη'_smooth σ).contDiffOn)
      have hcont : Continuous (fun x => (ψ σ x : ℂ) * (ChernWeil.extDeriv (η' σ) x) std) :=
        (Complex.continuous_ofReal.comp (hψ_smooth σ).continuous).mul
          ((ContinuousAlternatingMap.apply ℝ (Fin (n + 1) → ℝ) ℂ std).continuous.comp hd.continuous)
      exact hcont.integrable_of_hasCompactSupport
        (((hψ_supp σ).comp_left Complex.ofReal_zero).mul_right)
    have hcomm := Complex.reCLM.integral_comp_comm hint_c
    change Complex.reCLM (∫ x, (ψ σ x : ℂ) * (ChernWeil.extDeriv (η' σ) x) std) = _
    rw [← hcomm]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [F, Complex.reCLM_apply]
  change 0 < (∑ σ : Equiv.Perm (Fin (k + m)),
      ∫ x : Fin (n + 1) → ℝ, (ψ σ x : ℂ) * (ChernWeil.extDeriv (η' σ) x) std).re
  rw [hIre]
  let P₀ : Gr k (k + m) := chart0 k m 0
  have hex_σ : ∃ σ₀ : Equiv.Perm (Fin (k + m)), 0 < pouGr e R hR σ₀ P₀ := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ σ : Equiv.Perm (Fin (k + m)), pouGr e R hR σ P₀ ≤ 0 :=
      Finset.sum_nonpos fun σ _ => hall σ
    have hsum1 : ∑ σ : Equiv.Perm (Fin (k + m)), pouGr e R hR σ P₀ = 1 := sum_pouGr e R hR hcov P₀
    linarith
  obtain ⟨σ₀, hσ₀_pos⟩ := hex_σ
  have hP₀_open : P₀ ∈ chartOpen σ₀ := by
    by_contra hnot
    have h0 : pouGr e R hR σ₀ P₀ = 0 := by simp [pouGr, bumpGr, hnot]
    linarith
  let x₀ : Fin (n + 1) → ℝ := e.symm (chartInv σ₀ P₀.1)
  have hF_pos : 0 < F σ₀ x₀ := by
    have hchart : chartPerm σ₀ (e x₀) = P₀ := by
      simp only [x₀, e.apply_symm_apply]
      exact chartPerm_chartInv σ₀ hP₀_open
    have hψ_pos : 0 < ψ σ₀ x₀ := by simpa [ψ, hchart] using hσ₀_pos
    exact mul_pos hψ_pos (hpos' σ₀ x₀)
  have hball : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball x₀ δ, F σ₀ x₀ / 2 ≤ F σ₀ x := by
    have hhalf : F σ₀ x₀ / 2 < F σ₀ x₀ := by linarith
    have hnhds : { x | F σ₀ x₀ / 2 < F σ₀ x } ∈ 𝓝 x₀ :=
      (isOpen_lt continuous_const (hF_cont σ₀)).mem_nhds hhalf
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
    exact ⟨δ, hδ, fun x hx => (hsub hx).le⟩
  obtain ⟨δ, hδ, hge⟩ := hball
  have hint_σ₀_pos : 0 < ∫ x : Fin (n + 1) → ℝ, F σ₀ x := by
    have h1 : ∫ x in Metric.ball x₀ δ, (F σ₀ x₀ / 2) ≤ ∫ x in Metric.ball x₀ δ, F σ₀ x :=
      MeasureTheory.setIntegral_mono_on
        (integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne))
        (hF_int σ₀).integrableOn Metric.isOpen_ball.measurableSet hge
    have h2 : ∫ x in Metric.ball x₀ δ, F σ₀ x ≤ ∫ x : Fin (n + 1) → ℝ, F σ₀ x :=
      MeasureTheory.setIntegral_le_integral (hF_int σ₀)
        (Filter.Eventually.of_forall (hF_nonneg σ₀))
    have hvol_pos : 0 < (volume (Metric.ball x₀ δ)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hδ).ne'
        MeasureTheory.measure_ball_lt_top.ne
    have hconst : ∫ _x in Metric.ball x₀ δ, (F σ₀ x₀ / 2) =
        (volume (Metric.ball x₀ δ)).toReal * (F σ₀ x₀ / 2) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      rfl
    have hprod_pos : 0 < (volume (Metric.ball x₀ δ)).toReal * (F σ₀ x₀ / 2) :=
      mul_pos hvol_pos (by linarith)
    linarith
  have hle_sum : ∫ x : Fin (n + 1) → ℝ, F σ₀ x ≤
      ∑ σ : Equiv.Perm (Fin (k + m)), ∫ x : Fin (n + 1) → ℝ, F σ x :=
    Finset.single_le_sum (f := fun σ => ∫ x : Fin (n + 1) → ℝ, F σ x)
      (fun σ _ => MeasureTheory.integral_nonneg (hF_nonneg σ)) (Finset.mem_univ σ₀)
  linarith

/-- On `Gr(k, k+m)` (`0 < k`, `0 < m`), a chartwise-compatible smooth `(2mk - 1)`-form `η`
cannot have exterior derivative `dη` with strictly positive real part on every chart. -/
theorem stokes_contradiction_of_exact_pos {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (b : Module.Basis (Fin (2 * m * k)) ℝ (E_chart k m))
    (η : Equiv.Perm (Fin (k + m)) → ChernWeil.Form (E_chart k m) (2 * m * k - 1))
    (hη_smooth : ∀ σ, ContDiff ℝ (⊤ : ℕ∞) (η σ))
    (hη_compat : ∀ σ τ Z, chartPerm τ Z ∈ chartOpen σ →
      η τ Z = ChernWeil.pullbackForm (fun W => chartInv σ (chartPermVal τ W)) (η σ) Z)
    (hpos : ∀ σ Z, 0 < ((ChernWeil.extDeriv (η σ) Z)
      (b ∘ Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos two_pos hm) hk)))).re) :
    False := by
  have hn1 : (2 * m * k - 1) + 1 = 2 * m * k :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos two_pos hm) hk)
  have : FiniteDimensional ℂ (E_chart k m) := CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ (E_chart k m) := FiniteDimensional.trans ℝ ℂ (E_chart k m)
  let b' : Module.Basis (Fin ((2 * m * k - 1) + 1)) ℝ (E_chart k m) := b.reindex (finCongr hn1.symm)
  let e : (Fin ((2 * m * k - 1) + 1) → ℝ) ≃L[ℝ] E_chart k m :=
    b'.equivFun.symm.toContinuousLinearEquiv
  have he_std : ∀ i : Fin ((2 * m * k - 1) + 1), e (Pi.single i 1) = b (Fin.cast hn1 i) := by
    intro i
    change b'.equivFun.symm (Pi.single i 1) = b (Fin.cast hn1 i)
    apply b'.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    have hb' : b (Fin.cast hn1 i) = b' i := by simp [b']
    rw [hb']
    ext j
    simp [Pi.single_apply, eq_comm]
  obtain ⟨R, hR, hcov⟩ := exists_chart_radius_coord e
  have hη_smooth' : ∀ σ, ContDiff ℝ (⊤ : ℕ∞) (η σ) := hη_smooth
  have hI_zero := stokes_global_integral_eq_zero e R hR hcov η hη_smooth' hη_compat
  have hpos' : ∀ σ x, 0 < ((ChernWeil.extDeriv (ChernWeil.pullbackForm e (η σ)) x)
      (fun i => Pi.single i 1)).re := by
    intro σ x
    have hnat : ChernWeil.extDeriv (ChernWeil.pullbackForm (e : _ → _) (η σ)) x =
        ChernWeil.pullbackForm (e : _ → _) (ChernWeil.extDeriv (η σ)) x :=
      ChernWeil.extDeriv_pullback (Ω' := Set.univ) (Ω := Set.univ)
        isOpen_univ isOpen_univ e.contDiff.contDiffOn (mapsTo_univ _ _)
        (hη_smooth' σ).contDiffOn x (Set.mem_univ x)
    have hnat_val : (ChernWeil.extDeriv (ChernWeil.pullbackForm e (η σ)) x) (fun i => Pi.single i 1) =
        (ChernWeil.pullbackForm e (ChernWeil.extDeriv (η σ)) x) (fun i => Pi.single i 1) :=
      congrArg (fun ω => ω (fun i => Pi.single i 1)) hnat
    rw [hnat_val]
    have heq : (ChernWeil.pullbackForm e (ChernWeil.extDeriv (η σ)) x) (fun i => Pi.single i 1) =
        (ChernWeil.extDeriv (η σ) (e x)) (b ∘ Fin.cast hn1) := by
      change (ChernWeil.extDeriv (η σ) (e x)) (fun i => fderiv ℝ (e : _ → _) x (Pi.single i 1)) = _
      congr 1; funext i
      have hf : fderiv ℝ (e : _ → _) x = e.toContinuousLinearMap := e.hasFDerivAt.fderiv
      rw [hf]
      exact he_std i
    rw [heq]
    exact hpos σ (e x)
  have hI_pos := stokes_global_integral_re_pos e R hR hcov η hη_smooth' hpos'
  rw [hI_zero, Complex.zero_re] at hI_pos
  exact lt_irrefl 0 hI_pos

end BlackadarHandelman.Grassmannian
