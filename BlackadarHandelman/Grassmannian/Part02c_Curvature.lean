import BlackadarHandelman.Grassmannian.Part02a_DiffForms
import BlackadarHandelman.Grassmannian.Part02b_MatFormsHomotopy
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Chern–Weil Forms and the Five Fundamental Theorems

Implements `projCurv`, `scaledCurv`, `chernForm`, and proves the 5 fundamental
Chern–Weil theorems on open subsets `Ω ⊆ E`:
1. Naturality under pullback (`chernForm_pullback`)
2. Closedness (`extDeriv_chernForm`)
3. Vanishing above rank (`chernForm_eq_zero_of_rank_lt`)
4. Block-diagonal multiplicativity (`chernForm_blockDiag`)
5. Homotopy / Transgression (`chernForm_homotopy_exact`) with pullback-natural
   transgression forms (`chernTransgression_pullback`).
-/

open scoped Topology BigOperators Matrix Matrix.Norms.Elementwise
open Filter Set ContinuousAlternatingMap

namespace BlackadarHandelman.ChernWeil

section CurvatureIdentities

variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Entrywise cast of a matrix-valued differential form along `p = q`. -/
noncomputable def castMatForm {N M p q : ℕ} (h : p = q) (A : MatForm E N M p) : MatForm E N M q :=
  matFormOfEntries (fun i j => castForm h (matFormEntry A i j))

@[simp]
lemma matFormEntry_castMatForm {N M p q : ℕ} (h : p = q) (A : MatForm E N M p)
    (i : Fin N) (j : Fin M) :
    matFormEntry (castMatForm h A) i j = castForm h (matFormEntry A i j) := rfl

lemma isSmoothMatFormOn_castMatForm {Ω : Set E} {N M p q : ℕ} (h : p = q)
    {A : MatForm E N M p} (hA : IsSmoothMatFormOn Ω A) :
    IsSmoothMatFormOn Ω (castMatForm h A) :=
  fun i j => castForm_isSmoothOn h (hA i j)

/-- Curvature 2-form of a projection-valued map `P`: `F_P = P · (dP ∧ dP)`. -/
noncomputable def projCurv {N : ℕ} (P : E → Matrix (Fin N) (Fin N) ℂ) : MatForm E N N 2 :=
  matMulLeft P (matWedge (matExtDeriv P) (matExtDeriv P))

/-- Scaled curvature 2-form `(i / (2π)) · F_P`. -/
noncomputable def scaledCurv {N : ℕ} (P : E → Matrix (Fin N) (Fin N) ℂ) : MatForm E N N 2 :=
  matFormOfEntries (fun i j x => (Complex.I / (2 * (Real.pi : ℂ))) • matFormEntry (projCurv P) i j x)

lemma matFormEntry_scaledCurv {N : ℕ} (P : E → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (x : E) :
    matFormEntry (scaledCurv P) i j x =
      (Complex.I / (2 * (Real.pi : ℂ))) • matFormEntry (projCurv P) i j x := rfl

lemma isSmoothMatFormOn_projCurv {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) :
    IsSmoothMatFormOn Ω (projCurv P) :=
  isSmoothMatFormOn_matMulLeft hP
    (isSmoothMatFormOn_matWedge (isSmoothMatFormOn_matExtDeriv hΩ hP)
      (isSmoothMatFormOn_matExtDeriv hΩ hP))

lemma isSmoothMatFormOn_scaledCurv {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) :
    IsSmoothMatFormOn Ω (scaledCurv P) := by
  intro i j
  have h1 := isSmoothMatFormOn_projCurv hΩ hP i j
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (Complex.I / (2 * (Real.pi : ℂ))) • matFormEntry (projCurv P) i j x) Ω
  exact (contDiffOn_const (c := (Complex.I / (2 * (Real.pi : ℂ))))).smul h1

lemma pullbackMatForm_projCurv {Ω' : Set E'} {Ω : Set E} {N : ℕ}
    {f : E' → E} {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω') (hmaps : MapsTo f Ω' Ω)
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) :
    ∀ x ∈ Ω', pullbackMatForm f (projCurv P) x = projCurv (P ∘ f) x := by
  intro x hx
  simp only [projCurv, pullbackMatForm_matMulLeft, pullbackMatForm_matWedge]
  have hd := pullbackMatForm_matExtDeriv hΩ' hΩ hf hmaps hP x hx
  apply matForm_ext; intro i l
  simp only [matFormEntry_matMulLeft, matFormEntry_matWedge, wedge]
  apply Finset.sum_congr rfl; intro j _
  congr 1
  apply Finset.sum_congr rfl; intro k _
  have h1 : matFormEntry (pullbackMatForm f (matExtDeriv P)) j k x =
      matFormEntry (matExtDeriv (P ∘ f)) j k x := by
    ext v; exact congrArg (fun α => α v j k) hd
  have h2 : matFormEntry (pullbackMatForm f (matExtDeriv P)) k l x =
      matFormEntry (matExtDeriv (P ∘ f)) k l x := by
    ext v; exact congrArg (fun α => α v k l) hd
  rw [h1, h2]

lemma pullbackMatForm_scaledCurv {Ω' : Set E'} {Ω : Set E} {N : ℕ}
    {f : E' → E} {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω') (hmaps : MapsTo f Ω' Ω)
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) :
    ∀ x ∈ Ω', pullbackMatForm f (scaledCurv P) x = scaledCurv (P ∘ f) x := by
  intro x hx
  have hp := pullbackMatForm_projCurv hΩ' hΩ hf hmaps hP x hx
  apply matForm_ext; intro i j; ext v
  have h1 := congrArg (fun α => α v i j) hp
  change (Complex.I / (2 * (Real.pi : ℂ))) * (pullbackMatForm f (projCurv P) x v i j) =
    (Complex.I / (2 * (Real.pi : ℂ))) * (projCurv (P ∘ f) x v i j)
  rw [h1]

/-- Differentiating `P * P = P` on an open set `Ω` gives `dP · P + P · dP = dP`. -/
lemma proj_dP_mul_P_add_P_mul_dP {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω)
    (hproj : ∀ x ∈ Ω, P x * P x = P x) :
    ∀ x ∈ Ω, matMulRight (matExtDeriv P) P x + matMulLeft P (matExtDeriv P) x = matExtDeriv P x := by
  intro x hx
  have h0 : IsSmoothMatFormOn Ω (matZeroForm P) := isSmoothMatFormOn_matZeroForm hP
  have hEq : ∀ y ∈ Ω, matWedge (matZeroForm P) (matZeroForm P) y = matZeroForm P y := by
    intro y hy
    rw [matWedge_matZeroForm_right]
    apply matForm_ext; intro i l; ext v
    change (∑ j : Fin N, P y j l • ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (P y i j)) v = P y i l
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.constOfIsEmpty_apply, smul_eq_mul]
    have hmul := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i l) (hproj y hy)
    rw [Matrix.mul_apply] at hmul
    rw [← hmul]
    apply Finset.sum_congr rfl; intro j _; ring
  have hd_eq : matExtDerivForm (matWedge (matZeroForm P) (matZeroForm P)) x = matExtDeriv P x := by
    apply matForm_ext; intro i l
    change _root_.extDeriv (matFormEntry (matWedge (matZeroForm P) (matZeroForm P)) i l) x =
      _root_.extDeriv (matFormEntry (matZeroForm P) i l) x
    refine Filter.EventuallyEq.extDeriv_eq ?_
    filter_upwards [hΩ.mem_nhds hx] with y hy
    ext v; exact congrArg (fun α => α v i l) (hEq y hy)
  have hleib := extDeriv_matWedge hΩ h0 h0 hx
  rw [hd_eq] at hleib
  simp only [pow_zero, one_smul] at hleib
  rw [matWedge_matZeroForm_right, matWedge_matZeroForm_left] at hleib
  ext v i l
  have h := congrArg (fun α => α v i l) hleib
  change matExtDeriv P x v i l =
    matMulRight (matExtDeriv P) P x v i l + matMulLeft P (matExtDeriv P) x v i l at h
  exact h.symm

/-- `P · dP · P = 0` on `Ω` for any smooth projection `P`. -/
lemma proj_P_mul_dP_mul_P {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω)
    (hproj : ∀ x ∈ Ω, P x * P x = P x) :
    ∀ x ∈ Ω, matMulLeft P (matMulRight (matExtDeriv P) P) x = 0 := by
  intro x hx
  have h1 := proj_dP_mul_P_add_P_mul_dP hΩ hP hproj x hx
  apply matForm_ext; intro i l; ext v
  have hmul : ∀ (A B C : MatForm E N N 1), A x + B x = C x →
      matMulLeft P (matMulRight A P) x v i l + matMulLeft P (matMulRight B P) x v i l =
      matMulLeft P (matMulRight C P) x v i l := by
    intro A B C hABC
    simp only [matMulLeft, matMulRight, matFormOfEntries_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, matFormEntry_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro k _
    rw [← mul_add]; congr 1
    exact congrArg (fun α => α v j k) hABC
  have h2 := hmul _ _ _ h1
  have hA : matMulLeft P (matMulRight (matMulRight (matExtDeriv P) P) P) x =
      matMulLeft P (matMulRight (matExtDeriv P) P) x := by
    have hR : matMulRight (matMulRight (matExtDeriv P) P) P =
        matMulRight (matExtDeriv P) (fun y => P y * P y) :=
      funext (fun y => matMulRight_matMulRight _ _ _ y)
    rw [hR]
    apply matForm_ext; intro a b; ext w
    simp [matFormEntry_matMulLeft, matFormEntry_matMulRight, hproj x hx]
  have hB : matMulLeft P (matMulRight (matMulLeft P (matExtDeriv P)) P) x =
      matMulLeft P (matMulRight (matExtDeriv P) P) x := by
    have hLR : matMulRight (matMulLeft P (matExtDeriv P)) P =
        matMulLeft P (matMulRight (matExtDeriv P) P) :=
      funext (fun y => (matMulLeft_matMulRight _ _ _ y).symm)
    rw [hLR, matMulLeft_matMulLeft]
    apply matForm_ext; intro a b; ext w
    simp [matFormEntry_matMulLeft, matFormEntry_matMulRight, hproj x hx]
  rw [hA, hB] at h2
  change matMulLeft P (matMulRight (matExtDeriv P) P) x v i l = 0
  linear_combination h2

/-- `P · (dP ∧ dP) = (dP ∧ dP) · P` on `Ω`. -/
lemma proj_P_mul_dP_wedge_dP_eq_right {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω)
    (hproj : ∀ x ∈ Ω, P x * P x = P x) :
    ∀ x ∈ Ω, matMulLeft P (matWedge (matExtDeriv P) (matExtDeriv P)) x =
      matMulRight (matWedge (matExtDeriv P) (matExtDeriv P)) P x := by
  intro x hx
  have h1 := proj_dP_mul_P_add_P_mul_dP hΩ hP hproj x hx
  have hPdP : matMulLeft P (matExtDeriv P) x = matExtDeriv P x - matMulRight (matExtDeriv P) P x :=
    eq_sub_of_add_eq' h1
  have hdPP : matMulRight (matExtDeriv P) P x = matExtDeriv P x - matMulLeft P (matExtDeriv P) x :=
    eq_sub_of_add_eq h1
  rw [matMulLeft_matWedge, matMulRight_matWedge]
  apply matForm_ext; intro i l
  simp only [matFormEntry_matWedge, wedge]
  have hL : ∀ j : Fin N,
      wedgeAlt (matFormEntry (matMulLeft P (matExtDeriv P)) i j x) (matFormEntry (matExtDeriv P) j l x) =
      wedgeAlt (matFormEntry (matExtDeriv P) i j x) (matFormEntry (matExtDeriv P) j l x) -
      wedgeAlt (matFormEntry (matMulRight (matExtDeriv P) P) i j x) (matFormEntry (matExtDeriv P) j l x) := by
    intro j
    have hj : matFormEntry (matMulLeft P (matExtDeriv P)) i j x =
        matFormEntry (matExtDeriv P) i j x - matFormEntry (matMulRight (matExtDeriv P) P) i j x := by
      ext v; exact congrArg (fun α => α v i j) hPdP
    rw [hj, sub_eq_add_neg, wedgeAlt_add_left, wedgeAlt_neg_left, sub_eq_add_neg]
  have hR : ∀ j : Fin N,
      wedgeAlt (matFormEntry (matExtDeriv P) i j x) (matFormEntry (matMulRight (matExtDeriv P) P) j l x) =
      wedgeAlt (matFormEntry (matExtDeriv P) i j x) (matFormEntry (matExtDeriv P) j l x) -
      wedgeAlt (matFormEntry (matExtDeriv P) i j x) (matFormEntry (matMulLeft P (matExtDeriv P)) j l x) := by
    intro j
    have hj : matFormEntry (matMulRight (matExtDeriv P) P) j l x =
        matFormEntry (matExtDeriv P) j l x - matFormEntry (matMulLeft P (matExtDeriv P)) j l x := by
      ext v; exact congrArg (fun α => α v j l) hdPP
    rw [hj, sub_eq_add_neg, wedgeAlt_add_right, wedgeAlt_neg_right, sub_eq_add_neg]
  simp_rw [hL, hR, Finset.sum_sub_distrib]
  congr 1
  exact congrArg (fun α => (matEntryCLM i l).compContinuousAlternatingMap α)
    (matWedge_matMulRight_left (matExtDeriv P) P (matExtDeriv P) x)

lemma projCurv_mul_P_left {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hproj : ∀ x ∈ Ω, P x * P x = P x) :
    ∀ x ∈ Ω, matMulLeft P (projCurv P) x = projCurv P x := by
  intro x hx
  simp only [projCurv, matMulLeft_matMulLeft]
  apply matForm_ext; intro i j; ext v
  simp [matFormEntry_matMulLeft, hproj x hx]

lemma projCurv_mul_P_right {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω)
    (hproj : ∀ x ∈ Ω, P x * P x = P x) :
    ∀ x ∈ Ω, matMulRight (projCurv P) P x = projCurv P x := by
  intro x hx
  have h1 := proj_P_mul_dP_wedge_dP_eq_right hΩ hP hproj x hx
  calc matMulRight (projCurv P) P x
      = matMulRight (matMulRight (matWedge (matExtDeriv P) (matExtDeriv P)) P) P x := by
        apply matForm_ext; intro i j; ext v
        have h1' : ∀ k, matFormEntry (projCurv P) i k x =
            matFormEntry (matMulRight (matWedge (matExtDeriv P) (matExtDeriv P)) P) i k x := by
          intro k; ext w; exact congrArg (fun α => α w i k) h1
        simp only [matFormEntry_matMulRight, ContinuousAlternatingMap.sum_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, h1']
    _ = matMulRight (matWedge (matExtDeriv P) (matExtDeriv P)) P x := by
        rw [matMulRight_matMulRight]
        apply matForm_ext; intro i j; ext v
        simp [matFormEntry_matMulRight, hproj x hx]
    _ = projCurv P x := h1.symm

/-- `d(projCurv P) = dP ∧ dP ∧ dP` on `Ω`. -/
lemma extDeriv_projCurv {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) :
    ∀ x ∈ Ω, matExtDerivForm (projCurv P) x =
      castMatForm (by omega : 1 + 2 = 2 + 1)
        (matWedge (matExtDeriv P) (matWedge (matExtDeriv P) (matExtDeriv P))) x := by
  intro x hx
  have h0 : IsSmoothMatFormOn Ω (matZeroForm P) := isSmoothMatFormOn_matZeroForm hP
  have hdP : IsSmoothMatFormOn Ω (matExtDeriv P) := isSmoothMatFormOn_matExtDeriv hΩ hP
  have hdPdP : IsSmoothMatFormOn Ω (matWedge (matExtDeriv P) (matExtDeriv P)) :=
    isSmoothMatFormOn_matWedge hdP hdP
  have hd_dPdP : ∀ i l, matFormEntry (matExtDerivForm (matWedge (matExtDeriv P) (matExtDeriv P))) i l x = 0 := by
    intro i l
    have hleib := extDeriv_matWedge hΩ hdP hdP hx
    have hddP := matExtDerivForm_matExtDeriv hΩ hP x hx
    ext v
    have h := congrArg (fun α => α v i l) hleib
    have h1 : ∀ j : Fin N, matFormEntry (matExtDerivForm (matExtDeriv P)) i j x = 0 := by
      intro j; ext w; exact congrArg (fun α => α w i j) hddP
    have h2 : ∀ j : Fin N, matFormEntry (matExtDerivForm (matExtDeriv P)) j l x = 0 := by
      intro j; ext w; exact congrArg (fun α => α w j l) hddP
    change matExtDerivForm (matWedge (matExtDeriv P) (matExtDeriv P)) x v i l = 0
    rw [h]
    change matFormEntry (matWedge (matExtDerivForm (matExtDeriv P)) (matExtDeriv P)) i l x v +
      (-1 : ℂ) ^ 1 * matFormEntry (matWedge (matExtDeriv P) (matExtDerivForm (matExtDeriv P))) i l x v = 0
    simp [matFormEntry_matWedge, wedge, h1, h2]
  apply matForm_ext; intro i l
  have hev : matFormEntry (matWedge (matZeroForm P) (matWedge (matExtDeriv P) (matExtDeriv P))) i l =ᶠ[𝓝 x]
      castForm (Nat.zero_add 2).symm (matFormEntry (projCurv P) i l) := by
    filter_upwards [hΩ.mem_nhds hx] with y _
    ext v
    exact congrArg (fun α => α v i l) (matWedge_matZeroForm_left P (matWedge (matExtDeriv P) (matExtDeriv P)) y)
  have hleib := extDeriv_matWedge hΩ h0 hdPdP hx
  have hlhs : matFormEntry (matExtDerivForm (matWedge (matZeroForm P) (matWedge (matExtDeriv P) (matExtDeriv P)))) i l x =
      castAlt (by omega : 2 + 1 = 0 + 2 + 1) (matFormEntry (matExtDerivForm (projCurv P)) i l x) := by
    change _root_.extDeriv (matFormEntry (matWedge (matZeroForm P) (matWedge (matExtDeriv P) (matExtDeriv P))) i l) x = _
    rw [hev.extDeriv_eq]
    exact extDeriv_castForm (Ω := Ω) (Nat.zero_add 2).symm x hx
  ext v
  have h := congrArg (fun α => α (v ∘ finCongr (by omega : 2 + 1 = 0 + 2 + 1).symm) i l) hleib
  have hL : matExtDerivForm (matWedge (matZeroForm P) (matWedge (matExtDeriv P) (matExtDeriv P))) x
      (v ∘ finCongr (by omega : 2 + 1 = 0 + 2 + 1).symm) i l =
      matFormEntry (matExtDerivForm (projCurv P)) i l x v := by
    have h1 := congrArg (· (v ∘ finCongr (by omega : 2 + 1 = 0 + 2 + 1).symm)) hlhs
    simp only [castAlt_apply] at h1
    exact h1
  rw [← hL, h]
  change matFormEntry (matWedge (matExtDeriv P) (matWedge (matExtDeriv P) (matExtDeriv P))) i l x
      ((v ∘ finCongr (by omega : 2 + 1 = 0 + 2 + 1).symm) ∘ finCongr (by omega : 0 + 1 + (1 + 1) = 0 + 2 + 1)) +
    (-1 : ℂ) ^ 0 * matFormEntry (matWedge (matZeroForm P) (matExtDerivForm (matWedge (matExtDeriv P) (matExtDeriv P)))) i l x
      ((v ∘ finCongr (by omega : 2 + 1 = 0 + 2 + 1).symm) ∘ finCongr (by omega : 0 + (2 + 1) = 0 + 2 + 1)) =
    matFormEntry (matWedge (matExtDeriv P) (matWedge (matExtDeriv P) (matExtDeriv P))) i l x
      (v ∘ finCongr (by omega : 1 + 2 = 2 + 1))
  have h2z : matFormEntry (matWedge (matZeroForm P) (matExtDerivForm (matWedge (matExtDeriv P) (matExtDeriv P)))) i l x
      ((v ∘ finCongr (by omega : 2 + 1 = 0 + 2 + 1).symm) ∘ finCongr (by omega : 0 + (2 + 1) = 0 + 2 + 1)) = 0 := by
    simp [matFormEntry_matWedge, wedge, hd_dPdP]
  rw [h2z, mul_zero, add_zero]
  exact congrArg (matFormEntry (matWedge (matExtDeriv P) (matWedge (matExtDeriv P) (matExtDeriv P))) i l x)
    (by funext t; exact congrArg v (Fin.ext rfl))

/-- `P · d(projCurv P) · P = 0` on `Ω`. -/
lemma proj_P_mul_dCurv_mul_P {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω)
    (hproj : ∀ x ∈ Ω, P x * P x = P x) :
    ∀ x ∈ Ω, matMulLeft P (matMulRight (matExtDerivForm (projCurv P)) P) x = 0 := by
  intro x hx
  have hd := extDeriv_projCurv hΩ hP x hx
  have hPdP2 := proj_P_mul_dP_wedge_dP_eq_right hΩ hP hproj x hx
  have hPdPP := proj_P_mul_dP_mul_P hΩ hP hproj x hx
  have hmid : matMulLeft P (matMulRight (matWedge (matWedge (matExtDeriv P) (matExtDeriv P)) (matExtDeriv P)) P) x = 0 := by
    have hR : matMulRight (matWedge (matWedge (matExtDeriv P) (matExtDeriv P)) (matExtDeriv P)) P =
        matWedge (matWedge (matExtDeriv P) (matExtDeriv P)) (matMulRight (matExtDeriv P) P) :=
      funext (fun y => matMulRight_matWedge _ _ _ y)
    rw [hR, matMulLeft_matWedge]
    have h1 : matWedge (matMulLeft P (matWedge (matExtDeriv P) (matExtDeriv P))) (matMulRight (matExtDeriv P) P) x =
        matWedge (matMulRight (matWedge (matExtDeriv P) (matExtDeriv P)) P) (matMulRight (matExtDeriv P) P) x := by
      apply matForm_ext; intro i l
      simp only [matFormEntry_matWedge, wedge]
      apply Finset.sum_congr rfl; intro j _
      have hj : matFormEntry (matMulLeft P (matWedge (matExtDeriv P) (matExtDeriv P))) i j x =
          matFormEntry (matMulRight (matWedge (matExtDeriv P) (matExtDeriv P)) P) i j x := by
        ext w; exact congrArg (fun α => α w i j) hPdP2
      rw [hj]
    rw [h1, matWedge_matMulRight_left]
    apply matForm_ext; intro i l
    rw [matFormEntry_matWedge]
    apply Finset.sum_eq_zero; intro j _
    have hj : matFormEntry (matMulLeft P (matMulRight (matExtDeriv P) P)) j l x = 0 := by
      ext w; exact congrArg (fun α => α w j l) hPdPP
    simp [wedge, hj]
  have hassoc := matWedge_assoc (matExtDeriv P) (matExtDeriv P) (matExtDeriv P) x
  apply matForm_ext; intro i l; ext v
  have h0 := congrArg (fun α => α v i l) hmid
  simp only [matMulLeft, matMulRight, matFormOfEntries_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, matFormEntry_apply] at h0 ⊢
  rw [← h0]
  apply Finset.sum_congr rfl; intro j _
  congr 1; apply Finset.sum_congr rfl; intro k _
  congr 1
  have hjk1 := congrArg (fun α => α v j k) hd
  have hjk2 := congrArg (fun α => α v j k) hassoc
  simpa [castMatForm, castForm, castAlt_apply] using hjk1.trans hjk2.symm

/-- Powers of a square matrix-valued 2-form `A`: `matFormPow A j : MatForm E N N (2 * j)`. -/
noncomputable def matFormPow {N : ℕ} (A : MatForm E N N 2) : (j : ℕ) → MatForm E N N (2 * j)
  | 0 => matZeroForm (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ))
  | j + 1 => castMatForm (by omega : 2 * j + 2 = 2 * (j + 1)) (matWedge (matFormPow A j) A)

lemma isSmoothMatFormOn_matFormPow {Ω : Set E} {N : ℕ} {A : MatForm E N N 2}
    (hA : IsSmoothMatFormOn Ω A) : ∀ j, IsSmoothMatFormOn Ω (matFormPow A j)
  | 0 => isSmoothMatFormOn_matZeroForm contDiffOn_const
  | j + 1 => isSmoothMatFormOn_castMatForm (by omega)
      (isSmoothMatFormOn_matWedge (isSmoothMatFormOn_matFormPow hA j) hA)

lemma matWedge_matFormPow_add {N : ℕ} (A : MatForm E N N 2) (a b : ℕ) (x : E) :
    matWedge (matFormPow A a) (matFormPow A b) x =
      castMatForm (by omega : 2 * (a + b) = 2 * a + 2 * b) (matFormPow A (a + b)) x := by
  induction b with
  | zero =>
    rw [matFormPow, matWedge_matZeroForm_right]
    apply matForm_ext; intro i l; ext v
    simp [matFormEntry_matMulRight, Matrix.one_apply, castMatForm, castForm,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, apply_ite (fun α : ContinuousAlternatingMap ℝ E ℂ (Fin (2 * a)) => α v)]
  | succ b ih =>
    apply matForm_ext; intro i l; ext v
    have h1 : matFormPow A (b + 1) =
        castMatForm (by omega : 2 * b + 2 = 2 * (b + 1)) (matWedge (matFormPow A b) A) := rfl
    have h2 : matFormPow A (a + (b + 1)) =
        castMatForm (by omega : 2 * (a + b) + 2 = 2 * (a + (b + 1))) (matWedge (matFormPow A (a + b)) A) := rfl
    have hassoc := matWedge_assoc (matFormPow A a) (matFormPow A b) A x
    have hstep : matFormEntry (matWedge (matFormPow A a) (matFormPow A (b + 1))) i l x v =
        matFormEntry (matWedge (matWedge (matFormPow A a) (matFormPow A b)) A) i l x
          (v ∘ finCongr (by omega : 2 * a + 2 * (b + 1) = 2 * a + 2 * b + 2).symm) := by
      have ha := congrArg (fun α => α (v ∘ finCongr (by omega : 2 * a + 2 * (b + 1) = 2 * a + 2 * b + 2).symm) i l) hassoc
      change matFormEntry (matWedge (matFormPow A a) (matFormPow A (b + 1))) i l x v =
        matWedge (matWedge (matFormPow A a) (matFormPow A b)) A x
          (v ∘ finCongr (by omega : 2 * a + 2 * (b + 1) = 2 * a + 2 * b + 2).symm) i l
      rw [ha]
      change (∑ j : Fin N, wedgeAlt (matFormEntry (matFormPow A a) i j x)
        (castAlt (by omega) (matFormEntry (matWedge (matFormPow A b) A) j l x))) v =
        (∑ j : Fin N, wedgeAlt (matFormEntry (matFormPow A a) i j x)
          (matFormEntry (matWedge (matFormPow A b) A) j l x)) _
      simp_rw [EvenFormAlg.wedgeAlt_castAlt_right, ContinuousAlternatingMap.sum_apply, castAlt_apply]
      apply Finset.sum_congr rfl; intro j _
      exact congrArg (wedgeAlt _ _) (by funext t; exact congrArg v (Fin.ext rfl))
    rw [hstep]
    have hih : ∀ j : Fin N, matFormEntry (matWedge (matFormPow A a) (matFormPow A b)) i j x =
        castAlt (by omega) (matFormEntry (matFormPow A (a + b)) i j x) := by
      intro j; ext w; exact congrArg (fun α => α w i j) ih
    change (∑ j : Fin N, wedgeAlt (matFormEntry (matWedge (matFormPow A a) (matFormPow A b)) i j x)
      (matFormEntry A j l x)) (v ∘ finCongr _) =
      (∑ j : Fin N, wedgeAlt (matFormEntry (matFormPow A (a + b)) i j x) (matFormEntry A j l x)) _
    simp_rw [hih, EvenFormAlg.wedgeAlt_castAlt_left, ContinuousAlternatingMap.sum_apply, castAlt_apply]
    apply Finset.sum_congr rfl; intro j _
    exact congrArg (wedgeAlt _ _) (by funext t; exact congrArg v (Fin.ext rfl))

/-- Closedness of `Tr((projCurv P)^j)` on `Ω` for all `j ≥ 1`. -/
lemma extDeriv_matTrace_projCurv_pow {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω)
    (hproj : ∀ x ∈ Ω, P x * P x = P x) (j : ℕ) :
    ∀ x ∈ Ω, extDeriv (matTrace (matFormPow (projCurv P) j)) x = 0 := by
  intro x hx
  have hF : IsSmoothMatFormOn Ω (projCurv P) := isSmoothMatFormOn_projCurv hΩ hP
  have hdF_P := proj_P_mul_dCurv_mul_P hΩ hP hproj x hx
  have hQ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => 1 - P y) Ω := contDiffOn_const.sub hP
  have hQ_proj : ∀ y ∈ Ω, (1 - P y) * (1 - P y) = 1 - P y := by
    intro y hy; simp [sub_mul, mul_sub, hproj y hy]
  have hdFQ := proj_P_mul_dCurv_mul_P hΩ hQ_smooth hQ_proj x hx
  have hdQ_eq : ∀ y ∈ Ω, matExtDeriv (fun z => 1 - P z) y = -matExtDeriv P y := by
    intro y hy
    apply matForm_ext; intro a b; ext v
    have hPab : DifferentiableAt ℝ (matFormEntry (matZeroForm P) a b) y :=
      ((isSmoothMatFormOn_matZeroForm hP a b).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
    have h1 : matFormEntry (matZeroForm (fun z => 1 - P z)) a b =
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) ((1 : Matrix (Fin N) (Fin N) ℂ) a b)) +
        (-matFormEntry (matZeroForm P) a b) := by
      ext z w; simp [matFormEntry_matZeroForm, sub_eq_add_neg]
    change _root_.extDeriv (matFormEntry (matZeroForm (fun z => 1 - P z)) a b) y v =
      -(_root_.extDeriv (matFormEntry (matZeroForm P) a b) y) v
    rw [h1, _root_.extDeriv_add (differentiableAt_const _) hPab.neg]
    have hc : _root_.extDeriv (fun _ : E => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        ((1 : Matrix (Fin N) (Fin N) ℂ) a b)) y = 0 := by
      ext w; simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    have hneg : _root_.extDeriv (-matFormEntry (matZeroForm P) a b) y =
        -_root_.extDeriv (matFormEntry (matZeroForm P) a b) y := by
      have := _root_.extDeriv_smul (-1 : ℝ) (matFormEntry (matZeroForm P) a b) (x := y)
      simpa using this
    simp only [hc, zero_add, hneg, ContinuousAlternatingMap.neg_apply]
  have hdF_1subP : matMulLeft (fun y => 1 - P y)
      (matMulRight (matExtDerivForm (projCurv P)) (fun y => 1 - P y)) x = 0 := by
    have hcurvQ := extDeriv_projCurv hΩ hQ_smooth x hx
    have hcurvP := extDeriv_projCurv hΩ hP x hx
    have hneg_curv : ∀ a b, matFormEntry (matExtDerivForm (projCurv (fun z => 1 - P z))) a b x =
        -matFormEntry (matExtDerivForm (projCurv P)) a b x := by
      intro a b
      ext v
      have hQ := congrArg (fun α => α v a b) hcurvQ
      have hP' := congrArg (fun α => α v a b) hcurvP
      change matExtDerivForm (projCurv (fun z => 1 - P z)) x v a b = -(matExtDerivForm (projCurv P) x v a b)
      rw [hQ, hP']
      change matFormEntry (matWedge (matExtDeriv (fun z => 1 - P z)) (matWedge (matExtDeriv (fun z => 1 - P z)) (matExtDeriv (fun z => 1 - P z)))) a b x (v ∘ finCongr (by omega)) =
        -(matFormEntry (matWedge (matExtDeriv P) (matWedge (matExtDeriv P) (matExtDeriv P))) a b x (v ∘ finCongr (by omega)))
      simp only [matFormEntry_matWedge, ContinuousAlternatingMap.sum_apply, wedge]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k _
      have hk : matFormEntry (matExtDeriv (fun z => 1 - P z)) a k x = -matFormEntry (matExtDeriv P) a k x := by
        ext w; exact congrArg (fun α => α w a k) (hdQ_eq x hx)
      have hkl : matFormEntry (matWedge (matExtDeriv (fun z => 1 - P z)) (matExtDeriv (fun z => 1 - P z))) k b x =
          matFormEntry (matWedge (matExtDeriv P) (matExtDeriv P)) k b x := by
        simp only [matFormEntry_matWedge, wedge]
        apply Finset.sum_congr rfl; intro l _
        have h1 : matFormEntry (matExtDeriv (fun z => 1 - P z)) k l x = -matFormEntry (matExtDeriv P) k l x := by
          ext w; exact congrArg (fun α => α w k l) (hdQ_eq x hx)
        have h2 : matFormEntry (matExtDeriv (fun z => 1 - P z)) l b x = -matFormEntry (matExtDeriv P) l b x := by
          ext w; exact congrArg (fun α => α w l b) (hdQ_eq x hx)
        rw [h1, h2, wedgeAlt_neg_left, wedgeAlt_neg_right, neg_neg]
      simp only [matFormEntry_matWedge, wedge] at hkl
      rw [hk, hkl, wedgeAlt_neg_left]; rfl
    apply matForm_ext; intro a b; ext v
    have h0 := congrArg (fun α => α v a b) hdFQ
    simp only [matMulLeft, matMulRight, matFormOfEntries_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, matFormEntry_apply] at h0 ⊢
    have hneg : ∀ c d, matExtDerivForm (projCurv (fun z => 1 - P z)) x v c d =
        -matExtDerivForm (projCurv P) x v c d := fun c d => congrArg (· v) (hneg_curv c d)
    simp_rw [hneg, mul_neg, Finset.sum_neg_distrib, mul_neg, Finset.sum_neg_distrib] at h0
    exact neg_eq_zero.mp h0
  have htr_dF : matTrace (matExtDerivForm (projCurv P)) x = 0 := by
    have hsplit : matTrace (matExtDerivForm (projCurv P)) x =
        matTrace (matMulLeft P (matExtDerivForm (projCurv P))) x +
        matTrace (matMulLeft (fun y => 1 - P y) (matExtDerivForm (projCurv P))) x := by
      ext v
      simp only [matTrace, matFormEntry_matMulLeft, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      have : ∑ k : Fin N, (P x i k * matFormEntry (matExtDerivForm (projCurv P)) k i x v +
          (1 - P x) i k * matFormEntry (matExtDerivForm (projCurv P)) k i x v) =
          ∑ k : Fin N, (1 : Matrix (Fin N) (Fin N) ℂ) i k * matFormEntry (matExtDerivForm (projCurv P)) k i x v := by
        apply Finset.sum_congr rfl; intro k _; simp [Matrix.sub_apply]; ring
      rw [this]; simp [Matrix.one_apply]
    rw [hsplit]
    have h1 : matTrace (matMulLeft P (matExtDerivForm (projCurv P))) x = 0 := by
      have hPP : matTrace (matMulLeft P (matExtDerivForm (projCurv P))) x =
          matTrace (matMulLeft P (matMulLeft P (matExtDerivForm (projCurv P)))) x := by
        have h := matMulLeft_matMulLeft P P (matExtDerivForm (projCurv P)) x
        ext v; simp only [matTrace, ContinuousAlternatingMap.sum_apply]
        apply Finset.sum_congr rfl; intro i _
        have hi := congrArg (fun α => α v i i) h
        change matMulLeft P (matExtDerivForm (projCurv P)) x v i i =
          matMulLeft P (matMulLeft P (matExtDerivForm (projCurv P))) x v i i
        rw [hi]; simp [matMulLeft, hproj x hx]
      rw [hPP, matTrace_matMulLeft_comm]
      have hLR := (matMulLeft_matMulRight P (matExtDerivForm (projCurv P)) P x).symm
      ext v; simp only [matTrace, ContinuousAlternatingMap.sum_apply]
      apply Finset.sum_eq_zero; intro i _
      have hi := congrArg (fun α => α v i i) (hLR.trans hdF_P)
      exact hi
    have h2 : matTrace (matMulLeft (fun y => 1 - P y) (matExtDerivForm (projCurv P))) x = 0 := by
      have hQQ : matTrace (matMulLeft (fun y => 1 - P y) (matExtDerivForm (projCurv P))) x =
          matTrace (matMulLeft (fun y => 1 - P y) (matMulLeft (fun y => 1 - P y) (matExtDerivForm (projCurv P)))) x := by
        have h := matMulLeft_matMulLeft (fun y => 1 - P y) (fun y => 1 - P y) (matExtDerivForm (projCurv P)) x
        ext v; simp only [matTrace, ContinuousAlternatingMap.sum_apply]
        apply Finset.sum_congr rfl; intro i _
        have hi := congrArg (fun α => α v i i) h
        change matMulLeft (fun y => 1 - P y) (matExtDerivForm (projCurv P)) x v i i =
          matMulLeft (fun y => 1 - P y) (matMulLeft (fun y => 1 - P y) (matExtDerivForm (projCurv P))) x v i i
        rw [hi]; simp [matMulLeft, hQ_proj x hx]
      rw [hQQ, matTrace_matMulLeft_comm]
      have hLR := (matMulLeft_matMulRight (fun y => 1 - P y) (matExtDerivForm (projCurv P)) (fun y => 1 - P y) x).symm
      ext v; simp only [matTrace, ContinuousAlternatingMap.sum_apply]
      apply Finset.sum_eq_zero; intro i _
      exact congrArg (fun α => α v i i) (hLR.trans hdF_1subP)
    rw [h1, h2, add_zero]
  have htr_pow_dF : ∀ k : ℕ,
      matTrace (matWedge (matFormPow (projCurv P) k) (matExtDerivForm (projCurv P))) x = 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · ext v
      simp only [matTrace, matFormEntry_matWedge, matFormPow, matFormEntry_matZeroForm,
        wedge, wedgeAlt_constOfIsEmpty_left, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, castAlt_apply,
        ContinuousAlternatingMap.sum_apply]
      have htrv := congrArg (fun α => α (v ∘ finCongr (by omega : 2 * 0 + (2 + 1) = 2 + 1).symm)) htr_dF
      simpa [matTrace, ContinuousAlternatingMap.sum_apply] using htrv
    · have hPFk : matMulLeft P (matFormPow (projCurv P) k) x = matFormPow (projCurv P) k x := by
        cases k with
        | zero => omega
        | succ k' =>
          induction k' with
          | zero =>
            have hF1 : matFormPow (projCurv P) 1 x = projCurv P x := by
              apply matForm_ext; intro c d; ext w
              change (∑ l : Fin N, wedgeAlt (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
                ((1 : Matrix (Fin N) (Fin N) ℂ) c l)) (matFormEntry (projCurv P) l d x)) (w ∘ finCongr (by omega)) =
                matFormEntry (projCurv P) c d x w
              simp [wedgeAlt_constOfIsEmpty_left, Matrix.one_apply]
            have hP1 := projCurv_mul_P_left hproj x hx
            apply matForm_ext; intro a b; ext v
            have hL : matMulLeft P (matFormPow (projCurv P) 1) x v a b = matMulLeft P (projCurv P) x v a b := by
              simp only [matMulLeft, matFormOfEntries_apply, ContinuousAlternatingMap.sum_apply,
                ContinuousAlternatingMap.smul_apply, smul_eq_mul, matFormEntry_apply]
              apply Finset.sum_congr rfl; intro l _
              congr 1; exact congrArg (fun α => α v l b) hF1
            change matMulLeft P (matFormPow (projCurv P) 1) x v a b = matFormPow (projCurv P) 1 x v a b
            rw [hL, hP1, hF1]
          | succ k'' ih =>
            have hih := ih (by omega)
            apply matForm_ext; intro a b; ext v
            change (∑ l : Fin N, P x a l • castAlt (by omega)
              (matFormEntry (matWedge (matFormPow (projCurv P) (k'' + 1)) (projCurv P)) l b x)) v =
              castAlt (by omega) (matFormEntry (matWedge (matFormPow (projCurv P) (k'' + 1)) (projCurv P)) a b x) v
            simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
              castAlt_apply]
            have hMW := congrArg (fun α => α (v ∘ finCongr (by omega)) a b)
              (matMulLeft_matWedge P (matFormPow (projCurv P) (k'' + 1)) (projCurv P) x)
            simp only [matMulLeft, matWedge, matFormOfEntries_apply, ContinuousAlternatingMap.sum_apply,
              ContinuousAlternatingMap.smul_apply, matFormEntry_apply, wedge] at hMW ⊢
            rw [hMW]
            apply Finset.sum_congr rfl; intro l _
            have hl : matFormEntry (matMulLeft P (matFormPow (projCurv P) (k'' + 1))) a l x =
                matFormEntry (matFormPow (projCurv P) (k'' + 1)) a l x := by
              ext w; exact congrArg (fun α => α w a l) hih
            exact congrArg (fun α => wedgeAlt α _ _) hl
      have hFkP : matMulRight (matFormPow (projCurv P) k) P x = matFormPow (projCurv P) k x := by
        cases k with
        | zero => omega
        | succ k' =>
          have hPR := projCurv_mul_P_right hΩ hP hproj x hx
          apply matForm_ext; intro a b; ext v
          change (∑ l : Fin N, P x l b • castAlt (by omega)
            (matFormEntry (matWedge (matFormPow (projCurv P) k') (projCurv P)) a l x)) v =
            castAlt (by omega) (matFormEntry (matWedge (matFormPow (projCurv P) k') (projCurv P)) a b x) v
          simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
            castAlt_apply]
          have hMW := congrArg (fun α => α (v ∘ finCongr (by omega)) a b)
            (matMulRight_matWedge (matFormPow (projCurv P) k') (projCurv P) P x)
          simp only [matMulRight, matWedge, matFormOfEntries_apply, ContinuousAlternatingMap.sum_apply,
            ContinuousAlternatingMap.smul_apply, matFormEntry_apply, wedge] at hMW ⊢
          rw [hMW]
          apply Finset.sum_congr rfl; intro l _
          have hl : matFormEntry (matMulRight (projCurv P) P) l b x = matFormEntry (projCurv P) l b x := by
            ext w; exact congrArg (fun α => α w l b) hPR
          exact congrArg (fun α => wedgeAlt _ α _) hl
      have hstep1 : matTrace (matWedge (matFormPow (projCurv P) k) (matExtDerivForm (projCurv P))) x =
          matTrace (matMulLeft P (matWedge (matMulRight (matFormPow (projCurv P) k) P) (matExtDerivForm (projCurv P)))) x := by
        have hML := funext (fun y => matMulLeft_matWedge P (matMulRight (matFormPow (projCurv P) k) P) (matExtDerivForm (projCurv P)) y)
        rw [hML]
        ext v; simp only [matTrace, matFormEntry_matWedge, ContinuousAlternatingMap.sum_apply, wedge]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro l _
        have hl : matFormEntry (matMulLeft P (matMulRight (matFormPow (projCurv P) k) P)) i l x =
            matFormEntry (matFormPow (projCurv P) k) i l x := by
          have h1 : matMulLeft P (matMulRight (matFormPow (projCurv P) k) P) x =
              matMulLeft P (matFormPow (projCurv P) k) x := by
            apply matForm_ext; intro c d; ext w
            simp only [matFormEntry_matMulLeft, ContinuousAlternatingMap.sum_apply,
              ContinuousAlternatingMap.smul_apply, smul_eq_mul]
            apply Finset.sum_congr rfl; intro m _
            congr 1; exact congrArg (fun α => α w m d) hFkP
          ext w; exact congrArg (fun α => α w i l) (h1.trans hPFk)
        rw [hl]
      rw [hstep1, matTrace_matMulLeft_comm]
      have hMR : matMulRight (matWedge (matMulRight (matFormPow (projCurv P) k) P) (matExtDerivForm (projCurv P))) P =
          matWedge (matMulRight (matFormPow (projCurv P) k) P) (matMulRight (matExtDerivForm (projCurv P)) P) :=
        funext (fun y => matMulRight_matWedge _ _ _ y)
      have hMW : matWedge (matMulRight (matFormPow (projCurv P) k) P) (matMulRight (matExtDerivForm (projCurv P)) P) =
          matWedge (matFormPow (projCurv P) k) (matMulLeft P (matMulRight (matExtDerivForm (projCurv P)) P)) :=
        funext (fun y => matWedge_matMulRight_left _ _ _ y)
      rw [hMR, hMW]
      ext v; simp only [matTrace, matFormEntry_matWedge, ContinuousAlternatingMap.sum_apply, wedge]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro l _
      have hl : matFormEntry (matMulLeft P (matMulRight (matExtDerivForm (projCurv P)) P)) l i x = 0 := by
        ext w; exact congrArg (fun α => α w l i) hdF_P
      rw [hl, wedgeAlt_zero_right]; rfl
  -- Generalized induction: ∀ m c, Tr(d(F^m) ∧ F^c) = 0
  have hgen : ∀ m c : ℕ,
      matTrace (matWedge (matExtDerivForm (matFormPow (projCurv P) m)) (matFormPow (projCurv P) c)) x = 0 := by
    intro m
    induction m with
    | zero =>
      intro c
      ext v
      simp only [matTrace, matFormEntry_matWedge, matFormEntry_matExtDerivForm, matFormPow,
        ContinuousAlternatingMap.sum_apply, wedge]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro l _
      have h0 : extDeriv (matFormEntry (matZeroForm (fun _ : E => (1 : Matrix (Fin N) (Fin N) ℂ))) i l) x = 0 := by
        have hconst : matFormEntry (matZeroForm (fun _ : E => (1 : Matrix (Fin N) (Fin N) ℂ))) i l =
            fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) ((1 : Matrix (Fin N) (Fin N) ℂ) i l) := by
          ext y w; simp [matFormEntry_matZeroForm]
        rw [hconst]
        ext w; simp [extDeriv, _root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      rw [h0, wedgeAlt_zero_left]; rfl
    | succ m ih =>
      intro c
      have hFm := isSmoothMatFormOn_matFormPow hF m
      have hleib := extDeriv_matWedge hΩ hFm hF hx
      have hpow1 : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      have hdm1 : ∀ i l, matFormEntry (matExtDerivForm (matFormPow (projCurv P) (m + 1))) i l x =
          castAlt (by omega : 2 * m + 1 + 2 = 2 * (m + 1) + 1)
            (matFormEntry (matWedge (matExtDerivForm (matFormPow (projCurv P) m)) (projCurv P)) i l x) +
          castAlt (by omega : 2 * m + (2 + 1) = 2 * (m + 1) + 1)
            (matFormEntry (matWedge (matFormPow (projCurv P) m) (matExtDerivForm (projCurv P))) i l x) := by
        intro i l
        have hcast_d : matFormEntry (matExtDerivForm (matFormPow (projCurv P) (m + 1))) i l x =
            castAlt (by omega : 2 * m + 2 + 1 = 2 * (m + 1) + 1)
              (matFormEntry (matExtDerivForm (matWedge (matFormPow (projCurv P) m) (projCurv P))) i l x) :=
          extDeriv_castForm (Ω := Ω) (by omega : 2 * m + 2 = 2 * (m + 1)) x hx
        rw [hcast_d]
        ext v
        have h := congrArg (fun α => α (v ∘ finCongr (by omega : 2 * m + 2 + 1 = 2 * (m + 1) + 1)) i l) hleib
        rw [hpow1, one_smul] at h
        change matExtDerivForm (matWedge (matFormPow (projCurv P) m) (projCurv P)) x (v ∘ finCongr _) i l = _
        rw [h]; rfl
      ext v
      simp only [matTrace, matFormEntry_matWedge, ContinuousAlternatingMap.sum_apply, wedge]
      simp_rw [hdm1, wedgeAlt_add_left, EvenFormAlg.wedgeAlt_castAlt_left,
        ContinuousAlternatingMap.add_apply, Finset.sum_add_distrib]
      have hterm1 : ∑ i : Fin N, ∑ l : Fin N,
          castAlt (by omega : 2 * m + 1 + 2 + 2 * c = 2 * (m + 1) + 1 + 2 * c)
            (wedgeAlt (matFormEntry (matWedge (matExtDerivForm (matFormPow (projCurv P) m)) (projCurv P)) i l x)
              (matFormEntry (matFormPow (projCurv P) c) l i x)) v = 0 := by
        have hassoc := matWedge_assoc (matExtDerivForm (matFormPow (projCurv P) m)) (projCurv P) (matFormPow (projCurv P) c) x
        have hF1 : matFormPow (projCurv P) 1 x = projCurv P x := by
          apply matForm_ext; intro a b; ext w
          change (∑ k : Fin N, wedgeAlt (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
            ((1 : Matrix (Fin N) (Fin N) ℂ) a k)) (matFormEntry (projCurv P) k b x)) (w ∘ finCongr (by omega)) =
            matFormEntry (projCurv P) a b x w
          simp [wedgeAlt_constOfIsEmpty_left, Matrix.one_apply]
        have hFc1 : matWedge (projCurv P) (matFormPow (projCurv P) c) x =
            castMatForm (by omega : 2 * (1 + c) = 2 + 2 * c) (matFormPow (projCurv P) (1 + c)) x := by
          have hadd := matWedge_matFormPow_add (projCurv P) 1 c x
          apply matForm_ext; intro a b; ext w
          have h := congrArg (fun α => α w a b) hadd
          simp only [matFormEntry_apply, matWedge, matFormOfEntries_apply, ContinuousAlternatingMap.sum_apply,
            wedge] at h ⊢
          rw [← h]
          apply Finset.sum_congr rfl; intro k _
          have hk : matFormEntry (matFormPow (projCurv P) 1) a k x = matFormEntry (projCurv P) a k x := by
            ext z; exact congrArg (fun α => α z a k) hF1
          rw [hk]
        have hsum_eq : ∑ i : Fin N, ∑ l : Fin N,
            castAlt (by omega : 2 * m + 1 + 2 + 2 * c = 2 * (m + 1) + 1 + 2 * c)
              (wedgeAlt (matFormEntry (matWedge (matExtDerivForm (matFormPow (projCurv P) m)) (projCurv P)) i l x)
                (matFormEntry (matFormPow (projCurv P) c) l i x)) v =
            matTrace (matWedge (matExtDerivForm (matFormPow (projCurv P) m)) (matFormPow (projCurv P) (1 + c))) x
              (v ∘ finCongr (by omega)) := by
          have htr1 : ∀ i : Fin N,
              (∑ l : Fin N, wedgeAlt (matFormEntry (matWedge (matExtDerivForm (matFormPow (projCurv P) m)) (projCurv P)) i l x)
                (matFormEntry (matFormPow (projCurv P) c) l i x)) (v ∘ finCongr (by omega)) =
              (∑ k : Fin N, wedgeAlt (matFormEntry (matExtDerivForm (matFormPow (projCurv P) m)) i k x)
                (matFormEntry (matFormPow (projCurv P) (1 + c)) k i x)) (v ∘ finCongr (by omega)) := by
            intro i
            have hi := congrArg (fun α => α (v ∘ finCongr (by omega)) i i) hassoc
            change matWedge (matWedge (matExtDerivForm (matFormPow (projCurv P) m)) (projCurv P))
              (matFormPow (projCurv P) c) x (v ∘ finCongr _) i i = _
            rw [hi]
            change (∑ k : Fin N, wedgeAlt (matFormEntry (matExtDerivForm (matFormPow (projCurv P) m)) i k x)
              (matFormEntry (matWedge (projCurv P) (matFormPow (projCurv P) c)) k i x)) ((v ∘ finCongr _) ∘ finCongr _) = _
            have hk : ∀ k : Fin N, matFormEntry (matWedge (projCurv P) (matFormPow (projCurv P) c)) k i x =
                castAlt (by omega) (matFormEntry (matFormPow (projCurv P) (1 + c)) k i x) := by
              intro k; ext w; exact congrArg (fun α => α w k i) hFc1
            simp_rw [hk, EvenFormAlg.wedgeAlt_castAlt_right, ContinuousAlternatingMap.sum_apply, castAlt_apply]
            rfl
          simp only [castAlt_apply, matTrace, ContinuousAlternatingMap.sum_apply]
          apply Finset.sum_congr rfl; intro i _
          rw [← ContinuousAlternatingMap.sum_apply, htr1 i]
          rfl
        rw [hsum_eq, ih (1 + c)]; rfl
      have hterm2 : ∑ i : Fin N, ∑ l : Fin N,
          castAlt (by omega : 2 * m + (2 + 1) + 2 * c = 2 * (m + 1) + 1 + 2 * c)
            (wedgeAlt (matFormEntry (matWedge (matFormPow (projCurv P) m) (matExtDerivForm (projCurv P))) i l x)
              (matFormEntry (matFormPow (projCurv P) c) l i x)) v = 0 := by
        -- Cyclic trace: Tr((F^m ∧ dF) ∧ F^c) = Tr(F^c ∧ (F^m ∧ dF)) = Tr(F^{c+m} ∧ dF) = 0
        have hcyc := matTrace_matWedge_comm_even (⟨c, by omega⟩ : Even (2 * c))
          (matFormPow (projCurv P) c) (matWedge (matFormPow (projCurv P) m) (matExtDerivForm (projCurv P))) x
        have hassoc := matWedge_assoc (matFormPow (projCurv P) c) (matFormPow (projCurv P) m) (matExtDerivForm (projCurv P)) x
        have hadd := matWedge_matFormPow_add (projCurv P) c m x
        have h0 : matTrace (matWedge (matFormPow (projCurv P) c)
            (matWedge (matFormPow (projCurv P) m) (matExtDerivForm (projCurv P)))) x = 0 := by
          ext w
          have h1 : matTrace (matWedge (matFormPow (projCurv P) c)
              (matWedge (matFormPow (projCurv P) m) (matExtDerivForm (projCurv P)))) x w =
              matTrace (matWedge (matFormPow (projCurv P) (c + m)) (matExtDerivForm (projCurv P))) x
                (w ∘ finCongr (by omega)) := by
            simp only [matTrace, ContinuousAlternatingMap.sum_apply]
            apply Finset.sum_congr rfl; intro i _
            have hi := congrArg (fun α => α (w ∘ finCongr (by omega : 2 * c + 2 * m + 3 = 2 * c + (2 * m + 3))) i i) hassoc
            have hi' : matWedge (matFormPow (projCurv P) c) (matWedge (matFormPow (projCurv P) m) (matExtDerivForm (projCurv P))) x w i i =
                matWedge (matWedge (matFormPow (projCurv P) c) (matFormPow (projCurv P) m)) (matExtDerivForm (projCurv P)) x
                  (w ∘ finCongr (by omega)) i i := by
              change matWedge (matWedge (matFormPow (projCurv P) c) (matFormPow (projCurv P) m)) (matExtDerivForm (projCurv P)) x
                  (w ∘ finCongr (by omega : 2 * c + 2 * m + 3 = 2 * c + (2 * m + 3))) i i =
                matWedge (matFormPow (projCurv P) c) (matWedge (matFormPow (projCurv P) m) (matExtDerivForm (projCurv P))) x
                  ((w ∘ finCongr (by omega : 2 * c + 2 * m + 3 = 2 * c + (2 * m + 3))) ∘
                    finCongr (by omega : 2 * c + (2 * m + 3) = 2 * c + 2 * m + 3)) i i at hi
              have hw : (w ∘ finCongr (by omega : 2 * c + 2 * m + 3 = 2 * c + (2 * m + 3))) ∘
                  finCongr (by omega : 2 * c + (2 * m + 3) = 2 * c + 2 * m + 3) = w := by
                funext t; exact congrArg w (Fin.ext rfl)
              rw [hw] at hi
              exact hi.symm
            change matWedge (matFormPow (projCurv P) c) (matWedge (matFormPow (projCurv P) m) (matExtDerivForm (projCurv P))) x w i i = _
            rw [hi']
            change (∑ k : Fin N, wedgeAlt (matFormEntry (matWedge (matFormPow (projCurv P) c) (matFormPow (projCurv P) m)) i k x)
              (matFormEntry (matExtDerivForm (projCurv P)) k i x)) (w ∘ finCongr _) =
              (∑ k : Fin N, wedgeAlt (matFormEntry (matFormPow (projCurv P) (c + m)) i k x)
                (matFormEntry (matExtDerivForm (projCurv P)) k i x)) _
            have hk : ∀ k : Fin N, matFormEntry (matWedge (matFormPow (projCurv P) c) (matFormPow (projCurv P) m)) i k x =
                castAlt (by omega) (matFormEntry (matFormPow (projCurv P) (c + m)) i k x) := by
              intro k; ext z; exact congrArg (fun α => α z i k) hadd
            simp_rw [hk, EvenFormAlg.wedgeAlt_castAlt_left, ContinuousAlternatingMap.sum_apply, castAlt_apply]
            apply Finset.sum_congr rfl; intro k _
            exact congrArg (wedgeAlt _ _) (by funext t; exact congrArg w (Fin.ext rfl))
          rw [h1, htr_pow_dF (c + m)]; rfl
        have hcyc' : matTrace (matWedge (matWedge (matFormPow (projCurv P) m) (matExtDerivForm (projCurv P)))
            (matFormPow (projCurv P) c)) x = 0 := by
          ext w
          have hcw := congrArg (· (w ∘ finCongr (Nat.add_comm (2 * m + 3) (2 * c)).symm)) hcyc
          rw [h0] at hcw
          simp only [castAlt_apply] at hcw
          have hw : (w ∘ finCongr (Nat.add_comm (2 * m + 3) (2 * c)).symm) ∘
              finCongr (Nat.add_comm (2 * m + 3) (2 * c)) = w := by
            funext t; exact congrArg w (Fin.ext rfl)
          rw [hw] at hcw
          exact hcw.symm
        have := congrArg (· (v ∘ finCongr (by omega : 2 * m + (2 + 1) + 2 * c = 2 * (m + 1) + 1 + 2 * c))) hcyc'
        simpa [matTrace, matFormEntry_matWedge, wedge, castAlt_apply] using this
      rw [hterm1, hterm2, add_zero]; rfl
  -- Specialize hgen j 0!
  rw [extDeriv_matTrace hΩ (isSmoothMatFormOn_matFormPow hF j) hx]
  have h0 := hgen j 0
  ext v
  have hv := congrArg (· (v ∘ finCongr (by omega : 2 * j + 1 = 2 * j + 1 + 2 * 0).symm)) h0
  simp only [matTrace, matFormEntry_matWedge, matFormPow, matFormEntry_matZeroForm,
    wedge, wedgeAlt_constOfIsEmpty_right, Matrix.one_apply, ite_smul, one_smul,
    ContinuousAlternatingMap.sum_apply] at hv
  have hv' : ∑ i : Fin N, extDeriv (matFormEntry (matFormPow (projCurv P) j) i i) x v = 0 := by
    refine Eq.trans ?_ hv
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single i]
    · simp [matFormEntry_matExtDerivForm]
    · intro l _ hne; simp [hne]
    · simp
  simpa [matTrace, matFormEntry_matExtDerivForm, ContinuousAlternatingMap.sum_apply] using hv'

end CurvatureIdentities

end BlackadarHandelman.ChernWeil
