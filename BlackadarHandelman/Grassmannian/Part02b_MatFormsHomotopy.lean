import BlackadarHandelman.Grassmannian.Part02a_DiffForms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Matrix-Valued Differential Forms, Fiber Integration, and Even-Degree Form Algebra

1. Matrix-valued differential forms (`MatForm`), entrywise wedge product `matWedge`,
   matrix exterior derivative, trace, pullback, and graded Leibniz rule.
2. Fiber integration `fiberIntegral` along `[0, 1]`, its smoothness, pullback naturality,
   and Cartan's homotopy formula `extDeriv_fiberIntegral`.
3. The commutative algebra `EvenFormAlg E` of even-degree alternating forms at a point,
   and Newton's identity for matrices over any commutative ring.
-/

open scoped Topology BigOperators Interval Matrix.Norms.Elementwise
open Filter Set MeasureTheory ContinuousAlternatingMap

namespace BlackadarHandelman.ChernWeil

section MatrixForms

variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Matrix-valued differential `p`-form on a real normed space `E`. -/
abbrev MatForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N M p : ℕ) :=
  E → ContinuousAlternatingMap ℝ E (Matrix (Fin N) (Fin M) ℂ) (Fin p)

/-- Continuous linear map extracting the `(i, j)` entry of a complex matrix. -/
noncomputable def matEntryCLM {N M : ℕ} (i : Fin N) (j : Fin M) :
    Matrix (Fin N) (Fin M) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun A => by
      rw [one_mul]
      calc ‖A i j‖ ≤ ‖A i‖ := norm_le_pi_norm (A i) j
        _ ≤ ‖A‖ := norm_le_pi_norm A i)

@[simp]
lemma matEntryCLM_apply {N M : ℕ} (i : Fin N) (j : Fin M) (A : Matrix (Fin N) (Fin M) ℂ) :
    matEntryCLM i j A = A i j := rfl

/-- Extract the `(i, j)` scalar `p`-form from a matrix-valued `p`-form `A`. -/
noncomputable def matFormEntry {N M p : ℕ} (A : MatForm E N M p) (i : Fin N) (j : Fin M) :
    Form E p :=
  fun x => (matEntryCLM i j).compContinuousAlternatingMap (A x)

@[simp]
lemma matFormEntry_apply {N M p : ℕ} (A : MatForm E N M p) (i : Fin N) (j : Fin M)
    (x : E) (v : Fin p → E) :
    matFormEntry A i j x v = A x v i j := rfl

/-- Construct a matrix-valued `p`-form from its `(i, j)` scalar `p`-form entries. -/
noncomputable def matFormOfEntries {N M p : ℕ} (A : Fin N → Fin M → Form E p) :
    MatForm E N M p :=
  fun x => ContinuousAlternatingMap.pi (fun i => ContinuousAlternatingMap.pi (fun j => A i j x))

@[simp]
lemma matFormOfEntries_apply {N M p : ℕ} (A : Fin N → Fin M → Form E p)
    (x : E) (v : Fin p → E) (i : Fin N) (j : Fin M) :
    matFormOfEntries A x v i j = A i j x v := rfl

@[simp]
lemma matFormEntry_matFormOfEntries {N M p : ℕ} (A : Fin N → Fin M → Form E p)
    (i : Fin N) (j : Fin M) :
    matFormEntry (matFormOfEntries A) i j = A i j := by
  ext x v; rfl

@[simp]
lemma matFormOfEntries_matFormEntry {N M p : ℕ} (A : MatForm E N M p) :
    matFormOfEntries (fun i j => matFormEntry A i j) = A := by
  ext x v i j; rfl

lemma matForm_ext {N M p : ℕ} {A B : MatForm E N M p} {x : E}
    (h : ∀ i j, matFormEntry A i j x = matFormEntry B i j x) : A x = B x := by
  ext v i j
  exact congrArg (· v) (h i j)

/-- Smoothness (`C^∞`) of a matrix-valued differential form on `Ω ⊆ E` (entrywise). -/
def IsSmoothMatFormOn (Ω : Set E) {N M p : ℕ} (A : MatForm E N M p) : Prop :=
  ∀ i j, IsSmoothFormOn Ω (matFormEntry A i j)

lemma isSmoothFormOn_matFormEntry {Ω : Set E} {N M p : ℕ} {A : MatForm E N M p}
    (hA : IsSmoothMatFormOn Ω A) (i : Fin N) (j : Fin M) :
    IsSmoothFormOn Ω (matFormEntry A i j) :=
  hA i j

lemma isSmoothMatFormOn_matFormOfEntries {Ω : Set E} {N M p : ℕ}
    {A : Fin N → Fin M → Form E p}
    (hA : ∀ i j, IsSmoothFormOn Ω (A i j)) :
    IsSmoothMatFormOn Ω (matFormOfEntries A) :=
  fun i j => hA i j

/-- View a matrix-valued function `P : E → M_{N×M}(ℂ)` as a matrix-valued `0`-form. -/
noncomputable def matZeroForm {N M : ℕ} (P : E → Matrix (Fin N) (Fin M) ℂ) :
    MatForm E N M 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (P x)

/-- Exterior derivative of a matrix-valued `p`-form (defined entrywise). -/
noncomputable def matExtDerivForm {N M p : ℕ} (A : MatForm E N M p) :
    MatForm E N M (p + 1) :=
  matFormOfEntries (fun i j => extDeriv (matFormEntry A i j))

/-- Exterior derivative `dP` of a matrix-valued function `P : E → M_{N×M}(ℂ)` as a `1`-form. -/
noncomputable def matExtDeriv {N M : ℕ} (P : E → Matrix (Fin N) (Fin M) ℂ) :
    MatForm E N M 1 :=
  matExtDerivForm (matZeroForm P)

@[simp]
lemma matFormEntry_matExtDerivForm {N M p : ℕ} (A : MatForm E N M p)
    (i : Fin N) (j : Fin M) :
    matFormEntry (matExtDerivForm A) i j = extDeriv (matFormEntry A i j) := rfl

lemma matFormEntry_matZeroForm {N M : ℕ} (P : E → Matrix (Fin N) (Fin M) ℂ)
    (i : Fin N) (j : Fin M) (x : E) :
    matFormEntry (matZeroForm P) i j x =
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (P x i j) := by
  ext v; rfl

lemma isSmoothMatFormOn_matZeroForm {Ω : Set E} {N M : ℕ} {P : E → Matrix (Fin N) (Fin M) ℂ}
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) :
    IsSmoothMatFormOn Ω (matZeroForm P) := by
  intro i j
  have hPij : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => P x i j) Ω :=
    (matEntryCLM i j).contDiff.comp_contDiffOn hP
  have heq : matFormEntry (matZeroForm P) i j =
      fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (P x i j) := by
    ext x v; rfl
  rw [heq]
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.contDiff.comp_contDiffOn hPij

lemma isSmoothMatFormOn_matExtDerivForm {Ω : Set E} {N M p : ℕ} {A : MatForm E N M p}
    (hΩ : IsOpen Ω) (hA : IsSmoothMatFormOn Ω A) :
    IsSmoothMatFormOn Ω (matExtDerivForm A) :=
  fun i j => extDeriv_isSmoothOn hΩ (hA i j)

lemma isSmoothMatFormOn_matExtDeriv {Ω : Set E} {N M : ℕ} {P : E → Matrix (Fin N) (Fin M) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) :
    IsSmoothMatFormOn Ω (matExtDeriv P) :=
  isSmoothMatFormOn_matExtDerivForm hΩ (isSmoothMatFormOn_matZeroForm hP)

lemma matExtDerivForm_matExtDeriv {Ω : Set E} {N M : ℕ} {P : E → Matrix (Fin N) (Fin M) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) :
    ∀ x ∈ Ω, matExtDerivForm (matExtDeriv P) x = 0 := by
  intro x hx
  apply matForm_ext
  intro i j
  exact extDeriv_extDeriv hΩ (isSmoothMatFormOn_matZeroForm hP i j) x hx

/-- Matrix-valued wedge product: `(matWedge A B)_{i, l} = ∑ j, A_{i, j} ∧ B_{j, l}`. -/
noncomputable def matWedge {N M L p q : ℕ}
    (A : MatForm E N M p) (B : MatForm E M L q) : MatForm E N L (p + q) :=
  matFormOfEntries (fun i l x => ∑ j : Fin M, wedge (matFormEntry A i j) (matFormEntry B j l) x)

lemma matFormEntry_matWedge {N M L p q : ℕ}
    (A : MatForm E N M p) (B : MatForm E M L q) (i : Fin N) (l : Fin L) (x : E) :
    matFormEntry (matWedge A B) i l x =
      ∑ j : Fin M, wedge (matFormEntry A i j) (matFormEntry B j l) x := rfl

lemma isSmoothMatFormOn_matWedge {Ω : Set E} {N M L p q : ℕ}
    {A : MatForm E N M p} {B : MatForm E M L q}
    (hA : IsSmoothMatFormOn Ω A) (hB : IsSmoothMatFormOn Ω B) :
    IsSmoothMatFormOn Ω (matWedge A B) := by
  intro i l
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ j : Fin M, wedge (matFormEntry A i j) (matFormEntry B j l) x) Ω
  exact ContDiffOn.sum (fun j _ => wedge_isSmoothOn (hA i j) (hB j l))

/-- Left multiplication of a matrix-valued `p`-form by a matrix-valued function `P`. -/
noncomputable def matMulLeft {N M L p : ℕ}
    (P : E → Matrix (Fin N) (Fin M) ℂ) (A : MatForm E M L p) : MatForm E N L p :=
  matFormOfEntries (fun i l x => ∑ j : Fin M, (P x i j) • matFormEntry A j l x)

/-- Right multiplication of a matrix-valued `p`-form by a matrix-valued function `P`. -/
noncomputable def matMulRight {N M L p : ℕ}
    (A : MatForm E N M p) (P : E → Matrix (Fin M) (Fin L) ℂ) : MatForm E N L p :=
  matFormOfEntries (fun i l x => ∑ j : Fin M, (P x j l) • matFormEntry A i j x)

lemma matFormEntry_matMulLeft {N M L p : ℕ}
    (P : E → Matrix (Fin N) (Fin M) ℂ) (A : MatForm E M L p) (i : Fin N) (l : Fin L) (x : E) :
    matFormEntry (matMulLeft P A) i l x = ∑ j : Fin M, (P x i j) • matFormEntry A j l x := rfl

lemma matFormEntry_matMulRight {N M L p : ℕ}
    (A : MatForm E N M p) (P : E → Matrix (Fin M) (Fin L) ℂ) (i : Fin N) (l : Fin L) (x : E) :
    matFormEntry (matMulRight A P) i l x = ∑ j : Fin M, (P x j l) • matFormEntry A i j x := rfl

lemma isSmoothMatFormOn_matMulLeft {Ω : Set E} {N M L p : ℕ}
    {P : E → Matrix (Fin N) (Fin M) ℂ} {A : MatForm E M L p}
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) (hA : IsSmoothMatFormOn Ω A) :
    IsSmoothMatFormOn Ω (matMulLeft P A) := by
  intro i l
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ j : Fin M, (P x i j) • matFormEntry A j l x) Ω
  refine ContDiffOn.sum (fun j _ => ?_)
  exact ((matEntryCLM i j).contDiff.comp_contDiffOn hP).smul (hA j l)

lemma isSmoothMatFormOn_matMulRight {Ω : Set E} {N M L p : ℕ}
    {A : MatForm E N M p} {P : E → Matrix (Fin M) (Fin L) ℂ}
    (hA : IsSmoothMatFormOn Ω A) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) :
    IsSmoothMatFormOn Ω (matMulRight A P) := by
  intro i l
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ j : Fin M, (P x j l) • matFormEntry A i j x) Ω
  refine ContDiffOn.sum (fun j _ => ?_)
  exact ((matEntryCLM j l).contDiff.comp_contDiffOn hP).smul (hA i j)

lemma matWedge_matZeroForm_left {N M L p : ℕ}
    (P : E → Matrix (Fin N) (Fin M) ℂ) (A : MatForm E M L p) (x : E) :
    matWedge (matZeroForm P) A x = castAlt (Nat.zero_add p).symm (matMulLeft P A x) := by
  ext v i l
  change (∑ j : Fin M, wedgeAlt (matFormEntry (matZeroForm P) i j x) (matFormEntry A j l x)) v =
    (∑ j : Fin M, (P x i j) • matFormEntry A j l x) (v ∘ finCongr (Nat.zero_add p).symm)
  simp only [ContinuousAlternatingMap.sum_apply, matFormEntry_matZeroForm,
    wedgeAlt_constOfIsEmpty_left, ContinuousAlternatingMap.smul_apply, castAlt_apply]

lemma matWedge_matZeroForm_right {N M L p : ℕ}
    (A : MatForm E N M p) (P : E → Matrix (Fin M) (Fin L) ℂ) (x : E) :
    matWedge A (matZeroForm P) x = matMulRight A P x := by
  apply matForm_ext
  intro i l
  rw [matFormEntry_matWedge, matFormEntry_matMulRight]
  apply Finset.sum_congr rfl
  intro j _
  change wedgeAlt (matFormEntry A i j x) (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (P x j l)) = _
  exact wedgeAlt_constOfIsEmpty_right _ _

lemma matMulLeft_matMulLeft {N M L K p : ℕ}
    (P : E → Matrix (Fin N) (Fin M) ℂ) (Q : E → Matrix (Fin M) (Fin L) ℂ)
    (A : MatForm E L K p) (x : E) :
    matMulLeft P (matMulLeft Q A) x = matMulLeft (fun y => P y * Q y) A x := by
  apply matForm_ext
  intro i k
  ext v
  simp only [matFormEntry_matMulLeft, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _; ring

lemma matMulRight_matMulRight {N M L K p : ℕ}
    (A : MatForm E N M p) (P : E → Matrix (Fin M) (Fin L) ℂ)
    (Q : E → Matrix (Fin L) (Fin K) ℂ) (x : E) :
    matMulRight (matMulRight A P) Q x = matMulRight A (fun y => P y * Q y) x := by
  apply matForm_ext
  intro i k
  ext v
  simp only [matFormEntry_matMulRight, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _; ring

lemma matMulLeft_matMulRight {N M L K p : ℕ}
    (P : E → Matrix (Fin N) (Fin M) ℂ) (A : MatForm E M L p)
    (Q : E → Matrix (Fin L) (Fin K) ℂ) (x : E) :
    matMulLeft P (matMulRight A Q) x = matMulRight (matMulLeft P A) Q x := by
  apply matForm_ext
  intro i k
  ext v
  simp only [matFormEntry_matMulLeft, matFormEntry_matMulRight,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _; ring

lemma matMulLeft_matWedge {N M L K p q : ℕ}
    (P : E → Matrix (Fin N) (Fin M) ℂ) (A : MatForm E M L p) (B : MatForm E L K q) (x : E) :
    matMulLeft P (matWedge A B) x = matWedge (matMulLeft P A) B x := by
  apply matForm_ext
  intro i k
  rw [matFormEntry_matMulLeft, matFormEntry_matWedge]
  change ∑ j : Fin M, P x i j • ∑ l : Fin L, wedgeAlt (matFormEntry A j l x) (matFormEntry B l k x) =
    ∑ l : Fin L, wedgeAlt (∑ j : Fin M, P x i j • matFormEntry A j l x) (matFormEntry B l k x)
  simp_rw [Finset.smul_sum, wedgeAlt_sum_left, wedgeAlt_smul_left]
  exact Finset.sum_comm

lemma matMulRight_matWedge {N M L K p q : ℕ}
    (A : MatForm E N M p) (B : MatForm E M L q) (P : E → Matrix (Fin L) (Fin K) ℂ) (x : E) :
    matMulRight (matWedge A B) P x = matWedge A (matMulRight B P) x := by
  apply matForm_ext
  intro i k
  rw [matFormEntry_matMulRight, matFormEntry_matWedge]
  change ∑ l : Fin L, P x l k • ∑ j : Fin M, wedgeAlt (matFormEntry A i j x) (matFormEntry B j l x) =
    ∑ j : Fin M, wedgeAlt (matFormEntry A i j x) (∑ l : Fin L, P x l k • matFormEntry B j l x)
  simp_rw [Finset.smul_sum, wedgeAlt_sum_right, wedgeAlt_smul_right]
  exact Finset.sum_comm

lemma matWedge_matMulRight_left {N M L K p q : ℕ}
    (A : MatForm E N M p) (P : E → Matrix (Fin M) (Fin L) ℂ) (B : MatForm E L K q) (x : E) :
    matWedge (matMulRight A P) B x = matWedge A (matMulLeft P B) x := by
  apply matForm_ext
  intro i k
  change ∑ l : Fin L, wedgeAlt (∑ j : Fin M, P x j l • matFormEntry A i j x) (matFormEntry B l k x) =
    ∑ j : Fin M, wedgeAlt (matFormEntry A i j x) (∑ l : Fin L, P x j l • matFormEntry B l k x)
  simp_rw [wedgeAlt_sum_left, wedgeAlt_sum_right, wedgeAlt_smul_left, wedgeAlt_smul_right]
  exact Finset.sum_comm

lemma matWedge_assoc {N M L K p q r : ℕ}
    (A : MatForm E N M p) (B : MatForm E M L q) (C : MatForm E L K r) (x : E) :
    matWedge (matWedge A B) C x =
      castAlt (Nat.add_assoc p q r).symm (matWedge A (matWedge B C) x) := by
  ext v i k
  change (∑ l : Fin L, wedgeAlt (∑ j : Fin M, wedgeAlt (matFormEntry A i j x) (matFormEntry B j l x))
    (matFormEntry C l k x)) v =
    (∑ j : Fin M, wedgeAlt (matFormEntry A i j x)
      (∑ l : Fin L, wedgeAlt (matFormEntry B j l x) (matFormEntry C l k x)))
        (v ∘ finCongr (Nat.add_assoc p q r).symm)
  simp_rw [wedgeAlt_sum_left, wedgeAlt_sum_right, ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  exact congrArg (· v) (wedgeAlt_assoc _ _ _)

/-- Trace of a square matrix-valued `p`-form. -/
noncomputable def matTrace {N p : ℕ} (A : MatForm E N N p) : Form E p :=
  fun x => ∑ i : Fin N, matFormEntry A i i x

lemma isSmoothFormOn_matTrace {Ω : Set E} {N p : ℕ} {A : MatForm E N N p}
    (hA : IsSmoothMatFormOn Ω A) : IsSmoothFormOn Ω (matTrace A) :=
  ContDiffOn.sum (fun i _ => hA i i)

lemma extDeriv_zero_form {p : ℕ} (x : E) :
    _root_.extDeriv (fun _ : E => (0 : ContinuousAlternatingMap ℝ E ℂ (Fin p))) x = 0 := by
  ext v
  simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

lemma extDeriv_matTrace {Ω : Set E} {N p : ℕ} {A : MatForm E N N p}
    (hΩ : IsOpen Ω) (hA : IsSmoothMatFormOn Ω A) {x : E} (hx : x ∈ Ω) :
    extDeriv (matTrace A) x = matTrace (matExtDerivForm A) x := by
  have hd : ∀ i : Fin N, DifferentiableAt ℝ (matFormEntry A i i) x :=
    fun i => ((hA i i).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  change _root_.extDeriv (fun y => ∑ i : Fin N, matFormEntry A i i y) x =
    ∑ i : Fin N, _root_.extDeriv (matFormEntry A i i) x
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact extDeriv_zero_form x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : DifferentiableAt ℝ (fun y => ∑ i ∈ s, matFormEntry A i i y) x :=
      DifferentiableAt.fun_sum (fun i _ => hd i)
    rw [_root_.extDeriv_fun_add (hd a) hs, ih]

/-- Cyclic trace property for matrix wedge when the first form has even degree. -/
lemma matTrace_matWedge_comm_even {N M p q : ℕ} (hp : Even p)
    (A : MatForm E N M p) (B : MatForm E M N q) (x : E) :
    matTrace (matWedge A B) x =
      castAlt (Nat.add_comm q p) (matTrace (matWedge B A) x) := by
  simp only [matTrace, matFormEntry_matWedge, castAlt_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hcomm := wedgeAlt_comm (matFormEntry A i j x) (matFormEntry B j i x)
  rcases hp with ⟨k, rfl⟩
  have hpow : (-1 : ℂ) ^ ((k + k) * q) = 1 := by
    have : (k + k) * q = 2 * (k * q) := by ring
    rw [this, pow_mul]; norm_num
  rw [hpow, one_smul] at hcomm
  exact hcomm

lemma matTrace_matMulLeft_comm {N M p : ℕ}
    (P : E → Matrix (Fin N) (Fin M) ℂ) (A : MatForm E M N p) (x : E) :
    matTrace (matMulLeft P A) x = matTrace (matMulRight A P) x := by
  simp only [matTrace, matFormEntry_matMulLeft, matFormEntry_matMulRight]
  exact Finset.sum_comm

/-- Graded Leibniz rule for matrix-valued wedge product. -/
lemma extDeriv_matWedge {Ω : Set E} {N M L p q : ℕ}
    {A : MatForm E N M p} {B : MatForm E M L q}
    (hΩ : IsOpen Ω) (hA : IsSmoothMatFormOn Ω A) (hB : IsSmoothMatFormOn Ω B)
    {x : E} (hx : x ∈ Ω) :
    matExtDerivForm (matWedge A B) x =
      castAlt (by omega : p + 1 + q = p + q + 1) (matWedge (matExtDerivForm A) B x) +
        (-1 : ℂ) ^ p • castAlt (by omega : p + (q + 1) = p + q + 1) (matWedge A (matExtDerivForm B) x) := by
  have hAij : ∀ i j, DifferentiableAt ℝ (matFormEntry A i j) x :=
    fun i j => ((hA i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hBjl : ∀ j l, DifferentiableAt ℝ (matFormEntry B j l) x :=
    fun j l => ((hB j l).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  ext v i l
  change extDeriv (fun y => ∑ j : Fin M, wedge (matFormEntry A i j) (matFormEntry B j l) y) x v =
    (∑ j : Fin M, wedgeAlt (extDeriv (matFormEntry A i j) x) (matFormEntry B j l x))
      (v ∘ finCongr (by omega : p + 1 + q = p + q + 1)) +
    (-1 : ℂ) ^ p *
      (∑ j : Fin M, wedgeAlt (matFormEntry A i j x) (extDeriv (matFormEntry B j l) x))
        (v ∘ finCongr (by omega : p + (q + 1) = p + q + 1))
  have hsum : extDeriv (fun y => ∑ j : Fin M, wedge (matFormEntry A i j) (matFormEntry B j l) y) x =
      ∑ j : Fin M, extDeriv (wedge (matFormEntry A i j) (matFormEntry B j l)) x := by
    change _root_.extDeriv (fun y => ∑ j : Fin M, wedge (matFormEntry A i j) (matFormEntry B j l) y) x =
      ∑ j : Fin M, _root_.extDeriv (wedge (matFormEntry A i j) (matFormEntry B j l)) x
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact extDeriv_zero_form x
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha' : DifferentiableAt ℝ (wedge (matFormEntry A i a) (matFormEntry B a l)) x :=
        ((wedge_isSmoothOn (hA i a) (hB a l)).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
      have hs' : DifferentiableAt ℝ (fun y => ∑ j ∈ s, wedge (matFormEntry A i j) (matFormEntry B j l) y) x :=
        DifferentiableAt.fun_sum (fun j _ =>
          ((wedge_isSmoothOn (hA i j) (hB j l)).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
      rw [_root_.extDeriv_fun_add ha' hs', ih]
  rw [hsum, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [extDeriv_wedge (hAij i j) (hBjl j l)]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, castAlt_apply, wedge]
  rfl

/-- Pullback of a matrix-valued differential form. -/
noncomputable def pullbackMatForm {N M p : ℕ} (f : E' → E) (A : MatForm E N M p) :
    MatForm E' N M p :=
  matFormOfEntries (fun i j => pullbackForm f (matFormEntry A i j))

@[simp]
lemma matFormEntry_pullbackMatForm {N M p : ℕ} (f : E' → E) (A : MatForm E N M p)
    (i : Fin N) (j : Fin M) :
    matFormEntry (pullbackMatForm f A) i j = pullbackForm f (matFormEntry A i j) := rfl

lemma pullbackMatForm_matWedge {N M L p q : ℕ} (f : E' → E)
    (A : MatForm E N M p) (B : MatForm E M L q) :
    pullbackMatForm f (matWedge A B) = matWedge (pullbackMatForm f A) (pullbackMatForm f B) := by
  ext x v i l
  change (∑ j : Fin M, wedgeAlt (matFormEntry A i j (f x)) (matFormEntry B j l (f x))) (fderiv ℝ f x ∘ v) =
    (∑ j : Fin M, wedgeAlt ((matFormEntry A i j (f x)).compContinuousLinearMap (fderiv ℝ f x))
      ((matFormEntry B j l (f x)).compContinuousLinearMap (fderiv ℝ f x))) v
  simp only [ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (· v) (wedgeAlt_compContinuousLinearMap (matFormEntry A i j (f x)) (matFormEntry B j l (f x)) (fderiv ℝ f x))

lemma pullbackMatForm_matMulLeft {N M L p : ℕ} (f : E' → E)
    (P : E → Matrix (Fin N) (Fin M) ℂ) (A : MatForm E M L p) :
    pullbackMatForm f (matMulLeft P A) = matMulLeft (P ∘ f) (pullbackMatForm f A) := by
  ext x v i l
  change (∑ j : Fin M, (P (f x) i j) • matFormEntry A j l (f x)) (fderiv ℝ f x ∘ v) =
    (∑ j : Fin M, (P (f x) i j) • (matFormEntry A j l (f x)).compContinuousLinearMap (fderiv ℝ f x)) v
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]

lemma pullbackMatForm_matExtDeriv {N M : ℕ} {Ω' : Set E'} {Ω : Set E}
    {f : E' → E} {P : E → Matrix (Fin N) (Fin M) ℂ}
    (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω') (hmaps : MapsTo f Ω' Ω)
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) :
    ∀ x ∈ Ω', pullbackMatForm f (matExtDeriv P) x = matExtDeriv (P ∘ f) x := by
  intro x hx
  apply matForm_ext
  intro i j
  change pullbackForm f (extDeriv (matFormEntry (matZeroForm P) i j)) x =
    extDeriv (matFormEntry (matZeroForm (P ∘ f)) i j) x
  have hpb := extDeriv_pullback hΩ' hΩ hf hmaps (isSmoothMatFormOn_matZeroForm hP i j) x hx
  have h0 : pullbackForm f (matFormEntry (matZeroForm P) i j) =
      matFormEntry (matZeroForm (P ∘ f)) i j := by
    ext y v; rfl
  rw [h0] at hpb
  exact hpb.symm

end MatrixForms

section FiberIntegration

variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Interior product with `∂/∂t = (1, 0) : ℝ × E` pulled back to slice `{t} × E`. -/
noncomputable def sliceContractCLM (k : ℕ) :
    ContinuousAlternatingMap ℝ (ℝ × E) ℂ (Fin (k + 1)) →L[ℝ]
      ContinuousAlternatingMap ℝ E ℂ (Fin k) :=
  LinearMap.mkContinuous
    { toFun := fun α =>
        { toContinuousMultilinearMap :=
            MultilinearMap.mkContinuous
              { toFun := fun v => α (Fin.cons ((1 : ℝ), (0 : E)) (fun i => ((0 : ℝ), v i)))
                map_update_add' := fun v i x y => by
                  let g : (Fin k → E) → (Fin (k + 1) → ℝ × E) :=
                    fun w => Fin.cons ((1 : ℝ), (0 : E)) (fun j => ((0 : ℝ), w j))
                  have h : ∀ z : E, g (Function.update v i z) =
                      Function.update (g v) i.succ ((0 : ℝ), z) := by
                    intro z; funext j
                    cases j using Fin.cases with
                    | zero =>
                      simp [g, Function.update_of_ne (Fin.succ_ne_zero i).symm]
                    | succ j =>
                      by_cases hj : j = i
                      · subst hj; simp [g]
                      · have : j.succ ≠ i.succ := fun h => hj (Fin.succ_injective _ h)
                        simp [g, Function.update, hj, this]
                  change α (g (Function.update v i (x + y))) =
                    α (g (Function.update v i x)) + α (g (Function.update v i y))
                  rw [h, h, h]
                  have hadd : ((0 : ℝ), x + y) = ((0 : ℝ), x) + ((0 : ℝ), y) := by ext <;> simp
                  rw [hadd, α.map_update_add]
                map_update_smul' := fun v i c x => by
                  let g : (Fin k → E) → (Fin (k + 1) → ℝ × E) :=
                    fun w => Fin.cons ((1 : ℝ), (0 : E)) (fun j => ((0 : ℝ), w j))
                  have h : ∀ z : E, g (Function.update v i z) =
                      Function.update (g v) i.succ ((0 : ℝ), z) := by
                    intro z; funext j
                    cases j using Fin.cases with
                    | zero =>
                      simp [g, Function.update_of_ne (Fin.succ_ne_zero i).symm]
                    | succ j =>
                      by_cases hj : j = i
                      · subst hj; simp [g]
                      · have : j.succ ≠ i.succ := fun h => hj (Fin.succ_injective _ h)
                        simp [g, Function.update, hj, this]
                  change α (g (Function.update v i (c • x))) =
                    c • α (g (Function.update v i x))
                  rw [h, h]
                  have hsmul : ((0 : ℝ), c • x) = c • ((0 : ℝ), x) := by ext <;> simp
                  rw [hsmul, α.map_update_smul] }
              ‖α‖ (fun v => by
                simp only [MultilinearMap.coe_mk]
                let u : Fin (k + 1) → ℝ × E := Fin.cons ((1 : ℝ), (0 : E)) (fun i => ((0 : ℝ), v i))
                have hprod : ∏ j : Fin (k + 1), ‖u j‖ = ∏ i : Fin k, ‖v i‖ := by
                  rw [Fin.prod_univ_succ]
                  simp [u, Prod.norm_def]
                rw [← hprod]
                exact α.le_opNorm u)
          map_eq_zero_of_eq' := fun v i j hv hij => by
            exact α.map_eq_zero_of_eq _ (i := i.succ) (j := j.succ)
              (by simp [hv]) (fun h => hij (Fin.succ_injective _ h)) }
      map_add' := fun _ _ => by ext v; rfl
      map_smul' := fun _ _ => by ext v; rfl }
    1 (fun α => by
      rw [one_mul]
      refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg α) (fun v => ?_)
      let u : Fin (k + 1) → ℝ × E := Fin.cons ((1 : ℝ), (0 : E)) (fun i => ((0 : ℝ), v i))
      have hprod : ∏ j : Fin (k + 1), ‖u j‖ = ∏ i : Fin k, ‖v i‖ := by
        rw [Fin.prod_univ_succ]
        simp [u, Prod.norm_def]
      change ‖α u‖ ≤ ‖α‖ * ∏ i : Fin k, ‖v i‖
      rw [← hprod]
      exact α.le_opNorm u)

@[simp]
lemma sliceContractCLM_apply {k : ℕ}
    (α : ContinuousAlternatingMap ℝ (ℝ × E) ℂ (Fin (k + 1))) (v : Fin k → E) :
    sliceContractCLM k α v = α (Fin.cons ((1 : ℝ), (0 : E)) (fun i => ((0 : ℝ), v i))) := rfl

/-- Slice contraction `ι_{∂/∂t} ω` at time `t`. -/
noncomputable def sliceContract {k : ℕ} (ω : Form (ℝ × E) (k + 1)) (t : ℝ) : Form E k :=
  fun x => sliceContractCLM k (ω (t, x))

/-- Fiber integration operator `I(ω)(x) = ∫ t in (0:ℝ)..1, ι_{∂/∂t} ω (t, x)`. -/
noncomputable def fiberIntegral {k : ℕ} (ω : Form (ℝ × E) (k + 1)) : Form E k :=
  fun x => ∫ t in (0 : ℝ)..1, sliceContract ω t x

/-- Naturality of `fiberIntegral` under pullback along `Prod.map id f`. -/
theorem fiberIntegral_pullback {k : ℕ} (f : E' → E) (ω : Form (ℝ × E) (k + 1))
    {I_open : Set ℝ} {Ω : Set E} (hIcc : Set.Icc (0 : ℝ) 1 ⊆ I_open)
    (hω : IsSmoothFormOn (I_open ×ˢ Ω) ω)
    {x' : E'} (hfx' : f x' ∈ Ω) (hf : DifferentiableAt ℝ f x') :
    fiberIntegral (pullbackForm (Prod.map id f) ω) x' =
      pullbackForm f (fiberIntegral ω) x' := by
  let L : ContinuousAlternatingMap ℝ E ℂ (Fin k) →L[ℝ] ContinuousAlternatingMap ℝ E' ℂ (Fin k) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ f x')
  have hslice : ∀ t : ℝ,
      sliceContract (pullbackForm (Prod.map id f) ω) t x' =
        L (sliceContract ω t (f x')) := by
    intro t
    ext v
    have hfd : fderiv ℝ (Prod.map (id : ℝ → ℝ) f) (t, x') =
        (ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ f x') :=
      ((hasFDerivAt_id t).prodMap (t, x') hf.hasFDerivAt).fderiv
    simp only [sliceContract, sliceContractCLM_apply, pullbackForm, L,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, hfd]
    congr 1
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp
  simp only [fiberIntegral, pullbackForm]
  simp_rw [hslice]
  have hint : IntervalIntegrable (fun t => sliceContract ω t (f x')) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hcont : ContinuousOn (fun t : ℝ => ω (t, f x')) (Set.Icc 0 1) :=
      hω.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨hIcc ht, hfx'⟩)
    exact (sliceContractCLM (E := E) k).continuous.comp_continuousOn hcont
  exact ContinuousLinearMap.intervalIntegral_comp_comm L hint

/-- Partial derivative in `E` of a smooth function `F : ℝ × E → Y` is smooth. -/
lemma contDiffOn_partialFDeriv {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {I_open : Set ℝ} {Ω : Set E} (hI : IsOpen I_open) (hΩ : IsOpen Ω)
    {F : ℝ × E → Y} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (I_open ×ˢ Ω)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × E => fderiv ℝ (fun y => F (p.1, y)) p.2) (I_open ×ˢ Ω) := by
  have hD : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) (I_open ×ˢ Ω) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ F (I_open ×ˢ Ω)) (I_open ×ˢ Ω) :=
      hF.fderivWithin (hI.prod hΩ).uniqueDiffOn (by simp)
    exact h1.congr (fun p hp => (fderivWithin_of_isOpen (hI.prod hΩ) hp).symm)
  let inrCLM : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (fderiv ℝ F p).comp inrCLM) (I_open ×ˢ Ω) :=
    ((ContinuousLinearMap.compL ℝ E (ℝ × E) Y).flip inrCLM).contDiff.comp_contDiffOn hD
  refine hcomp.congr (fun p hp => ?_)
  have hFp : DifferentiableAt ℝ F p :=
    (hF.contDiffAt ((hI.prod hΩ).mem_nhds hp)).differentiableAt (by simp)
  have hinc : HasFDerivAt (fun y : E => (p.1, y)) inrCLM p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (hFp.hasFDerivAt.comp p.2 hinc).fderiv

/-- Differentiating a smooth parameter-dependent interval integral `x ↦ ∫ t in (0:ℝ)..1, F (t, x)`
on a finite-dimensional real normed space `E`. -/
lemma hasFDerivAt_intervalIntegral_smooth [FiniteDimensional ℝ E] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {I_open : Set ℝ} {Ω : Set E} (hI : IsOpen I_open) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ I_open)
    (hΩ : IsOpen Ω) {F : ℝ × E → Y} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (I_open ×ˢ Ω))
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, F (t, x))
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => F (t, y)) x₀) x₀ := by
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  have hδ2 : 0 < δ / 2 := half_pos hδpos
  have hcb_sub : Metric.closedBall x₀ (δ / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hδpos)).trans hball
  have hDF_smooth := contDiffOn_partialFDeriv hI hΩ hF
  have hK_compact : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x₀ (δ / 2)) :=
    isCompact_Icc.prod (isCompact_closedBall x₀ (δ / 2))
  have hK_sub : Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x₀ (δ / 2) ⊆ I_open ×ˢ Ω :=
    Set.prod_mono hIcc hcb_sub
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn (hDF_smooth.continuousOn.mono hK_sub)
  have hball_mem : Metric.ball x₀ (δ / 2) ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hδ2
  have hmeas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun t => F (t, x)) (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [hball_mem] with x hx
    have hcont : ContinuousOn (fun t : ℝ => F (t, x)) (Set.Icc 0 1) :=
      hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨hIcc ht, hcb_sub (Metric.ball_subset_closedBall hx)⟩)
    exact (hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hint : IntervalIntegrable (fun t => F (t, x₀)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨hIcc ht, hx₀⟩)
  have hmeas' : AEStronglyMeasurable (fun t => fderiv ℝ (fun y => F (t, y)) x₀)
      (volume.restrict (Ι (0 : ℝ) 1)) := by
    have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ (fun y => F (t, y)) x₀) (Set.Icc 0 1) :=
      hDF_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨hIcc ht, hx₀⟩)
    exact (hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hbound : ∀ᵐ t ∂volume.restrict (Ι (0 : ℝ) 1),
      ∀ x ∈ Metric.ball x₀ (δ / 2), ‖fderiv ℝ (fun y => F (t, y)) x‖ ≤ C := by
    refine (ae_restrict_mem measurableSet_uIoc).mono (fun t ht x hx => ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hC (t, x) ⟨Set.Ioc_subset_Icc_self ht, Metric.ball_subset_closedBall hx⟩
  have hdiff : ∀ᵐ t ∂volume.restrict (Ι (0 : ℝ) 1),
      ∀ x ∈ Metric.ball x₀ (δ / 2),
        HasFDerivAt (fun y => F (t, y)) (fderiv ℝ (fun y => F (t, y)) x) x := by
    refine (ae_restrict_mem measurableSet_uIoc).mono (fun t ht x hx => ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem : (t, x) ∈ I_open ×ˢ Ω := ⟨hIcc (Set.Ioc_subset_Icc_self ht), hcb_sub (Metric.ball_subset_closedBall hx)⟩
    have hFp : DifferentiableAt ℝ F (t, x) :=
      (hF.contDiffAt ((hI.prod hΩ).mem_nhds hmem)).differentiableAt (by simp)
    exact (hFp.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).differentiableAt.hasFDerivAt
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le'' hball_mem hmeas hint hmeas' hbound
    intervalIntegrable_const hdiff

/-- Smoothness (`C^∞`) of a parameter-dependent interval integral `x ↦ ∫ t in (0:ℝ)..1, F (t, x)`. -/
lemma contDiffOn_intervalIntegral_smooth.{u} {E₀ : Type u}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {I_open : Set ℝ} {Ω : Set E₀} (hI : IsOpen I_open) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ I_open)
    (hΩ : IsOpen Ω) :
    ∀ n : ℕ, ∀ {Y' : Type u} [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
      {F : ℝ × E₀ → Y'}, ContDiffOn ℝ (⊤ : ℕ∞) F (I_open ×ˢ Ω) →
        ContDiffOn ℝ (n : WithTop ℕ∞) (fun x => ∫ t in (0 : ℝ)..1, F (t, x)) Ω := by
  intro n
  induction n with
  | zero =>
    intro Y' _ _ _ F hF
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    exact (hasFDerivAt_intervalIntegral_smooth hI hIcc hΩ hF hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro Y' _ _ _ F hF
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_hasFDerivWithinAt (by norm_cast; exact ENat.natCast_ne_top n)]
    intro x hx
    refine ⟨Ω, mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds hx),
      fun h => absurd h (by exact WithTop.coe_ne_top),
      fun x => ∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => F (t, y)) x,
      fun y hy => (hasFDerivAt_intervalIntegral_smooth hI hIcc hΩ hF hy).hasFDerivWithinAt,
      ih (contDiffOn_partialFDeriv hI hΩ hF)⟩

/-- `fiberIntegral ω` is smooth (`C^∞`) on `Ω` whenever `ω` is smooth on `I_open ×ˢ Ω`. -/
theorem fiberIntegral_isSmoothOn [FiniteDimensional ℝ E] {k : ℕ}
    {I_open : Set ℝ} {Ω : Set E} (hI : IsOpen I_open) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ I_open)
    (hΩ : IsOpen Ω) {ω : Form (ℝ × E) (k + 1)} (hω : IsSmoothFormOn (I_open ×ˢ Ω) ω) :
    IsSmoothFormOn Ω (fiberIntegral ω) := by
  have hS : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × E => sliceContractCLM k (ω p)) (I_open ×ˢ Ω) :=
    (sliceContractCLM (E := E) k).contDiff.comp_contDiffOn hω
  rw [IsSmoothFormOn, contDiffOn_infty]
  intro n
  exact contDiffOn_intervalIntegral_smooth hI hIcc hΩ n hS

/-- Cartan's homotopy formula for a closed smooth form `ω` on `I_open ×ˢ Ω`:
`extDeriv (fiberIntegral ω) x = pullbackForm (fun y => (1, y)) ω x - pullbackForm (fun y => (0, y)) ω x`. -/
theorem extDeriv_fiberIntegral [FiniteDimensional ℝ E] {k : ℕ}
    {I_open : Set ℝ} {Ω : Set E} (hI : IsOpen I_open) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ I_open)
    (hΩ : IsOpen Ω) {ω : Form (ℝ × E) (k + 1)} (hω : IsSmoothFormOn (I_open ×ˢ Ω) ω)
    (hclosed : ∀ p ∈ I_open ×ˢ Ω, extDeriv ω p = 0)
    {x : E} (hx : x ∈ Ω) :
    extDeriv (fiberIntegral ω) x =
      pullbackForm (fun y : E => ((1 : ℝ), y)) ω x -
        pullbackForm (fun y : E => ((0 : ℝ), y)) ω x := by
  have hS : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × E => sliceContractCLM k (ω p)) (I_open ×ˢ Ω) :=
    (sliceContractCLM (E := E) k).contDiff.comp_contDiffOn hω
  have hfd : HasFDerivAt (fiberIntegral ω)
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => sliceContract ω t y) x) x :=
    hasFDerivAt_intervalIntegral_smooth hI hIcc hΩ hS hx
  ext v
  simp only [extDeriv, ContinuousAlternatingMap.sub_apply, pullbackForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hf1 : fderiv ℝ (fun y : E => ((1 : ℝ), y)) x = ContinuousLinearMap.inr ℝ ℝ E :=
    ((hasFDerivAt_const (1 : ℝ) x).prodMk (hasFDerivAt_id x)).fderiv
  have hf0 : fderiv ℝ (fun y : E => ((0 : ℝ), y)) x = ContinuousLinearMap.inr ℝ ℝ E :=
    ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)).fderiv
  rw [hf1, hf0, _root_.extDeriv_apply hfd.differentiableAt]
  have hterm : ∀ i : Fin (k + 1),
      (-1 : ℤ) ^ i.val • fderiv ℝ (fun y => fiberIntegral ω y (i.removeNth v)) x (v i) =
      ∫ t in (0 : ℝ)..1,
        (-1 : ℤ) ^ i.val • fderiv ℝ (fun y => sliceContract ω t y (i.removeNth v)) x (v i) := by
    intro i
    let ev2 : ContinuousAlternatingMap ℝ E ℂ (Fin k) →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun α => α (i.removeNth v)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (∏ j, ‖i.removeNth v j‖) (fun α => by rw [mul_comm]; exact α.le_opNorm _)
    have hFi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × E => ev2 (sliceContractCLM k (ω p))) (I_open ×ˢ Ω) :=
      ev2.contDiff.comp_contDiffOn hS
    have hfd_i := hasFDerivAt_intervalIntegral_smooth hI hIcc hΩ hFi hx
    have hEq_nhds : (fun y => fiberIntegral ω y (i.removeNth v)) =ᶠ[𝓝 x]
        (fun y => ∫ t in (0 : ℝ)..1, ev2 (sliceContractCLM k (ω (t, y)))) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have hint_y : IntervalIntegrable (fun t => sliceContract ω t y) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact hS.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => ⟨hIcc ht, hy⟩)
      exact (ContinuousLinearMap.intervalIntegral_comp_comm ev2 hint_y).symm
    rw [hEq_nhds.fderiv_eq, hfd_i.fderiv]
    let ev_vi : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (v i)
    have hint_df : IntervalIntegrable (fun t => fderiv ℝ (fun y => ev2 (sliceContractCLM k (ω (t, y)))) x) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (contDiffOn_partialFDeriv hI hΩ hFi).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨hIcc ht, hx⟩)
    change (-1 : ℤ) ^ i.val • ev_vi (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => ev2 (sliceContractCLM k (ω (t, y)))) x) = _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm ev_vi hint_df]
    simp only [zsmul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    rfl
  simp_rw [hterm]
  have hint_i : ∀ i : Fin (k + 1),
      IntervalIntegrable (fun t => (-1 : ℤ) ^ i.val •
        fderiv ℝ (fun y => sliceContract ω t y (i.removeNth v)) x (v i)) volume 0 1 := by
    intro i
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    let ev2 : ContinuousAlternatingMap ℝ E ℂ (Fin k) →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun α => α (i.removeNth v)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (∏ j, ‖i.removeNth v j‖) (fun α => by rw [mul_comm]; exact α.le_opNorm _)
    have hFi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × E => ev2 (sliceContractCLM k (ω p))) (I_open ×ˢ Ω) :=
      ev2.contDiff.comp_contDiffOn hS
    let ev_vi : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (v i)
    have hcont : ContinuousOn (fun t => fderiv ℝ (fun y => sliceContract ω t y (i.removeNth v)) x (v i)) (Set.Icc 0 1) :=
      ev_vi.continuous.comp_continuousOn
        ((contDiffOn_partialFDeriv hI hΩ hFi).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨hIcc ht, hx⟩))
    exact (continuous_const_smul ((-1 : ℤ) ^ i.val)).comp_continuousOn hcont
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hint_i i)]
  let g : ℝ → ℂ := fun t => ω (t, x) (fun j => ((0 : ℝ), v j))
  have hderiv_g : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g (∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        fderiv ℝ (fun y => sliceContract ω t y (i.removeNth v)) x (v i)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hmem : (t, x) ∈ I_open ×ˢ Ω := ⟨hIcc ht, hx⟩
    have hω_diff : DifferentiableAt ℝ ω (t, x) :=
      (hω.contDiffAt ((hI.prod hΩ).mem_nhds hmem)).differentiableAt (by simp)
    let u : Fin (k + 2) → ℝ × E := Fin.cons ((1 : ℝ), (0 : E)) (fun j => ((0 : ℝ), v j))
    have hcl : extDeriv ω (t, x) u = 0 := by rw [hclosed (t, x) hmem]; rfl
    simp only [extDeriv] at hcl
    rw [_root_.extDeriv_apply hω_diff, Fin.sum_univ_succ] at hcl
    have h0 : (-1 : ℤ) ^ (0 : Fin (k + 2)).val •
        fderiv ℝ (fun p => ω p ((0 : Fin (k + 2)).removeNth u)) (t, x) (u 0) =
        deriv g t := by
      simp only [Fin.val_zero, pow_zero, one_zsmul]
      have hu0 : u 0 = ((1 : ℝ), (0 : E)) := rfl
      have hrem0 : (0 : Fin (k + 2)).removeNth u = fun j => ((0 : ℝ), v j) := by
        funext j; simp [Fin.removeNth, u]
      rw [hrem0, hu0]
      have hev : DifferentiableAt ℝ (fun p : ℝ × E => ω p (fun j => ((0 : ℝ), v j))) (t, x) := by
        let ev : ContinuousAlternatingMap ℝ (ℝ × E) ℂ (Fin (k + 1)) →L[ℝ] ℂ :=
          LinearMap.mkContinuous
            { toFun := fun α => α (fun j => ((0 : ℝ), v j))
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
            (∏ j, ‖((0 : ℝ), v j)‖) (fun α => by rw [mul_comm]; exact α.le_opNorm _)
        exact ev.differentiableAt.comp (t, x) hω_diff
      have hcomp := hev.hasFDerivAt.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) x t))
      have hdg : HasDerivAt g (fderiv ℝ (fun p => ω p (fun j => ((0 : ℝ), v j))) (t, x) ((1 : ℝ), (0 : E))) t := by
        convert hcomp.hasDerivAt using 1
        · funext s; rfl
        · simp
      exact hdg.deriv.symm
    have hsucc : ∀ i : Fin (k + 1),
        (-1 : ℤ) ^ i.succ.val •
          fderiv ℝ (fun p => ω p (i.succ.removeNth u)) (t, x) (u i.succ) =
        -((-1 : ℤ) ^ i.val • fderiv ℝ (fun y => sliceContract ω t y (i.removeNth v)) x (v i)) := by
      intro i
      have hus : u i.succ = ((0 : ℝ), v i) := rfl
      have hrem : i.succ.removeNth u =
          Fin.cons ((1 : ℝ), (0 : E)) (fun j => ((0 : ℝ), i.removeNth v j)) := by
        funext j
        cases j using Fin.cases with
        | zero => simp [Fin.removeNth, u]
        | succ j => simp [Fin.removeNth, u, Fin.succ_succAbove_succ]
      rw [hrem, hus]
      have hfd_eq : fderiv ℝ (fun p => ω p (Fin.cons ((1 : ℝ), (0 : E)) (fun j => ((0 : ℝ), i.removeNth v j))))
          (t, x) ((0 : ℝ), v i) =
          fderiv ℝ (fun y => sliceContract ω t y (i.removeNth v)) x (v i) := by
        let w_i : Fin (k + 1) → ℝ × E :=
          Fin.cons ((1 : ℝ), (0 : E)) (fun j => ((0 : ℝ), i.removeNth v j))
        let ev : ContinuousAlternatingMap ℝ (ℝ × E) ℂ (Fin (k + 1)) →L[ℝ] ℂ :=
          LinearMap.mkContinuous
            { toFun := fun α => α w_i
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
            (∏ j, ‖w_i j‖)
            (fun α => by rw [mul_comm]; exact α.le_opNorm w_i)
        have hev : DifferentiableAt ℝ (fun p => ω p (Fin.cons ((1 : ℝ), (0 : E)) (fun j => ((0 : ℝ), i.removeNth v j)))) (t, x) :=
          ev.differentiableAt.comp (t, x) hω_diff
        have hinc : HasFDerivAt (fun y : E => (t, y)) ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x :=
          (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
        have hcomp := hev.hasFDerivAt.comp x hinc
        have hfd_eq' := congrArg (fun (L : E →L[ℝ] ℂ) => L (v i)) hcomp.fderiv
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply] at hfd_eq'
        exact hfd_eq'.symm
      rw [hfd_eq, Fin.val_succ, pow_succ, zsmul_eq_mul, zsmul_eq_mul]
      push_cast; ring
    rw [h0] at hcl
    simp_rw [hsucc, Finset.sum_neg_distrib] at hcl
    have hval : deriv g t = ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        fderiv ℝ (fun y => sliceContract ω t y (i.removeNth v)) x (v i) := by
      have : deriv g t - ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
          fderiv ℝ (fun y => sliceContract ω t y (i.removeNth v)) x (v i) = 0 := by
        simpa [sub_eq_add_neg] using hcl
      exact sub_eq_zero.mp this
    have hg_diff : DifferentiableAt ℝ g t := by
      let ev : ContinuousAlternatingMap ℝ (ℝ × E) ℂ (Fin (k + 1)) →L[ℝ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun α => α (fun j => ((0 : ℝ), v j))
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          (∏ j, ‖((0 : ℝ), v j)‖) (fun α => by rw [mul_comm]; exact α.le_opNorm _)
      exact (ev.differentiableAt.comp (t, x) hω_diff).comp t
        ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (𝕜 := ℝ) x))
    rw [← hval]
    exact hg_diff.hasDerivAt
  have hint_sum : IntervalIntegrable
      (fun t => ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        fderiv ℝ (fun y => sliceContract ω t y (i.removeNth v)) x (v i)) volume 0 1 := by
    have h := IntervalIntegrable.sum Finset.univ (fun i _ => hint_i i)
    convert h using 1
    funext t; simp [Finset.sum_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hint_sum]
  rfl

end FiberIntegration

section EvenFormAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Graded commutative algebra of even-degree alternating forms at a point of `E`. -/
@[ext]
structure EvenFormAlg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  coeff : (k : ℕ) → ContinuousAlternatingMap ℝ E ℂ (Fin (2 * k))

namespace EvenFormAlg

noncomputable instance : Zero (EvenFormAlg E) := ⟨⟨fun _ => 0⟩⟩

noncomputable instance : One (EvenFormAlg E) :=
  ⟨⟨fun k => if h : k = 0 then castAlt (by omega) (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1) else 0⟩⟩

noncomputable instance : Add (EvenFormAlg E) := ⟨fun a b => ⟨fun k => a.coeff k + b.coeff k⟩⟩
noncomputable instance : Neg (EvenFormAlg E) := ⟨fun a => ⟨fun k => -a.coeff k⟩⟩
noncomputable instance : Sub (EvenFormAlg E) := ⟨fun a b => ⟨fun k => a.coeff k - b.coeff k⟩⟩

noncomputable instance : Mul (EvenFormAlg E) :=
  ⟨fun a b => ⟨fun k => ∑ i : Fin (k + 1),
    castAlt (by have := i.isLt; omega : 2 * i.val + 2 * (k - i.val) = 2 * k)
      (wedgeAlt (a.coeff i.val) (b.coeff (k - i.val)))⟩⟩

@[simp] lemma zero_coeff (k : ℕ) : (0 : EvenFormAlg E).coeff k = 0 := rfl
@[simp] lemma add_coeff (a b : EvenFormAlg E) (k : ℕ) : (a + b).coeff k = a.coeff k + b.coeff k := rfl
@[simp] lemma neg_coeff (a : EvenFormAlg E) (k : ℕ) : (-a).coeff k = -a.coeff k := rfl
@[simp] lemma sub_coeff (a b : EvenFormAlg E) (k : ℕ) : (a - b).coeff k = a.coeff k - b.coeff k := rfl

lemma mul_coeff (a b : EvenFormAlg E) (k : ℕ) :
    (a * b).coeff k = ∑ i : Fin (k + 1),
      castAlt (by have := i.isLt; omega : 2 * i.val + 2 * (k - i.val) = 2 * k)
        (wedgeAlt (a.coeff i.val) (b.coeff (k - i.val))) := rfl

/-- Embed a scalar `c : ℂ` in degree 0 of `EvenFormAlg E`. -/
noncomputable def ofComplex (c : ℂ) : EvenFormAlg E :=
  ⟨fun k => if h : k = 0 then castAlt (by omega) (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c) else 0⟩

/-- Embed a 2-form `α` in degree 1 of `EvenFormAlg E`. -/
noncomputable def ofTwoForm (α : ContinuousAlternatingMap ℝ E ℂ (Fin 2)) : EvenFormAlg E :=
  ⟨fun k => if h : k = 1 then castAlt (by omega) α else 0⟩

lemma one_coeff (k : ℕ) : (1 : EvenFormAlg E).coeff k =
    if h : k = 0 then castAlt (by omega) (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1) else 0 := rfl

lemma one_mul_alg (a : EvenFormAlg E) : (1 : EvenFormAlg E) * a = a := by
  refine EvenFormAlg.ext (funext fun k => ?_)
  rw [mul_coeff, Fin.sum_univ_succ]
  have hrest : ∑ i : Fin k,
      castAlt (by have := i.succ.isLt; omega : 2 * i.succ.val + 2 * (k - i.succ.val) = 2 * k)
        (wedgeAlt ((1 : EvenFormAlg E).coeff i.succ.val) (a.coeff (k - i.succ.val))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h0 : (1 : EvenFormAlg E).coeff i.succ.val = 0 := by
      rw [one_coeff]; simp
    rw [h0, wedgeAlt_zero_left, castAlt_zero]
  rw [hrest, add_zero]
  have h10 : (1 : EvenFormAlg E).coeff 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := by
    rw [one_coeff]; simp
  ext v
  simp only [Fin.val_zero, Nat.sub_zero, h10, wedgeAlt_constOfIsEmpty_left, one_smul]
  rfl

lemma mul_comm_alg (a b : EvenFormAlg E) : a * b = b * a := by
  refine EvenFormAlg.ext (funext fun k => ?_)
  rw [mul_coeff, mul_coeff]
  refine Fintype.sum_equiv (Fin.revPerm (n := k + 1)) _ _ (fun i => ?_)
  have hi : (Fin.revPerm i).val = k - i.val := by
    simp [Fin.revPerm, Fin.val_rev]
  have hsub : k - (Fin.revPerm i).val = i.val := by
    have := i.isLt; omega
  have hcomm := wedgeAlt_comm (a.coeff i.val) (b.coeff (k - i.val))
  have hpow : (-1 : ℂ) ^ ((2 * i.val) * (2 * (k - i.val))) = 1 := by
    have : 2 * i.val * (2 * (k - i.val)) = 2 * (2 * i.val * (k - i.val)) := by ring
    rw [this, pow_mul]; norm_num
  rw [hpow, one_smul] at hcomm
  rw [hcomm, castAlt_trans]
  ext v
  simp only [castAlt_apply]
  have hgen : ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ = k - i.val) (hm₂ : m₂ = i.val)
      (h1 : 2 * (k - i.val) + 2 * i.val = 2 * k) (h2 : 2 * m₁ + 2 * m₂ = 2 * k),
      wedgeAlt (b.coeff (k - i.val)) (a.coeff i.val) (v ∘ finCongr h1) =
        wedgeAlt (b.coeff m₁) (a.coeff m₂) (v ∘ finCongr h2) := by
    intro m₁ m₂ hm₁ hm₂ h1 h2
    subst hm₁; subst hm₂; rfl
  exact hgen (Fin.revPerm i).val (k - (Fin.revPerm i).val) hi hsub _ _

lemma wedgeAlt_castAlt_left {p p' q : ℕ} (h : p = p')
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt (castAlt h α) β = castAlt (by omega : p + q = p' + q) (wedgeAlt α β) := by
  subst h; simp

lemma wedgeAlt_castAlt_right {p q q' : ℕ} (h : q = q')
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt α (castAlt h β) = castAlt (by omega : p + q = p + q') (wedgeAlt α β) := by
  subst h; simp

lemma mul_assoc_alg (a b c : EvenFormAlg E) : (a * b) * c = a * (b * c) := by
  refine EvenFormAlg.ext (funext fun k => ?_)
  rw [mul_coeff, mul_coeff]
  let T : Finset (ℕ × ℕ) :=
    (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)
  let F : (p : ℕ × ℕ) → p ∈ T → ContinuousAlternatingMap ℝ E ℂ (Fin (2 * k)) :=
    fun p hp =>
      castAlt (by
        have hle : p.1 + p.2 ≤ k := (Finset.mem_filter.mp hp).2
        omega : 2 * p.1 + 2 * p.2 + 2 * (k - p.1 - p.2) = 2 * k)
        (wedgeAlt (wedgeAlt (a.coeff p.1) (b.coeff p.2)) (c.coeff (k - p.1 - p.2)))
  have hL : ∑ m : Fin (k + 1),
      castAlt (by have := m.isLt; omega : 2 * m.val + 2 * (k - m.val) = 2 * k)
        (wedgeAlt ((a * b).coeff m.val) (c.coeff (k - m.val))) =
      ∑ p ∈ T.attach, F p.1 p.2 := by
    simp_rw [mul_coeff, wedgeAlt_sum_left, castAlt_sum, wedgeAlt_castAlt_left, castAlt_trans]
    rw [← Fintype.sum_sigma (f := fun x : Σ m : Fin (k + 1), Fin (m.val + 1) =>
      castAlt (by have := x.1.isLt; have := x.2.isLt; omega : 2 * x.2.val + 2 * (x.1.val - x.2.val) + 2 * (k - x.1.val) = 2 * k)
        (wedgeAlt (wedgeAlt (a.coeff x.2.val) (b.coeff (x.1.val - x.2.val))) (c.coeff (k - x.1.val))))]
    refine Finset.sum_bij
      (fun x _ => ⟨(x.2.val, x.1.val - x.2.val), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := x.1.isLt; have := x.2.isLt; omega),
          Finset.mem_range.mpr (by have := x.1.isLt; omega)⟩,
          by have := x.1.isLt; have := x.2.isLt; omega⟩⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun x₁ _ x₂ _ h => by
        have h1 : x₁.2.val = x₂.2.val := congrArg (fun z => z.1.1) h
        have h2 : x₁.1.val - x₁.2.val = x₂.1.val - x₂.2.val := congrArg (fun z => z.1.2) h
        have hm : x₁.1 = x₂.1 := Fin.ext (by have := x₁.2.isLt; have := x₂.2.isLt; omega)
        cases x₁; cases x₂; dsimp at hm; subst hm
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h1)))
      (fun p _ => by
        have hle : p.1.1 + p.1.2 ≤ k := (Finset.mem_filter.mp p.2).2
        refine ⟨⟨⟨p.1.1 + p.1.2, by omega⟩, ⟨p.1.1, by dsimp; omega⟩⟩, Finset.mem_univ _, ?_⟩
        ext <;> simp)
      (fun x _ => by
        have hsub : k - x.2.val - (x.1.val - x.2.val) = k - x.1.val := by
          have := x.1.isLt; have := x.2.isLt; omega
        simp only [F]
        have harg : ∀ m n (hmn : m = n), c.coeff n = castAlt (by omega) (c.coeff m) := fun m n hmn => by subst hmn; simp
        have harg' := harg (k - x.2.val - (x.1.val - x.2.val)) (k - x.1.val) hsub
        rw [harg', wedgeAlt_castAlt_right, castAlt_trans])
  have hR : ∑ i : Fin (k + 1),
      castAlt (by have := i.isLt; omega : 2 * i.val + 2 * (k - i.val) = 2 * k)
        (wedgeAlt (a.coeff i.val) ((b * c).coeff (k - i.val))) =
      ∑ p ∈ T.attach, F p.1 p.2 := by
    simp_rw [mul_coeff, wedgeAlt_sum_right, castAlt_sum, wedgeAlt_castAlt_right, castAlt_trans]
    rw [← Fintype.sum_sigma (f := fun x : Σ i : Fin (k + 1), Fin (k - i.val + 1) =>
      castAlt (by have := x.1.isLt; have := x.2.isLt; omega : 2 * x.1.val + (2 * x.2.val + 2 * (k - x.1.val - x.2.val)) = 2 * k)
        (wedgeAlt (a.coeff x.1.val) (wedgeAlt (b.coeff x.2.val) (c.coeff (k - x.1.val - x.2.val)))))]
    refine Finset.sum_bij
      (fun x _ => ⟨(x.1.val, x.2.val), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr x.1.isLt,
          Finset.mem_range.mpr (by have := x.1.isLt; have := x.2.isLt; omega)⟩,
          by have := x.1.isLt; have := x.2.isLt; omega⟩⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun x₁ _ x₂ _ h => by
        have h1 : x₁.1 = x₂.1 := Fin.ext (congrArg (fun z => z.1.1) h)
        have h2 : x₁.2.val = x₂.2.val := congrArg (fun z => z.1.2) h
        cases x₁; cases x₂; dsimp at h1; subst h1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h2)))
      (fun p _ => by
        have hle : p.1.1 + p.1.2 ≤ k := (Finset.mem_filter.mp p.2).2
        refine ⟨⟨⟨p.1.1, by omega⟩, ⟨p.1.2, by dsimp; omega⟩⟩, Finset.mem_univ _, ?_⟩
        ext <;> simp)
      (fun x _ => by
        simp only [F]
        rw [wedgeAlt_assoc, castAlt_trans])
  rw [hL, hR]

noncomputable instance : CommRing (EvenFormAlg E) where
  add_assoc a b c := by ext k; exact add_assoc _ _ _
  zero_add a := by ext k; exact zero_add _
  add_zero a := by ext k; exact add_zero _
  nsmul := nsmulRec
  add_comm a b := by ext k; exact add_comm _ _
  zsmul := zsmulRec
  neg_add_cancel a := by ext k; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext k; exact sub_eq_add_neg _ _
  mul_assoc := mul_assoc_alg
  one_mul := one_mul_alg
  mul_one a := by rw [mul_comm_alg, one_mul_alg]
  left_distrib a b c := by
    ext k; simp only [mul_coeff, add_coeff, wedgeAlt_add_right, castAlt_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext k; simp only [mul_coeff, add_coeff, wedgeAlt_add_left, castAlt_add, Finset.sum_add_distrib]
  zero_mul a := by ext k; simp [mul_coeff]
  mul_zero a := by ext k; simp [mul_coeff]
  mul_comm := mul_comm_alg

noncomputable instance : SMul ℂ (EvenFormAlg E) := ⟨fun c a => ⟨fun k => c • a.coeff k⟩⟩

@[simp] lemma smul_coeff (c : ℂ) (a : EvenFormAlg E) (k : ℕ) : (c • a).coeff k = c • a.coeff k := rfl

noncomputable instance : Module ℂ (EvenFormAlg E) where
  one_smul a := by ext k; exact one_smul _ _
  mul_smul c d a := by ext k; exact mul_smul _ _ _
  smul_zero c := by ext k; exact smul_zero _
  smul_add c a b := by ext k; exact smul_add _ _ _
  add_smul c d a := by ext k; exact add_smul _ _ _
  zero_smul a := by ext k; exact zero_smul _ _

noncomputable instance : Algebra ℂ (EvenFormAlg E) :=
  Algebra.ofModule
    (fun c a b => by ext k; simp [mul_coeff, wedgeAlt_smul_left, Finset.smul_sum])
    (fun c a b => by ext k; simp [mul_coeff, wedgeAlt_smul_right, Finset.smul_sum])

/-- Ring homomorphism `EvenFormAlg E →+* EvenFormAlg E'` induced by pullback along `L : E' →L[ℝ] E`. -/
noncomputable def pullbackHom {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (L : E' →L[ℝ] E) : EvenFormAlg E →+* EvenFormAlg E' where
  toFun a := ⟨fun k => (a.coeff k).compContinuousLinearMap L⟩
  map_one' := by
    ext k v
    change (if h : k = 0 then castAlt (by omega) (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1) else 0) (L ∘ v) =
      (if h : k = 0 then castAlt (by omega) (ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) 1) else 0) v
    split_ifs <;> simp
  map_mul' a b := by
    ext k v
    simp only [mul_coeff, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.sum_apply, castAlt_apply]
    apply Finset.sum_congr rfl
    intro i _
    have h := congrArg (· (v ∘ finCongr (by have := i.isLt; omega : 2 * i.val + 2 * (k - i.val) = 2 * k)))
      (wedgeAlt_compContinuousLinearMap (a.coeff i.val) (b.coeff (k - i.val)) L)
    exact h
  map_zero' := by ext k v; rfl
  map_add' a b := by ext k v; rfl

end EvenFormAlg

end EvenFormAlgebra

section NewtonIdentity

/-- Product rule for the derivative of a matrix determinant over `R[X]`:
`derivative (det (1 + X • M)) = trace (adjugate (1 + X • M) * M)`. -/
lemma derivative_det_one_add_X_smul {R : Type*} [CommRing R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) :
    Polynomial.derivative ((1 : Matrix (Fin N) (Fin N) (Polynomial R)) + (Polynomial.X : Polynomial R) • M.map (⇑(Polynomial.C (R := R)))).det =
      (Matrix.adjugate ((1 : Matrix (Fin N) (Fin N) (Polynomial R)) + (Polynomial.X : Polynomial R) • M.map (⇑(Polynomial.C (R := R)))) *
        M.map (⇑(Polynomial.C (R := R)))).trace := by
  classical
  let A : Matrix (Fin N) (Fin N) (Polynomial R) := 1 + (Polynomial.X : Polynomial R) • M.map (⇑(Polynomial.C (R := R)))
  have hderiv_entry : ∀ i j : Fin N, Polynomial.derivative (A i j) = Polynomial.C (M i j) := by
    intro i j
    simp only [A, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_C, mul_zero, add_zero, one_mul]
    split_ifs <;> simp
  change Polynomial.derivative A.det = (Matrix.adjugate A * M.map (⇑(Polynomial.C (R := R)))).trace
  rw [Matrix.det_apply, _root_.map_sum]
  simp_rw [Units.smul_def, map_zsmul, Polynomial.derivative_prod_finset]
  have hswap : ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ •
      ∑ i : Fin N, (∏ j ∈ Finset.univ.erase i, A (σ j) j) * Polynomial.derivative (A (σ i) i) =
      ∑ i : Fin N, ∑ k : Fin N,
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i = k),
          Equiv.Perm.sign σ • ∏ j ∈ Finset.univ.erase i, A (σ j) j) * Polynomial.C (M k i) := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin N) => σ i)
      (t := (Finset.univ : Finset (Fin N))) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ hσ
    have hσi : σ i = k := (Finset.mem_filter.mp hσ).2
    rw [hderiv_entry, hσi, smul_mul_assoc]
  simp_rw [← Units.smul_def]
  rw [hswap]
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  rw [← Finset.sum_subset (Finset.filter_subset (fun σ : Equiv.Perm (Fin N) => σ i = k) Finset.univ)]
  · apply Finset.sum_congr rfl
    intro σ hσ
    have hσi : σ i = k := (Finset.mem_filter.mp hσ).2
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h0 : A.updateRow k (Pi.single i 1) (σ i) i = 1 := by
      rw [hσi, Matrix.updateRow_self, Pi.single_eq_same]
    rw [h0, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    have hne : σ j ≠ k := fun h => (Finset.mem_erase.mp hj).1 (σ.injective (h.trans hσi.symm))
    rw [Matrix.updateRow_ne hne]
  · intro σ _ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have h0 : ∏ j : Fin N, A.updateRow k (Pi.single i 1) (σ j) j = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) ?_
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
      have hne : σ.symm k ≠ i := fun h => hσ (by rw [← h, Equiv.apply_symm_apply])
      exact Pi.single_eq_of_ne hne 1
    rw [h0, smul_zero]

/-- Newton's identity for any `N × N` matrix `M` over any commutative ring `R`:
for `r ≥ 1`, `r * coeff r (det (1 + X • M)) = ∑ j < r, (-1)^j * coeff (r - 1 - j) (det (1 + X • M)) * Tr(M^{j+1})`. -/
theorem matrix_newton_identity {R : Type*} [CommRing R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (r : ℕ) (hr : 1 ≤ r) :
    (r : R) * ((1 : Matrix (Fin N) (Fin N) (Polynomial R)) + (Polynomial.X : Polynomial R) • M.map (⇑(Polynomial.C (R := R)))).det.coeff r =
      ∑ j ∈ Finset.range r,
        (-1 : R) ^ j * ((1 : Matrix (Fin N) (Fin N) (Polynomial R)) + (Polynomial.X : Polynomial R) • M.map (⇑(Polynomial.C (R := R)))).det.coeff (r - 1 - j) *
          (M ^ (j + 1)).trace := by
  let A : Matrix (Fin N) (Fin N) (Polynomial R) := 1 + (Polynomial.X : Polynomial R) • M.map (⇑(Polynomial.C (R := R)))
  let MC : Matrix (Fin N) (Fin N) (Polynomial R) := M.map (⇑(Polynomial.C (R := R)))
  let S : Matrix (Fin N) (Fin N) (Polynomial R) :=
    ∑ j ∈ Finset.range r, ((-(Polynomial.X : Polynomial R)) ^ j) • (MC ^ j)
  have htel : A * S = 1 - ((-(Polynomial.X : Polynomial R)) ^ r) • (MC ^ r) := by
    have h1 : A * S = ∑ j ∈ Finset.range r,
        (((-(Polynomial.X : Polynomial R)) ^ j) • (MC ^ j) -
          ((-(Polynomial.X : Polynomial R)) ^ (j + 1)) • (MC ^ (j + 1))) := by
      simp only [A, S, Finset.mul_sum, add_mul, one_mul, Matrix.mul_smul, Matrix.smul_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ', pow_succ', neg_mul, neg_smul, sub_neg_eq_add, smul_smul, mul_comm (Polynomial.X : Polynomial R)]
    rw [h1]
    have hsub := Finset.sum_range_sub' (fun j => ((-(Polynomial.X : Polynomial R)) ^ j) • (MC ^ j)) r
    simp only [pow_zero, one_smul] at hsub
    exact hsub
  have hadj : Matrix.adjugate A * A = A.det • (1 : Matrix (Fin N) (Fin N) (Polynomial R)) :=
    Matrix.adjugate_mul A
  have hmul : Matrix.adjugate A * MC -
      Matrix.adjugate A * (((-(Polynomial.X : Polynomial R)) ^ r) • (MC ^ r)) * MC =
      A.det • (S * MC) := by
    calc Matrix.adjugate A * MC - Matrix.adjugate A * (((-(Polynomial.X : Polynomial R)) ^ r) • (MC ^ r)) * MC
        = Matrix.adjugate A * (1 - ((-(Polynomial.X : Polynomial R)) ^ r) • (MC ^ r)) * MC := by
          simp [mul_sub, sub_mul]
      _ = Matrix.adjugate A * (A * S) * MC := by rw [htel]
      _ = (Matrix.adjugate A * A) * (S * MC) := by simp [Matrix.mul_assoc]
      _ = A.det • (S * MC) := by rw [hadj, Matrix.smul_mul, one_mul]
  have htr := congrArg (fun X => X.trace.coeff (r - 1)) hmul
  have hlhs1 : (Matrix.adjugate A * MC).trace.coeff (r - 1) = (r : R) * A.det.coeff r := by
    rw [← derivative_det_one_add_X_smul M, Polynomial.coeff_derivative]
    have hr1 : r - 1 + 1 = r := by omega
    rw [mul_comm, ← Nat.cast_add_one, hr1]
  have hlhs2 : (Matrix.adjugate A * (((-(Polynomial.X : Polynomial R)) ^ r) • (MC ^ r)) * MC).trace.coeff (r - 1) = 0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hX : (-Polynomial.X : Polynomial R) ^ r = Polynomial.C ((-1 : R) ^ r) * Polynomial.X ^ r := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
    rw [hX, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have hlt : ¬ (r ≤ r - 1) := by omega
    simp [hlt]
  have hrhs : (A.det • (S * MC)).trace.coeff (r - 1) =
      ∑ j ∈ Finset.range r,
        (-1 : R) ^ j * A.det.coeff (r - 1 - j) * (M ^ (j + 1)).trace := by
    rw [Matrix.trace_smul, smul_eq_mul]
    have hSMC : (S * MC).trace =
        ∑ j ∈ Finset.range r, Polynomial.C ((-1 : R) ^ j * (M ^ (j + 1)).trace) * Polynomial.X ^ j := by
      simp only [S, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      have hpow : MC ^ j * MC = (M ^ (j + 1)).map Polynomial.C := by
        rw [← pow_succ, ← RingHom.mapMatrix_apply, map_pow]; rfl
      have htrmap : ((M ^ (j + 1)).map (⇑(Polynomial.C (R := R)))).trace =
          Polynomial.C ((M ^ (j + 1)).trace) := by
        simp [Matrix.trace, Matrix.diag_apply, _root_.map_sum]
      rw [hpow, htrmap, neg_eq_neg_one_mul, mul_pow,
        ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, map_mul]
      ring
    rw [hSMC, Finset.mul_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j ≤ r - 1 := by
      have := Finset.mem_range.mp hj; omega
    rw [mul_comm A.det, mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ j),
      Polynomial.coeff_mul_X_pow' _ _ _, if_pos hjlt]
    ring
  rw [Matrix.trace_sub, Polynomial.coeff_sub, hlhs1, hlhs2, sub_zero, hrhs] at htr
  exact htr

end NewtonIdentity

end BlackadarHandelman.ChernWeil
