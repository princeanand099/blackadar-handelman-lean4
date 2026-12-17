import ChallengeDefs
import BlackadarHandelman.CuntzBasics
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Smooth Atlas on `Gr(k, n)` and Smooth Projection Lift
-/

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra CStarModule

namespace BlackadarHandelman.Grassmannian

/-! ### 0. Matrix Abbreviations, Block Operations, and Calculus Helpers -/

abbrev CSM (m n : ℕ) : Type := CStarMatrix (Fin m) (Fin n) ℂ
abbrev E_chart (k m : ℕ) : Type := CSM m k

private lemma cm_assoc {k l m n : ℕ} (L : CSM k l) (M : CSM l m) (N : CSM m n) : L * M * N = L * (M * N) := Matrix.mul_assoc L M N
private lemma cm_mul1 {m n : ℕ} (M : CSM m n) : M * (1 : CSM n n) = M := Matrix.mul_one M
private lemma cm_1mul {m n : ℕ} (M : CSM m n) : (1 : CSM m m) * M = M := Matrix.one_mul M
private lemma cm_mul0 {l m n : ℕ} (M : CSM l m) : M * (0 : CSM m n) = 0 := Matrix.mul_zero M
private lemma cm_0mul {l m n : ℕ} (M : CSM m n) : (0 : CSM l m) * M = 0 := Matrix.zero_mul M
private lemma cm_amul {l m n : ℕ} (L M : CSM l m) (N : CSM m n) : (L + M) * N = L * N + M * N := Matrix.add_mul L M N
private lemma cm_smul {l m n : ℕ} (L M : CSM l m) (N : CSM m n) : (L - M) * N = L * N - M * N := Matrix.sub_mul L M N
private lemma cm_muls {l m n : ℕ} (L : CSM l m) (M N : CSM m n) : L * (M - N) = L * M - L * N := Matrix.mul_sub L M N
private lemma cm_ctmul {l m n : ℕ} (M : CSM l m) (N : CSM m n) : (M * N).conjTranspose = N.conjTranspose * M.conjTranspose := Matrix.conjTranspose_mul M N
private lemma cm_ctct {m n : ℕ} (M : CSM m n) : M.conjTranspose.conjTranspose = M := by ext i j; exact star_star (M i j)
private lemma cm_ct0 {m n : ℕ} : (0 : CSM m n).conjTranspose = 0 := by ext i j; simp
private lemma cm_ct1 {n : ℕ} : (1 : CSM n n).conjTranspose = 1 := by rw [← CStarMatrix.star_eq_conjTranspose, star_one]

def fromBlocks {k m : ℕ} (A : CSM k k) (B : CSM k m) (C : CSM m k) (D : CSM m m) : CSM (k + m) (k + m) :=
  CStarMatrix.ofMatrix fun i j =>
    Fin.addCases (fun i₁ => Fin.addCases (fun j₁ => A i₁ j₁) (fun j₂ => B i₁ j₂) j)
      (fun i₂ => Fin.addCases (fun j₁ => C i₂ j₁) (fun j₂ => D i₂ j₂) j) i

@[simp] lemma fromBlocks_apply {k m : ℕ} (A : CSM k k) (B : CSM k m) (C : CSM m k) (D : CSM m m) (i j : Fin (k + m)) :
    fromBlocks A B C D i j = Fin.addCases (fun i₁ => Fin.addCases (fun j₁ => A i₁ j₁) (fun j₂ => B i₁ j₂) j)
      (fun i₂ => Fin.addCases (fun j₁ => C i₂ j₁) (fun j₂ => D i₂ j₂) j) i := rfl

def topLeftBlock {k m : ℕ} (P : CSM (k + m) (k + m)) : CSM k k := CStarMatrix.ofMatrix fun i j => P (Fin.castAdd m i) (Fin.castAdd m j)
def topRightBlock {k m : ℕ} (P : CSM (k + m) (k + m)) : CSM k m := CStarMatrix.ofMatrix fun i j => P (Fin.castAdd m i) (Fin.natAdd k j)
def botLeftBlock {k m : ℕ} (P : CSM (k + m) (k + m)) : CSM m k := CStarMatrix.ofMatrix fun i j => P (Fin.natAdd k i) (Fin.castAdd m j)
def botRightBlock {k m : ℕ} (P : CSM (k + m) (k + m)) : CSM m m := CStarMatrix.ofMatrix fun i j => P (Fin.natAdd k i) (Fin.natAdd k j)
def vertStack {k m r : ℕ} (A : CSM k r) (B : CSM m r) : CSM (k + m) r :=
  CStarMatrix.ofMatrix fun i j => Fin.addCases (fun i₁ => A i₁ j) (fun i₂ => B i₂ j) i

@[simp] lemma topLeftBlock_apply {k m : ℕ} (P : CSM (k + m) (k + m)) (i j) : topLeftBlock P i j = P (Fin.castAdd m i) (Fin.castAdd m j) := rfl
@[simp] lemma topRightBlock_apply {k m : ℕ} (P : CSM (k + m) (k + m)) (i j) : topRightBlock P i j = P (Fin.castAdd m i) (Fin.natAdd k j) := rfl
@[simp] lemma botLeftBlock_apply {k m : ℕ} (P : CSM (k + m) (k + m)) (i j) : botLeftBlock P i j = P (Fin.natAdd k i) (Fin.castAdd m j) := rfl
@[simp] lemma botRightBlock_apply {k m : ℕ} (P : CSM (k + m) (k + m)) (i j) : botRightBlock P i j = P (Fin.natAdd k i) (Fin.natAdd k j) := rfl
@[simp] lemma vertStack_apply {k m r : ℕ} (A : CSM k r) (B : CSM m r) (i j) :
    vertStack A B i j = Fin.addCases (fun i₁ => A i₁ j) (fun i₂ => B i₂ j) i := rfl

lemma fromBlocks_decomp {k m : ℕ} (P : CSM (k + m) (k + m)) :
    fromBlocks (topLeftBlock P) (topRightBlock P) (botLeftBlock P) (botRightBlock P) = P := by
  ext i j; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> refine Fin.addCases (fun _ => by simp) (fun _ => by simp) j

@[simp] lemma topLeftBlock_fromBlocks {k m : ℕ} (A : CSM k k) (B : CSM k m) (C : CSM m k) (D : CSM m m) :
    topLeftBlock (fromBlocks A B C D) = A := by ext i j; simp
@[simp] lemma topRightBlock_fromBlocks {k m : ℕ} (A : CSM k k) (B : CSM k m) (C : CSM m k) (D : CSM m m) :
    topRightBlock (fromBlocks A B C D) = B := by ext i j; simp
@[simp] lemma botLeftBlock_fromBlocks {k m : ℕ} (A : CSM k k) (B : CSM k m) (C : CSM m k) (D : CSM m m) :
    botLeftBlock (fromBlocks A B C D) = C := by ext i j; simp

lemma fromBlocks_ct {k m : ℕ} (A : CSM k k) (B : CSM k m) (C : CSM m k) (D : CSM m m) :
    (fromBlocks A B C D).conjTranspose = fromBlocks A.conjTranspose C.conjTranspose B.conjTranspose D.conjTranspose := by
  ext i j; change star (fromBlocks A B C D j i) = _
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
    simp only [fromBlocks_apply, Fin.addCases_left, Fin.addCases_right] <;> rfl

lemma fromBlocks_mul {k m : ℕ} (A₁ : CSM k k) (B₁ : CSM k m) (C₁ : CSM m k) (D₁ : CSM m m)
    (A₂ : CSM k k) (B₂ : CSM k m) (C₂ : CSM m k) (D₂ : CSM m m) :
    fromBlocks A₁ B₁ C₁ D₁ * fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j; change ∑ l : Fin (k + m), fromBlocks A₁ B₁ C₁ D₁ i l * fromBlocks A₂ B₂ C₂ D₂ l j = _
  rw [Fin.sum_univ_add]
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
    simp only [fromBlocks_apply, Fin.addCases_left, Fin.addCases_right] <;> rfl

lemma vertStack_ct_mul {k m r s : ℕ} (A₁ : CSM k r) (B₁ : CSM m r) (A₂ : CSM k s) (B₂ : CSM m s) :
    (vertStack A₁ B₁).conjTranspose * vertStack A₂ B₂ = A₁.conjTranspose * A₂ + B₁.conjTranspose * B₂ := by
  ext i j; change ∑ l : Fin (k + m), star (vertStack A₁ B₁ l i) * vertStack A₂ B₂ l j = _
  rw [Fin.sum_univ_add]; simp only [vertStack_apply, Fin.addCases_left, Fin.addCases_right]; rfl

lemma vertStack_mul_mul_ct {k m r : ℕ} (A : CSM k r) (B : CSM m r) (M : CSM r r) :
    vertStack A B * M * (vertStack A B).conjTranspose =
      fromBlocks (A * M * A.conjTranspose) (A * M * B.conjTranspose) (B * M * A.conjTranspose) (B * M * B.conjTranspose) := by
  ext i j; change ∑ l : Fin r, (∑ t : Fin r, vertStack A B i t * M t l) * star (vertStack A B j l) = _
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
    simp only [vertStack_apply, fromBlocks_apply, Fin.addCases_left, Fin.addCases_right] <;> rfl

lemma vertStack_mul_ct {k m r : ℕ} (A₁ : CSM k r) (B₁ : CSM m r) (A₂ : CSM k r) (B₂ : CSM m r) :
    vertStack A₁ B₁ * (vertStack A₂ B₂).conjTranspose =
      fromBlocks (A₁ * A₂.conjTranspose) (A₁ * B₂.conjTranspose) (B₁ * A₂.conjTranspose) (B₁ * B₂.conjTranspose) := by
  ext i j; change ∑ l : Fin r, vertStack A₁ B₁ i l * star (vertStack A₂ B₂ j l) = _
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
    simp only [vertStack_apply, fromBlocks_apply, Fin.addCases_left, Fin.addCases_right] <;> rfl

lemma csm_bilin_mul (l m n : ℕ) : IsBoundedBilinearMap ℂ (fun p : CSM l m × CSM m n => p.1 * p.2) where
  add_left := Matrix.add_mul; smul_left := Matrix.smul_mul
  add_right := Matrix.mul_add; smul_right := fun c M N => Matrix.mul_smul M c N
  bound := ⟨1, zero_lt_one, fun M N => by simpa using cstarMatrix_norm_mul_le M N⟩

noncomputable def conjTransposeCLM (m n : ℕ) : CSM m n →L[ℝ] CSM n m :=
  LinearMap.mkContinuous
    { toFun := CStarMatrix.conjTranspose, map_add' := Matrix.conjTranspose_add
      map_smul' := fun c M => by ext i j; change star ((c : ℂ) * M j i) = (c : ℂ) * star (M j i); simp [mul_comm] }
    1 (fun M => by change ‖M.conjTranspose‖ ≤ 1 * ‖M‖; rw [one_mul]; exact (cstarMatrix_norm_conjTranspose M).le)

@[simp] lemma conjTransposeCLM_apply {m n : ℕ} (M : CSM m n) : conjTransposeCLM m n M = M.conjTranspose := rfl

noncomputable def botStackCLM (k m r : ℕ) : CSM m r →L[ℂ] CSM (k + m) r := by
  haveI : FiniteDimensional ℂ (CSM m r) := CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  exact LinearMap.toContinuousLinearMap
    { toFun := vertStack (0 : CSM k r)
      map_add' := fun _ _ => by ext i j; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) i
      map_smul' := fun _ _ => by ext i j; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) i }

@[simp] lemma botStackCLM_apply {k m r : ℕ} (B : CSM m r) : botStackCLM k m r B = vertStack 0 B := rfl

noncomputable def topLeftCLM (k m : ℕ) : CSM (k + m) (k + m) →L[ℂ] CSM k k := by
  haveI : FiniteDimensional ℂ (CSM (k + m) (k + m)) := CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  exact LinearMap.toContinuousLinearMap { toFun := topLeftBlock, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

lemma contDiff_csm_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : ℕ}
    {f : E → CSM l m} {g : E → CSM m n} {r : WithTop ℕ∞} (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) :
    ContDiff ℝ r (fun x => f x * g x) :=
  ((csm_bilin_mul l m n).contDiff.restrict_scalars ℝ).comp (hf.prodMk hg)

lemma contDiffOn_csm_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : ℕ} {s : Set E}
    {f : E → CSM l m} {g : E → CSM m n} {r : WithTop ℕ∞} (hf : ContDiffOn ℝ r f s) (hg : ContDiffOn ℝ r g s) :
    ContDiffOn ℝ r (fun x => f x * g x) s :=
  ((csm_bilin_mul l m n).contDiff.restrict_scalars ℝ).comp_contDiffOn (hf.prodMk hg)

lemma contDiffOn_csm_mul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {l m n : ℕ} {s : Set E}
    {f : E → CSM l m} {g : E → CSM m n} {r : WithTop ℕ∞} (hf : ContDiffOn ℂ r f s) (hg : ContDiffOn ℂ r g s) :
    ContDiffOn ℂ r (fun x => f x * g x) s :=
  (csm_bilin_mul l m n).contDiff.comp_contDiffOn (hf.prodMk hg)

private lemma continuous_csm_mul {X : Type*} [TopologicalSpace X] {l m n : ℕ}
    {f : X → CSM l m} {g : X → CSM m n} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) := (csm_bilin_mul l m n).continuous.comp (hf.prodMk hg)

lemma hasFDerivAt_csm_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : ℕ}
    {f : E → CSM l m} {g : E → CSM m n} {f' : E →L[ℝ] CSM l m} {g' : E →L[ℝ] CSM m n} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => f y * g y)
      ((((csm_bilin_mul l m n).deriv (f x, g x)).restrictScalars ℝ).comp (f'.prod g')) x := by
  have h1 : HasFDerivAt (fun p : CSM l m × CSM m n => p.1 * p.2)
      (((csm_bilin_mul l m n).deriv (f x, g x)).restrictScalars ℝ) (f x, g x) :=
    ((csm_bilin_mul l m n).hasFDerivAt (f x, g x)).restrictScalars ℝ
  exact h1.comp x (hf.prodMk hg)

private lemma unit_mat_inj {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    (hinj : Function.Injective (Matrix.toLin' M)) : IsUnit M := by
  let e := LinearEquiv.ofBijective (Matrix.toLin' M) ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Minv := LinearMap.toMatrix' e.symm.toLinearMap
  refine ⟨⟨M, Minv, ?_, ?_⟩, rfl⟩
  · apply Matrix.toLin'.injective; ext v i
    have hc : Matrix.toLin' (M * Minv) = e.toLinearMap.comp e.symm.toLinearMap := by rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']; rfl
    rw [hc]; simp
  · apply Matrix.toLin'.injective; ext v i
    have hc : Matrix.toLin' (Minv * M) = e.symm.toLinearMap.comp e.toLinearMap := by rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']; rfl
    rw [hc]; simp

private lemma unit_csm_mat {k : ℕ} {A : CSM k k} (h : IsUnit (CStarMatrix.ofMatrix.symm A)) : IsUnit A := by
  obtain ⟨u, hu⟩ := h
  refine ⟨⟨A, CStarMatrix.ofMatrix (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ), ?_, ?_⟩, rfl⟩
  · exact CStarMatrix.ofMatrix.symm.injective (show CStarMatrix.ofMatrix.symm A * (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ) = 1 by rw [← hu]; exact u.mul_inv)
  · exact CStarMatrix.ofMatrix.symm.injective (show (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ) * CStarMatrix.ofMatrix.symm A = 1 by rw [← hu]; exact u.inv_mul)

private noncomputable def finsetPerm {k m : ℕ} (S : Finset (Fin (k + m))) (hS : S.card = k) : Equiv.Perm (Fin (k + m)) :=
  have hSc : Sᶜ.card = m := by have := Finset.card_compl S; rw [Fintype.card_fin, hS] at this; omega
  let eS : Fin k ≃ { i : Fin (k + m) // i ∈ S } := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hS)).symm
  let eSc : Fin m ≃ { i : Fin (k + m) // i ∈ Sᶜ } := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hSc)).symm
  finSumFinEquiv.symm.trans ((Equiv.sumCongr eS eSc).trans
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i => if hi : i ∈ S then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := fun s => by cases s with | inl a => simp [a.2] | inr b => simp [Finset.mem_compl.mp b.2]
      right_inv := fun i => by by_cases hi : i ∈ S <;> simp [hi] })

private lemma finsetPerm_mem_iff {k m : ℕ} (S : Finset (Fin (k + m))) (hS : S.card = k) (x : Fin (k + m)) :
    (∃ a : Fin k, (finsetPerm S hS).symm x = Fin.castAdd m a) ↔ x ∈ S := by
  constructor
  · rintro ⟨a, ha⟩; rw [show x = finsetPerm S hS (Fin.castAdd m a) by rw [← ha, Equiv.apply_symm_apply]]; simp [finsetPerm]
  · intro hx
    let eS : Fin k ≃ { i : Fin (k + m) // i ∈ S } := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hS)).symm
    exact ⟨eS.symm ⟨x, hx⟩, (finsetPerm S hS).injective (by rw [Equiv.apply_symm_apply]; simp [finsetPerm, eS])⟩

lemma eq_zero_of_isStarProjection_trace_zero {n : ℕ} {E : CSM n n} (hE : IsStarProjection E)
    (htr : Matrix.trace (CStarMatrix.ofMatrix.symm E) = 0) : E = 0 := by
  have hsq : E.conjTranspose * E = E := by rw [← CStarMatrix.star_eq_conjTranspose, hE.isSelfAdjoint.star_eq, hE.isIdempotentElem.eq]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ‖E j i‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re htr; simp only [Complex.zero_re] at hre; rw [← hre]
    have htr' : Matrix.trace (CStarMatrix.ofMatrix.symm E) = ∑ i : Fin n, ∑ j : Fin n, star (E j i) * E j i := by
      rw [congrArg (fun M => Matrix.trace (CStarMatrix.ofMatrix.symm M)) hsq.symm]; rfl
    rw [htr', Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  ext j i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)))

/-! ### 1A. Standard Affine Chart `chart0` on `Gr k (k + m)` -/

def V0 {k m : ℕ} (Z : E_chart k m) : CSM (k + m) k := vertStack (1 : CSM k k) Z
def gramMat {k m : ℕ} (Z : E_chart k m) : CSM k k := 1 + Z.conjTranspose * Z

lemma V0_conjTranspose_mul_self {k m : ℕ} (Z : E_chart k m) : (V0 Z).conjTranspose * V0 Z = gramMat Z := by
  unfold V0 gramMat; rw [vertStack_ct_mul, cm_ct1, cm_1mul]

lemma gramMat_star {k m : ℕ} (Z : E_chart k m) : star (gramMat Z) = gramMat Z := by
  unfold gramMat; rw [star_add, star_one, CStarMatrix.star_eq_conjTranspose, cm_ctmul, cm_ctct]

lemma isUnit_gramMat {k m : ℕ} (Z : E_chart k m) : IsUnit (gramMat Z) := by
  refine unit_csm_mat (unit_mat_inj ?_); rw [injective_iff_map_eq_zero]; intro v hv
  let Zm := CStarMatrix.ofMatrix.symm Z
  have hM : CStarMatrix.ofMatrix.symm (gramMat Z) = 1 + Zm.conjTranspose * Zm := rfl
  have hq : dotProduct (star v) ((CStarMatrix.ofMatrix.symm (gramMat Z)).mulVec v) = 0 := by
    have hv' : (CStarMatrix.ofMatrix.symm (gramMat Z)).mulVec v = 0 := hv; rw [hv', dotProduct_zero]
  rw [hM, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec] at hq
  have hre := congrArg Complex.re hq
  simp only [Complex.zero_re, Complex.add_re, dotProduct, Complex.re_sum, Pi.star_apply] at hre
  have hnorm : (∑ i : Fin k, ‖v i‖ ^ 2) + (∑ j : Fin m, ‖Zm.mulVec v j‖ ^ 2) = 0 := by
    rw [← hre]; congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;>
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hvs : ∑ i : Fin k, ‖v i‖ ^ 2 = 0 := by
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin k => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _),
      Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin m => ‖Zm.mulVec v j‖ ^ 2) (fun _ _ => sq_nonneg _)]
  ext i; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hvs i (Finset.mem_univ i)))

noncomputable def chart0Val (k m : ℕ) (Z : E_chart k m) : CSM (k + m) (k + m) :=
  V0 Z * Ring.inverse (gramMat Z) * (V0 Z).conjTranspose

lemma chart0Val_isStarProjection {k m : ℕ} (Z : E_chart k m) : IsStarProjection (chart0Val k m Z) := by
  have hinv_mul : Ring.inverse (gramMat Z) * gramMat Z = 1 := Ring.inverse_mul_cancel _ (isUnit_gramMat Z)
  have hinv_star : star (Ring.inverse (gramMat Z)) = Ring.inverse (gramMat Z) := by
    have h1 : gramMat Z * star (Ring.inverse (gramMat Z)) = 1 := by
      calc gramMat Z * star (Ring.inverse (gramMat Z)) = star (Ring.inverse (gramMat Z) * gramMat Z) := by rw [star_mul, gramMat_star]
        _ = 1 := by rw [hinv_mul, star_one]
    calc star (Ring.inverse (gramMat Z)) = Ring.inverse (gramMat Z) * (gramMat Z * star (Ring.inverse (gramMat Z))) := by rw [← mul_assoc, hinv_mul, one_mul]
      _ = Ring.inverse (gramMat Z) := by rw [h1, mul_one]
  refine ⟨by change chart0Val k m Z * chart0Val k m Z = chart0Val k m Z; unfold chart0Val
             calc _ = V0 Z * (Ring.inverse (gramMat Z) * ((V0 Z).conjTranspose * V0 Z)) * Ring.inverse (gramMat Z) * (V0 Z).conjTranspose := by simp only [cm_assoc]
               _ = _ := by rw [V0_conjTranspose_mul_self, hinv_mul, cm_mul1],
          by change star (chart0Val k m Z) = chart0Val k m Z; unfold chart0Val
             rw [CStarMatrix.star_eq_conjTranspose, cm_ctmul, cm_ctmul, cm_ctct, ← CStarMatrix.star_eq_conjTranspose, hinv_star]; simp only [cm_assoc]⟩

lemma chart0Val_trace {k m : ℕ} (Z : E_chart k m) :
    Matrix.trace (CStarMatrix.ofMatrix.symm (chart0Val k m Z)) = (k : ℂ) := by
  let Vm := CStarMatrix.ofMatrix.symm (V0 Z); let Gi := CStarMatrix.ofMatrix.symm (Ring.inverse (gramMat Z))
  change Matrix.trace ((Vm * Gi) * Vm.conjTranspose) = (k : ℂ); rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h1 : Vm.conjTranspose * Vm * Gi = 1 := congrArg CStarMatrix.ofMatrix.symm
    (show (V0 Z).conjTranspose * V0 Z * Ring.inverse (gramMat Z) = 1 by rw [V0_conjTranspose_mul_self, Ring.mul_inverse_cancel _ (isUnit_gramMat Z)])
  rw [h1, Matrix.trace_one, Fintype.card_fin]

noncomputable def chart0 (k m : ℕ) (Z : E_chart k m) : Gr k (k + m) :=
  ⟨chart0Val k m Z, chart0Val_isStarProjection Z, chart0Val_trace Z⟩

lemma contDiff_V0 (k m : ℕ) : ContDiff ℝ ⊤ (V0 (k := k) (m := m)) := by
  have h : V0 (k := k) (m := m) = fun Z => vertStack (1 : CSM k k) 0 + ((botStackCLM k m k).restrictScalars ℝ) Z := by
    ext Z i j; refine Fin.addCases (fun _ => by simp [V0]) (fun _ => by simp [V0]) i
  rw [h]; exact contDiff_const.add ((botStackCLM k m k).restrictScalars ℝ).contDiff

lemma contDiff_gramMat (k m : ℕ) : ContDiff ℝ ⊤ (gramMat (k := k) (m := m)) :=
  contDiff_const.add (contDiff_csm_mul (conjTransposeCLM m k).contDiff contDiff_id)

theorem contDiff_chart0Val (k m : ℕ) : ContDiff ℝ ⊤ (chart0Val k m) := by
  have hV := contDiff_V0 k m; have hG := contDiff_gramMat k m
  have hGi : ContDiff ℝ ⊤ (fun Z : E_chart k m => Ring.inverse (gramMat Z)) := by
    rw [contDiff_iff_contDiffAt]; intro Z; obtain ⟨u, hu⟩ := isUnit_gramMat Z
    exact (hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ⊤ Ring.inverse (gramMat Z)).comp Z hG.contDiffAt
  exact contDiff_csm_mul (contDiff_csm_mul hV hGi) ((conjTransposeCLM (k + m) k).contDiff.comp hV)

lemma hasFDerivAt_V0_zero (k m : ℕ) :
    HasFDerivAt (V0 (k := k) (m := m)) ((botStackCLM k m k).restrictScalars ℝ) 0 := by
  have h : V0 (k := k) (m := m) = fun Z => vertStack (1 : CSM k k) 0 + ((botStackCLM k m k).restrictScalars ℝ) Z := by
    ext Z i j; refine Fin.addCases (fun _ => by simp [V0]) (fun _ => by simp [V0]) i
  rw [h]; exact ((botStackCLM k m k).restrictScalars ℝ).hasFDerivAt.const_add _

lemma hasFDerivAt_gramMat_zero (k m : ℕ) : HasFDerivAt (gramMat (k := k) (m := m)) (0 : E_chart k m →L[ℝ] CSM k k) 0 :=
  ((hasFDerivAt_csm_mul (conjTransposeCLM m k).hasFDerivAt (hasFDerivAt_id (0 : E_chart k m))).congr_fderiv
    (ContinuousLinearMap.ext fun H => by
      change (0 : E_chart k m).conjTranspose * H + H.conjTranspose * (0 : E_chart k m) = 0
      rw [cm_ct0, cm_0mul, cm_mul0, add_zero])).const_add 1

theorem fderiv_chart0Val_zero (k m : ℕ) (H : E_chart k m) :
    fderiv ℝ (chart0Val k m) 0 H = fromBlocks 0 H.conjTranspose H 0 := by
  have hV := hasFDerivAt_V0_zero k m; have hG := hasFDerivAt_gramMat_zero k m
  have hG0 : gramMat (0 : E_chart k m) = 1 := by unfold gramMat; rw [cm_ct0, cm_0mul, add_zero]
  have hGi : HasFDerivAt (fun Z : E_chart k m => Ring.inverse (gramMat Z)) (0 : E_chart k m →L[ℝ] CSM k k) 0 := by
    have hinv : DifferentiableAt ℝ Ring.inverse (gramMat (0 : E_chart k m)) := by
      rw [hG0]; exact (contDiffAt_ringInverse ℝ (n := (1 : ℕ∞)) (1 : (CSM k k)ˣ)).differentiableAt one_ne_zero
    have hc : HasFDerivAt (fun Z : E_chart k m => Ring.inverse (gramMat Z))
        ((fderiv ℝ Ring.inverse (gramMat (0 : E_chart k m))).comp 0) 0 := HasFDerivAt.comp (0 : E_chart k m) hinv.hasFDerivAt hG
    simpa only [ContinuousLinearMap.comp_zero] using hc
  have hfull : HasFDerivAt (chart0Val k m) _ 0 :=
    hasFDerivAt_csm_mul (hasFDerivAt_csm_mul hV hGi) ((conjTransposeCLM (k + m) k).hasFDerivAt.comp (0 : E_chart k m) hV)
  refine (congrArg (fun L => L H) hfull.fderiv).trans ?_
  change V0 (0 : E_chart k m) * Ring.inverse (gramMat (0 : E_chart k m)) * (vertStack (0 : CSM k k) H).conjTranspose +
    (V0 (0 : E_chart k m) * (0 : CSM k k) + vertStack (0 : CSM k k) H * Ring.inverse (gramMat (0 : E_chart k m))) *
      (V0 (0 : E_chart k m)).conjTranspose = _
  rw [hG0, Ring.inverse_one, cm_mul1, cm_mul1, cm_mul0, zero_add]
  have h1 : V0 (0 : E_chart k m) * (vertStack (0 : CSM k k) H).conjTranspose = fromBlocks 0 H.conjTranspose 0 0 := by
    unfold V0; rw [vertStack_mul_ct, cm_ct0, cm_mul0, cm_0mul, cm_0mul, cm_1mul]
  have h2 : vertStack (0 : CSM k k) H * (V0 (0 : E_chart k m)).conjTranspose = fromBlocks 0 0 H 0 := by
    unfold V0; rw [vertStack_mul_ct, cm_ct1, cm_ct0, cm_0mul, cm_mul0, cm_mul0, cm_mul1]
  rw [h1, h2]; ext i j; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> refine Fin.addCases (fun _ => by simp) (fun _ => by simp) j

/-! ### 1B. `U(n)`-Action and Permuted Holomorphic / Smooth Atlas on `Gr k (k + m)` -/

def conjGrVal {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (P : CSM n n) : CSM n n :=
  CStarMatrix.ofMatrix U.1 * P * (CStarMatrix.ofMatrix U.1).conjTranspose

noncomputable def conjGrValCLM {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : CSM n n →L[ℂ] CSM n n := by
  haveI : FiniteDimensional ℂ (CSM n n) := CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  exact LinearMap.toContinuousLinearMap
    { toFun := conjGrVal U, map_add' := fun _ _ => by simp [conjGrVal, mul_add, add_mul], map_smul' := fun _ _ => by simp [conjGrVal] }

lemma contDiff_conjGrVal {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : ContDiff ℝ ⊤ (conjGrVal U) :=
  ((conjGrValCLM U).restrictScalars ℝ).contDiff

lemma u_mul_ct {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : CStarMatrix.ofMatrix U.1 * (CStarMatrix.ofMatrix U.1).conjTranspose = 1 :=
  CStarMatrix.ofMatrix.symm.injective (Matrix.mem_unitaryGroup_iff.mp U.2)

lemma u_ct_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : (CStarMatrix.ofMatrix U.1).conjTranspose * CStarMatrix.ofMatrix U.1 = 1 :=
  CStarMatrix.ofMatrix.symm.injective (Matrix.mem_unitaryGroup_iff'.mp U.2)

def conjGr {k n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (P : Gr k n) : Gr k n :=
  ⟨conjGrVal U P.1, ⟨by
      change conjGrVal U P.1 * conjGrVal U P.1 = conjGrVal U P.1; unfold conjGrVal
      let u := CStarMatrix.ofMatrix U.1
      calc u * P.1 * u.conjTranspose * (u * P.1 * u.conjTranspose)
          = u * P.1 * (u.conjTranspose * u) * P.1 * u.conjTranspose := by simp only [cm_assoc]
        _ = u * (P.1 * P.1) * u.conjTranspose := by rw [u_ct_mul, cm_mul1]; simp only [cm_assoc]
        _ = u * P.1 * u.conjTranspose := by rw [P.2.1.isIdempotentElem.eq],
    by change star (conjGrVal U P.1) = conjGrVal U P.1; unfold conjGrVal
       rw [CStarMatrix.star_eq_conjTranspose, cm_ctmul, cm_ctmul, cm_ctct, ← CStarMatrix.star_eq_conjTranspose, P.2.1.isSelfAdjoint.star_eq]; simp only [cm_assoc]⟩,
   by change Matrix.trace ((U.1 * CStarMatrix.ofMatrix.symm P.1) * U.1.conjTranspose) = (k : ℂ)
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.one_mul]; exact P.2.2⟩

noncomputable def conjGrHomeomorph {k n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : Gr k n ≃ₜ Gr k n where
  toFun := conjGr U; invFun := conjGr U⁻¹
  left_inv P := by
    apply Subtype.ext; let u := CStarMatrix.ofMatrix U.1
    have h1 : CStarMatrix.ofMatrix (U⁻¹).1 = u.conjTranspose := rfl
    change CStarMatrix.ofMatrix (U⁻¹).1 * (u * P.1 * u.conjTranspose) * (CStarMatrix.ofMatrix (U⁻¹).1).conjTranspose = P.1
    rw [h1, cm_ctct]; calc _ = (u.conjTranspose * u) * P.1 * (u.conjTranspose * u) := by simp only [cm_assoc]
      _ = P.1 := by rw [u_ct_mul, cm_1mul, cm_mul1]
  right_inv P := by
    apply Subtype.ext; let u := CStarMatrix.ofMatrix U.1
    have h1 : CStarMatrix.ofMatrix (U⁻¹).1 = u.conjTranspose := rfl
    change u * (CStarMatrix.ofMatrix (U⁻¹).1 * P.1 * (CStarMatrix.ofMatrix (U⁻¹).1).conjTranspose) * u.conjTranspose = P.1
    rw [h1, cm_ctct]; calc _ = (u * u.conjTranspose) * P.1 * (u * u.conjTranspose) := by simp only [cm_assoc]
      _ = P.1 := by rw [u_mul_ct, cm_1mul, cm_mul1]
  continuous_toFun := ((conjGrValCLM U).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((conjGrValCLM U⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : CSM n n := CStarMatrix.ofMatrix fun i j => if i = σ j then 1 else 0
@[simp] lemma permMat_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) : permMat σ i j = if i = σ j then 1 else 0 := rfl

lemma permMat_unitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMat σ).conjTranspose * permMat σ = 1 ∧ permMat σ * (permMat σ).conjTranspose = 1 := by
  refine ⟨by ext i j; change ∑ l, star (permMat σ l i) * permMat σ l j = (1 : Matrix (Fin n) (Fin n) ℂ) i j
             rw [Finset.sum_eq_single (σ i)]
             · by_cases h : i = j
               · subst h; simp [permMat_apply]
               · simp [permMat_apply, h, show σ i ≠ σ j from fun hc => h (σ.injective hc)]
             · intro l _ hl; simp [permMat_apply, hl]
             · intro h; exact absurd (Finset.mem_univ _) h,
          by ext i j; change ∑ l, permMat σ i l * star (permMat σ j l) = (1 : Matrix (Fin n) (Fin n) ℂ) i j
             rw [Finset.sum_eq_single (σ.symm i)]
             · by_cases h : i = j
               · subst h; simp [permMat_apply]
               · simp [permMat_apply, h, Ne.symm h]
             · intro l _ hl; simp [permMat_apply, show i ≠ σ l from fun hc => hl (by rw [hc, Equiv.symm_apply_apply])]
             · intro h; exact absurd (Finset.mem_univ _) h⟩

def permUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨CStarMatrix.ofMatrix.symm (permMat σ), Matrix.mem_unitaryGroup_iff.mpr (congrArg CStarMatrix.ofMatrix.symm (permMat_unitary σ).2)⟩

private lemma perm_conj_at {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : CSM n n) (i j : Fin n) :
    (permMat σ * M * (permMat σ).conjTranspose) i j = M (σ.symm i) (σ.symm j) := by
  change ∑ b, (∑ a, permMat σ i a * M a b) * star (permMat σ j b) = M (σ.symm i) (σ.symm j)
  have h1 : ∀ b, (∑ a, permMat σ i a * M a b) = M (σ.symm i) b := fun b => by
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp [permMat_apply]
    · intro a _ ha; simp [permMat_apply, show i ≠ σ a from fun h => ha (by rw [h, Equiv.symm_apply_apply])]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]; rw [Finset.sum_eq_single (σ.symm j)]
  · simp [permMat_apply]
  · intro b _ hb; simp [permMat_apply, show j ≠ σ b from fun h => hb (by rw [h, Equiv.symm_apply_apply])]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma perm_ct_conj_at {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : CSM n n) (i j : Fin n) :
    ((permMat σ).conjTranspose * M * permMat σ) i j = M (σ i) (σ j) := by
  change ∑ b, (∑ a, star (permMat σ a i) * M a b) * permMat σ b j = M (σ i) (σ j)
  have h1 : ∀ b, (∑ a, star (permMat σ a i) * M a b) = M (σ i) b := fun b => by
    rw [Finset.sum_eq_single (σ i)]
    · simp [permMat_apply]
    · intro a _ ha; simp [permMat_apply, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]; rw [Finset.sum_eq_single (σ j)]
  · simp [permMat_apply]
  · intro b _ hb; simp [permMat_apply, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma perm_cancel {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : CSM n n) :
    (permMat σ).conjTranspose * (permMat σ * M * (permMat σ).conjTranspose) * permMat σ = M := by
  calc _ = ((permMat σ).conjTranspose * permMat σ) * M * ((permMat σ).conjTranspose * permMat σ) := by simp only [cm_assoc]
    _ = M := by rw [(permMat_unitary σ).1, cm_1mul, cm_mul1]

lemma chart0Val_zero_eq {k m : ℕ} : chart0Val k m 0 = fromBlocks (1 : CSM k k) 0 0 0 := by
  unfold chart0Val V0 gramMat
  rw [cm_ct0, cm_0mul, add_zero, Ring.inverse_one, cm_mul1, vertStack_mul_ct, cm_ct1, cm_ct0, cm_1mul, cm_mul0, cm_0mul, cm_0mul]

theorem conjGr_transitive {k m : ℕ} (P : Gr k (k + m)) :
    ∃ U : Matrix.unitaryGroup (Fin (k + m)) ℂ, conjGr U (chart0 k m 0) = P := by
  let Pm := CStarMatrix.ofMatrix.symm P.1
  have hH : Pm.IsHermitian := congrArg CStarMatrix.ofMatrix.symm P.2.1.isSelfAdjoint.star_eq
  let U₀ := hH.eigenvectorUnitary
  let D : Matrix (Fin (k + m)) (Fin (k + m)) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hPm_eq : Pm = U₀.1 * D * U₀.1.conjTranspose := by
    simpa [U₀, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hU1 : U₀.1.conjTranspose * U₀.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp U₀.2
  have hD_sq : D * D = D := by
    have hsq : Pm * Pm = Pm := congrArg CStarMatrix.ofMatrix.symm P.2.1.isIdempotentElem.eq
    calc D * D = U₀.1.conjTranspose * (Pm * Pm) * U₀.1 := by
          rw [hPm_eq]; calc D * D = (U₀.1.conjTranspose * U₀.1) * D * (U₀.1.conjTranspose * U₀.1) * D * (U₀.1.conjTranspose * U₀.1) := by rw [hU1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = U₀.1.conjTranspose * Pm * U₀.1 := by rw [hsq]
      _ = D := by rw [hPm_eq]; calc _ = (U₀.1.conjTranspose * U₀.1) * D * (U₀.1.conjTranspose * U₀.1) := by simp only [Matrix.mul_assoc]
                    _ = D := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have heig : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := fun i => by
    have hi := congrArg (fun M : Matrix (Fin (k + m)) (Fin (k + m)) ℂ => M i i) hD_sq
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul] at hi
    rcases mul_eq_zero.mp (show hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 by linarith [Complex.ofReal_injective hi]) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  let S : Finset (Fin (k + m)) := Finset.univ.filter (fun i => hH.eigenvalues i = 1)
  have hScard : S.card = k := by
    have htrD : Matrix.trace D = (S.card : ℂ) := by
      rw [Matrix.trace_diagonal]; change ∑ i, (RCLike.ofReal (hH.eigenvalues i) : ℂ) = (S.card : ℂ)
      rw [Finset.sum_congr rfl fun i _ => show (RCLike.ofReal (hH.eigenvalues i) : ℂ) = if hH.eigenvalues i = 1 then 1 else 0 by rcases heig i with h | h <;> simp [h]]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have htrPm : Matrix.trace Pm = Matrix.trace D := by rw [hPm_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
    exact Nat.cast_injective (by rw [← htrD, ← htrPm]; exact P.2.2)
  let π := finsetPerm S hScard
  refine ⟨U₀ * permUnitary π, Subtype.ext (CStarMatrix.ofMatrix.symm.injective ?_)⟩
  change (U₀.1 * (permUnitary π).1) * CStarMatrix.ofMatrix.symm (chart0Val k m 0) * (U₀.1 * (permUnitary π).1).conjTranspose = Pm
  rw [hPm_eq, Matrix.conjTranspose_mul]
  have hmid : (permUnitary π).1 * CStarMatrix.ofMatrix.symm (chart0Val k m 0) * (permUnitary π).1.conjTranspose = D := by
    ext i j; change (permMat π * chart0Val k m 0 * (permMat π).conjTranspose) i j = D i j
    rw [perm_conj_at, chart0Val_zero_eq]
    by_cases hij : i = j
    · subst hij; simp only [D, Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      by_cases hi : i ∈ S
      · obtain ⟨a, ha⟩ := (finsetPerm_mem_iff S hScard i).mpr hi; rw [ha]; simp [(Finset.mem_filter.mp hi).2]
      · rcases Fin.addCases (motive := fun x => (∃ a, x = Fin.castAdd m a) ∨ (∃ b, x = Fin.natAdd k b))
            (fun a => Or.inl ⟨a, rfl⟩) (fun b => Or.inr ⟨b, rfl⟩) (π.symm i) with h | ⟨b, hb⟩
        · exact absurd ((finsetPerm_mem_iff S hScard i).mp h) hi
        · rw [hb]; rcases heig i with h0 | h1
          · simp [h0]
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hi
    · simp only [D, Matrix.diagonal_apply_ne _ hij]
      have hne : π.symm i ≠ π.symm j := fun hc => hij (π.symm.injective hc)
      rcases Fin.addCases (motive := fun x => (∃ a, x = Fin.castAdd m a) ∨ (∃ b, x = Fin.natAdd k b))
          (fun a => Or.inl ⟨a, rfl⟩) (fun b => Or.inr ⟨b, rfl⟩) (π.symm i) with ⟨a₁, ha₁⟩ | ⟨b₁, hb₁⟩ <;>
        rcases Fin.addCases (motive := fun x => (∃ a, x = Fin.castAdd m a) ∨ (∃ b, x = Fin.natAdd k b))
          (fun a => Or.inl ⟨a, rfl⟩) (fun b => Or.inr ⟨b, rfl⟩) (π.symm j) with ⟨a₂, ha₂⟩ | ⟨b₂, hb₂⟩
      · rw [ha₁, ha₂]; simp only [fromBlocks_apply, Fin.addCases_left]
        change (1 : Matrix (Fin k) (Fin k) ℂ) a₁ a₂ = 0; simp [show a₁ ≠ a₂ from fun hc => hne (by rw [ha₁, ha₂, hc])]
      · rw [ha₁, hb₂]; simp
      · rw [hb₁, ha₂]; simp
      · rw [hb₁, hb₂]; simp
  calc _ = U₀.1 * ((permUnitary π).1 * CStarMatrix.ofMatrix.symm (chart0Val k m 0) * (permUnitary π).1.conjTranspose) * U₀.1.conjTranspose := by simp only [Matrix.mul_assoc]
    _ = U₀.1 * D * U₀.1.conjTranspose := by rw [hmid]

noncomputable def chartPermVal {k m : ℕ} (σ : Equiv.Perm (Fin (k + m))) (Z : E_chart k m) : CSM (k + m) (k + m) :=
  conjGrVal (permUnitary σ) (chart0Val k m Z)
noncomputable def chartPerm {k m : ℕ} (σ : Equiv.Perm (Fin (k + m))) (Z : E_chart k m) : Gr k (k + m) :=
  conjGr (permUnitary σ) (chart0 k m Z)
def chartOpen {k m : ℕ} (σ : Equiv.Perm (Fin (k + m))) : Set (Gr k (k + m)) :=
  { P | IsUnit (topLeftBlock ((permMat σ).conjTranspose * P.1 * permMat σ)) }

lemma isOpen_chartOpen {k m : ℕ} (σ : Equiv.Perm (Fin (k + m))) : IsOpen (chartOpen σ) := by
  have heq : (fun P : Gr k (k + m) => (permMat σ).conjTranspose * P.1 * permMat σ) = fun P => conjGrVal (permUnitary σ)⁻¹ P.1 := by
    funext P; unfold conjGrVal; have h : CStarMatrix.ofMatrix ((permUnitary σ)⁻¹).1 = (permMat σ).conjTranspose := rfl; rw [h, cm_ctct]
  exact Units.isOpen.preimage ((topLeftCLM k m).continuous.comp (heq ▸ (conjGrValCLM (permUnitary σ)⁻¹).continuous.comp continuous_subtype_val))

lemma chart0Val_blocks {k m : ℕ} (Z : E_chart k m) :
    chart0Val k m Z = fromBlocks (Ring.inverse (gramMat Z)) (Ring.inverse (gramMat Z) * Z.conjTranspose)
      (Z * Ring.inverse (gramMat Z)) (Z * Ring.inverse (gramMat Z) * Z.conjTranspose) := by
  unfold chart0Val V0; rw [vertStack_mul_mul_ct, cm_1mul, cm_ct1, cm_mul1, cm_mul1]

lemma chartPerm_mem_chartOpen {k m : ℕ} (σ : Equiv.Perm (Fin (k + m))) (Z : E_chart k m) : chartPerm σ Z ∈ chartOpen σ := by
  change IsUnit (topLeftBlock ((permMat σ).conjTranspose * (permMat σ * chart0Val k m Z * (permMat σ).conjTranspose) * permMat σ))
  rw [perm_cancel, chart0Val_blocks, topLeftBlock_fromBlocks]
  obtain ⟨u, hu⟩ := isUnit_gramMat Z; rw [← hu, Ring.inverse_unit]; exact u⁻¹.isUnit

noncomputable def chartInv {k m : ℕ} (σ : Equiv.Perm (Fin (k + m))) (P : CSM (k + m) (k + m)) : E_chart k m :=
  botLeftBlock ((permMat σ).conjTranspose * P * permMat σ) * Ring.inverse (topLeftBlock ((permMat σ).conjTranspose * P * permMat σ))

theorem chartInv_chartPerm {k m : ℕ} (σ : Equiv.Perm (Fin (k + m))) (Z : E_chart k m) : chartInv σ (chartPerm σ Z).1 = Z := by
  unfold chartInv; rw [show (permMat σ).conjTranspose * (chartPerm σ Z).1 * permMat σ = chart0Val k m Z from perm_cancel σ _,
    chart0Val_blocks, topLeftBlock_fromBlocks, botLeftBlock_fromBlocks]
  obtain ⟨u, hu⟩ := isUnit_gramMat Z; rw [← hu, Ring.inverse_unit, Ring.inverse_unit, inv_inv, cm_assoc, Units.inv_mul, cm_mul1]

theorem chartPerm_chartInv {k m : ℕ} (σ : Equiv.Perm (Fin (k + m))) {P : Gr k (k + m)} (hP : P ∈ chartOpen σ) :
    chartPerm σ (chartInv σ P.1) = P := by
  let Q := (permMat σ).conjTranspose * P.1 * permMat σ
  have hQ_eq : Q = (conjGr (permUnitary σ)⁻¹ P).1 := by
    have h : CStarMatrix.ofMatrix ((permUnitary σ)⁻¹).1 = (permMat σ).conjTranspose := rfl
    change (permMat σ).conjTranspose * P.1 * permMat σ = CStarMatrix.ofMatrix ((permUnitary σ)⁻¹).1 * P.1 * (CStarMatrix.ofMatrix ((permUnitary σ)⁻¹).1).conjTranspose
    rw [h, cm_ctct]
  have hQp : IsStarProjection Q := hQ_eq ▸ (conjGr (permUnitary σ)⁻¹ P).2.1
  have hQtr : Matrix.trace (CStarMatrix.ofMatrix.symm Q) = (k : ℂ) := hQ_eq ▸ (conjGr (permUnitary σ)⁻¹ P).2.2
  let A := topLeftBlock Q; let B := botLeftBlock Q; let C := topRightBlock Q; let D := botRightBlock Q
  let a := Ring.inverse A; let Z : E_chart k m := B * a
  have hQd : Q = fromBlocks A C B D := (fromBlocks_decomp Q).symm
  have hQs : Q.conjTranspose = Q := by rw [← CStarMatrix.star_eq_conjTranspose, hQp.isSelfAdjoint.star_eq]
  have hQ2 : Q * Q = Q := hQp.isIdempotentElem.eq
  have hAs : A.conjTranspose = A := by have h := congrArg topLeftBlock hQs; rwa [hQd, fromBlocks_ct, topLeftBlock_fromBlocks, topLeftBlock_fromBlocks] at h
  have hC : C = B.conjTranspose := by have h := congrArg topRightBlock hQs; rw [hQd, fromBlocks_ct, topRightBlock_fromBlocks, topRightBlock_fromBlocks] at h; exact h.symm
  have hAe : A * A + B.conjTranspose * B = A := by have h := congrArg topLeftBlock hQ2; rwa [hQd, hC, fromBlocks_mul, topLeftBlock_fromBlocks, topLeftBlock_fromBlocks] at h
  have hBe : B * A + D * B = B := by have h := congrArg botLeftBlock hQ2; rwa [hQd, hC, fromBlocks_mul, botLeftBlock_fromBlocks, botLeftBlock_fromBlocks] at h
  have haA : a * A = 1 := Ring.inverse_mul_cancel A hP; have hAa : A * a = 1 := Ring.mul_inverse_cancel A hP
  have has : a.conjTranspose = a := by
    have h1 : A * a.conjTranspose = 1 := by calc A * a.conjTranspose = (a * A).conjTranspose := by rw [cm_ctmul, hAs]
                                               _ = 1 := by rw [haA, cm_ct1]
    calc a.conjTranspose = a * (A * a.conjTranspose) := by rw [← cm_assoc, haA, cm_1mul]
      _ = a := by rw [h1, cm_mul1]
  have hGi : Ring.inverse (gramMat Z) = A := by
    have hAG : A * gramMat Z = 1 := by
      unfold gramMat; rw [mul_add, cm_mul1]
      calc A + A * (Z.conjTranspose * Z) = A + (A * a) * (B.conjTranspose * B) * a := by simp only [Z, cm_ctmul, has, cm_assoc]
        _ = (A * A + B.conjTranspose * B) * a := by rw [hAa, cm_1mul, add_mul, cm_assoc, cm_assoc, hAa, cm_mul1]
        _ = 1 := by rw [hAe, hAa]
    calc Ring.inverse (gramMat Z) = (A * gramMat Z) * Ring.inverse (gramMat Z) := by rw [hAG, cm_1mul]
      _ = A := by rw [cm_assoc, Ring.mul_inverse_cancel _ (isUnit_gramMat Z), cm_mul1]
  let P0 := chart0Val k m Z
  have hP0 : P0 = fromBlocks A B.conjTranspose B (B * a * B.conjTranspose) := by
    change chart0Val k m Z = _; rw [chart0Val_blocks, hGi]
    have h1 : Z * A = B := by simp only [Z, cm_assoc, haA, cm_mul1]
    have h2 : A * Z.conjTranspose = B.conjTranspose := by simp only [Z, cm_ctmul, has, ← cm_assoc, hAa, cm_1mul]
    have h3 : Z * A * Z.conjTranspose = B * a * B.conjTranspose := by rw [h1]; simp only [Z, cm_ctmul, has, cm_assoc]
    rw [h3, h1, h2]
  have hQP0 : Q * P0 = P0 := by
    rw [hQd, hC, hP0, fromBlocks_mul]
    have h12 : A * B.conjTranspose + B.conjTranspose * (B * a * B.conjTranspose) = B.conjTranspose := by
      calc _ = A * (A * a) * B.conjTranspose + B.conjTranspose * B * (a * B.conjTranspose) := by rw [hAa, cm_mul1]; simp only [cm_assoc]
        _ = (A * A + B.conjTranspose * B) * (a * B.conjTranspose) := by rw [cm_amul]; simp only [cm_assoc]
        _ = B.conjTranspose := by rw [hAe, ← cm_assoc, hAa, cm_1mul]
    have h22 : B * B.conjTranspose + D * (B * a * B.conjTranspose) = B * a * B.conjTranspose := by
      calc _ = B * B.conjTranspose + (D * B) * (a * B.conjTranspose) := by simp only [cm_assoc]
        _ = B * B.conjTranspose + (B - B * A) * (a * B.conjTranspose) := by rw [eq_sub_of_add_eq' hBe]
        _ = B * B.conjTranspose + (B * a * B.conjTranspose - B * (A * a) * B.conjTranspose) := by rw [cm_smul]; simp only [cm_assoc]
        _ = B * a * B.conjTranspose := by rw [hAa, cm_mul1]; abel
    rw [hAe, h12, hBe, h22]
  have hP0Q : P0 * Q = P0 := by
    have h := congrArg CStarMatrix.conjTranspose hQP0
    rwa [cm_ctmul, hQs, ← CStarMatrix.star_eq_conjTranspose, (chart0Val_isStarProjection Z).isSelfAdjoint.star_eq] at h
  have hEp : IsStarProjection (Q - P0) :=
    ⟨by change (Q - P0) * (Q - P0) = Q - P0; rw [sub_mul, mul_sub, mul_sub, hQ2, hQP0, hP0Q, (chart0Val_isStarProjection Z).isIdempotentElem.eq]; abel,
     by change star (Q - P0) = Q - P0; rw [star_sub, hQp.isSelfAdjoint.star_eq, (chart0Val_isStarProjection Z).isSelfAdjoint.star_eq]⟩
  have hEQ : Q = P0 := sub_eq_zero.mp (eq_zero_of_isStarProjection_trace_zero hEp (by
    change Matrix.trace (CStarMatrix.ofMatrix.symm Q - CStarMatrix.ofMatrix.symm P0) = 0; rw [Matrix.trace_sub, hQtr, chart0Val_trace Z, sub_self]))
  apply Subtype.ext; change permMat σ * P0 * (permMat σ).conjTranspose = P.1; rw [← hEQ]
  calc _ = (permMat σ * (permMat σ).conjTranspose) * P.1 * (permMat σ * (permMat σ).conjTranspose) := by simp only [Q, cm_assoc]
    _ = P.1 := by rw [(permMat_unitary σ).2, cm_1mul, cm_mul1]

theorem chartOpen_cover {k m : ℕ} (P : Gr k (k + m)) : ∃ σ : Equiv.Perm (Fin (k + m)), P ∈ chartOpen σ := by
  obtain ⟨U, hU⟩ := conjGr_transitive P
  let Wc : CSM (k + m) k := CStarMatrix.ofMatrix U.1 * V0 (0 : E_chart k m)
  let W : Matrix (Fin (k + m)) (Fin k) ℂ := CStarMatrix.ofMatrix.symm Wc
  have hG0 : gramMat (0 : E_chart k m) = 1 := by unfold gramMat; rw [cm_ct0, cm_0mul, add_zero]
  have hW_orth : W.conjTranspose * W = 1 := congrArg CStarMatrix.ofMatrix.symm (show Wc.conjTranspose * Wc = 1 by
    calc _ = (V0 (0 : E_chart k m)).conjTranspose * ((CStarMatrix.ofMatrix U.1).conjTranspose * CStarMatrix.ofMatrix U.1) * V0 (0 : E_chart k m) := by simp only [Wc, cm_ctmul, cm_assoc]
      _ = 1 := by rw [u_ct_mul, cm_mul1, V0_conjTranspose_mul_self, hG0])
  have hP_eq : CStarMatrix.ofMatrix.symm P.1 = W * W.conjTranspose := congrArg CStarMatrix.ofMatrix.symm (show P.1 = Wc * Wc.conjTranspose by
    rw [← hU]; change CStarMatrix.ofMatrix U.1 * chart0Val k m 0 * (CStarMatrix.ofMatrix U.1).conjTranspose = _
    unfold chart0Val; rw [hG0, Ring.inverse_one, cm_mul1]; simp only [Wc, cm_ctmul, cm_assoc])
  let row : Fin (k + m) → (Fin k → ℂ) := fun i j => W i j
  have hspan : Submodule.span ℂ (Set.range row) = ⊤ := by
    rw [eq_top_iff]; intro c _
    have hc : ∑ i : Fin (k + m), (∑ l : Fin k, star (W i l) * c l) • row i = c := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row, Finset.sum_mul]; rw [Finset.sum_comm]
      have h1 : ∀ l : Fin k, ∑ i, star (W i l) * c l * W i j = (W.conjTranspose * W) l j * c l := fun l => by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [h1, hW_orth, Matrix.one_apply]; simp
    rw [← hc]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℂ (Set.range row)
  have ht_top : Submodule.span ℂ (Set.range (Subtype.val : t → Fin k → ℂ)) = ⊤ := by rw [Subtype.range_coe, ht_span, hspan]
  let : Fintype t := ((Set.finite_range row).subset ht_sub).fintype
  have ht_card : Fintype.card t = k := by have h := Module.finrank_eq_card_basis (Module.Basis.mk ht_li (le_of_eq ht_top.symm)); rw [Module.finrank_fin_fun] at h; exact h.symm
  choose idx hidx using (fun x : t => ht_sub x.2)
  have hidx_inj : Function.Injective idx := fun x y hxy => Subtype.ext (by rw [← hidx x, ← hidx y, hxy])
  let S : Finset (Fin (k + m)) := Finset.univ.image idx
  have hScard : S.card = k := by rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, ht_card]
  let σ := finsetPerm S hScard; refine ⟨σ, ?_⟩
  let W₁ : Matrix (Fin k) (Fin k) ℂ := fun i j => W (σ (Fin.castAdd m i)) j
  have hW₁_unit : IsUnit W₁ := by
    let eS : Fin k ≃ { i : Fin (k + m) // i ∈ S } := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hScard)).symm
    have hli : LinearIndependent ℂ (fun i : Fin k => W₁ i) := by
      have hmem : ∀ i : Fin k, ∃ x : t, idx x = (eS i).1 := fun i => let ⟨x, _, hx⟩ := Finset.mem_image.mp (eS i).2; ⟨x, hx⟩
      choose f hf using hmem
      have hfi : Function.Injective f := fun i j hij => eS.injective (Subtype.ext (by rw [← hf i, ← hf j, hij]))
      let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, by simp [ht_card]⟩)
      have hσl : ∀ i : Fin k, σ (Fin.castAdd m i) = (eS i).1 := fun i => by simp [σ, finsetPerm, eS]
      have hfun : (fun i : Fin k => W₁ i) = (fun x : t => (x : Fin k → ℂ)) ∘ e := by
        ext i j; simp only [W₁, e, Function.comp_apply, Equiv.ofBijective_apply, hσl]
        change row (eS i).1 j = (f i : Fin k → ℂ) j; rw [← hidx (f i), hf i]
      rw [hfun]; exact ht_li.comp e e.injective
    obtain ⟨u, hu⟩ : IsUnit W₁.transpose := unit_mat_inj (by
      rw [injective_iff_map_eq_zero]; intro c hc
      exact funext (Fintype.linearIndependent_iff.mp hli c (by ext j; simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun hc j)))
    refine ⟨⟨W₁, (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ).transpose,
      by simpa [hu, Matrix.transpose_mul] using congrArg Matrix.transpose u.inv_mul,
      by simpa [hu, Matrix.transpose_mul] using congrArg Matrix.transpose u.mul_inv⟩, rfl⟩
  have hW₁s : IsUnit W₁.conjTranspose := by
    obtain ⟨u, hu⟩ := hW₁_unit
    exact ⟨⟨W₁.conjTranspose, (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ).conjTranspose,
      by rw [← Matrix.conjTranspose_mul, ← hu, Units.inv_mul, Matrix.conjTranspose_one],
      by rw [← Matrix.conjTranspose_mul, ← hu, Units.mul_inv, Matrix.conjTranspose_one]⟩, rfl⟩
  have hblk : CStarMatrix.ofMatrix.symm (topLeftBlock ((permMat σ).conjTranspose * P.1 * permMat σ)) = W₁ * W₁.conjTranspose := by
    ext i j; change ((permMat σ).conjTranspose * P.1 * permMat σ) (Fin.castAdd m i) (Fin.castAdd m j) = _
    rw [perm_ct_conj_at]; exact congrArg (fun M : Matrix (Fin (k + m)) (Fin (k + m)) ℂ => M (σ (Fin.castAdd m i)) (σ (Fin.castAdd m j))) hP_eq
  exact unit_csm_mat (hblk.symm ▸ hW₁_unit.mul hW₁s)

private def transTop {k m : ℕ} (σ τ : Equiv.Perm (Fin (k + m))) (Z : E_chart k m) : CSM k k :=
  CStarMatrix.ofMatrix fun i j => ((permMat τ).conjTranspose * permMat σ * V0 Z) (Fin.castAdd m i) j
private def transBot {k m : ℕ} (σ τ : Equiv.Perm (Fin (k + m))) (Z : E_chart k m) : CSM m k :=
  CStarMatrix.ofMatrix fun i j => ((permMat τ).conjTranspose * permMat σ * V0 Z) (Fin.natAdd k i) j

private lemma trans_conj {k m : ℕ} (σ τ : Equiv.Perm (Fin (k + m))) (Z : E_chart k m) :
    (permMat τ).conjTranspose * chartPermVal σ Z * permMat τ =
      vertStack (transTop σ τ Z) (transBot σ τ Z) * Ring.inverse (gramMat Z) * (vertStack (transTop σ τ Z) (transBot σ τ Z)).conjTranspose := by
  have hvs : (permMat τ).conjTranspose * permMat σ * V0 Z = vertStack (transTop σ τ Z) (transBot σ τ Z) := by
    ext i j; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp only [vertStack_apply, Fin.addCases_left, Fin.addCases_right] <;> rfl
  rw [← hvs]; unfold chartPermVal conjGrVal chart0Val
  have hσ : CStarMatrix.ofMatrix (permUnitary σ).1 = permMat σ := rfl
  rw [hσ, cm_ctmul, cm_ctmul, cm_ctct]; simp only [cm_assoc]

private lemma transTop_isUnit {k m : ℕ} (σ τ : Equiv.Perm (Fin (k + m))) {Z : E_chart k m}
    (hZ : chartPerm σ Z ∈ chartOpen τ) : IsUnit (transTop σ τ Z) := by
  have htop : topLeftBlock ((permMat τ).conjTranspose * chartPermVal σ Z * permMat τ) =
      transTop σ τ Z * Ring.inverse (gramMat Z) * (transTop σ τ Z).conjTranspose := by rw [trans_conj, vertStack_mul_mul_ct, topLeftBlock_fromBlocks]
  have hu : IsUnit (transTop σ τ Z * Ring.inverse (gramMat Z) * (transTop σ τ Z).conjTranspose) := htop ▸ hZ
  have hdet : (CStarMatrix.ofMatrix.symm (transTop σ τ Z)).det ≠ 0 := by
    intro h0; obtain ⟨v, hv⟩ := hu
    have hdet0 : (CStarMatrix.ofMatrix.symm (v : CSM k k)).det = 0 := by
      rw [hv]; change (CStarMatrix.ofMatrix.symm (transTop σ τ Z) * CStarMatrix.ofMatrix.symm (Ring.inverse (gramMat Z)) *
        CStarMatrix.ofMatrix.symm (transTop σ τ Z).conjTranspose).det = 0
      rw [Matrix.det_mul, Matrix.det_mul, h0, zero_mul, zero_mul]
    have h1 : (CStarMatrix.ofMatrix.symm (v : CSM k k) * CStarMatrix.ofMatrix.symm (↑v⁻¹ : CSM k k)).det = 1 := by
      rw [show CStarMatrix.ofMatrix.symm (v : CSM k k) * CStarMatrix.ofMatrix.symm (↑v⁻¹ : CSM k k) = 1 from congrArg CStarMatrix.ofMatrix.symm v.mul_inv, Matrix.det_one]
    rw [Matrix.det_mul, hdet0, zero_mul] at h1; exact zero_ne_one h1
  exact unit_csm_mat ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))

private lemma trans_eq_rat {k m : ℕ} (σ τ : Equiv.Perm (Fin (k + m))) {Z : E_chart k m}
    (hZ : chartPerm σ Z ∈ chartOpen τ) : chartInv τ (chartPermVal σ Z) = transBot σ τ Z * Ring.inverse (transTop σ τ Z) := by
  unfold chartInv; rw [trans_conj, vertStack_mul_mul_ct, topLeftBlock_fromBlocks, botLeftBlock_fromBlocks]
  obtain ⟨u₁, hu₁⟩ := transTop_isUnit σ τ hZ; obtain ⟨uG, huG⟩ := isUnit_gramMat Z
  obtain ⟨u₂, hu₂⟩ : IsUnit (transTop σ τ Z).conjTranspose :=
    ⟨⟨(transTop σ τ Z).conjTranspose, (↑u₁⁻¹ : CSM k k).conjTranspose,
      by rw [← cm_ctmul, ← hu₁, Units.inv_mul, cm_ct1], by rw [← cm_ctmul, ← hu₁, Units.mul_inv, cm_ct1]⟩, rfl⟩
  have hinv : Ring.inverse (transTop σ τ Z * Ring.inverse (gramMat Z) * (transTop σ τ Z).conjTranspose) =
      (↑u₂⁻¹ : CSM k k) * gramMat Z * (↑u₁⁻¹ : CSM k k) := by
    rw [← hu₂, ← hu₁, ← huG, Ring.inverse_unit]
    have hp : (u₁ : CSM k k) * (↑uG⁻¹ : CSM k k) * u₂ = ((u₁ * uG⁻¹ * u₂ : (CSM k k)ˣ) : CSM k k) := rfl
    rw [hp, Ring.inverse_unit]; simp [mul_assoc]
  rw [hinv, ← hu₂, ← hu₁, ← huG, Ring.inverse_unit]
  calc _ = transBot σ τ Z * ((↑uG⁻¹ : CSM k k) * ((u₂ : CSM k k) * (↑u₂⁻¹ : CSM k k)) * (uG : CSM k k)) * (↑u₁⁻¹ : CSM k k) := by simp only [cm_assoc]
    _ = transBot σ τ Z * Ring.inverse (u₁ : CSM k k) := by rw [Units.mul_inv, cm_mul1, Units.inv_mul, cm_mul1, Ring.inverse_unit]

private lemma contDiff_V0_complex (k m : ℕ) : ContDiff ℂ ⊤ (V0 (k := k) (m := m)) := by
  have h : V0 (k := k) (m := m) = fun Z => vertStack (1 : CSM k k) 0 + botStackCLM k m k Z := by
    ext Z i j; refine Fin.addCases (fun _ => by simp [V0]) (fun _ => by simp [V0]) i
  rw [h]; exact contDiff_const.add (botStackCLM k m k).contDiff

theorem contDiffOn_transitionMap_complex {k m : ℕ} (σ τ : Equiv.Perm (Fin (k + m))) :
    ContDiffOn ℂ ⊤ (fun Z : E_chart k m => chartInv τ (chartPermVal σ Z)) { Z | chartPerm σ Z ∈ chartOpen τ } := by
  have : FiniteDimensional ℂ (CSM (k + m) k) := CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  let P := (permMat τ).conjTranspose * permMat σ
  let L₁ : CSM (k + m) k →L[ℂ] CSM k k := LinearMap.toContinuousLinearMap
    { toFun := fun M => CStarMatrix.ofMatrix fun i j => (P * M) (Fin.castAdd m i) j
      map_add' := fun M₁ M₂ => by ext i j; exact congrArg (fun X : CSM (k + m) k => X (Fin.castAdd m i) j) (Matrix.mul_add P M₁ M₂)
      map_smul' := fun c M => by ext i j; exact congrArg (fun X : CSM (k + m) k => X (Fin.castAdd m i) j) (Matrix.mul_smul P c M) }
  let L₂ : CSM (k + m) k →L[ℂ] CSM m k := LinearMap.toContinuousLinearMap
    { toFun := fun M => CStarMatrix.ofMatrix fun i j => (P * M) (Fin.natAdd k i) j
      map_add' := fun M₁ M₂ => by ext i j; exact congrArg (fun X : CSM (k + m) k => X (Fin.natAdd k i) j) (Matrix.mul_add P M₁ M₂)
      map_smul' := fun c M => by ext i j; exact congrArg (fun X : CSM (k + m) k => X (Fin.natAdd k i) j) (Matrix.mul_smul P c M) }
  have h1 : ContDiff ℂ ⊤ (transTop σ τ) := L₁.contDiff.comp (contDiff_V0_complex k m)
  have h2 : ContDiff ℂ ⊤ (transBot σ τ) := L₂.contDiff.comp (contDiff_V0_complex k m)
  have hinv : ContDiffOn ℂ ⊤ (fun Z : E_chart k m => Ring.inverse (transTop σ τ Z)) { Z | chartPerm σ Z ∈ chartOpen τ } := fun Z hZ => by
    obtain ⟨u, hu⟩ := transTop_isUnit σ τ hZ
    exact ((hu ▸ contDiffAt_ringInverse ℂ u : ContDiffAt ℂ ⊤ Ring.inverse (transTop σ τ Z)).comp Z h1.contDiffAt).contDiffWithinAt
  exact (contDiffOn_csm_mul_complex h2.contDiffOn hinv).congr fun Z hZ => trans_eq_rat σ τ hZ

theorem contDiffOn_transitionMap {k m : ℕ} (σ τ : Equiv.Perm (Fin (k + m))) :
    ContDiffOn ℝ ⊤ (fun Z : E_chart k m => chartInv τ (chartPermVal σ Z)) { Z | chartPerm σ Z ∈ chartOpen τ } :=
  (contDiffOn_transitionMap_complex σ τ).restrict_scalars ℝ

theorem differentiableOn_transitionMap {k m : ℕ} (σ τ : Equiv.Perm (Fin (k + m))) :
    DifferentiableOn ℂ (fun Z : E_chart k m => chartInv τ (chartPermVal σ Z)) { Z | chartPerm σ Z ∈ chartOpen τ } :=
  (contDiffOn_transitionMap_complex σ τ).differentiableOn (by simp)

/-! ### 2A. Binomial Inverse Square Root `invSqrt` on `CStarMatrix` -/

noncomputable def invSqrtCoeff (j : ℕ) : ℝ := (-1 : ℝ) ^ j * Ring.choose (-1 / 2 : ℝ) j
lemma invSqrtCoeff_zero : invSqrtCoeff 0 = 1 := by simp [invSqrtCoeff]

lemma invSqrtCoeff_succ (j : ℕ) : invSqrtCoeff (j + 1) = invSqrtCoeff j * ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) := by
  unfold invSqrtCoeff
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, pow_succ, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
  simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev]
  have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
  field_simp [h1, h2]; ring

lemma invSqrtCoeff_nonneg_le_one (j : ℕ) : 0 ≤ invSqrtCoeff j ∧ invSqrtCoeff j ≤ 1 := by
  induction j with
  | zero => simp [invSqrtCoeff_zero]
  | succ j ih =>
    rw [invSqrtCoeff_succ]
    have hnum : 0 ≤ 2 * (j : ℝ) + 1 := by positivity
    have hden : 0 < 2 * (j : ℝ) + 2 := by positivity
    exact ⟨mul_nonneg ih.1 (div_nonneg hnum hden.le),
      (mul_le_mul ih.2 ((div_le_one hden).mpr (by linarith)) (div_nonneg hnum hden.le) zero_le_one).trans (by norm_num)⟩

lemma invSqrtCoeff_cauchy_sq (n : ℕ) : ∑ p ∈ Finset.antidiagonal n, invSqrtCoeff p.1 * invSqrtCoeff p.2 = 1 := by
  have hc := congrArg (PowerSeries.coeff n) (PowerSeries.binomialSeries_add (A := ℝ) (-1 / 2 : ℝ) (-1 / 2 : ℝ))
  rw [PowerSeries.coeff_mul, show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num] at hc
  simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] at hc
  have hneg : Ring.choose (-1 : ℝ) n = (-1 : ℝ) ^ n := by
    rw [Ring.choose_neg, show (1 : ℝ) + (n : ℝ) - 1 = n by ring, Ring.choose_natCast,
      Nat.choose_self, Nat.cast_one, Units.smul_def, zsmul_eq_mul, mul_one, Int.cast_negOnePow]; simp
  rw [hneg] at hc
  calc _ = (-1 : ℝ) ^ n * ∑ p ∈ Finset.antidiagonal n, Ring.choose (-1 / 2 : ℝ) p.1 * Ring.choose (-1 / 2 : ℝ) p.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp => ?_; unfold invSqrtCoeff; rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring
    _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ n := by rw [← hc]
    _ = 1 := by rw [← mul_pow]; norm_num

noncomputable def invSqrtAux {N : ℕ} (X : CSM N N) : CSM N N := ∑' j : ℕ, (invSqrtCoeff j : ℂ) • X ^ j
noncomputable def invSqrt {N : ℕ} (Y : CSM N N) : CSM N N := invSqrtAux (1 - Y)

lemma summable_norm_invSqrtAux {N : ℕ} {X : CSM N N} (hX : ‖X‖ < 1) :
    Summable (fun j : ℕ => ‖(invSqrtCoeff j : ℂ) • X ^ j‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (summable_geometric_of_lt_one (norm_nonneg X) hX)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (invSqrtCoeff_nonneg_le_one j).1]
  have hpow : ‖X ^ j‖ ≤ ‖X‖ ^ j := match j with | 0 => by simpa using norm_one_le_one (B := CSM N N) | j + 1 => norm_pow_le' X (Nat.succ_pos j)
  exact (mul_le_mul (invSqrtCoeff_nonneg_le_one j).2 hpow (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

lemma invSqrtAux_sq_mul {N : ℕ} {X : CSM N N} (hX : ‖X‖ < 1) : invSqrtAux X * invSqrtAux X * (1 - X) = 1 := by
  have hs := summable_norm_invSqrtAux hX
  have hprod : invSqrtAux X * invSqrtAux X = ∑' n : ℕ, X ^ n := by
    unfold invSqrtAux; rw [tsum_mul_tsum_of_summable_norm hs hs]
    let f : ℕ × ℕ → CSM N N := fun p => ((invSqrtCoeff p.1 : ℂ) • X ^ p.1) * ((invSqrtCoeff p.2 : ℂ) • X ^ p.2)
    have hs_prod : Summable f := by
      refine Summable.of_norm ?_
      have h1 : Summable (fun p : ℕ × ℕ => ‖(invSqrtCoeff p.1 : ℂ) • X ^ p.1‖ * ‖(invSqrtCoeff p.2 : ℂ) • X ^ p.2‖) :=
        hs.mul_of_nonneg hs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => norm_mul_le _ _) h1
    let e : (Σ n : ℕ, Finset.antidiagonal n) ≃ ℕ × ℕ :=
      { toFun := fun s => s.2.1, invFun := fun p => ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
        left_inv := fun ⟨n, ⟨p, hp⟩⟩ => by have h := Finset.mem_antidiagonal.mp hp; subst h; rfl, right_inv := fun _ => rfl }
    have hs_e : Summable (fun c : (Σ n : ℕ, Finset.antidiagonal n) => f (e c)) := hs_prod.comp_injective e.injective
    change ∑' p : ℕ × ℕ, f p = ∑' n : ℕ, X ^ n
    rw [← e.tsum_eq, hs_e.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
    refine tsum_congr fun n => ?_; rw [tsum_fintype]
    have hsum : ∑ p : Finset.antidiagonal n, f (e ⟨n, p⟩) =
        ∑ p ∈ Finset.antidiagonal n, ((invSqrtCoeff p.1 * invSqrtCoeff p.2 : ℝ) : ℂ) • X ^ n := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach (Finset.antidiagonal n)]
      exact Finset.sum_congr rfl fun p _ => by
        simp only [f, e, Equiv.coe_fn_mk, smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp p.2, Complex.ofReal_mul]
    rw [hsum, ← Finset.sum_smul]
    have hcoeff : (∑ p ∈ Finset.antidiagonal n, ((invSqrtCoeff p.1 * invSqrtCoeff p.2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, invSqrtCoeff_cauchy_sq n, Complex.ofReal_one]
    rw [hcoeff, one_smul]
  rw [hprod]
  have hgeom : Summable (fun n : ℕ => X ^ n) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (summable_geometric_of_lt_one (norm_nonneg X) hX))
    cases j with | zero => simpa using norm_one_le_one (B := CSM N N) | succ j => exact norm_pow_le' X (Nat.succ_pos j)
  rw [mul_sub, mul_one, ← hgeom.tsum_mul_right, show (∑' n : ℕ, X ^ n * X) = ∑' n : ℕ, X ^ (n + 1) from tsum_congr fun n => (pow_succ X n).symm,
    hgeom.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]

lemma invSqrtAux_star {N : ℕ} {X : CSM N N} (hX : ‖X‖ < 1) (hstar : star X = X) : star (invSqrtAux X) = invSqrtAux X := by
  have hs := (summable_norm_invSqrtAux hX).of_norm; unfold invSqrtAux
  rw [CStarMatrix.star_eq_conjTranspose, ← conjTransposeCLM_apply, (conjTransposeCLM N N).map_tsum hs]
  exact tsum_congr fun j => by rw [conjTransposeCLM_apply, ← CStarMatrix.star_eq_conjTranspose, star_smul, star_pow, hstar, Complex.star_def, Complex.conj_ofReal]

lemma invSqrtAux_commute {N : ℕ} {P X : CSM N N} (hX : ‖X‖ < 1) (hcomm : P * X = X * P) : P * invSqrtAux X = invSqrtAux X * P := by
  have hs := (summable_norm_invSqrtAux hX).of_norm; unfold invSqrtAux
  rw [← hs.tsum_mul_left, ← hs.tsum_mul_right]
  exact tsum_congr fun j => by rw [mul_smul_comm, smul_mul_assoc, (Commute.pow_right hcomm j).eq]

lemma invSqrt_sq_mul {N : ℕ} {Y : CSM N N} (hY : ‖1 - Y‖ < 1) : invSqrt Y * invSqrt Y * Y = 1 := by unfold invSqrt; simpa using invSqrtAux_sq_mul hY
lemma invSqrt_star {N : ℕ} {Y : CSM N N} (hY : ‖1 - Y‖ < 1) (hstar : star Y = Y) : star (invSqrt Y) = invSqrt Y :=
  invSqrtAux_star hY (by rw [star_sub, star_one, hstar])
lemma invSqrt_commute {N : ℕ} {P Y : CSM N N} (hY : ‖1 - Y‖ < 1) (hcomm : P * Y = Y * P) : P * invSqrt Y = invSqrt Y * P :=
  invSqrtAux_commute hY (by rw [mul_sub, sub_mul, mul_one, one_mul, hcomm])

theorem contDiffOn_invSqrt (N : ℕ) : ContDiffOn ℝ ⊤ (invSqrt (N := N)) { Y | ‖1 - Y‖ < 1 } := by
  let p : FormalMultilinearSeries ℂ (CSM N N) (CSM N N) := fun n => (invSqrtCoeff n : ℂ) • ContinuousMultilinearMap.mkPiAlgebraFin ℂ n (CSM N N)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound p 1 (r := 1) fun n => ?_
    simp only [NNReal.coe_one, one_pow, mul_one]
    refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
    simp only [p, smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply, one_mul]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (invSqrtCoeff_nonneg_le_one n).1]
    have hprod : ‖(List.ofFn v).prod‖ ≤ ∏ i : Fin n, ‖v i‖ := by
      have hle : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ n (CSM N N)‖ ≤ 1 :=
        (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (𝕜 := ℂ) (n := n) (A := CSM N N)).trans (max_le le_rfl (norm_one_le_one (B := CSM N N)))
      simpa only [ContinuousMultilinearMap.mkPiAlgebraFin_apply] using
        ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ n (CSM N N)).le_opNorm v).trans (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) hle)
    exact (mul_le_mul (invSqrtCoeff_nonneg_le_one n).2 hprod (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hfps : HasFPowerSeriesOnBall (invSqrtAux (N := N)) p 0 1 :=
    { r_le := hrad, r_pos := zero_lt_one, hasSum := fun {y} hy => by
        have hy' : ‖y‖ < 1 := by rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ← ENNReal.coe_one, ENNReal.coe_lt_coe] at hy; exact hy
        have hterm : ∀ n, p n (fun _ => y) = (invSqrtCoeff n : ℂ) • y ^ n := fun n => by simp only [p, ContinuousMultilinearMap.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate]
        simpa only [zero_add, hterm, invSqrtAux] using (summable_norm_invSqrtAux hy').of_norm.hasSum }
  have hcdC : ContDiffOn ℂ ⊤ (invSqrtAux (N := N)) { X : CSM N N | ‖X‖ < 1 } := by
    have hset : Metric.eball (0 : CSM N N) 1 = { X : CSM N N | ‖X‖ < 1 } := by
      ext X; simp only [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ← ENNReal.coe_one, ENNReal.coe_lt_coe, Set.mem_ofPred_eq]; rfl
    rw [← hset]; exact hfps.analyticOnNhd.contDiffOn Metric.isOpen_eball.uniqueDiffOn
  exact (hcdC.restrict_scalars ℝ).comp (contDiff_const.sub contDiff_id).contDiffOn fun _ h => h

lemma continuousOn_invSqrt (N : ℕ) : ContinuousOn (invSqrt (N := N)) { Y | ‖1 - Y‖ < 1 } := (contDiffOn_invSqrt N).continuousOn

/-! ### 2B. Block Diagonal `P_diag`, Lemma 3.3, Smooth Lift, and Complementary Projection -/

def P_diag_ext (k n : ℕ) : CSM n n →⋆ₐ[ℂ] CSM (k * n) (k * n) where
  toFun A := CStarMatrix.ofMatrix fun i j => if i.divNat = j.divNat then A i.modNat j.modNat else 0
  map_one' := by
    ext i j; change (if i.divNat = j.divNat then (1 : Matrix (Fin n) (Fin n) ℂ) i.modNat j.modNat else 0) = (1 : Matrix (Fin (k * n)) (Fin (k * n)) ℂ) i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Matrix.one_apply, hij, ↓reduceIte]
      by_cases h1 : i.divNat = j.divNat
      · simp [h1, show i.modNat ≠ j.modNat from fun hc => hij (finProdFinEquiv.symm.injective (Prod.ext h1 hc))]
      · simp [h1]
  map_mul' A B := by
    ext i j
    change (if i.divNat = j.divNat then ∑ l : Fin n, A i.modNat l * B l j.modNat else 0) =
      ∑ t : Fin (k * n), (if i.divNat = t.divNat then A i.modNat t.modNat else 0) * (if t.divNat = j.divNat then B t.modNat j.modNat else 0)
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hdiv : ∀ (a : Fin k) (b : Fin n), (finProdFinEquiv (a, b)).divNat = a := fun a b => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
    have hmod : ∀ (a : Fin k) (b : Fin n), (finProdFinEquiv (a, b)).modNat = b := fun a b => congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))
    simp_rw [hdiv, hmod]; rw [Finset.sum_eq_single i.divNat]
    · by_cases h1 : i.divNat = j.divNat <;> simp [h1]
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_zero' := by ext i j; change (if i.divNat = j.divNat then (0 : ℂ) else 0) = 0; simp
  map_add' A B := by
    ext i j; change (if i.divNat = j.divNat then A i.modNat j.modNat + B i.modNat j.modNat else 0) =
      (if i.divNat = j.divNat then A i.modNat j.modNat else 0) + (if i.divNat = j.divNat then B i.modNat j.modNat else 0); split_ifs <;> simp
  commutes' c := by
    ext i j; change (if i.divNat = j.divNat then algebraMap ℂ (CSM n n) c i.modNat j.modNat else 0) = algebraMap ℂ (CSM (k * n) (k * n)) c i j
    simp only [CStarMatrix.algebraMap_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      by_cases h1 : i.divNat = j.divNat
      · simp [h1, show i.modNat ≠ j.modNat from fun hc => hij (finProdFinEquiv.symm.injective (Prod.ext h1 hc))]
      · simp [h1]
  map_star' A := by
    ext i j; change (if i.divNat = j.divNat then star (A j.modNat i.modNat) else 0) = star (if j.divNat = i.divNat then A j.modNat i.modNat else 0)
    by_cases h : i.divNat = j.divNat
    · simp [h]
    · simp [h, Ne.symm h]

def P_diag (k n : ℕ) (V : Gr k n) : CSM (k * n) (k * n) := P_diag_ext k n V.1

lemma P_diag_isStarProjection (k n : ℕ) (V : Gr k n) : IsStarProjection (P_diag k n V) :=
  ⟨by change P_diag_ext k n V.1 * P_diag_ext k n V.1 = P_diag_ext k n V.1; rw [← map_mul, V.2.1.isIdempotentElem.eq],
   by change star (P_diag_ext k n V.1) = P_diag_ext k n V.1; rw [← map_star, V.2.1.isSelfAdjoint.star_eq]⟩

lemma P_diag_trace (k n : ℕ) (V : Gr k n) :
    Matrix.trace (CStarMatrix.ofMatrix.symm (P_diag k n V)) = (k * k : ℂ) := by
  change ∑ i : Fin (k * n), (if i.divNat = i.divNat then V.1 i.modNat i.modNat else 0) = (k * k : ℂ)
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hmod : ∀ (a : Fin k) (b : Fin n), (finProdFinEquiv (a, b)).modNat = b := fun a b => congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))
  have hrow : ∀ a : Fin k, ∑ b : Fin n, (if (finProdFinEquiv (a, b)).divNat = (finProdFinEquiv (a, b)).divNat then
      V.1 (finProdFinEquiv (a, b)).modNat (finProdFinEquiv (a, b)).modNat else 0) = (k : ℂ) := fun _ =>
    (Finset.sum_congr rfl fun b _ => by simp [hmod]).trans V.2.2
  rw [Finset.sum_congr rfl fun a _ => hrow a]; simp [Finset.sum_const, nsmul_eq_mul]

lemma contDiff_P_diag_ext (k n : ℕ) : ContDiff ℝ ⊤ (P_diag_ext k n) :=
  ((LinearMap.mkContinuous (P_diag_ext k n).toLinearMap 1 fun A => by simpa using starAlgHom_norm_le (P_diag_ext k n) A).restrictScalars ℝ).contDiff

private lemma csm_norm_sq_le {p q : ℕ} (M : CSM p q) : ‖M‖ ^ 2 ≤ ‖M.conjTranspose * M‖ := by
  rw [(cstarMatrix_norm_conjTranspose M).symm, CStarMatrix.norm_def]
  have hle : ∀ v : WithCStarModule ℂ (Fin q → ℂ), ‖CStarMatrix.toCLM M.conjTranspose v‖ ^ 2 ≤ ‖M.conjTranspose * M‖ * ‖v‖ ^ 2 := fun v => by
    have hi : inner ℂ (CStarMatrix.toCLM M.conjTranspose v) (CStarMatrix.toCLM M.conjTranspose v) =
        inner ℂ (CStarMatrix.toCLM (M.conjTranspose * M) v) v := by
      rw [cstarMatrix_toCLM_mul, ContinuousLinearMap.comp_apply]; exact CStarMatrix.inner_toCLM_conjTranspose_right
    rw [CStarModule.norm_sq_eq (A := ℂ), hi]
    calc _ ≤ ‖CStarMatrix.toCLM (M.conjTranspose * M) v‖ * ‖v‖ := CStarModule.norm_inner_le _
      _ ≤ (‖CStarMatrix.toCLM (M.conjTranspose * M)‖ * ‖v‖) * ‖v‖ := by gcongr; exact (CStarMatrix.toCLM (M.conjTranspose * M)).le_opNorm v
      _ = ‖M.conjTranspose * M‖ * ‖v‖ ^ 2 := by rw [CStarMatrix.norm_def]; ring
  have hop : ‖CStarMatrix.toCLM M.conjTranspose‖ ≤ Real.sqrt ‖M.conjTranspose * M‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => by
      have hv := hle v; have hs : (Real.sqrt ‖M.conjTranspose * M‖ * ‖v‖) ^ 2 = ‖M.conjTranspose * M‖ * ‖v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      nlinarith [norm_nonneg (CStarMatrix.toCLM M.conjTranspose v), mul_nonneg (Real.sqrt_nonneg ‖M.conjTranspose * M‖) (norm_nonneg v)]
  calc ‖CStarMatrix.toCLM M.conjTranspose‖ ^ 2 ≤ (Real.sqrt ‖M.conjTranspose * M‖) ^ 2 := by gcongr
    _ = ‖M.conjTranspose * M‖ := Real.sq_sqrt (norm_nonneg _)

private lemma polar_iso {p q : ℕ} {P : CSM q q} (hP : IsStarProjection P) (X : CSM p q)
    (hS : ‖1 - ((X * P).conjTranspose * (X * P) + (1 - P))‖ < 1) :
    let X₁ : CSM p q := X * P; let S : CSM q q := X₁.conjTranspose * X₁ + (1 - P); let W : CSM p q := X₁ * invSqrt S * P
    W.conjTranspose * W = P ∧ W * P = W := by
  intro X₁ S W
  have hPs : P.conjTranspose = P := by rw [← CStarMatrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq]
  have hP2 : P * P = P := hP.isIdempotentElem.eq
  have hSs : star S = S := by
    change star (X₁.conjTranspose * X₁ + (1 - P)) = _
    rw [star_add, star_sub, star_one, hP.isSelfAdjoint.star_eq, CStarMatrix.star_eq_conjTranspose, cm_ctmul, cm_ctct]
  have hPX : P * (X₁.conjTranspose * X₁) = X₁.conjTranspose * X₁ := by simp only [X₁, cm_ctmul, hPs, ← cm_assoc, hP2]
  have hXP : (X₁.conjTranspose * X₁) * P = X₁.conjTranspose * X₁ := by simp only [X₁, cm_ctmul, hPs, cm_assoc, hP2]
  have hPS : P * S = X₁.conjTranspose * X₁ := by simp only [S, mul_add, mul_sub, mul_one, hPX, hP2, sub_self, add_zero]
  have hSP : S * P = X₁.conjTranspose * X₁ := by simp only [S, add_mul, sub_mul, one_mul, hXP, hP2, sub_self, add_zero]
  have hcP : P * invSqrt S = invSqrt S * P := invSqrt_commute hS (hPS.trans hSP.symm)
  have hcS : S * invSqrt S = invSqrt S * S := invSqrt_commute hS rfl
  have his : (invSqrt S).conjTranspose = invSqrt S := by rw [← CStarMatrix.star_eq_conjTranspose, invSqrt_star hS hSs]
  refine ⟨?_, by simp only [W, cm_assoc, hP2]⟩
  calc W.conjTranspose * W = P * invSqrt S * (X₁.conjTranspose * X₁) * invSqrt S * P := by simp only [W, cm_ctmul, hPs, his, cm_assoc]
    _ = P * (invSqrt S * P) * (S * invSqrt S) * P := by rw [← hPS]; simp only [cm_assoc]
    _ = (P * P) * (invSqrt S * invSqrt S * S) * P := by rw [← hcP, hcS]; simp only [cm_assoc]
    _ = P := by rw [hP2, invSqrt_sq_mul hS, mul_one, hP2]

/-- **Lemma 3.3 (Continuous Projection Lift)**. -/
theorem exists_continuous_isometry_of_approx {k n D : ℕ}
    (x : Gr k n → CSM (D * n) (k * n)) (hx_cont : Continuous x)
    (hx_approx : ∀ V : Gr k n, ‖(x V).conjTranspose * x V - P_diag k n V‖ < 1 / 4) :
    ∃ W : Gr k n → CSM (D * n) (k * n), Continuous W ∧ ∀ V : Gr k n, (W V).conjTranspose * W V = P_diag k n V := by
  let x₁ := fun V : Gr k n => x V * P_diag k n V
  let S := fun V : Gr k n => (x₁ V).conjTranspose * x₁ V + (1 - P_diag k n V)
  have hS_bd : ∀ V : Gr k n, ‖1 - S V‖ < 1 := fun V => by
    let P := P_diag k n V; have hP := P_diag_isStarProjection k n V
    have hPs : P.conjTranspose = P := by rw [← CStarMatrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq]
    have hP2 : P * P = P := hP.isIdempotentElem.eq
    have hd : 1 - S V = P * (P - (x V).conjTranspose * x V) * P := by
      rw [show 1 - S V = P - (x₁ V).conjTranspose * x₁ V by simp only [S, P]; abel]
      simp only [x₁, P, cm_ctmul, hPs, cm_muls, cm_smul, cm_assoc, hP2]
    rw [hd]; have hPn := norm_le_one_of_isStarProjection hP
    have hle : ‖P * (P - (x V).conjTranspose * x V) * P‖ ≤ ‖(x V).conjTranspose * x V - P‖ := by
      rw [norm_sub_rev]
      calc _ ≤ ‖P * (P - (x V).conjTranspose * x V)‖ * ‖P‖ := cstarMatrix_norm_mul_le _ _
        _ ≤ (‖P‖ * ‖P - (x V).conjTranspose * x V‖) * ‖P‖ := mul_le_mul_of_nonneg_right (cstarMatrix_norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * ‖P - (x V).conjTranspose * x V‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hPn (norm_nonneg _)) hPn (norm_nonneg _) (by linarith [norm_nonneg (P - (x V).conjTranspose * x V)])
        _ = ‖P - (x V).conjTranspose * x V‖ := by ring
    linarith [hx_approx V]
  have hPc : Continuous (P_diag k n) := (contDiff_P_diag_ext k n).continuous.comp continuous_subtype_val
  have hx₁c : Continuous x₁ := continuous_csm_mul hx_cont hPc
  have hSc : Continuous S := (continuous_csm_mul ((conjTransposeCLM (D * n) (k * n)).continuous.comp hx₁c) hx₁c).add (continuous_const.sub hPc)
  exact ⟨fun V => x₁ V * invSqrt (S V) * P_diag k n V,
    continuous_csm_mul (continuous_csm_mul hx₁c ((continuousOn_invSqrt (k * n)).comp_continuous hSc hS_bd)) hPc,
    fun V => (polar_iso (P_diag_isStarProjection k n V) (x V) (hS_bd V)).1⟩

private def smoothSubalg (k n : ℕ) : Subalgebra ℝ C(Gr k n, ℝ) where
  carrier := { f | ∃ F : CSM n n → ℝ, ContDiff ℝ ⊤ F ∧ ∀ V : Gr k n, F V.1 = f V }
  mul_mem' := by rintro _ _ ⟨F, hF, hFe⟩ ⟨G, hG, hGe⟩; exact ⟨fun A => F A * G A, hF.mul hG, fun V => by simp [hFe V, hGe V]⟩
  add_mem' := by rintro _ _ ⟨F, hF, hFe⟩ ⟨G, hG, hGe⟩; exact ⟨fun A => F A + G A, hF.add hG, fun V => by simp [hFe V, hGe V]⟩
  algebraMap_mem' c := ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

private lemma approx_real {k n : ℕ} (f : C(Gr k n, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : CSM n n → ℝ, ContDiff ℝ ⊤ F ∧ ∀ V : Gr k n, |F V.1 - f V| < ε := by
  have hsep : (smoothSubalg k n).SeparatesPoints := fun V₁ V₂ hne => by
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, V₁.1 i j ≠ V₂.1 i j := by by_contra h; push Not at h; exact hne (Subtype.ext (by ext i j; exact h i j))
    let eC : CSM n n →L[ℂ] ℂ :=
      { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        cont := (continuous_apply j).comp ((continuous_apply i).comp CStarMatrix.ofMatrixL.symm.continuous) }
    by_cases hre : (V₁.1 i j).re ≠ (V₂.1 i j).re
    · have hF : ContDiff ℝ ⊤ (fun A : CSM n n => (eC A).re) := Complex.reCLM.contDiff.comp (eC.restrictScalars ℝ).contDiff
      let g : C(Gr k n, ℝ) := ⟨fun V => (eC V.1).re, hF.continuous.comp continuous_subtype_val⟩
      exact ⟨g, ⟨g, ⟨fun A => (eC A).re, hF, fun _ => rfl⟩, rfl⟩, hre⟩
    · push Not at hre
      have hF : ContDiff ℝ ⊤ (fun A : CSM n n => (eC A).im) := Complex.imCLM.contDiff.comp (eC.restrictScalars ℝ).contDiff
      let g : C(Gr k n, ℝ) := ⟨fun V => (eC V.1).im, hF.continuous.comp continuous_subtype_val⟩
      exact ⟨g, ⟨g, ⟨fun A => (eC A).im, hF, fun _ => rfl⟩, rfl⟩, fun hc => hij (Complex.ext hre hc)⟩
  have hmem : f ∈ closure (smoothSubalg k n : Set C(Gr k n, ℝ)) := by
    have : f ∈ (smoothSubalg k n).topologicalClosure := by rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep]; trivial
    exact this
  obtain ⟨g, ⟨F, hF, hFeq⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨F, hF, fun V => ?_⟩; rw [dist_comm] at hdist
  have h2 : |g V - f V| < ε := by rw [← Real.dist_eq]; exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist V) hdist
  rwa [hFeq V]

private def matUnit {p q : ℕ} (i : Fin p) (j : Fin q) : CSM p q := CStarMatrix.ofMatrix fun a b => if a = i ∧ b = j then 1 else 0
@[simp] private lemma matUnit_apply {p q : ℕ} (i : Fin p) (j : Fin q) (a b) : matUnit i j a b = if a = i ∧ b = j then 1 else 0 := rfl

private lemma norm_matUnit_le {p q : ℕ} (i : Fin p) (j : Fin q) : ‖matUnit i j‖ ≤ 1 := by
  let E := matUnit i j; have hsq := csm_norm_sq_le E
  have hd : E.conjTranspose * E = CStarMatrix.ofMatrix fun a b : Fin q => if a = j ∧ b = j then 1 else 0 := by
    ext a b; change ∑ l : Fin p, star (E l a) * E l b = _; rw [Finset.sum_eq_single i]
    · change star (matUnit i j i a) * matUnit i j i b = if a = j ∧ b = j then 1 else 0
      by_cases ha : a = j <;> by_cases hb : b = j <;> simp [matUnit_apply, ha, hb]
    · intro l _ hl; simp [E, matUnit_apply, hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hp : IsStarProjection (E.conjTranspose * E) := ⟨by
    change (E.conjTranspose * E) * (E.conjTranspose * E) = _; rw [hd]; ext a b
    change ∑ l : Fin q, (if a = j ∧ l = j then (1 : ℂ) else 0) * (if l = j ∧ b = j then 1 else 0) = if a = j ∧ b = j then 1 else 0
    rw [Finset.sum_eq_single j]
    · by_cases ha : a = j <;> by_cases hb : b = j <;> simp [ha, hb]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h, by
    change star (E.conjTranspose * E) = _; rw [hd]; ext a b
    change star (if b = j ∧ a = j then (1 : ℂ) else 0) = if a = j ∧ b = j then 1 else 0
    by_cases ha : a = j <;> by_cases hb : b = j <;> simp [ha, hb]⟩
  nlinarith [norm_nonneg E, norm_le_one_of_isStarProjection hp]

private lemma approx_mat {k n p q : ℕ} (W : Gr k n → CSM p q) (hW : Continuous W) {ε : ℝ} (hε : 0 < ε) :
    ∃ W₀ : CSM n n → CSM p q, ContDiff ℝ ⊤ W₀ ∧ ∀ V : Gr k n, ‖W₀ V.1 - W V‖ < ε := by
  let M : ℝ := (p * q : ℕ) + 1; have hM : 0 < M := by positivity
  let δ : ℝ := ε / (2 * M); have hδ : 0 < δ := by positivity
  choose Fre hFre_cd hFre_bd using fun (i : Fin p) (j : Fin q) =>
    approx_real ⟨fun V => (W V i j).re, Complex.continuous_re.comp ((continuous_apply j).comp ((continuous_apply i).comp (CStarMatrix.ofMatrixL.symm.continuous.comp hW)))⟩ hδ
  choose Fim hFim_cd hFim_bd using fun (i : Fin p) (j : Fin q) =>
    approx_real ⟨fun V => (W V i j).im, Complex.continuous_im.comp ((continuous_apply j).comp ((continuous_apply i).comp (CStarMatrix.ofMatrixL.symm.continuous.comp hW)))⟩ hδ
  let W₀ : CSM n n → CSM p q := fun A => ∑ i, ∑ j, (((Fre i j A : ℂ) + Complex.I * (Fim i j A : ℂ)) • matUnit i j)
  refine ⟨W₀, ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((Complex.ofRealCLM.contDiff.comp (hFre_cd i j)).add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hFim_cd i j)))).smul contDiff_const, fun V => ?_⟩
  have hdec : W₀ V.1 - W V = ∑ i, ∑ j, (((Fre i j V.1 - (W V i j).re : ℝ) : ℂ) + Complex.I * ((Fim i j V.1 - (W V i j).im : ℝ) : ℂ)) • matUnit i j := by
    ext a b
    have hs : ∀ f : Fin p → Fin q → ℂ, CStarMatrix.ofMatrixL.symm (∑ i, ∑ j, f i j • matUnit i j) a b = f a b := fun f => by
      rw [map_sum, Matrix.sum_apply]
      have h1 : ∀ i, CStarMatrix.ofMatrixL.symm (∑ j, f i j • matUnit i j) a b = if a = i then f i b else 0 := fun i => by
        rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single b]
        · change f i b * matUnit i b a b = _; by_cases ha : a = i <;> simp [matUnit_apply, ha]
        · intro j _ hj; change f i j * matUnit i j a b = 0; simp [matUnit_apply, Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_eq_single a]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    change CStarMatrix.ofMatrixL.symm (∑ i, ∑ j, ((Fre i j V.1 : ℂ) + Complex.I * (Fim i j V.1 : ℂ)) • matUnit i j) a b - W V a b =
      CStarMatrix.ofMatrixL.symm (∑ i, ∑ j, (((Fre i j V.1 - (W V i j).re : ℝ) : ℂ) + Complex.I * ((Fim i j V.1 - (W V i j).im : ℝ) : ℂ)) • matUnit i j) a b
    rw [hs, hs]; apply Complex.ext <;> simp
  rw [hdec]
  calc _ ≤ ∑ i : Fin p, ∑ j : Fin q, ‖(((Fre i j V.1 - (W V i j).re : ℝ) : ℂ) + Complex.I * ((Fim i j V.1 - (W V i j).im : ℝ) : ℂ)) • matUnit i j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i : Fin p, ∑ j : Fin q, (2 * δ) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [norm_smul]
        have h1 : ‖((Fre i j V.1 - (W V i j).re : ℝ) : ℂ) + Complex.I * ((Fim i j V.1 - (W V i j).im : ℝ) : ℂ)‖ ≤ 2 * δ := by
          calc _ ≤ ‖((Fre i j V.1 - (W V i j).re : ℝ) : ℂ)‖ + ‖Complex.I * ((Fim i j V.1 - (W V i j).im : ℝ) : ℂ)‖ := norm_add_le _ _
            _ = |Fre i j V.1 - (W V i j).re| + |Fim i j V.1 - (W V i j).im| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ 2 * δ := by have ha : |Fre i j V.1 - (W V i j).re| < δ := hFre_bd i j V; have hb : |Fim i j V.1 - (W V i j).im| < δ := hFim_bd i j V; linarith
        exact (mul_le_mul h1 (norm_matUnit_le i j) (norm_nonneg _) (by positivity)).trans (by rw [mul_one])
    _ = ((p * q : ℕ) : ℝ) * (2 * δ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ < M * (2 * δ) := by nlinarith [show ((p * q : ℕ) : ℝ) < M by simp [M]]
    _ = ε := by simp only [δ]; field_simp [hM.ne']

/-- **Smooth Isometry Lift** via Stone–Weierstrass and the binomial inverse square root. -/
theorem exists_smooth_isometry_of_continuous {k n D : ℕ}
    (W : Gr k n → CSM (D * n) (k * n)) (hW_cont : Continuous W)
    (hW_iso : ∀ V : Gr k n, (W V).conjTranspose * W V = P_diag k n V) :
    ∃ (Ω : Set (CSM n n)) (U : CSM n n → CSM (D * n) (k * n)),
      IsOpen Ω ∧ ContDiffOn ℝ ⊤ U Ω ∧ (∀ V : Gr k n, V.1 ∈ Ω) ∧
      (∀ V : Gr k n, (U V.1).conjTranspose * U V.1 = P_diag k n V) ∧
      (∀ V : Gr k n, U V.1 * P_diag k n V = U V.1) := by
  obtain ⟨W₀, hW₀_cd, hW₀_ap⟩ := approx_mat W hW_cont (ε := 1 / 20) (by norm_num)
  let W₁ : CSM n n → CSM (D * n) (k * n) := fun A => W₀ A * P_diag_ext k n A
  let S : CSM n n → CSM (k * n) (k * n) := fun A => (W₁ A).conjTranspose * W₁ A + (1 - P_diag_ext k n A)
  let Ω : Set (CSM n n) := { A | ‖1 - S A‖ < 1 / 2 }
  let U : CSM n n → CSM (D * n) (k * n) := fun A => W₁ A * invSqrt (S A) * P_diag_ext k n A
  have hP_cd := contDiff_P_diag_ext k n; have hW₁_cd : ContDiff ℝ ⊤ W₁ := contDiff_csm_mul hW₀_cd hP_cd
  have hS_cd : ContDiff ℝ ⊤ S := (contDiff_csm_mul ((conjTransposeCLM (D * n) (k * n)).contDiff.comp hW₁_cd) hW₁_cd).add (contDiff_const.sub hP_cd)
  have hmem : ∀ V : Gr k n, V.1 ∈ Ω := fun V => by
    let P := P_diag k n V; have hP := P_diag_isStarProjection k n V
    have hPs : P.conjTranspose = P := by rw [← CStarMatrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq]
    have hP2 : P * P = P := hP.isIdempotentElem.eq
    have hPn := norm_le_one_of_isStarProjection hP
    have hWn : ‖W V‖ ≤ 1 := by have h := csm_norm_sq_le (W V); rw [hW_iso V] at h; nlinarith [norm_nonneg (W V)]
    have hWP : W V * P = W V := by
      have h0 : (W V - W V * P).conjTranspose * (W V - W V * P) = 0 := by
        have hct : (W V - W V * P).conjTranspose = (W V).conjTranspose - P * (W V).conjTranspose := by
          have h1 : (W V * P).conjTranspose = P * (W V).conjTranspose := by rw [cm_ctmul, hPs]
          ext i j; change star (W V j i - (W V * P) j i) = _; rw [star_sub, ← h1]; rfl
        rw [hct, cm_smul, cm_muls, cm_muls]
        have hA : (W V).conjTranspose * (W V * P) = P := by rw [← cm_assoc, hW_iso V, hP2]
        have hB : P * (W V).conjTranspose * W V = P := by rw [cm_assoc, hW_iso V, hP2]
        have hC : P * (W V).conjTranspose * (W V * P) = P := by rw [cm_assoc, hA, hP2]
        rw [hW_iso V, hA, hB, hC]; abel
      have h := csm_norm_sq_le (W V - W V * P); rw [h0, norm_zero] at h
      exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (W V - W V * P)]))).symm
    have hW₁d : ‖W₁ V.1 - W V‖ < 1 / 20 := by
      rw [show W₁ V.1 - W V = (W₀ V.1 - W V) * P by change W₀ V.1 * P - W V = _; rw [cm_smul, hWP]]
      calc _ ≤ ‖W₀ V.1 - W V‖ * ‖P‖ := cstarMatrix_norm_mul_le _ _
        _ ≤ ‖W₀ V.1 - W V‖ * 1 := by gcongr
        _ < 1 / 20 := by rw [mul_one]; exact hW₀_ap V
    have hW₁n : ‖W₁ V.1‖ ≤ 21 / 20 := by
      have ht : ‖W₁ V.1‖ ≤ ‖W₁ V.1 - W V‖ + ‖W V‖ := by calc ‖W₁ V.1‖ = ‖(W₁ V.1 - W V) + W V‖ := by abel_nf
                                                            _ ≤ _ := norm_add_le _ _
      linarith
    change ‖1 - S V.1‖ < 1 / 2
    rw [show 1 - S V.1 = P - (W₁ V.1).conjTranspose * W₁ V.1 by simp only [S, P, P_diag]; abel, norm_sub_rev]
    have halg : (W₁ V.1).conjTranspose * W₁ V.1 - P = (W₁ V.1 - W V).conjTranspose * W₁ V.1 + (W V).conjTranspose * (W₁ V.1 - W V) := by
      rw [show (W₁ V.1 - W V).conjTranspose = (W₁ V.1).conjTranspose - (W V).conjTranspose by ext i j; exact star_sub _ _,
        cm_smul, cm_muls, hW_iso V]; abel
    rw [halg]
    calc _ ≤ ‖(W₁ V.1 - W V).conjTranspose * W₁ V.1‖ + ‖(W V).conjTranspose * (W₁ V.1 - W V)‖ := norm_add_le _ _
      _ ≤ ‖(W₁ V.1 - W V).conjTranspose‖ * ‖W₁ V.1‖ + ‖(W V).conjTranspose‖ * ‖W₁ V.1 - W V‖ := add_le_add (cstarMatrix_norm_mul_le _ _) (cstarMatrix_norm_mul_le _ _)
      _ = ‖W₁ V.1 - W V‖ * ‖W₁ V.1‖ + ‖W V‖ * ‖W₁ V.1 - W V‖ := by rw [cstarMatrix_norm_conjTranspose, cstarMatrix_norm_conjTranspose]
      _ ≤ (1 / 20) * (21 / 20) + 1 * (1 / 20) := by gcongr
      _ < 1 / 2 := by norm_num
  refine ⟨Ω, U, isOpen_Iio.preimage (continuous_norm.comp (continuous_const.sub hS_cd.continuous)),
    contDiffOn_csm_mul (contDiffOn_csm_mul hW₁_cd.contDiffOn
      ((contDiffOn_invSqrt (k * n)).comp hS_cd.contDiffOn fun _ hA => lt_trans hA (by norm_num : (1 : ℝ) / 2 < 1))) hP_cd.contDiffOn, hmem,
    fun V => (polar_iso (P_diag_isStarProjection k n V) (W₀ V.1) (lt_trans (hmem V) (by norm_num : (1 : ℝ) / 2 < 1))).1,
    fun V => (polar_iso (P_diag_isStarProjection k n V) (W₀ V.1) (lt_trans (hmem V) (by norm_num : (1 : ℝ) / 2 < 1))).2⟩

/-- **Smooth Complementary Projection** `R(A) = 1 - U(A) U(A)ᴴ` of trace `D * n - k^2`. -/
theorem smoothComplementProj {k n D : ℕ}
    {Ω : Set (CSM n n)} {U : CSM n n → CSM (D * n) (k * n)}
    (hU_cd : ContDiffOn ℝ ⊤ U Ω) (hU_iso : ∀ V : Gr k n, (U V.1).conjTranspose * U V.1 = P_diag k n V)
    (hU_proj : ∀ V : Gr k n, U V.1 * P_diag k n V = U V.1) :
    let R : CSM n n → CSM (D * n) (D * n) := fun A => 1 - U A * (U A).conjTranspose
    ContDiffOn ℝ ⊤ R Ω ∧ (∀ V : Gr k n, IsStarProjection (R V.1)) ∧
    (∀ V : Gr k n, Matrix.trace (CStarMatrix.ofMatrix.symm (R V.1)) = ((D * n : ℕ) : ℂ) - ((k * k : ℕ) : ℂ)) := by
  intro R
  refine ⟨contDiffOn_const.sub (contDiffOn_csm_mul hU_cd ((conjTransposeCLM (D * n) (k * n)).contDiff.comp_contDiffOn hU_cd)), fun V => ?_, fun V => ?_⟩
  · have hQ2 : (U V.1 * (U V.1).conjTranspose) * (U V.1 * (U V.1).conjTranspose) = U V.1 * (U V.1).conjTranspose := by
      calc _ = U V.1 * ((U V.1).conjTranspose * U V.1) * (U V.1).conjTranspose := by simp only [cm_assoc]
        _ = U V.1 * (U V.1).conjTranspose := by rw [hU_iso V, hU_proj V]
    refine ⟨by change (1 - U V.1 * (U V.1).conjTranspose) * (1 - U V.1 * (U V.1).conjTranspose) = 1 - U V.1 * (U V.1).conjTranspose
               rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hQ2]; abel,
            by change star (1 - U V.1 * (U V.1).conjTranspose) = 1 - U V.1 * (U V.1).conjTranspose
               rw [star_sub, star_one, CStarMatrix.star_eq_conjTranspose, cm_ctmul, cm_ctct]⟩
  · change Matrix.trace ((1 : Matrix (Fin (D * n)) (Fin (D * n)) ℂ) -
        CStarMatrix.ofMatrix.symm (U V.1) * (CStarMatrix.ofMatrix.symm (U V.1)).conjTranspose) = _
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_mul_comm]
    have h1 : (CStarMatrix.ofMatrix.symm (U V.1)).conjTranspose * CStarMatrix.ofMatrix.symm (U V.1) =
        CStarMatrix.ofMatrix.symm (P_diag k n V) := congrArg CStarMatrix.ofMatrix.symm (hU_iso V)
    rw [h1, P_diag_trace k n V, ← Nat.cast_mul]

end BlackadarHandelman.Grassmannian
