import ChallengeDefs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Foundational Cuntz Subequivalence, `PosMat`, `DimFunc`, and `posCfc` Lemmas
-/

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra CStarModule

namespace BlackadarHandelman

/-! ### 0. General C*-Algebra Contraction Helper -/

lemma starAlgHom_norm_le {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  have hsq : ‖φ a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [sq, sq, ← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self,
      ← map_star, ← map_mul]
    have ha : IsSelfAdjoint (star a * a) := .star_mul_self a
    have hφa : IsSelfAdjoint (φ (star a * a)) := ha.map φ
    rw [← hφa.toReal_spectralRadius_complex_eq_norm, ← ha.toReal_spectralRadius_complex_eq_norm]
    have hsub : spectrum ℂ (φ (star a * a)) ⊆ spectrum ℂ (star a * a) :=
      AlgHom.spectrum_apply_subset φ.toAlgHom (star a * a)
    have hsr : spectralRadius ℂ (φ (star a * a)) ≤ spectralRadius ℂ (star a * a) := by
      rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
      exact iSup_le fun x => iSup_le fun hx => le_iSup₂_of_le x (hsub hx) le_rfl
    have hne_top : spectralRadius ℂ (star a * a) ≠ ⊤ := by
      rw [IsSelfAdjoint.spectralRadius_eq_nnnorm ha]
      exact ENNReal.coe_ne_top
    exact ENNReal.toReal_mono hne_top hsr
  nlinarith [norm_nonneg (φ a), norm_nonneg a]

lemma starAlgHom_continuous {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun a => by simpa using starAlgHom_norm_le φ a

lemma norm_one_le_one {B : Type*} [CStarAlgebra B] : ‖(1 : B)‖ ≤ 1 := by
  have hsq : ‖(1 : B)‖ * ‖(1 : B)‖ = ‖(1 : B)‖ := by
    calc ‖(1 : B)‖ * ‖(1 : B)‖ = ‖star (1 : B) * 1‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖(1 : B)‖ := by simp
  nlinarith [norm_nonneg (1 : B)]

lemma spectrum_norm_le_of_isSelfAdjoint {B : Type*} [CStarAlgebra B] {a : B}
    (ha : IsSelfAdjoint a) {z : ℂ} (hz : z ∈ spectrum ℂ a) : ‖z‖ ≤ ‖a‖ := by
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ a := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z hz le_rfl
  have hne_top : spectralRadius ℂ a ≠ ⊤ := by
    rw [ha.spectralRadius_eq_nnnorm]
    exact ENNReal.coe_ne_top
  have htr : ‖z‖ ≤ (spectralRadius ℂ a).toReal := by
    simpa using ENNReal.toReal_mono hne_top hle
  rwa [ha.toReal_spectralRadius_complex_eq_norm] at htr

/-! ### 1. `posCfc` Helper Lemmas -/

section PosCfc

lemma posCfc_zero {B : Type*} [CStarAlgebra B] (a : B) : posCfc (fun _ => 0) a = 0 := by
  unfold posCfc
  simp

lemma posCfc_star {B : Type*} [CStarAlgebra B] (f : ℝ → ℝ) (a : B) :
    star (posCfc f a) = posCfc f a := by
  unfold posCfc
  rw [← cfc_star (R := ℂ)]
  exact cfc_congr fun z _ => by simp

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

lemma spectrum_re_mem_Icc_of_nonneg {a : B} (ha : 0 ≤ a) {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    z.re ∈ Set.Icc (0 : ℝ) ‖a‖ := by
  have hz_nonneg : (0 : ℂ) ≤ z := spectrum_nonneg_of_nonneg ha hz
  have hre : 0 ≤ z.re := (Complex.nonneg_iff.mp hz_nonneg).1
  have him : z.im = 0 := (Complex.nonneg_iff.mp hz_nonneg).2.symm
  have hnorm : ‖z‖ ≤ ‖a‖ := spectrum_norm_le_of_isSelfAdjoint ha.isSelfAdjoint hz
  have hz_eq : ‖z‖ = z.re := by
    have hzc : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
    calc ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm hzc.symm
      _ = z.re := by rw [Complex.norm_real, Real.norm_of_nonneg hre]
  exact ⟨hre, hz_eq ▸ hnorm⟩

lemma spectrum_eq_re_of_nonneg {a : B} (ha : 0 ≤ a) {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    (z.re : ℂ) = z := by
  have hz_nonneg : (0 : ℂ) ≤ z := spectrum_nonneg_of_nonneg ha hz
  have him : z.im = 0 := (Complex.nonneg_iff.mp hz_nonneg).2.symm
  exact Complex.ext rfl (by simp [him])

lemma posCfc_const (c : ℝ) {a : B} (ha : 0 ≤ a) :
    posCfc (fun _ => c) a = (c : ℂ) • (1 : B) := by
  unfold posCfc
  have : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  simpa [Algebra.algebraMap_eq_smul_one] using cfc_const (R := ℂ) (c : ℂ) a

lemma posCfc_id {a : B} (ha : 0 ≤ a) : posCfc id a = a := by
  unfold posCfc
  have : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  calc cfc (fun z : ℂ => (z.re : ℂ)) a
      = cfc (id : ℂ → ℂ) a := cfc_congr fun z hz => spectrum_eq_re_of_nonneg ha hz
    _ = a := cfc_id' ℂ a

private lemma contOn_re {f : ℝ → ℝ} (hf : Continuous f) (s : Set ℂ) :
    ContinuousOn (fun z : ℂ => (f z.re : ℂ)) s :=
  (Complex.continuous_ofReal.comp (hf.comp Complex.continuous_re)).continuousOn

lemma posCfc_mul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : B} (ha : 0 ≤ a) :
    posCfc (fun t => f t * g t) a = posCfc f a * posCfc g a := by
  unfold posCfc; have := ha.isSelfAdjoint.isStarNormal
  rw [← cfc_mul (R := ℂ) _ _ a (contOn_re hf _) (contOn_re hg _)]
  exact cfc_congr fun z _ => by simp [Complex.ofReal_mul]

lemma posCfc_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : B} (ha : 0 ≤ a) :
    posCfc (fun t => f t + g t) a = posCfc f a + posCfc g a := by
  unfold posCfc; have := ha.isSelfAdjoint.isStarNormal
  rw [← cfc_add (R := ℂ) (a := a) (hf := contOn_re hf _) (hg := contOn_re hg _)]
  exact cfc_congr fun z _ => by simp [Complex.ofReal_add]

lemma posCfc_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : B} (ha : 0 ≤ a) :
    posCfc (fun t => f t - g t) a = posCfc f a - posCfc g a := by
  unfold posCfc; have := ha.isSelfAdjoint.isStarNormal
  rw [← cfc_sub (R := ℂ) (a := a) (hf := contOn_re hf _) (hg := contOn_re hg _)]
  exact cfc_congr fun z _ => by simp [Complex.ofReal_sub]

lemma posCfc_congr {f g : ℝ → ℝ} {a : B} (ha : 0 ≤ a)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) ‖a‖, f t = g t) : posCfc f a = posCfc g a := by
  unfold posCfc
  refine cfc_congr fun z hz => ?_
  rw [h z.re (spectrum_re_mem_Icc_of_nonneg ha hz)]

lemma posCfc_comp {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : B} (ha : 0 ≤ a) :
    posCfc (f ∘ g) a = posCfc f (posCfc g a) := by
  unfold posCfc
  have hnorm : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  have hf' : ContinuousOn (fun z : ℂ => (f z.re : ℂ))
      ((fun z : ℂ => (g z.re : ℂ)) '' spectrum ℂ a) :=
    (Complex.continuous_ofReal.comp (hf.comp Complex.continuous_re)).continuousOn
  have hg' : ContinuousOn (fun z : ℂ => (g z.re : ℂ)) (spectrum ℂ a) :=
    (Complex.continuous_ofReal.comp (hg.comp Complex.continuous_re)).continuousOn
  rw [← cfc_comp (R := ℂ) (fun z : ℂ => (f z.re : ℂ)) (fun z : ℂ => (g z.re : ℂ)) a hnorm hf' hg']
  exact cfc_congr fun z _ => by simp [Function.comp]

lemma posCfc_le_of_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : B} (ha : 0 ≤ a)
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) ‖a‖, f t ≤ g t) :
    posCfc f a ≤ posCfc g a := by
  rw [← sub_nonneg, ← posCfc_sub hg hf ha]
  have hmax : posCfc (fun t => g t - f t) a = posCfc (fun t => max (g t - f t) 0) a := by
    refine posCfc_congr ha fun t ht => ?_
    exact (max_eq_left (sub_nonneg.mpr (hfg t ht))).symm
  rw [hmax]
  exact posCfc_nonneg ((hg.sub hf).max continuous_const) (fun _ => le_max_right _ _) ha

lemma posCfc_le_of_le_nonneg {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : B}
    (ha : 0 ≤ a) (hfg : ∀ t : ℝ, 0 ≤ t → f t ≤ g t) :
    posCfc f a ≤ posCfc g a :=
  posCfc_le_of_le hf hg ha fun t ht => hfg t ht.1

lemma norm_posCfc_le {f : ℝ → ℝ} {a : B} (ha : 0 ≤ a) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ t ∈ Set.Icc (0 : ℝ) ‖a‖, |f t| ≤ M) :
    ‖posCfc f a‖ ≤ M := by
  unfold posCfc
  have : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  refine norm_cfc_le (𝕜 := ℂ) hM fun z hz => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hbound z.re (spectrum_re_mem_Icc_of_nonneg ha hz)

lemma posCfc_map_starAlgHom {C : Type*} [CStarAlgebra C] (φ : B →⋆ₐ[ℂ] C)
    {f : ℝ → ℝ} (hf : Continuous f) {a : B} (ha : 0 ≤ a) :
    φ (posCfc f a) = posCfc f (φ a) := by
  unfold posCfc
  have : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  have : IsStarNormal (φ a) := (ha.isSelfAdjoint.map φ).isStarNormal
  have hf' : ContinuousOn (fun z : ℂ => (f z.re : ℂ)) (spectrum ℂ a) :=
    (Complex.continuous_ofReal.comp (hf.comp Complex.continuous_re)).continuousOn
  exact StarAlgHom.map_cfc φ (fun z : ℂ => (f z.re : ℂ)) a hf' (starAlgHom_continuous φ)

end PosCfc

/-! ### 2. `CStarMatrix` Rectangular & Block Helpers -/

section CStarMatrixHelpers

def mapMatStarAlgHom {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {p : ℕ+} (π : A →⋆ₐ[ℂ] B) :
    CStarMatrix (Fin p) (Fin p) A →⋆ₐ[ℂ] CStarMatrix (Fin p) (Fin p) B where
  toFun M := M.map π
  map_one' := by
    ext i j; change π ((1 : CStarMatrix (Fin p) (Fin p) A) i j) = _
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  map_mul' M N := by
    ext i j; change π (∑ k : Fin p, M i k * N k j) = ∑ k : Fin p, π (M i k) * π (N k j)
    simp [map_sum, map_mul]
  map_zero' := by ext i j; exact map_zero π
  map_add' M N := by ext i j; exact map_add π (M i j) (N i j)
  commutes' c := by
    ext i j
    change π (algebraMap ℂ (CStarMatrix (Fin p) (Fin p) A) c i j) =
      algebraMap ℂ (CStarMatrix (Fin p) (Fin p) B) c i j
    simp only [CStarMatrix.algebraMap_apply]
    split_ifs; exact AlgHomClass.commutes π c; exact map_zero π
  map_star' M := by ext i j; exact map_star π (M j i)

lemma cstarMatrix_toCLM_mul {A : Type*} [CStarAlgebra A] {l m n : Type*}
    [Fintype l] [Fintype m] [Fintype n]
    (M : CStarMatrix l m A) (N : CStarMatrix m n A) :
    CStarMatrix.toCLM (M * N) = (CStarMatrix.toCLM N).comp (CStarMatrix.toCLM M) := by
  ext v k
  simp only [ContinuousLinearMap.comp_apply, CStarMatrix.toCLM_apply_eq_sum,
    WithCStarModule.equiv_symm_pi_apply, CStarMatrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

private lemma cstarMatrix_mul_assoc {A : Type*} [CStarAlgebra A] {k l m n : Type*}
    [Fintype l] [Fintype m] (L : CStarMatrix k l A) (M : CStarMatrix l m A)
    (N : CStarMatrix m n A) : L * M * N = L * (M * N) := Matrix.mul_assoc L M N

private lemma cstarMatrix_conjTranspose_mul {A : Type*} [CStarAlgebra A] {l m n : Type*} [Fintype m]
    (M : CStarMatrix l m A) (N : CStarMatrix m n A) :
    (M * N).conjTranspose = N.conjTranspose * M.conjTranspose := Matrix.conjTranspose_mul M N

private lemma cstarMatrix_conjTranspose_conjTranspose {A : Type*} [CStarAlgebra A] {m n : Type*}
    (M : CStarMatrix m n A) : M.conjTranspose.conjTranspose = M := by
  ext i j; exact star_star (M i j)

private lemma cstarMatrix_mul_sub {A : Type*} [CStarAlgebra A] {l m n : Type*} [Fintype m]
    (L : CStarMatrix l m A) (M N : CStarMatrix m n A) : L * (M - N) = L * M - L * N :=
  Matrix.mul_sub L M N

private lemma cstarMatrix_sub_mul {A : Type*} [CStarAlgebra A] {l m n : Type*} [Fintype m]
    (L M : CStarMatrix l m A) (N : CStarMatrix m n A) : (L - M) * N = L * N - M * N :=
  Matrix.sub_mul L M N

def rectBlockDiag {A : Type*} [Zero A] {p₁ q₁ p₂ q₂ : ℕ+}
    (X : CStarMatrix (Fin p₁) (Fin q₁) A) (Y : CStarMatrix (Fin p₂) (Fin q₂) A) :
    CStarMatrix (Fin ((p₁ : ℕ) + (p₂ : ℕ))) (Fin ((q₁ : ℕ) + (q₂ : ℕ))) A :=
  CStarMatrix.ofMatrix fun i j =>
    Fin.addCases
      (fun i₁ => Fin.addCases (fun j₁ => X i₁ j₁) (fun _ => 0) j)
      (fun i₂ => Fin.addCases (fun _ => 0) (fun j₂ => Y i₂ j₂) j)
      i

@[simp] lemma rectBlockDiag_apply {A : Type*} [Zero A] {p₁ q₁ p₂ q₂ : ℕ+}
    (X : CStarMatrix (Fin p₁) (Fin q₁) A) (Y : CStarMatrix (Fin p₂) (Fin q₂) A)
    (i : Fin ((p₁ : ℕ) + (p₂ : ℕ))) (j : Fin ((q₁ : ℕ) + (q₂ : ℕ))) :
    rectBlockDiag X Y i j =
      Fin.addCases
        (fun i₁ => Fin.addCases (fun j₁ => X i₁ j₁) (fun _ => 0) j)
        (fun i₂ => Fin.addCases (fun _ => 0) (fun j₂ => Y i₂ j₂) j)
        i := rfl

lemma rectBlockDiag_conjTranspose {A : Type*} [CStarAlgebra A] {p₁ q₁ p₂ q₂ : ℕ+}
    (X : CStarMatrix (Fin p₁) (Fin q₁) A) (Y : CStarMatrix (Fin p₂) (Fin q₂) A) :
    (rectBlockDiag X Y).conjTranspose = rectBlockDiag X.conjTranspose Y.conjTranspose := by
  ext i j
  change star (rectBlockDiag X Y j i) = rectBlockDiag X.conjTranspose Y.conjTranspose i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp only [rectBlockDiag_apply, Fin.addCases_left, Fin.addCases_right, star_zero] <;>
    rfl

lemma rectBlockDiag_mul {A : Type*} [CStarAlgebra A] {p₁ q₁ r₁ p₂ q₂ r₂ : ℕ+}
    (X₁ : CStarMatrix (Fin p₁) (Fin q₁) A) (Y₁ : CStarMatrix (Fin p₂) (Fin q₂) A)
    (X₂ : CStarMatrix (Fin q₁) (Fin r₁) A) (Y₂ : CStarMatrix (Fin q₂) (Fin r₂) A) :
    rectBlockDiag X₁ Y₁ * rectBlockDiag X₂ Y₂ = rectBlockDiag (X₁ * X₂) (Y₁ * Y₂) := by
  ext i j
  change ∑ k : Fin ((q₁ : ℕ) + (q₂ : ℕ)), rectBlockDiag X₁ Y₁ i k * rectBlockDiag X₂ Y₂ k j =
    rectBlockDiag (X₁ * X₂) (Y₁ * Y₂) i j
  rw [Fin.sum_univ_add]
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp only [rectBlockDiag_apply, Fin.addCases_left, Fin.addCases_right,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add] <;>
    rfl

private def upperRightBlock {A : Type*} [Zero A] {p q : ℕ+} (z : CStarMatrix (Fin p) (Fin q) A) :
    CStarMatrix (Fin ((p : ℕ) + (q : ℕ))) (Fin ((p : ℕ) + (q : ℕ))) A :=
  CStarMatrix.ofMatrix fun i j =>
    Fin.addCases (fun i₁ => Fin.addCases (fun _ => 0) (fun j₂ => z i₁ j₂) j) (fun _ => 0) i

@[simp] private lemma upperRightBlock_apply {A : Type*} [Zero A] {p q : ℕ+}
    (z : CStarMatrix (Fin p) (Fin q) A) (i j : Fin ((p : ℕ) + (q : ℕ))) :
    upperRightBlock z i j =
      Fin.addCases (fun i₁ => Fin.addCases (fun _ => 0) (fun j₂ => z i₁ j₂) j) (fun _ => 0) i := rfl

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma cstarMatrix_norm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (M : CStarMatrix l m A) (N : CStarMatrix m n A) :
    ‖M * N‖ ≤ ‖M‖ * ‖N‖ := by
  rw [CStarMatrix.norm_def, CStarMatrix.norm_def, CStarMatrix.norm_def, cstarMatrix_toCLM_mul]
  calc ‖(CStarMatrix.toCLM N).comp (CStarMatrix.toCLM M)‖
      ≤ ‖CStarMatrix.toCLM N‖ * ‖CStarMatrix.toCLM M‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖CStarMatrix.toCLM M‖ * ‖CStarMatrix.toCLM N‖ := mul_comm _ _

lemma cstarMatrix_norm_conjTranspose_le {m n : Type*} [Fintype m] [Fintype n]
    (M : CStarMatrix m n A) : ‖M.conjTranspose‖ ≤ ‖M‖ := by
  refine CStarMatrix.norm_le_of_forall_inner_le (C := ‖M‖₊) fun v w => ?_
  have hinner : inner A w (CStarMatrix.toCLM M.conjTranspose v) =
      inner A (CStarMatrix.toCLM M w) v :=
    CStarMatrix.inner_toCLM_conjTranspose_right
  rw [hinner]
  calc ‖inner A (CStarMatrix.toCLM M w) v‖
      ≤ ‖CStarMatrix.toCLM M w‖ * ‖v‖ := CStarModule.norm_inner_le _
    _ ≤ (‖CStarMatrix.toCLM M‖ * ‖w‖) * ‖v‖ := by
        gcongr
        exact (CStarMatrix.toCLM M).le_opNorm w
    _ = ‖M‖ * ‖v‖ * ‖w‖ := by rw [CStarMatrix.norm_def]; ring

lemma cstarMatrix_norm_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (M : CStarMatrix m n A) : ‖M.conjTranspose‖ = ‖M‖ := by
  refine le_antisymm (cstarMatrix_norm_conjTranspose_le M) ?_
  have h := cstarMatrix_norm_conjTranspose_le M.conjTranspose
  rwa [cstarMatrix_conjTranspose_conjTranspose] at h

private lemma blockDiag_algebraMap (p q : ℕ+) (c : ℂ) :
    PosMat.blockDiag (algebraMap ℂ (CStarMatrix (Fin p) (Fin p) A) c)
      (algebraMap ℂ (CStarMatrix (Fin q) (Fin q) A) c) =
      algebraMap ℂ (CStarMatrix (Fin ((p : ℕ) + (q : ℕ))) (Fin ((p : ℕ) + (q : ℕ))) A) c := by
  let _ := ‹PartialOrder A›; let _ := ‹StarOrderedRing A›
  ext i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp only [PosMat.blockDiag_apply, Fin.addCases_left, Fin.addCases_right,
      CStarMatrix.algebraMap_apply]
  · simp [Fin.castAdd_inj]
  · have hne : Fin.castAdd (q : ℕ) i₁ ≠ Fin.natAdd (p : ℕ) j₂ := by
      intro hc; have := congrArg Fin.val hc; simp at this; omega
    simp [hne]
  · have hne : Fin.natAdd (p : ℕ) i₂ ≠ Fin.castAdd (q : ℕ) j₁ := by
      intro hc; have := congrArg Fin.val hc; simp at this; omega
    simp [hne]
  · simp [Fin.natAdd_inj]

def blockDiagStarAlgHom (p q : ℕ+) :
    (CStarMatrix (Fin p) (Fin p) A × CStarMatrix (Fin q) (Fin q) A) →⋆ₐ[ℂ]
      CStarMatrix (Fin ((p : ℕ) + (q : ℕ))) (Fin ((p : ℕ) + (q : ℕ))) A where
  toFun x := PosMat.blockDiag x.1 x.2
  map_one' := by show PosMat.blockDiag 1 1 = 1; simpa only [map_one] using blockDiag_algebraMap (A := A) p q 1
  map_mul' x y := (PosMat.blockDiag_mul x.1 y.1 x.2 y.2).symm
  map_zero' := by
    ext i j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
      simp [PosMat.blockDiag_apply]
  map_add' x y := by
    ext i j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
      simp [PosMat.blockDiag_apply]
  commutes' c := blockDiag_algebraMap (A := A) p q c
  map_star' x := (PosMat.blockDiag_star x.1 x.2).symm

@[simp] private lemma blockDiagStarAlgHom_apply (p q : ℕ+)
    (x : CStarMatrix (Fin p) (Fin p) A × CStarMatrix (Fin q) (Fin q) A) :
    blockDiagStarAlgHom p q x = PosMat.blockDiag x.1 x.2 := rfl

lemma norm_blockDiag_le {p q : ℕ+} (M : CStarMatrix (Fin p) (Fin p) A)
    (N : CStarMatrix (Fin q) (Fin q) A) :
    ‖PosMat.blockDiag M N‖ ≤ max ‖M‖ ‖N‖ := by
  have h := starAlgHom_norm_le (blockDiagStarAlgHom (A := A) p q) (M, N)
  simpa [Prod.norm_def] using h

lemma conjTranspose_mul_self_nonneg {p q : ℕ+} (z : CStarMatrix (Fin p) (Fin q) A) :
    0 ≤ z.conjTranspose * z := by
  let Z := upperRightBlock z
  have hZ : star Z * Z = PosMat.blockDiag (0 : CStarMatrix (Fin p) (Fin p) A) (z.conjTranspose * z) := by
    ext i j
    change ∑ k : Fin ((p : ℕ) + (q : ℕ)), star (upperRightBlock z k i) * upperRightBlock z k j =
      PosMat.blockDiag (0 : CStarMatrix (Fin p) (Fin p) A) (z.conjTranspose * z) i j
    rw [Fin.sum_univ_add]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
      simp only [upperRightBlock_apply, PosMat.blockDiag_apply, Fin.addCases_left,
        Fin.addCases_right, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero] <;>
      rfl
  have hbd_nonneg : 0 ≤ PosMat.blockDiag (0 : CStarMatrix (Fin p) (Fin p) A) (z.conjTranspose * z) := by
    rw [← hZ]
    exact star_mul_self_nonneg Z
  have hinj : Function.Injective (blockDiagStarAlgHom (A := A) p q) := by
    intro x y hxy
    ext i j
    · have := congrArg (fun M => M (Fin.castAdd q i) (Fin.castAdd q j)) hxy
      simpa [PosMat.blockDiag_apply] using this
    · have := congrArg (fun M => M (Fin.natAdd p i) (Fin.natAdd p j)) hxy
      simpa [PosMat.blockDiag_apply] using this
  have hpair : (0 : CStarMatrix (Fin p) (Fin p) A × CStarMatrix (Fin q) (Fin q) A) ≤
      (0, z.conjTranspose * z) := by
    rw [← NonUnitalStarAlgHom.map_le_map_iff (blockDiagStarAlgHom (A := A) p q) hinj]
    simpa [map_zero] using hbd_nonneg
  exact hpair.2

lemma mul_conjTranspose_self_nonneg {p q : ℕ+} (z : CStarMatrix (Fin p) (Fin q) A) :
    0 ≤ z * z.conjTranspose := by
  have h := conjTranspose_mul_self_nonneg z.conjTranspose
  rwa [cstarMatrix_conjTranspose_conjTranspose] at h

end CStarMatrixHelpers

/-! ### 3. `PosMat` Helpers -/

namespace PosMat

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def nsmul : ℕ → PosMat A → PosMat A
  | 0, _ => PosMat.zero A
  | n + 1, a => a.oplus (nsmul n a)

@[simp] lemma nsmul_zero (a : PosMat A) : a.nsmul 0 = PosMat.zero A := rfl

@[simp] lemma nsmul_succ (n : ℕ) (a : PosMat A) : a.nsmul (n + 1) = a.oplus (a.nsmul n) := rfl

def map (π : A →⋆ₐ[ℂ] B) (a : PosMat A) : PosMat B :=
  ⟨a.1, ⟨a.2.1.map π, by
    have hsq := posCfc_sqrt_mul_self a.2.2
    let φ := mapMatStarAlgHom (p := a.1) π
    have h : a.2.1.map π =
        star (φ (posCfc (fun t => Real.sqrt (max t 0)) a.2.1)) *
          φ (posCfc (fun t => Real.sqrt (max t 0)) a.2.1) := by
      rw [← map_star, ← map_mul, hsq]; rfl
    rw [h]
    exact star_mul_self_nonneg _⟩⟩

@[simp] lemma map_zero (π : A →⋆ₐ[ℂ] B) : (PosMat.zero A).map π = PosMat.zero B := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  ext i j
  change π (0 : A) = 0
  exact _root_.map_zero π

@[simp] lemma map_one (π : A →⋆ₐ[ℂ] B) : (PosMat.one A).map π = PosMat.one B := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  change mapMatStarAlgHom (p := 1) π 1 = 1
  exact _root_.map_one _

lemma map_oplus (π : A →⋆ₐ[ℂ] B) (a b : PosMat A) :
    (a.oplus b).map π = (a.map π).oplus (b.map π) := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  change (blockDiag a.2.1 b.2.1).map π = blockDiag (a.2.1.map π) (b.2.1.map π)
  ext i j
  change π (blockDiag a.2.1 b.2.1 i j) = blockDiag (a.2.1.map π) (b.2.1.map π) i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp only [blockDiag_apply, Fin.addCases_left, Fin.addCases_right, _root_.map_zero] <;>
    rfl

def smul (c : ℝ) (hc : 0 ≤ c) (a : PosMat A) : PosMat A :=
  ⟨a.1, ⟨(c : ℂ) • a.2.1, by
    have hsq := posCfc_sqrt_mul_self a.2.2
    let s := (Real.sqrt c : ℂ) • posCfc (fun t => Real.sqrt (max t 0)) a.2.1
    have h : star s * s = (c : ℂ) • a.2.1 := by
      simp only [s, star_smul, smul_mul_smul_comm, hsq, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
    rw [← h]
    exact star_mul_self_nonneg s⟩⟩

def addSame {p : ℕ+} (a b : { x : CStarMatrix (Fin p) (Fin p) A // 0 ≤ x }) : PosMat A :=
  ⟨p, ⟨a.1 + b.1, add_nonneg a.2 b.2⟩⟩

end PosMat

/-! ### 4. Cuntz Subequivalence Lemmas (Lemma 2.2) -/

namespace CuntzSubequiv

private def permMat {A : Type*} [Zero A] [One A] {p q : ℕ} (e : Fin q ≃ Fin p) :
    CStarMatrix (Fin q) (Fin p) A :=
  CStarMatrix.ofMatrix fun i j => if e i = j then 1 else 0

@[simp] private lemma permMat_apply {A : Type*} [Zero A] [One A] {p q : ℕ}
    (e : Fin q ≃ Fin p) (i : Fin q) (j : Fin p) :
    permMat (A := A) e i j = if e i = j then 1 else 0 := rfl

private lemma permMat_conjTranspose_mul_mul {A : Type*} [CStarAlgebra A] {p q : ℕ}
    (e : Fin q ≃ Fin p) (b : CStarMatrix (Fin q) (Fin q) A) :
    (permMat (A := A) e).conjTranspose * b * permMat (A := A) e =
      CStarMatrix.ofMatrix fun i j => b (e.symm i) (e.symm j) := by
  ext i j
  change ∑ k : Fin q, (∑ l : Fin q, star (permMat (A := A) e l i) * b l k) *
      permMat (A := A) e k j = b (e.symm i) (e.symm j)
  have h1 : ∀ k : Fin q,
      (∑ l : Fin q, star (permMat (A := A) e l i) * b l k) = b (e.symm i) k := fun k => by
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro l _ hl; simp [show e l ≠ i from fun h => hl (by rw [← h, Equiv.symm_apply_apply])]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_eq_single (e.symm j)]
  · simp
  · intro k _ hk; simp [show e k ≠ j from fun h => hk (by rw [← h, Equiv.symm_apply_apply])]
  · intro h; exact absurd (Finset.mem_univ _) h

private def padRightMat {A : Type*} [Zero A] [One A] (p : ℕ+) :
    CStarMatrix (Fin p) (Fin ((p : ℕ) + ((1 : ℕ+) : ℕ))) A :=
  CStarMatrix.ofMatrix fun i j => Fin.addCases (fun j₁ => if i = j₁ then 1 else 0) (fun _ => 0) j

@[simp] private lemma padRightMat_apply {A : Type*} [Zero A] [One A]
    (p : ℕ+) (i : Fin p) (j : Fin ((p : ℕ) + ((1 : ℕ+) : ℕ))) :
    padRightMat (A := A) p i j =
      Fin.addCases (fun j₁ => if i = j₁ then 1 else 0) (fun _ => 0) j := rfl

private def dupIdMat {A : Type*} [Zero A] [One A] (p : ℕ+) :
    CStarMatrix (Fin ((p : ℕ) + (p : ℕ))) (Fin p) A :=
  CStarMatrix.ofMatrix fun i j =>
    Fin.addCases (fun i₁ => if i₁ = j then 1 else 0) (fun i₂ => if i₂ = j then 1 else 0) i

@[simp] private lemma dupIdMat_apply {A : Type*} [Zero A] [One A]
    (p : ℕ+) (i : Fin ((p : ℕ) + (p : ℕ))) (j : Fin p) :
    dupIdMat (A := A) p i j =
      Fin.addCases (fun i₁ => if i₁ = j then 1 else 0) (fun i₂ => if i₂ = j then 1 else 0) i := rfl

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

lemma refl (a : PosMat A) : CuntzSubequiv a a := by
  intro ε hε
  refine ⟨1, ?_⟩
  have h1 : (1 : CStarMatrix (Fin a.1) (Fin a.1) A).conjTranspose = 1 := by
    rw [← CStarMatrix.star_eq_conjTranspose, star_one]
  simpa [h1] using hε

lemma trans {a b c : PosMat A} (hab : CuntzSubequiv a b) (hbc : CuntzSubequiv b c) :
    CuntzSubequiv a c := by
  intro ε hε
  obtain ⟨x, hx⟩ := hab (ε / 2) (half_pos hε)
  have hden : 0 < 2 * (‖x‖ ^ 2 + 1) := by positivity
  obtain ⟨y, hy⟩ := hbc (ε / (2 * (‖x‖ ^ 2 + 1))) (div_pos hε hden)
  refine ⟨y * x, ?_⟩
  have hdiff : (y * x).conjTranspose * c.2.1 * (y * x) - a.2.1 =
      x.conjTranspose * (y.conjTranspose * c.2.1 * y - b.2.1) * x +
        (x.conjTranspose * b.2.1 * x - a.2.1) := by
    rw [cstarMatrix_conjTranspose_mul, cstarMatrix_mul_sub, cstarMatrix_sub_mul]
    simp only [cstarMatrix_mul_assoc]; abel
  rw [hdiff]
  have h1 : ‖x.conjTranspose * (y.conjTranspose * c.2.1 * y - b.2.1) * x‖ ≤
      ‖x‖ ^ 2 * ‖y.conjTranspose * c.2.1 * y - b.2.1‖ := by
    calc ‖x.conjTranspose * (y.conjTranspose * c.2.1 * y - b.2.1) * x‖
        ≤ ‖x.conjTranspose * (y.conjTranspose * c.2.1 * y - b.2.1)‖ * ‖x‖ :=
          cstarMatrix_norm_mul_le _ _
      _ ≤ (‖x.conjTranspose‖ * ‖y.conjTranspose * c.2.1 * y - b.2.1‖) * ‖x‖ := by
          gcongr; exact cstarMatrix_norm_mul_le _ _
      _ = ‖x‖ ^ 2 * ‖y.conjTranspose * c.2.1 * y - b.2.1‖ := by
          rw [cstarMatrix_norm_conjTranspose]; ring
  have h2 : ‖x‖ ^ 2 * ‖y.conjTranspose * c.2.1 * y - b.2.1‖ < ε / 2 := by
    have hpos : 0 < ε / (2 * (‖x‖ ^ 2 + 1)) := div_pos hε hden
    calc ‖x‖ ^ 2 * ‖y.conjTranspose * c.2.1 * y - b.2.1‖
        ≤ ‖x‖ ^ 2 * (ε / (2 * (‖x‖ ^ 2 + 1))) := by gcongr
      _ < (‖x‖ ^ 2 + 1) * (ε / (2 * (‖x‖ ^ 2 + 1))) := by nlinarith
      _ = ε / 2 := by field_simp
  calc _ ≤ ‖x.conjTranspose * (y.conjTranspose * c.2.1 * y - b.2.1) * x‖ +
          ‖x.conjTranspose * b.2.1 * x - a.2.1‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 h2) hx
    _ = ε := add_halves ε

lemma zero_le (a : PosMat A) : CuntzSubequiv (PosMat.zero A) a := by
  intro ε hε
  let x : CStarMatrix (Fin a.1) (Fin 1) A := 0
  refine ⟨x, ?_⟩
  have h0 : x.conjTranspose = 0 := by ext i j; simp [x]
  have hcalc : x.conjTranspose * a.2.1 * x - (0 : CStarMatrix (Fin 1) (Fin 1) A) = 0 := by
    rw [h0, CStarMatrix.zero_mul, CStarMatrix.zero_mul, sub_self]
  show ‖x.conjTranspose * a.2.1 * x - (0 : CStarMatrix (Fin 1) (Fin 1) A)‖ < ε
  rw [hcalc, norm_zero]
  exact hε

private lemma conjugate_nonneg_of_selfAdjoint {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {a r : B} (ha : 0 ≤ a) (hr : star r = r) : 0 ≤ r * a * r := by
  let s := posCfc (fun t => Real.sqrt (max t 0)) a
  have hs : star s * s = a := posCfc_sqrt_mul_self ha
  have h : r * a * r = star (s * r) * (s * r) := by
    rw [star_mul, hr, ← hs]
    simp only [mul_assoc]
  rw [h]
  exact star_mul_self_nonneg _

private lemma continuous_inv_sqrt_max_add {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun t : ℝ => 1 / Real.sqrt (max t 0 + δ)) :=
  continuous_const.div
    (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const))
    fun t => ne_of_gt (Real.sqrt_pos.mpr (by linarith [le_max_right t 0]))

lemma of_le {p : ℕ+} {a b : CStarMatrix (Fin p) (Fin p) A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≤ b) : CuntzSubequiv ⟨p, ⟨a, ha⟩⟩ ⟨p, ⟨b, hb⟩⟩ := by
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let f : ℝ → ℝ := fun t => 1 / Real.sqrt (max t 0 + δ)
  have hf_cont : Continuous f := continuous_inv_sqrt_max_add hδ
  let r : CStarMatrix (Fin p) (Fin p) A := posCfc f b
  let s : CStarMatrix (Fin p) (Fin p) A := posCfc (fun t => Real.sqrt (max t 0)) a
  have hr_star : star r = r := posCfc_star f b
  have hs_star : star s = s := posCfc_star _ a
  have hs_sq : s * s = a := by calc s * s = star s * s := by rw [hs_star]
    _ = a := posCfc_sqrt_mul_self ha
  have hr_inv : r * (b + (δ : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) A)) * r = 1 := by
    have hbd : b + (δ : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) A) = posCfc (fun t => t + δ) b := by
      have hid : posCfc (fun t => t) b = b := posCfc_id hb
      rw [posCfc_add (f := fun t => t) (g := fun _ => δ) continuous_id continuous_const hb,
        hid, posCfc_const δ hb]
    have hm1 : r * posCfc (fun t => t + δ) b = posCfc (fun t => f t * (t + δ)) b :=
      (posCfc_mul hf_cont (continuous_id.add continuous_const) hb).symm
    have hm2 : posCfc (fun t => f t * (t + δ)) b * r = posCfc (fun t => f t * (t + δ) * f t) b :=
      (posCfc_mul (hf_cont.mul (continuous_id.add continuous_const)) hf_cont hb).symm
    rw [hbd, hm1, hm2]
    have h1 : posCfc (fun t => f t * (t + δ) * f t) b = posCfc (fun _ => 1) b := by
      refine posCfc_congr hb fun t ht => ?_
      have hpos : 0 < t + δ := by linarith [ht.1]
      have hne : Real.sqrt (t + δ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      simp only [f, max_eq_left ht.1]; field_simp [hne]; rw [Real.sq_sqrt hpos.le]
    rw [h1, posCfc_const 1 hb]; simp
  let x : CStarMatrix (Fin p) (Fin p) A := r * s
  refine ⟨x, ?_⟩
  have hx_star : x.conjTranspose = s * r := by
    rw [← CStarMatrix.star_eq_conjTranspose, star_mul, hr_star, hs_star]
  have hxbx : x.conjTranspose * (b + (δ : ℂ) • 1) * x = a := by
    calc x.conjTranspose * (b + (δ : ℂ) • 1) * x
        = s * (r * (b + (δ : ℂ) • 1) * r) * s := by rw [hx_star]; simp only [x, mul_assoc]
      _ = a := by rw [hr_inv]; simp [hs_sq]
  have hdiff : x.conjTranspose * b * x - a = -((δ : ℂ) • (x.conjTranspose * x)) := by
    have h1 : x.conjTranspose * (b + (δ : ℂ) • 1) * x =
        x.conjTranspose * b * x + (δ : ℂ) • (x.conjTranspose * x) := by
      simp [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [h1] at hxbx; rw [← hxbx]; abel
  have hxx_norm : ‖x.conjTranspose * x‖ ≤ 1 := by
    rw [← CStarMatrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self,
      ← CStarRing.norm_self_mul_star]
    have hxx' : x * star x = r * a * r := by
      calc x * star x = r * (s * s) * r := by rw [CStarMatrix.star_eq_conjTranspose, hx_star]; simp only [x, mul_assoc]
        _ = r * a * r := by rw [hs_sq]
    rw [hxx']
    have h0 : (0 : CStarMatrix (Fin p) (Fin p) A) ≤ r * a * r :=
      conjugate_nonneg_of_selfAdjoint ha hr_star
    have hle1 : r * a * r ≤ 1 := by
      rw [← hr_inv, ← sub_nonneg]
      have hsub : r * (b + (δ : ℂ) • 1) * r - r * a * r = r * ((b - a) + (δ : ℂ) • 1) * r := by
        simp only [mul_add, add_mul, mul_sub, sub_mul]; abel
      rw [hsub]
      have hδ1 : (0 : CStarMatrix (Fin p) (Fin p) A) ≤ (δ : ℂ) • 1 := by
        let w : CStarMatrix (Fin p) (Fin p) A := (Real.sqrt δ : ℂ) • 1
        have hpos : star w * w = (δ : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) A) := by
          simp only [w, star_smul, star_one, smul_mul_smul_comm, mul_one, Complex.star_def,
            Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hδ.le]
        rw [← hpos]; exact star_mul_self_nonneg w
      exact conjugate_nonneg_of_selfAdjoint (add_nonneg (sub_nonneg.mpr hab) hδ1) hr_star
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle1 h0).trans norm_one_le_one
  rw [hdiff, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  calc δ * ‖x.conjTranspose * x‖ ≤ δ * 1 := by gcongr
    _ = ε / 2 := by simp [δ]
    _ < ε := half_lt_self hε

lemma oplus_mono {a₁ b₁ a₂ b₂ : PosMat A} (h₁ : CuntzSubequiv a₁ b₁)
    (h₂ : CuntzSubequiv a₂ b₂) : CuntzSubequiv (a₁.oplus a₂) (b₁.oplus b₂) := by
  intro ε hε
  obtain ⟨x₁, hx₁⟩ := h₁ ε hε
  obtain ⟨x₂, hx₂⟩ := h₂ ε hε
  refine ⟨rectBlockDiag x₁ x₂, ?_⟩
  change ‖(rectBlockDiag x₁ x₂).conjTranspose * PosMat.blockDiag b₁.2.1 b₂.2.1 *
      rectBlockDiag x₁ x₂ - PosMat.blockDiag a₁.2.1 a₂.2.1‖ < ε
  have heq : (rectBlockDiag x₁ x₂).conjTranspose * PosMat.blockDiag b₁.2.1 b₂.2.1 *
      rectBlockDiag x₁ x₂ - PosMat.blockDiag a₁.2.1 a₂.2.1 =
      PosMat.blockDiag (x₁.conjTranspose * b₁.2.1 * x₁ - a₁.2.1)
        (x₂.conjTranspose * b₂.2.1 * x₂ - a₂.2.1) := by
    have hbd : PosMat.blockDiag b₁.2.1 b₂.2.1 = rectBlockDiag b₁.2.1 b₂.2.1 := rfl
    rw [hbd, rectBlockDiag_conjTranspose, rectBlockDiag_mul, rectBlockDiag_mul]
    ext i j
    change rectBlockDiag (x₁.conjTranspose * b₁.2.1 * x₁) (x₂.conjTranspose * b₂.2.1 * x₂) i j -
      PosMat.blockDiag a₁.2.1 a₂.2.1 i j =
      PosMat.blockDiag (x₁.conjTranspose * b₁.2.1 * x₁ - a₁.2.1)
        (x₂.conjTranspose * b₂.2.1 * x₂ - a₂.2.1) i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
      simp only [rectBlockDiag_apply, PosMat.blockDiag_apply, Fin.addCases_left,
        Fin.addCases_right, sub_zero] <;>
      rfl
  rw [heq]
  exact lt_of_le_of_lt (norm_blockDiag_le _ _) (max_lt hx₁ hx₂)

lemma oplus_comm (a b : PosMat A) : CuntzSubequiv (a.oplus b) (b.oplus a) := by
  intro ε hε
  let e : Fin ((b.1 : ℕ) + (a.1 : ℕ)) ≃ Fin ((a.1 : ℕ) + (b.1 : ℕ)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin b.1) (Fin a.1)).trans finSumFinEquiv)
  refine ⟨permMat e, ?_⟩
  show ‖(permMat (A := A) e).conjTranspose * PosMat.blockDiag b.2.1 a.2.1 * permMat (A := A) e -
      PosMat.blockDiag a.2.1 b.2.1‖ < ε
  have heq : (permMat (A := A) e).conjTranspose * PosMat.blockDiag b.2.1 a.2.1 *
      permMat (A := A) e = PosMat.blockDiag a.2.1 b.2.1 := by
    rw [permMat_conjTranspose_mul_mul]
    ext i j
    change PosMat.blockDiag b.2.1 a.2.1 (e.symm i) (e.symm j) = PosMat.blockDiag a.2.1 b.2.1 i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
      simp [e, PosMat.blockDiag_apply]
  rw [heq, sub_self, norm_zero]
  exact hε

private def assocEquiv (p q r : ℕ+) :
    Fin ((p : ℕ) + ((q + r : ℕ+) : ℕ)) ≃ Fin (((p + q : ℕ+) : ℕ) + (r : ℕ)) :=
  finCongr (by change (p : ℕ) + ((q : ℕ) + (r : ℕ)) = ((p : ℕ) + (q : ℕ)) + (r : ℕ); omega)

private lemma blockDiag_apply_eq {p q : ℕ+}
    (a : CStarMatrix (Fin p) (Fin p) A) (b : CStarMatrix (Fin q) (Fin q) A)
    (i j : Fin ((p : ℕ) + (q : ℕ))) :
    PosMat.blockDiag a b i j =
      if hi : i.val < (p : ℕ) then
        if hj : j.val < (p : ℕ) then a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < (p : ℕ) then 0 else
          b ⟨i.val - (p : ℕ), by omega⟩ ⟨j.val - (p : ℕ), by omega⟩ := by
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · exact (by rw [PosMat.blockDiag_apply]; simp : PosMat.blockDiag a b _ _ = a i₁ j₁).trans
      (by simp [i₁.isLt, j₁.isLt])
  · exact (by rw [PosMat.blockDiag_apply]; simp : PosMat.blockDiag a b _ _ = 0).trans
      (by simp [i₁.isLt, show ¬ ((p : ℕ) + j₂.val < (p : ℕ)) by omega])
  · exact (by rw [PosMat.blockDiag_apply]; simp : PosMat.blockDiag a b _ _ = 0).trans
      (by simp [j₁.isLt, show ¬ ((p : ℕ) + i₂.val < (p : ℕ)) by omega])
  · exact (by rw [PosMat.blockDiag_apply]; simp : PosMat.blockDiag a b _ _ = b i₂ j₂).trans
      (by simp [show ¬ ((p : ℕ) + i₂.val < (p : ℕ)) by omega,
        show ¬ ((p : ℕ) + j₂.val < (p : ℕ)) by omega])

private lemma blockDiag_assoc_entry {p q r : ℕ+}
    (a : CStarMatrix (Fin p) (Fin p) A) (b : CStarMatrix (Fin q) (Fin q) A)
    (c : CStarMatrix (Fin r) (Fin r) A) (i j : Fin (((p + q : ℕ+) : ℕ) + (r : ℕ))) :
    PosMat.blockDiag (q := q + r) a (PosMat.blockDiag b c)
        ((assocEquiv p q r).symm i) ((assocEquiv p q r).symm j) =
      PosMat.blockDiag (p := p + q) (PosMat.blockDiag a b) c i j := by
  have hpq : ((p + q : ℕ+) : ℕ) = (p : ℕ) + (q : ℕ) := rfl
  have hqr : ((q + r : ℕ+) : ℕ) = (q : ℕ) + (r : ℕ) := rfl
  let ab : CStarMatrix (Fin (p + q : ℕ+)) (Fin (p + q : ℕ+)) A := PosMat.blockDiag a b
  let bc : CStarMatrix (Fin (q + r : ℕ+)) (Fin (q + r : ℕ+)) A := PosMat.blockDiag b c
  change PosMat.blockDiag a bc ((assocEquiv p q r).symm i) ((assocEquiv p q r).symm j) =
    PosMat.blockDiag ab c i j
  rw [blockDiag_apply_eq a bc, blockDiag_apply_eq ab c]
  have hi_val : ((assocEquiv p q r).symm i).val = i.val := rfl
  have hj_val : ((assocEquiv p q r).symm j).val = j.val := rfl
  simp only [hi_val, hj_val]
  by_cases hi : i.val < (p : ℕ) <;> by_cases hj : j.val < (p : ℕ)
  · have hi1 : i.val < ((p + q : ℕ+) : ℕ) := by omega
    have hj1 : j.val < ((p + q : ℕ+) : ℕ) := by omega
    simp only [hi, hj, hi1, hj1, dite_true]
    exact ((blockDiag_apply_eq a b ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).trans (by simp [hi, hj])).symm
  · have hi1 : i.val < ((p + q : ℕ+) : ℕ) := by omega
    by_cases hj1 : j.val < ((p + q : ℕ+) : ℕ) <;> simp only [hi, hj, hi1, hj1, dite_true, dite_false]
    exact ((blockDiag_apply_eq a b ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).trans (by simp [hi, hj])).symm
  · have hj1 : j.val < ((p + q : ℕ+) : ℕ) := by omega
    by_cases hi1 : i.val < ((p + q : ℕ+) : ℕ) <;> simp only [hi, hj, hi1, hj1, dite_true, dite_false]
    exact ((blockDiag_apply_eq a b ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).trans (by simp [hi, hj])).symm
  · by_cases hi1 : i.val < ((p + q : ℕ+) : ℕ) <;> by_cases hj1 : j.val < ((p + q : ℕ+) : ℕ) <;>
      simp only [hi, hj, hi1, hj1, dite_true, dite_false]
    · have hiq : i.val - (p : ℕ) < (q : ℕ) := by omega
      have hjq : j.val - (p : ℕ) < (q : ℕ) := by omega
      exact ((blockDiag_apply_eq b c ⟨i.val - (p : ℕ), by omega⟩ ⟨j.val - (p : ℕ), by omega⟩).trans
        (by simp [hiq, hjq]) : PosMat.blockDiag b c _ _ = b ⟨i.val - p, hiq⟩ ⟨j.val - p, hjq⟩).trans
        (((blockDiag_apply_eq a b ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).trans
          (by simp [hi, hj]) : PosMat.blockDiag a b _ _ = b ⟨i.val - p, hiq⟩ ⟨j.val - p, hjq⟩).symm)
    · exact (blockDiag_apply_eq b c ⟨i.val - (p : ℕ), by omega⟩ ⟨j.val - (p : ℕ), by omega⟩).trans
        (by simp [show i.val - (p : ℕ) < (q : ℕ) by omega, show ¬ (j.val - (p : ℕ) < (q : ℕ)) by omega])
    · exact (blockDiag_apply_eq b c ⟨i.val - (p : ℕ), by omega⟩ ⟨j.val - (p : ℕ), by omega⟩).trans
        (by simp [show ¬ (i.val - (p : ℕ) < (q : ℕ)) by omega, show j.val - (p : ℕ) < (q : ℕ) by omega])
    · refine (blockDiag_apply_eq b c ⟨i.val - (p : ℕ), by omega⟩ ⟨j.val - (p : ℕ), by omega⟩).trans ?_
      simp only [show ¬ (i.val - (p : ℕ) < (q : ℕ)) by omega,
        show ¬ (j.val - (p : ℕ) < (q : ℕ)) by omega, dite_false]
      congr 1 <;> (apply Fin.ext; dsimp; omega)

lemma oplus_assoc (a b c : PosMat A) :
    CuntzSubequiv ((a.oplus b).oplus c) (a.oplus (b.oplus c)) := by
  rcases a with ⟨p, ⟨a, ha⟩⟩
  rcases b with ⟨q, ⟨b, hb⟩⟩
  rcases c with ⟨r, ⟨c, hc⟩⟩
  intro ε hε
  let ab : CStarMatrix (Fin (p + q : ℕ+)) (Fin (p + q : ℕ+)) A := PosMat.blockDiag a b
  let bc : CStarMatrix (Fin (q + r : ℕ+)) (Fin (q + r : ℕ+)) A := PosMat.blockDiag b c
  let e := assocEquiv p q r
  refine ⟨permMat e, ?_⟩
  show ‖(permMat (A := A) e).conjTranspose * PosMat.blockDiag a bc * permMat (A := A) e -
      PosMat.blockDiag ab c‖ < ε
  have heq : (permMat (A := A) e).conjTranspose * PosMat.blockDiag a bc * permMat (A := A) e =
      PosMat.blockDiag ab c := by
    rw [permMat_conjTranspose_mul_mul]
    ext i j
    exact blockDiag_assoc_entry a b c i j
  rw [heq, sub_self, norm_zero]
  exact hε

lemma oplus_assoc_symm (a b c : PosMat A) :
    CuntzSubequiv (a.oplus (b.oplus c)) ((a.oplus b).oplus c) := by
  rcases a with ⟨p, ⟨a, ha⟩⟩
  rcases b with ⟨q, ⟨b, hb⟩⟩
  rcases c with ⟨r, ⟨c, hc⟩⟩
  intro ε hε
  let ab : CStarMatrix (Fin (p + q : ℕ+)) (Fin (p + q : ℕ+)) A := PosMat.blockDiag a b
  let bc : CStarMatrix (Fin (q + r : ℕ+)) (Fin (q + r : ℕ+)) A := PosMat.blockDiag b c
  let e := (assocEquiv p q r).symm
  refine ⟨permMat e, ?_⟩
  show ‖(permMat (A := A) e).conjTranspose * PosMat.blockDiag ab c * permMat (A := A) e -
      PosMat.blockDiag a bc‖ < ε
  have heq : (permMat (A := A) e).conjTranspose * PosMat.blockDiag ab c * permMat (A := A) e =
      PosMat.blockDiag a bc := by
    rw [permMat_conjTranspose_mul_mul]
    ext i j
    have h := blockDiag_assoc_entry a b c (assocEquiv p q r i) (assocEquiv p q r j)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact h.symm
  rw [heq, sub_self, norm_zero]
  exact hε

omit [PartialOrder A] [StarOrderedRing A] in
private lemma sum_star_ite_one_mul {n : ℕ} (i : Fin n) (f : Fin n → A) :
    (∑ l : Fin n, star (if l = i then (1 : A) else 0) * f l) = f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [PartialOrder A] [StarOrderedRing A] in
private lemma sum_mul_ite_one {n : ℕ} (j : Fin n) (f : Fin n → A) :
    (∑ k : Fin n, f k * if k = j then (1 : A) else 0) = f j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma oplus_zero_right (a : PosMat A) : CuntzSubequiv (a.oplus (PosMat.zero A)) a := by
  intro ε hε
  let x : CStarMatrix (Fin a.1) (Fin ((a.1 : ℕ) + ((1 : ℕ+) : ℕ))) A := padRightMat a.1
  refine ⟨x, ?_⟩
  show ‖x.conjTranspose * a.2.1 * x - PosMat.blockDiag (q := 1) a.2.1 0‖ < ε
  have heq : x.conjTranspose * a.2.1 * x = PosMat.blockDiag (q := 1) a.2.1 0 := by
    ext i j
    change ∑ k : Fin a.1, (∑ l : Fin a.1, star (padRightMat (A := A) a.1 l i) * a.2.1 l k) *
      padRightMat (A := A) a.1 k j = PosMat.blockDiag (q := 1) a.2.1 0 i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp only [padRightMat_apply, Fin.addCases_left, PosMat.blockDiag_apply,
        sum_star_ite_one_mul, sum_mul_ite_one]
    · simp only [padRightMat_apply, Fin.addCases_left, Fin.addCases_right, PosMat.blockDiag_apply,
        mul_zero, Finset.sum_const_zero]
    · simp only [padRightMat_apply, Fin.addCases_left, Fin.addCases_right, PosMat.blockDiag_apply,
        star_zero, zero_mul, Finset.sum_const_zero]
    · simp only [padRightMat_apply, Fin.addCases_right, PosMat.blockDiag_apply,
        star_zero, zero_mul, mul_zero, Finset.sum_const_zero]; rfl
  rw [heq, sub_self, norm_zero]
  exact hε

lemma le_oplus_zero_right (a : PosMat A) : CuntzSubequiv a (a.oplus (PosMat.zero A)) := by
  intro ε hε
  let x : CStarMatrix (Fin ((a.1 : ℕ) + ((1 : ℕ+) : ℕ))) (Fin a.1) A := (padRightMat a.1).conjTranspose
  refine ⟨x, ?_⟩
  show ‖x.conjTranspose * PosMat.blockDiag (q := 1) a.2.1 0 * x - a.2.1‖ < ε
  have heq : x.conjTranspose * PosMat.blockDiag (q := 1) a.2.1 0 * x = a.2.1 := by
    ext i j
    change ∑ k : Fin ((a.1 : ℕ) + ((1 : ℕ+) : ℕ)),
      (∑ l : Fin ((a.1 : ℕ) + ((1 : ℕ+) : ℕ)),
        star (star (padRightMat (A := A) a.1 i l)) *
          PosMat.blockDiag (q := 1) a.2.1 0 l k) *
        star (padRightMat (A := A) a.1 j k) = a.2.1 i j
    rw [Fin.sum_univ_add]
    simp only [Fin.sum_univ_add, padRightMat_apply, Fin.addCases_left, Fin.addCases_right,
      PosMat.blockDiag_apply, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
      star_star]
    have h1 : ∀ k : Fin a.1,
        (∑ l : Fin a.1, (if i = l then (1 : A) else 0) * a.2.1 l k) = a.2.1 i k := fun k => by
      rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
    simp_rw [h1]
    rw [Finset.sum_eq_single j] <;> simp +contextual [Ne.symm]
  rw [heq, sub_self, norm_zero]
  exact hε

lemma add_le_oplus {p : ℕ+} {a b : CStarMatrix (Fin p) (Fin p) A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    CuntzSubequiv ⟨p, ⟨a + b, add_nonneg ha hb⟩⟩
      (PosMat.oplus ⟨p, ⟨a, ha⟩⟩ ⟨p, ⟨b, hb⟩⟩) := by
  intro ε hε
  let x : CStarMatrix (Fin ((p : ℕ) + (p : ℕ))) (Fin p) A := dupIdMat p
  refine ⟨x, ?_⟩
  change ‖x.conjTranspose * PosMat.blockDiag a b * x - (a + b)‖ < ε
  have heq : x.conjTranspose * PosMat.blockDiag a b * x = a + b := by
    ext i j
    change ∑ k : Fin ((p : ℕ) + (p : ℕ)),
      (∑ l : Fin ((p : ℕ) + (p : ℕ)),
        star (dupIdMat (A := A) p l i) * PosMat.blockDiag a b l k) *
        dupIdMat (A := A) p k j = a i j + b i j
    rw [Fin.sum_univ_add]
    simp only [Fin.sum_univ_add, dupIdMat_apply, Fin.addCases_left, Fin.addCases_right,
      PosMat.blockDiag_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      sum_star_ite_one_mul, sum_mul_ite_one]
  rw [heq, sub_self, norm_zero]
  exact hε

lemma smul_le {c : ℝ} (hc : 0 ≤ c) (a : PosMat A) : CuntzSubequiv (a.smul c hc) a := by
  intro ε hε
  let x : CStarMatrix (Fin a.1) (Fin a.1) A := (Real.sqrt c : ℂ) • 1
  refine ⟨x, ?_⟩
  change ‖x.conjTranspose * a.2.1 * x - (c : ℂ) • a.2.1‖ < ε
  have hx : x.conjTranspose * a.2.1 * x = (c : ℂ) • a.2.1 := by
    rw [← CStarMatrix.star_eq_conjTranspose]
    simp only [x, star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hc]
  rw [hx, sub_self, norm_zero]
  exact hε

lemma le_smul {c : ℝ} (hc : 0 < c) (a : PosMat A) : CuntzSubequiv a (a.smul c hc.le) := by
  intro ε hε
  let r : ℝ := (Real.sqrt c)⁻¹
  let x : CStarMatrix (Fin a.1) (Fin a.1) A := (r : ℂ) • 1
  refine ⟨x, ?_⟩
  change ‖x.conjTranspose * ((c : ℂ) • a.2.1) * x - a.2.1‖ < ε
  have hx : x.conjTranspose * ((c : ℂ) • a.2.1) * x = a.2.1 := by
    rw [← CStarMatrix.star_eq_conjTranspose]
    simp only [x, star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
    have hcoeff : (r : ℂ) * ((c : ℂ) * (r : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hne : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
      have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      have hreal : r * (c * r) = 1 := by
        simp only [r]
        field_simp [hne]
        exact hsq.symm
      rw [hreal, Complex.ofReal_one]
    rw [hcoeff, one_smul]
  rw [hx, sub_self, norm_zero]
  exact hε

lemma star_mul_self_comm {p q : ℕ+} (z : CStarMatrix (Fin p) (Fin q) A) :
    CuntzSubequiv ⟨q, ⟨z.conjTranspose * z, conjTranspose_mul_self_nonneg z⟩⟩
      ⟨p, ⟨z * z.conjTranspose, mul_conjTranspose_self_nonneg z⟩⟩ := by
  intro ε hε
  let a : CStarMatrix (Fin q) (Fin q) A := z.conjTranspose * z
  have ha : 0 ≤ a := conjTranspose_mul_self_nonneg z
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let f : ℝ → ℝ := fun t => 1 / Real.sqrt (max t 0 + δ)
  have hf_cont : Continuous f := continuous_inv_sqrt_max_add hδ
  let h : CStarMatrix (Fin q) (Fin q) A := posCfc f a
  have hh_star : h.conjTranspose = h := by
    rw [← CStarMatrix.star_eq_conjTranspose]; exact posCfc_star f a
  refine ⟨z * h, ?_⟩
  change ‖(z * h).conjTranspose * (z * z.conjTranspose) * (z * h) - a‖ < ε
  have hprod : (z * h).conjTranspose * (z * z.conjTranspose) * (z * h) = h * a * a * h := by
    rw [cstarMatrix_conjTranspose_mul, hh_star]; simp only [a, cstarMatrix_mul_assoc]
  have hid : posCfc (fun t => t) a = a := posCfc_id ha
  have hdiff : h * a * a * h - a = posCfc (fun t => f t * t * t * f t - t) a := by
    have hm1 : h * a = posCfc (fun t => f t * t) a := by
      rw [posCfc_mul (f := f) (g := fun t => t) hf_cont continuous_id ha, hid]
    have hm2 : posCfc (fun t => f t * t) a * a = posCfc (fun t => f t * t * t) a := by
      rw [posCfc_mul (f := fun t => f t * t) (g := fun t => t)
        (hf_cont.mul continuous_id) continuous_id ha, hid]
    have hm3 : posCfc (fun t => f t * t * t) a * h = posCfc (fun t => f t * t * t * f t) a := by
      rw [posCfc_mul (f := fun t => f t * t * t) (g := f)
        ((hf_cont.mul continuous_id).mul continuous_id) hf_cont ha]
    rw [hm1, hm2, hm3, posCfc_sub (f := fun t => f t * t * t * f t) (g := fun t => t)
      (((hf_cont.mul continuous_id).mul continuous_id).mul hf_cont) continuous_id ha, hid]
  rw [hprod, hdiff]
  refine lt_of_le_of_lt (norm_posCfc_le ha hδ.le fun t ht => ?_) (half_lt_self hε)
  have ht0 : 0 ≤ t := ht.1
  have hpos : 0 < t + δ := by linarith
  have hne : Real.sqrt (t + δ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hval : f t * t * t * f t - t = -(t * δ / (t + δ)) := by
    simp only [f, max_eq_left ht0]; field_simp [hne]; rw [Real.sq_sqrt hpos.le]; ring
  rw [hval, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hpos]; nlinarith

lemma map_starAlgHom (π : A →⋆ₐ[ℂ] B) {a b : PosMat A} (hab : CuntzSubequiv a b) :
    CuntzSubequiv (a.map π) (b.map π) := by
  intro ε hε
  obtain ⟨x, hx⟩ := hab ε hε
  refine ⟨x.map π, ?_⟩
  change ‖(x.map π).conjTranspose * (b.2.1.map π) * (x.map π) - (a.2.1.map π)‖ < ε
  have heq : (x.map π).conjTranspose * (b.2.1.map π) * (x.map π) - (a.2.1.map π) =
      mapMatStarAlgHom π (x.conjTranspose * b.2.1 * x - a.2.1) := by
    ext i j
    change (∑ k : Fin b.1, (∑ l : Fin b.1, star (π (x l i)) * π (b.2.1 l k)) * π (x k j)) -
      π (a.2.1 i j) =
      π ((∑ k : Fin b.1, (∑ l : Fin b.1, star (x l i) * b.2.1 l k) * x k j) - a.2.1 i j)
    simp [map_sub, map_sum, map_mul, map_star]
  rw [heq]
  exact lt_of_le_of_lt (starAlgHom_norm_le (mapMatStarAlgHom π) _) hx

lemma cutDown_le (a : PosMat A) {ε : ℝ} (hε : 0 ≤ ε) :
    CuntzSubequiv (a.cutDown ε) a := by
  refine of_le (a.cutDown ε).2.2 a.2.2 ?_
  change posCfc (fun t : ℝ => max (t - ε) 0) a.2.1 ≤ a.2.1
  have hle : posCfc (fun t : ℝ => max (t - ε) 0) a.2.1 ≤ posCfc id a.2.1 :=
    posCfc_le_of_le_nonneg ((continuous_id.sub continuous_const).max continuous_const)
      continuous_id a.2.2 fun t ht => max_le (by dsimp; linarith) ht
  simpa [posCfc_id a.2.2] using hle

lemma cutDown_antitone (a : PosMat A) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    CuntzSubequiv (a.cutDown ε₂) (a.cutDown ε₁) := by
  refine of_le (a.cutDown ε₂).2.2 (a.cutDown ε₁).2.2 ?_
  change posCfc (fun t : ℝ => max (t - ε₂) 0) a.2.1 ≤ posCfc (fun t : ℝ => max (t - ε₁) 0) a.2.1
  exact posCfc_le_of_le_nonneg
    ((continuous_id.sub continuous_const).max continuous_const)
    ((continuous_id.sub continuous_const).max continuous_const)
    a.2.2 fun t _ => max_le_max_right 0 (by dsimp; linarith)

lemma nsmul_mono {n : ℕ} {a b : PosMat A} (hab : CuntzSubequiv a b) :
    CuntzSubequiv (a.nsmul n) (b.nsmul n) := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact oplus_mono hab ih

end CuntzSubequiv

/-! ### 5. `DimFunc` Helpers -/

namespace DimFunc

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

lemma nonneg (d : DimFunc A) (a : PosMat A) : 0 ≤ d a := d.nonneg' a
lemma map_zero (d : DimFunc A) : d (PosMat.zero A) = 0 := d.map_zero'
lemma map_one (d : DimFunc A) : d (PosMat.one A) = 1 := d.map_one'
lemma map_oplus (d : DimFunc A) (a b : PosMat A) : d (a.oplus b) = d a + d b := d.map_oplus' a b
lemma mono (d : DimFunc A) {a b : PosMat A} (h : CuntzSubequiv a b) : d a ≤ d b := d.mono' h

lemma congr (d : DimFunc A) {a b : PosMat A} (hab : CuntzSubequiv a b)
    (hba : CuntzSubequiv b a) : d a = d b := le_antisymm (d.mono hab) (d.mono hba)

lemma map_nsmul (d : DimFunc A) (n : ℕ) (a : PosMat A) : d (a.nsmul n) = n * d a := by
  induction n with
  | zero => simp [d.map_zero]
  | succ n ih => rw [PosMat.nsmul_succ, d.map_oplus, ih, Nat.cast_succ]; ring

lemma reg_bddAbove (d : DimFunc A) (a : PosMat A) :
    BddAbove { t : ℝ | ∃ ε : ℝ, 0 < ε ∧ t = d (PosMat.cutDown a ε) } :=
  ⟨d a, by rintro t ⟨ε, hε, rfl⟩; exact d.mono (CuntzSubequiv.cutDown_le a hε.le)⟩

lemma reg_nonempty (d : DimFunc A) (a : PosMat A) :
    { t : ℝ | ∃ ε : ℝ, 0 < ε ∧ t = d (PosMat.cutDown a ε) }.Nonempty :=
  ⟨d (PosMat.cutDown a 1), 1, zero_lt_one, rfl⟩

lemma reg_nonneg (d : DimFunc A) (a : PosMat A) : 0 ≤ d.reg a :=
  le_trans (d.nonneg _) (le_csSup (d.reg_bddAbove a) ⟨1, zero_lt_one, rfl⟩)

lemma reg_le (d : DimFunc A) (a : PosMat A) : d.reg a ≤ d a :=
  csSup_le (d.reg_nonempty a) (by rintro t ⟨ε, hε, rfl⟩; exact d.mono (CuntzSubequiv.cutDown_le a hε.le))

def pullback (π : A →⋆ₐ[ℂ] B) (d : DimFunc B) : DimFunc A where
  toFun a := d (a.map π)
  nonneg' a := d.nonneg _
  map_zero' := by rw [PosMat.map_zero, d.map_zero]
  map_one' := by rw [PosMat.map_one, d.map_one]
  map_oplus' a b := by rw [PosMat.map_oplus, d.map_oplus]
  mono' h := d.mono (h.map_starAlgHom π)

@[simp] lemma pullback_apply (π : A →⋆ₐ[ℂ] B) (d : DimFunc B) (a : PosMat A) :
    (d.pullback π) a = d (a.map π) := rfl

end DimFunc

/-! ### 6. Algebraic Direct Sum Membership for Cut-Downs of `aElemPos` -/

noncomputable def evalSummandPoint (r : ℕ+ → ℕ+) (k : ℕ+) (V : Gr (k : ℕ) (blockDim r k)) :
    AlgebraA r →⋆ₐ[ℂ] CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ where
  toFun x := x.fst • 1 + ((x.snd.1 : lp (B r) ∞) k) V
  map_one' := by
    change (1 : ℂ) • (1 : CStarMatrix _ _ ℂ) + 0 = 1; simp
  map_mul' x y := by
    let xv := ((x.snd.1 : lp (B r) ∞) k) V
    let yv := ((y.snd.1 : lp (B r) ∞) k) V
    change (x.fst * y.fst) • (1 : CStarMatrix _ _ ℂ) + (x.fst • yv + y.fst • xv + xv * yv) =
      (x.fst • (1 : CStarMatrix _ _ ℂ) + xv) * (y.fst • (1 : CStarMatrix _ _ ℂ) + yv)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, one_mul, mul_one,
      smul_smul, mul_comm y.fst x.fst]; abel
  map_zero' := by change (0 : ℂ) • (1 : CStarMatrix _ _ ℂ) + 0 = 0; simp
  map_add' x y := by
    let xv := ((x.snd.1 : lp (B r) ∞) k) V
    let yv := ((y.snd.1 : lp (B r) ∞) k) V
    change (x.fst + y.fst) • (1 : CStarMatrix _ _ ℂ) + (xv + yv) =
      (x.fst • (1 : CStarMatrix _ _ ℂ) + xv) + (y.fst • (1 : CStarMatrix _ _ ℂ) + yv)
    rw [add_smul]; abel
  commutes' c := by
    change c • (1 : CStarMatrix _ _ ℂ) + 0 = algebraMap ℂ (CStarMatrix _ _ ℂ) c
    rw [add_zero, Algebra.algebraMap_eq_smul_one]
  map_star' x := by
    let xv := ((x.snd.1 : lp (B r) ∞) k) V
    change star x.fst • (1 : CStarMatrix _ _ ℂ) + star xv =
      star (x.fst • (1 : CStarMatrix _ _ ℂ) + xv)
    rw [star_add, star_smul, star_one]

lemma inAlgDirectSum_cutDown_aElemPos (r : ℕ+ → ℕ+) (N : ℕ+) {ε : ℝ} (hε : 0 < ε) :
    InAlgDirectSum ((aElemPos r N).cutDown ε) := by
  let f : ℝ → ℝ := fun t => max (t - ε) 0
  have hf_cont : Continuous f := (continuous_id.sub continuous_const).max continuous_const
  let M : ℕ+ := ⟨Nat.floor (1 / ε) + 1, Nat.succ_pos _⟩
  refine ⟨M, fun i j => ?_⟩
  let e := CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r)
  have hcut : ((aElemPos r N).cutDown ε).2.1 i j = posCfc f (aElem r N) :=
    congrArg (fun M => M i j) (posCfc_map_starAlgHom e.toStarAlgHom hf_cont (aElem_nonneg r N)).symm
  rw [hcut]
  have hfst : (posCfc f (aElem r N)).fst = 0 := by
    change charInfty r (posCfc f (aElem r N)) = 0
    rw [posCfc_map_starAlgHom (charInfty r) hf_cont (aElem_nonneg r N)]
    change posCfc f (0 : ℂ) = 0
    refine norm_le_zero_iff.mp (norm_posCfc_le le_rfl le_rfl fun t ht => ?_)
    have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
    simp [f, ht0, max_eq_right (by linarith : (0 : ℝ) - ε ≤ 0)]
  refine ⟨hfst, fun k hk => ?_⟩
  ext V i' j'
  have hzeroV : (((posCfc f (aElem r N)).snd.1 : lp (B r) ∞) k) V = 0 := by
    have heval : (((posCfc f (aElem r N)).snd.1 : lp (B r) ∞) k) V =
        evalSummandPoint r k V (posCfc f (aElem r N)) := by
      change (((posCfc f (aElem r N)).snd.1 : lp (B r) ∞) k) V =
        (posCfc f (aElem r N)).fst • 1 + (((posCfc f (aElem r N)).snd.1 : lp (B r) ∞) k) V
      rw [hfst, zero_smul, zero_add]
    rw [heval, posCfc_map_starAlgHom (evalSummandPoint r k V) hf_cont (aElem_nonneg r N)]
    have ha_nonneg : 0 ≤ evalSummandPoint r k V (aElem r N) := by
      rw [← posCfc_sqrt_mul_self (aElem_nonneg r N), map_mul, map_star]
      exact star_mul_self_nonneg _
    have hnorm_le : ‖evalSummandPoint r k V (aElem r N)‖ ≤ ε := by
      have hk_gt : (1 : ℝ) / ε < (k : ℕ) :=
        lt_trans (by exact_mod_cast Nat.lt_floor_add_one (1 / ε)) (by exact_mod_cast hk : ((M : ℕ) : ℝ) < (k : ℕ))
      have hinv : (1 : ℝ) / (k : ℕ) ≤ ε := by
        rw [div_le_iff₀ (by exact_mod_cast k.pos : (0 : ℝ) < (k : ℕ))]
        rw [div_lt_iff₀ hε] at hk_gt; linarith
      have hev : evalSummandPoint r k V (aElem r N) = ((aElemI r N).1 k) V := by
        change (0 : ℂ) • 1 + ((aElemI r N).1 k) V = ((aElemI r N).1 k) V; simp
      rw [hev]
      change ‖(if N ≤ k then ((1 : ℂ) / (k : ℂ)) • tautProj r k else 0) V‖ ≤ ε
      split_ifs with hNk
      · change ‖((1 : ℂ) / (k : ℂ)) • V.1‖ ≤ ε
        rw [norm_smul, norm_div, norm_one, Complex.norm_natCast]
        have hV : ‖V.1‖ ≤ 1 := norm_le_one_of_isStarProjection V.2.1
        calc (1 : ℝ) / (k : ℕ) * ‖V.1‖ ≤ (1 : ℝ) / (k : ℕ) * 1 := by gcongr
          _ = (1 : ℝ) / (k : ℕ) := mul_one _
          _ ≤ ε := hinv
      · simpa using hε.le
    refine norm_le_zero_iff.mp (norm_posCfc_le ha_nonneg le_rfl fun t ht => ?_)
    simp [f, max_eq_right (sub_nonpos.mpr (le_trans ht.2 hnorm_le))]
  exact congrArg (fun M => M i' j') hzeroV

end BlackadarHandelman
