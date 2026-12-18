import ChallengeDefs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra Matrix

namespace BlackadarHandelman
namespace GrassmannianCW

/-! ### 1. Finite CW Complex Structure on `PUnit` -/

/-- Auxiliary cell indexing type for `PUnit`: a single 0-cell and no higher cells. -/
def punitCell : ℕ → Type
  | 0 => PUnit.{1}
  | _ + 1 => PEmpty.{1}

/-- Characteristic map for `PUnit`. -/
noncomputable def punitMap : (d : ℕ) → punitCell d → PartialEquiv (Fin d → ℝ) PUnit.{1}
  | 0, _ =>
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => 0
      source := Metric.ball 0 1
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun _ _ => by simp
      left_inv' := fun x _ => Subsingleton.elim _ _
      right_inv' := fun x _ => Subsingleton.elim _ _ }
  | _ + 1, i => i.elim

/-- `PUnit` is a CW complex via a single 0-cell. -/
@[instance_reducible]
noncomputable def cwComplexPUnit : Topology.CWComplex (Set.univ : Set PUnit.{1}) :=
  Topology.CWComplex.mkFinite Set.univ punitCell punitMap
    (by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun d hd => ?_⟩
      cases d with
      | zero => omega
      | succ n => exact ⟨fun i => i.elim⟩)
    (fun d => by
      cases d with
      | zero => exact inferInstanceAs (Finite PUnit.{1})
      | succ n => exact inferInstanceAs (Finite PEmpty.{1}))
    (fun d i => by
      cases d with
      | zero => rfl
      | succ n => exact i.elim)
    (fun d i => by
      cases d with
      | zero => exact continuousOn_const
      | succ n => exact i.elim)
    (fun d i => by
      cases d with
      | zero => exact continuousOn_const
      | succ n => exact i.elim)
    (by
      rintro ⟨d₁, i₁⟩ _ ⟨d₂, i₂⟩ _ hne
      cases d₁ with
      | succ n => exact i₁.elim
      | zero =>
        cases d₂ with
        | succ n => exact i₂.elim
        | zero =>
          cases i₁; cases i₂
          exact absurd rfl hne)
    (fun d i => by
      cases d with
      | zero =>
        intro x hx
        rw [Metric.mem_sphere, dist_zero_right] at hx
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0, norm_zero] at hx
        norm_num at hx
      | succ n => exact i.elim)
    (by
      refine Set.eq_univ_of_forall fun x =>
        Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨PUnit.unit, ⟨0, by simp, Subsingleton.elim _ _⟩⟩⟩)

/-- `PUnit` is a finite CW complex. -/
lemma finiteCWComplexPUnit :
    @Topology.RelCWComplex.Finite PUnit.{1} _ Set.univ ∅ cwComplexPUnit.instRelCWComplex :=
  Topology.CWComplex.finite_mkFinite Set.univ punitCell punitMap _ _ _ _ _ _ _ _

/-! ### 2. Basic Matrix Helpers for `Gr k n` -/

/-- Underlying `Matrix (Fin n) (Fin n) ℂ` of a point in `Gr k n`. -/
def matOf {k n : ℕ} (P : Gr k n) : Matrix (Fin n) (Fin n) ℂ :=
  CStarMatrix.ofMatrix.symm P.1

lemma matOf_mul_self {k n : ℕ} (P : Gr k n) : matOf P * matOf P = matOf P := by
  have h := P.2.1.isIdempotentElem.eq
  exact congrArg CStarMatrix.ofMatrix.symm h

lemma matOf_conjTranspose {k n : ℕ} (P : Gr k n) : (matOf P)ᴴ = matOf P := by
  have h := P.2.1.isSelfAdjoint.star_eq
  exact congrArg CStarMatrix.ofMatrix.symm h

lemma matOf_trace {k n : ℕ} (P : Gr k n) : Matrix.trace (matOf P) = (k : ℂ) :=
  P.2.2

lemma continuous_matOf {k n : ℕ} : Continuous (matOf (k := k) (n := n)) :=
  CStarMatrix.ofMatrixL.symm.continuous.comp continuous_subtype_val

/-- Construct an element of `Gr k n` from a Hermitian idempotent matrix of trace `k`. -/
def grOfMat {k n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hidem : M * M = M) (hherm : Mᴴ = M) (htr : Matrix.trace M = (k : ℂ)) : Gr k n :=
  ⟨CStarMatrix.ofMatrix M,
    ⟨⟨by
        change CStarMatrix.ofMatrix M * CStarMatrix.ofMatrix M = CStarMatrix.ofMatrix M
        exact congrArg CStarMatrix.ofMatrix hidem,
      by
        change star (CStarMatrix.ofMatrix M) = CStarMatrix.ofMatrix M
        exact congrArg CStarMatrix.ofMatrix hherm⟩,
      by simpa using htr⟩⟩

@[simp] lemma matOf_grOfMat {k n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hidem : M * M = M) (hherm : Mᴴ = M) (htr : Matrix.trace M = (k : ℂ)) :
    matOf (grOfMat M hidem hherm htr) = M := by
  simp [matOf, grOfMat]

lemma gr_ext {k n : ℕ} {P Q : Gr k n} (h : matOf P = matOf Q) : P = Q := by
  apply Subtype.ext
  exact CStarMatrix.ofMatrix.symm.injective h

/-- If `n < k`, the Grassmannian `Gr k n` is empty. -/
lemma isEmpty_gr_of_gt {k n : ℕ} (h : n < k) : IsEmpty (Gr k n) := by
  refine ⟨fun P => ?_⟩
  let M : Matrix (Fin n) (Fin n) ℂ := matOf P
  let Q : Matrix (Fin n) (Fin n) ℂ := 1 - M
  have hM : M * M = M := matOf_mul_self P
  have hMh : Mᴴ = M := matOf_conjTranspose P
  have hQ : Qᴴ * Q = Q := by
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hMh, sub_mul, mul_sub,
      one_mul, mul_one, hM]
    abel
  have hdiag : ∀ i : Fin n, (M i i).re ≤ 1 := by
    intro i
    have hi : (Q i i).re = ((Qᴴ * Q) i i).re := by rw [hQ]
    have hnonneg : 0 ≤ ((Qᴴ * Q) i i).re := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      change 0 ≤ (star (Q j i) * Q j i).re
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
    have hsub : (Q i i).re = 1 - (M i i).re := by
      simp [Q, Matrix.sub_apply]
    linarith
  have htr : (Matrix.trace M).re ≤ n := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    calc ∑ i : Fin n, (M i i).re ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
      _ = n := by simp
  have htrk : (Matrix.trace M).re = (k : ℝ) := by
    rw [matOf_trace P]; simp
  have : (k : ℝ) ≤ (n : ℝ) := by linarith
  have : k ≤ n := by exact_mod_cast this
  omega

/-! ### 3. Inner Product, Norms, and Radial Cube-to-Ball Homeomorphism -/

/-- Standard Hermitian inner product on `Fin m → ℂ`, conjugate-linear in the first slot. -/
def vecInner {m : ℕ} (u v : Fin m → ℂ) : ℂ :=
  ∑ c : Fin m, star (u c) * v c

/-- Squared Euclidean norm on `Fin m → ℂ`. -/
noncomputable def l2Sq {m : ℕ} (w : Fin m → ℂ) : ℝ :=
  ∑ c : Fin m, ‖w c‖ ^ 2

/-- Euclidean `ℓ²`-norm on `Fin m → ℂ`. -/
noncomputable def l2Norm {m : ℕ} (w : Fin m → ℂ) : ℝ :=
  Real.sqrt (l2Sq w)

/-- Real `ℓ^∞`-norm on `Fin m → ℂ` (max of `|Re|` and `|Im|` over all coordinates). -/
noncomputable def infNorm {m : ℕ} (z : Fin m → ℂ) : ℝ :=
  ‖fun c : Fin m => ((z c).re, (z c).im)‖

lemma l2Sq_nonneg {m : ℕ} (w : Fin m → ℂ) : 0 ≤ l2Sq w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Norm_nonneg {m : ℕ} (w : Fin m → ℂ) : 0 ≤ l2Norm w :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {m : ℕ} (w : Fin m → ℂ) : (l2Norm w) ^ 2 = l2Sq w :=
  Real.sq_sqrt (l2Sq_nonneg w)

lemma vecInner_self {m : ℕ} (w : Fin m → ℂ) : vecInner w w = (l2Sq w : ℂ) := by
  simp only [vecInner, l2Sq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

lemma l2Sq_eq_zero_iff {m : ℕ} (w : Fin m → ℂ) : l2Sq w = 0 ↔ w = 0 := by
  constructor
  · intro h
    funext c
    have hc : ‖w c‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (‖w i‖)).mp h c (Finset.mem_univ c)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hc)
  · rintro rfl
    simp [l2Sq]

lemma l2Norm_eq_zero_iff {m : ℕ} (w : Fin m → ℂ) : l2Norm w = 0 ↔ w = 0 := by
  rw [l2Norm, Real.sqrt_eq_zero (l2Sq_nonneg w), l2Sq_eq_zero_iff]

lemma infNorm_nonneg {m : ℕ} (z : Fin m → ℂ) : 0 ≤ infNorm z :=
  norm_nonneg _

lemma infNorm_eq_zero_iff {m : ℕ} (z : Fin m → ℂ) : infNorm z = 0 ↔ z = 0 := by
  rw [infNorm, norm_eq_zero]
  constructor
  · intro h
    funext c
    have hc := congrFun h c
    simp only [Pi.zero_apply, Prod.mk_eq_zero] at hc
    exact Complex.ext hc.1 hc.2
  · rintro rfl
    funext c
    simp

lemma l2Norm_smul_real {m : ℕ} (t : ℝ) (w : Fin m → ℂ) :
    l2Norm (t • w) = |t| * l2Norm w := by
  unfold l2Norm l2Sq
  have h : ∑ c : Fin m, ‖(t • w) c‖ ^ 2 = t ^ 2 * ∑ c : Fin m, ‖w c‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

lemma infNorm_smul_real {m : ℕ} (t : ℝ) (z : Fin m → ℂ) :
    infNorm (t • z) = |t| * infNorm z := by
  unfold infNorm
  have h : (fun c : Fin m => (((t • z) c).re, ((t • z) c).im)) =
      t • (fun c : Fin m => ((z c).re, (z c).im)) := by
    funext c
    simp [Complex.real_smul]
  rw [h, norm_smul, Real.norm_eq_abs]

lemma norm_apply_le_l2Norm {m : ℕ} (w : Fin m → ℂ) (c : Fin m) : ‖w c‖ ≤ l2Norm w := by
  rw [l2Norm, Real.le_sqrt (norm_nonneg _) (l2Sq_nonneg w)]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (‖w i‖)) (Finset.mem_univ c)

lemma norm_le_l2Norm {m : ℕ} (w : Fin m → ℂ) : ‖w‖ ≤ l2Norm w := by
  rw [pi_norm_le_iff_of_nonneg (l2Norm_nonneg w)]
  exact norm_apply_le_l2Norm w

lemma norm_apply_le_sqrt_two_mul_infNorm {m : ℕ} (z : Fin m → ℂ) (c : Fin m) :
    ‖z c‖ ≤ Real.sqrt 2 * infNorm z := by
  let f : Fin m → ℝ × ℝ := fun i => ((z i).re, (z i).im)
  have hre : |(z c).re| ≤ infNorm z := by
    calc |(z c).re| = ‖(z c).re‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f c‖ := le_max_left _ _
      _ ≤ ‖f‖ := norm_le_pi_norm f c
  have him : |(z c).im| ≤ infNorm z := by
    calc |(z c).im| = ‖(z c).im‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f c‖ := le_max_right _ _
      _ ≤ ‖f‖ := norm_le_pi_norm f c
  have hsq : ‖z c‖ ^ 2 ≤ (Real.sqrt 2 * infNorm z) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    have h1 : (z c).re * (z c).re ≤ infNorm z ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 : (z c).im * (z c).im ≤ infNorm z ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    linarith
  have hpos : 0 ≤ Real.sqrt 2 * infNorm z := mul_nonneg (Real.sqrt_nonneg 2) (infNorm_nonneg z)
  nlinarith [norm_nonneg (z c)]

lemma norm_le_sqrt_two_mul_infNorm {m : ℕ} (z : Fin m → ℂ) :
    ‖z‖ ≤ Real.sqrt 2 * infNorm z := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (infNorm_nonneg z))]
  exact norm_apply_le_sqrt_two_mul_infNorm z

lemma continuous_l2Sq {m : ℕ} : Continuous (l2Sq (m := m)) :=
  continuous_finsetSum _ fun c _ => ((continuous_apply c).norm).pow 2

lemma continuous_l2Norm {m : ℕ} : Continuous (l2Norm (m := m)) :=
  Real.continuous_sqrt.comp continuous_l2Sq

lemma continuous_infNorm {m : ℕ} : Continuous (infNorm (m := m)) := by
  unfold infNorm
  exact continuous_norm.comp (continuous_pi fun c =>
    (Complex.continuous_re.comp (continuous_apply c)).prodMk
      (Complex.continuous_im.comp (continuous_apply c)))

/-- Radial homeomorphism from the `ℓ^∞`-cube to the `ℓ²`-ball on `Fin m → ℂ`. -/
noncomputable def cubeToBall {m : ℕ} (z : Fin m → ℂ) : Fin m → ℂ :=
  if z = 0 then 0 else (infNorm z / l2Norm z) • z

/-- Inverse radial homeomorphism from the `ℓ²`-ball to the `ℓ^∞`-cube on `Fin m → ℂ`. -/
noncomputable def ballToCube {m : ℕ} (w : Fin m → ℂ) : Fin m → ℂ :=
  if w = 0 then 0 else (l2Norm w / infNorm w) • w

lemma l2Norm_cubeToBall {m : ℕ} (z : Fin m → ℂ) : l2Norm (cubeToBall z) = infNorm z := by
  unfold cubeToBall
  split_ifs with hz
  · subst hz
    rw [(l2Norm_eq_zero_iff 0).mpr rfl, (infNorm_eq_zero_iff 0).mpr rfl]
  · have hl2 : 0 < l2Norm z := lt_of_le_of_ne (l2Norm_nonneg z) (Ne.symm (by rwa [ne_eq, l2Norm_eq_zero_iff]))
    have hinf : 0 ≤ infNorm z := infNorm_nonneg z
    rw [l2Norm_smul_real, abs_of_nonneg (div_nonneg hinf hl2.le), div_mul_cancel₀ _ hl2.ne']

lemma infNorm_ballToCube {m : ℕ} (w : Fin m → ℂ) : infNorm (ballToCube w) = l2Norm w := by
  unfold ballToCube
  split_ifs with hw
  · subst hw
    rw [(l2Norm_eq_zero_iff 0).mpr rfl, (infNorm_eq_zero_iff 0).mpr rfl]
  · have hinf : 0 < infNorm w := lt_of_le_of_ne (infNorm_nonneg w) (Ne.symm (by rwa [ne_eq, infNorm_eq_zero_iff]))
    have hl2 : 0 ≤ l2Norm w := l2Norm_nonneg w
    rw [infNorm_smul_real, abs_of_nonneg (div_nonneg hl2 hinf.le), div_mul_cancel₀ _ hinf.ne']

lemma ballToCube_cubeToBall {m : ℕ} (z : Fin m → ℂ) : ballToCube (cubeToBall z) = z := by
  by_cases hz : z = 0
  · subst hz; simp [cubeToBall, ballToCube]
  · have hcz : cubeToBall z ≠ 0 := by
      intro h0
      have := l2Norm_cubeToBall z
      rw [h0, (l2Norm_eq_zero_iff 0).mpr rfl] at this
      exact hz ((infNorm_eq_zero_iff z).mp this.symm)
    have hl2 : l2Norm z ≠ 0 := by rwa [ne_eq, l2Norm_eq_zero_iff]
    have hinf : infNorm z ≠ 0 := by rwa [ne_eq, infNorm_eq_zero_iff]
    have hl2_pos : 0 < l2Norm z := lt_of_le_of_ne (l2Norm_nonneg z) hl2.symm
    have hinf_pos : 0 < infNorm z := lt_of_le_of_ne (infNorm_nonneg z) hinf.symm
    have hinf_c : infNorm (cubeToBall z) = infNorm z / l2Norm z * infNorm z := by
      simp only [cubeToBall, hz, ↓reduceIte, infNorm_smul_real,
        abs_of_nonneg (div_nonneg hinf_pos.le hl2_pos.le)]
    simp only [ballToCube, hcz, ↓reduceIte, l2Norm_cubeToBall, hinf_c]
    simp only [cubeToBall, hz, ↓reduceIte, smul_smul]
    have hscalar : infNorm z / (infNorm z / l2Norm z * infNorm z) * (infNorm z / l2Norm z) = 1 := by
      field_simp [hl2, hinf]
    rw [hscalar, one_smul]

lemma cubeToBall_ballToCube {m : ℕ} (w : Fin m → ℂ) : cubeToBall (ballToCube w) = w := by
  by_cases hw : w = 0
  · subst hw; simp [cubeToBall, ballToCube]
  · have hbw : ballToCube w ≠ 0 := by
      intro h0
      have := infNorm_ballToCube w
      rw [h0, (infNorm_eq_zero_iff 0).mpr rfl] at this
      exact hw ((l2Norm_eq_zero_iff w).mp this.symm)
    have hl2 : l2Norm w ≠ 0 := by rwa [ne_eq, l2Norm_eq_zero_iff]
    have hinf : infNorm w ≠ 0 := by rwa [ne_eq, infNorm_eq_zero_iff]
    have hl2_pos : 0 < l2Norm w := lt_of_le_of_ne (l2Norm_nonneg w) hl2.symm
    have hinf_pos : 0 < infNorm w := lt_of_le_of_ne (infNorm_nonneg w) hinf.symm
    have hl2_b : l2Norm (ballToCube w) = l2Norm w / infNorm w * l2Norm w := by
      simp only [ballToCube, hw, ↓reduceIte, l2Norm_smul_real,
        abs_of_nonneg (div_nonneg hl2_pos.le hinf_pos.le)]
    simp only [cubeToBall, hbw, ↓reduceIte, infNorm_ballToCube, hl2_b]
    simp only [ballToCube, hw, ↓reduceIte, smul_smul]
    have hscalar : l2Norm w / (l2Norm w / infNorm w * l2Norm w) * (l2Norm w / infNorm w) = 1 := by
      field_simp [hl2, hinf]
    rw [hscalar, one_smul]

lemma continuous_cubeToBall {m : ℕ} : Continuous (cubeToBall (m := m)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont : ContinuousAt (infNorm (m := m)) 0 := continuous_infNorm.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδ_spec⟩ := hcont ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have h0 : cubeToBall (0 : Fin m → ℂ) = 0 := by simp [cubeToBall]
    rw [h0, dist_zero_right]
    have h1 : ‖cubeToBall y‖ ≤ infNorm y := (norm_le_l2Norm _).trans_eq (l2Norm_cubeToBall y)
    have h2 : infNorm y < ε := by
      have hspec := hδ_spec hy
      rw [(infNorm_eq_zero_iff 0).mpr rfl, Real.dist_eq, sub_zero, abs_of_nonneg (infNorm_nonneg y)] at hspec
      exact hspec
    linarith
  · have hcont_g : ContinuousAt (fun y : Fin m → ℂ => (infNorm y / l2Norm y) • y) z :=
      (continuous_infNorm.continuousAt.div continuous_l2Norm.continuousAt
        (by rwa [ne_eq, l2Norm_eq_zero_iff])).smul continuousAt_id
    refine hcont_g.congr ?_
    have hopen : IsOpen ({0} : Set (Fin m → ℂ))ᶜ := isClosed_singleton.isOpen_compl
    filter_upwards [hopen.mem_nhds hz] with y hy
    have hy' : y ≠ 0 := Set.mem_compl_singleton_iff.mp hy
    simp [cubeToBall, hy']

lemma continuous_ballToCube {m : ℕ} : Continuous (ballToCube (m := m)) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont : ContinuousAt (fun y : Fin m → ℂ => Real.sqrt 2 * l2Norm y) 0 :=
      (continuous_const.mul continuous_l2Norm).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδ_spec⟩ := hcont ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have h0 : ballToCube (0 : Fin m → ℂ) = 0 := by simp [ballToCube]
    rw [h0, dist_zero_right]
    have h1 : ‖ballToCube y‖ ≤ Real.sqrt 2 * l2Norm y :=
      (norm_le_sqrt_two_mul_infNorm _).trans_eq (by rw [infNorm_ballToCube])
    have h2 : Real.sqrt 2 * l2Norm y < ε := by
      have hspec := hδ_spec hy
      rw [(l2Norm_eq_zero_iff 0).mpr rfl, mul_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (l2Norm_nonneg y))] at hspec
      exact hspec
    linarith
  · have hcont_g : ContinuousAt (fun y : Fin m → ℂ => (l2Norm y / infNorm y) • y) w :=
      (continuous_l2Norm.continuousAt.div continuous_infNorm.continuousAt
        (by rwa [ne_eq, infNorm_eq_zero_iff])).smul continuousAt_id
    refine hcont_g.congr ?_
    have hopen : IsOpen ({0} : Set (Fin m → ℂ))ᶜ := isClosed_singleton.isOpen_compl
    filter_upwards [hopen.mem_nhds hw] with y hy
    have hy' : y ≠ 0 := Set.mem_compl_singleton_iff.mp hy
    simp [ballToCube, hy']

/-! ### 4. Elementary Householder/Cayley Unitary `tStepMat` -/

/-- Auxiliary real quantity `r(w) = √(1 - ‖w‖₂²)`. -/
noncomputable def stepRad {m : ℕ} (w : Fin m → ℂ) : ℝ :=
  Real.sqrt (1 - l2Sq w)

lemma stepRad_nonneg {m : ℕ} (w : Fin m → ℂ) : 0 ≤ stepRad w :=
  Real.sqrt_nonneg _

lemma one_add_stepRad_pos {m : ℕ} (w : Fin m → ℂ) : 0 < 1 + stepRad w := by
  linarith [stepRad_nonneg w]

lemma continuous_stepRad {m : ℕ} : Continuous (stepRad (m := m)) :=
  Real.continuous_sqrt.comp (continuous_const.sub continuous_l2Sq)

/-- Elementary `(m + 1) × (m + 1)` unitary matrix sending `e_m` to `(w, √(1 - ‖w‖₂²))`
whenever `‖w‖₂ ≤ 1`. -/
noncomputable def tStepMat {m : ℕ} (w : Fin m → ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  fun a b =>
    Fin.lastCases
      (Fin.lastCases ((stepRad w : ℝ) : ℂ) (fun j => -star (w j)) b)
      (fun i =>
        Fin.lastCases (w i)
          (fun j => (if i = j then (1 : ℂ) else 0) -
            ((1 / (1 + stepRad w) : ℝ) : ℂ) * w i * star (w j)) b)
      a

lemma tStepMat_last_last {m : ℕ} (w : Fin m → ℂ) :
    tStepMat w (Fin.last m) (Fin.last m) = (stepRad w : ℂ) := by
  simp [tStepMat]

lemma tStepMat_castSucc_last {m : ℕ} (w : Fin m → ℂ) (i : Fin m) :
    tStepMat w i.castSucc (Fin.last m) = w i := by
  simp [tStepMat]

lemma tStepMat_last_castSucc {m : ℕ} (w : Fin m → ℂ) (j : Fin m) :
    tStepMat w (Fin.last m) j.castSucc = -star (w j) := by
  simp [tStepMat]

lemma tStepMat_castSucc_castSucc {m : ℕ} (w : Fin m → ℂ) (i j : Fin m) :
    tStepMat w i.castSucc j.castSucc =
      (if i = j then (1 : ℂ) else 0) - ((1 / (1 + stepRad w) : ℝ) : ℂ) * w i * star (w j) := by
  simp [tStepMat]

lemma continuous_tStepMat {m : ℕ} : Continuous (tStepMat (m := m)) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
  · simp only [tStepMat_last_last]
    exact Complex.continuous_ofReal.comp continuous_stepRad
  · simp only [tStepMat_last_castSucc]
    exact (continuous_star.comp (continuous_apply j)).neg
  · simp only [tStepMat_castSucc_last]
    exact continuous_apply i
  · simp only [tStepMat_castSucc_castSucc]
    have hα : Continuous (fun w : Fin m → ℂ => ((1 / (1 + stepRad w) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.div (continuous_const.add continuous_stepRad)
          fun w => (one_add_stepRad_pos w).ne')
    exact continuous_const.sub ((hα.mul (continuous_apply i)).mul (continuous_star.comp (continuous_apply j)))

lemma tStepMat_conjTranspose_mul_self {m : ℕ} {w : Fin m → ℂ} (hw : l2Sq w ≤ 1) :
    (tStepMat w)ᴴ * tStepMat w = 1 := by
  have hr_sq : (stepRad w) ^ 2 = 1 - l2Sq w := Real.sq_sqrt (by linarith)
  have h1r : (1 : ℂ) + (stepRad w : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (one_add_stepRad_pos w).ne'
  set α : ℂ := ((1 / (1 + stepRad w) : ℝ) : ℂ)
  have hα_star : star α = α := by simp [α]
  have hα_def : α = 1 / (1 + (stepRad w : ℂ)) := by
    simp [α]
  have hww : ∑ c : Fin m, star (w c) * w c = (l2Sq w : ℂ) := vecInner_self w
  have hl2_eq : (l2Sq w : ℂ) = (1 - (stepRad w : ℂ)) * (1 + (stepRad w : ℂ)) := by
    have : l2Sq w = (1 - stepRad w) * (1 + stepRad w) := by nlinarith [hr_sq]
    exact_mod_cast this
  have hα_ww : α * (l2Sq w : ℂ) = 1 - (stepRad w : ℂ) := by
    rw [hα_def, hl2_eq]
    field_simp [h1r]
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
  · -- (last, last)
    simp only [Matrix.conjTranspose_apply, tStepMat_castSucc_last, tStepMat_last_last,
      Matrix.one_apply_eq, Complex.star_def, Complex.conj_ofReal]
    rw [show ∑ x : Fin m, (starRingEnd ℂ) (w x) * w x = ∑ x : Fin m, star (w x) * w x from rfl,
      hww, ← Complex.ofReal_mul, ← sq, hr_sq]
    push_cast; ring
  · -- (last, castSucc j)
    simp only [Matrix.conjTranspose_apply, tStepMat_castSucc_last, tStepMat_castSucc_castSucc,
      tStepMat_last_last, tStepMat_last_castSucc, Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
    have hsum : ∑ c : Fin m, star (w c) * ((if c = j then (1 : ℂ) else 0) - α * w c * star (w j)) =
        star (w j) - α * (l2Sq w : ℂ) * star (w j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      calc ∑ c : Fin m, star (w c) * (α * w c * star (w j))
          = α * (∑ c : Fin m, star (w c) * w c) * star (w j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by ring
        _ = α * (l2Sq w : ℂ) * star (w j) := by rw [hww]
    change (∑ c : Fin m, star (w c) * ((if c = j then (1 : ℂ) else 0) - α * w c * star (w j))) +
      star (stepRad w : ℂ) * (-star (w j)) = 0
    rw [hsum, hα_ww, Complex.star_def, Complex.conj_ofReal]
    ring
  · -- (castSucc i, last)
    simp only [Matrix.conjTranspose_apply, tStepMat_castSucc_castSucc, tStepMat_castSucc_last,
      tStepMat_last_castSucc, tStepMat_last_last, Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
    have hsum : ∑ c : Fin m,
        star ((if c = i then (1 : ℂ) else 0) - α * w c * star (w i)) * w c =
        w i - α * (l2Sq w : ℂ) * w i := by
      have hterm : ∀ c : Fin m,
          star ((if c = i then (1 : ℂ) else 0) - α * w c * star (w i)) * w c =
          (if c = i then w c else 0) - α * (star (w c) * w c) * w i := by
        intro c
        rw [star_sub, star_mul, star_mul, hα_star, star_star]
        split_ifs <;> simp <;> ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      calc ∑ c : Fin m, α * (star (w c) * w c) * w i
          = α * (∑ c : Fin m, star (w c) * w c) * w i := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = α * (l2Sq w : ℂ) * w i := by rw [hww]
    change (∑ c : Fin m, star ((if c = i then (1 : ℂ) else 0) - α * w c * star (w i)) * w c) +
      star (-star (w i)) * (stepRad w : ℂ) = 0
    rw [hsum, hα_ww, star_neg, star_star]
    ring
  · -- (castSucc i, castSucc j)
    simp only [Matrix.conjTranspose_apply, tStepMat_castSucc_castSucc, tStepMat_last_castSucc]
    have hcoeff : -2 * α + α * α * (l2Sq w : ℂ) + 1 = 0 := by
      rw [mul_assoc, hα_ww, hα_def]
      field_simp [h1r]
      ring
    have hsum : ∑ c : Fin m,
        star ((if c = i then (1 : ℂ) else 0) - α * w c * star (w i)) *
          ((if c = j then (1 : ℂ) else 0) - α * w c * star (w j)) =
        (if i = j then (1 : ℂ) else 0) + (-2 * α + α * α * (l2Sq w : ℂ)) * (w i * star (w j)) := by
      have hterm : ∀ c : Fin m,
          star ((if c = i then (1 : ℂ) else 0) - α * w c * star (w i)) *
            ((if c = j then (1 : ℂ) else 0) - α * w c * star (w j)) =
          ((if c = i then (if c = j then (1 : ℂ) else 0) else 0) -
            (if c = i then α * w c * star (w j) else 0)) -
          ((if c = j then α * star (w c) * w i else 0) -
            α * α * (star (w c) * w c) * (w i * star (w j))) := by
        intro c
        rw [star_sub, star_mul, star_mul, hα_star, star_star]
        split_ifs <;> simp_all <;> ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h4 : ∑ c : Fin m, α * α * (star (w c) * w c) * (w i * star (w j)) =
          α * α * (l2Sq w : ℂ) * (w i * star (w j)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hww]
      rw [h4]
      ring
    change (∑ c : Fin m,
        star ((if c = i then (1 : ℂ) else 0) - α * w c * star (w i)) *
          ((if c = j then (1 : ℂ) else 0) - α * w c * star (w j))) +
      star (-star (w i)) * (-star (w j)) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i.castSucc j.castSucc
    rw [hsum, star_neg, star_star]
    have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i.castSucc j.castSucc =
        if i = j then (1 : ℂ) else 0 := by
      simp [Matrix.one_apply]
    rw [h1]
    calc (if i = j then (1 : ℂ) else 0) + (-2 * α + α * α * (l2Sq w : ℂ)) * (w i * star (w j)) +
          -w i * -star (w j)
        = (if i = j then (1 : ℂ) else 0) + (-2 * α + α * α * (l2Sq w : ℂ) + 1) * (w i * star (w j)) := by ring
      _ = if i = j then (1 : ℂ) else 0 := by rw [hcoeff, zero_mul, add_zero]

lemma tStepMat_mul_conjTranspose {m : ℕ} {w : Fin m → ℂ} (hw : l2Sq w ≤ 1) :
    tStepMat w * (tStepMat w)ᴴ = 1 :=
  mul_eq_one_comm.mp (tStepMat_conjTranspose_mul_self hw)

/-! ### 5. Coordinate Embedding of Matrices `embedMatrix` -/

/-- Embed a `p × p` matrix into an `n × n` matrix along an injection `e : Fin p ↪ Fin n`,
acting as the identity on all coordinates outside `Set.range e`. -/
noncomputable def embedMatrix {p n : ℕ} (e : Fin p ↪ Fin n) (A : Matrix (Fin p) (Fin p) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun r c =>
    if hr : r ∈ Set.range e then
      if hc : c ∈ Set.range e then
        A (Classical.choose hr) (Classical.choose hc)
      else 0
    else if r = c then 1 else 0

lemma embedMatrix_apply_mem {p n : ℕ} (e : Fin p ↪ Fin n) (A : Matrix (Fin p) (Fin p) ℂ)
    (a b : Fin p) : embedMatrix e A (e a) (e b) = A a b := by
  have ha : e a ∈ Set.range e := ⟨a, rfl⟩
  have hb : e b ∈ Set.range e := ⟨b, rfl⟩
  simp only [embedMatrix, ha, hb, ↓reduceDIte]
  rw [e.injective (Classical.choose_spec ha), e.injective (Classical.choose_spec hb)]

lemma embedMatrix_apply_not_mem_left {p n : ℕ} (e : Fin p ↪ Fin n) (A : Matrix (Fin p) (Fin p) ℂ)
    {r : Fin n} (hr : r ∉ Set.range e) (c : Fin n) :
    embedMatrix e A r c = if r = c then 1 else 0 := by
  simp [embedMatrix, hr]

lemma embedMatrix_apply_not_mem_right {p n : ℕ} (e : Fin p ↪ Fin n) (A : Matrix (Fin p) (Fin p) ℂ)
    (r : Fin n) {c : Fin n} (hc : c ∉ Set.range e) :
    embedMatrix e A r c = if r = c then 1 else 0 := by
  by_cases hr : r ∈ Set.range e
  · have hne : r ≠ c := fun h => hc (h ▸ hr)
    simp [embedMatrix, hr, hc, hne]
  · simp [embedMatrix, hr]

lemma embedMatrix_conjTranspose {p n : ℕ} (e : Fin p ↪ Fin n) (A : Matrix (Fin p) (Fin p) ℂ) :
    (embedMatrix e A)ᴴ = embedMatrix e (Aᴴ) := by
  ext r c
  by_cases hr : r ∈ Set.range e
  · rcases hr with ⟨a, rfl⟩
    by_cases hc : c ∈ Set.range e
    · rcases hc with ⟨b, rfl⟩
      simp [Matrix.conjTranspose_apply, embedMatrix_apply_mem]
    · simp only [Matrix.conjTranspose_apply, embedMatrix_apply_not_mem_left e A hc,
        embedMatrix_apply_not_mem_right e Aᴴ (e a) hc]
      have hne : c ≠ e a := fun h => hc (h ▸ ⟨a, rfl⟩)
      simp [hne, hne.symm]
  · simp only [Matrix.conjTranspose_apply, embedMatrix_apply_not_mem_right e A c hr,
      embedMatrix_apply_not_mem_left e Aᴴ hr]
    by_cases hrc : r = c <;> simp [hrc, eq_comm]

lemma embedMatrix_one {p n : ℕ} (e : Fin p ↪ Fin n) :
    embedMatrix e (1 : Matrix (Fin p) (Fin p) ℂ) = 1 := by
  ext r c
  by_cases hr : r ∈ Set.range e
  · rcases hr with ⟨a, rfl⟩
    by_cases hc : c ∈ Set.range e
    · rcases hc with ⟨b, rfl⟩
      simp [embedMatrix_apply_mem, Matrix.one_apply, e.injective.eq_iff]
    · have hne : e a ≠ c := fun h => hc (h ▸ ⟨a, rfl⟩)
      simp [embedMatrix_apply_not_mem_right e _ _ hc, hne]
  · simp [embedMatrix_apply_not_mem_left e _ hr, Matrix.one_apply]

lemma embedMatrix_mul {p n : ℕ} (e : Fin p ↪ Fin n) (A B : Matrix (Fin p) (Fin p) ℂ) :
    embedMatrix e (A * B) = embedMatrix e A * embedMatrix e B := by
  ext r c
  rw [Matrix.mul_apply]
  by_cases hr : r ∈ Set.range e
  · rcases hr with ⟨a, rfl⟩
    by_cases hc : c ∈ Set.range e
    · rcases hc with ⟨b, rfl⟩
      rw [embedMatrix_apply_mem, Matrix.mul_apply]
      have hsum : ∑ k : Fin n, embedMatrix e A (e a) k * embedMatrix e B k (e b) =
          ∑ x ∈ Finset.univ.image e, embedMatrix e A (e a) x * embedMatrix e B x (e b) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have hx' : x ∉ Set.range e := by
          intro ⟨y, hy⟩; exact hx (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)
        rw [embedMatrix_apply_not_mem_right e A (e a) hx']
        have hne : e a ≠ x := fun h => hx' (h ▸ ⟨a, rfl⟩)
        simp [hne]
      rw [hsum, Finset.sum_image (fun x _ y _ hxy => e.injective hxy)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [embedMatrix_apply_mem, embedMatrix_apply_mem]
    · rw [embedMatrix_apply_not_mem_right e _ (e a) hc]
      have hne : e a ≠ c := fun h => hc (h ▸ ⟨a, rfl⟩)
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [embedMatrix_apply_not_mem_right e B k hc]
      by_cases hkc : k = c
      · subst hkc
        rw [embedMatrix_apply_not_mem_right e A (e a) hc,
          ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
      · simp [hkc]
  · rw [embedMatrix_apply_not_mem_left e _ hr]
    symm
    have hterm : ∀ k : Fin n, embedMatrix e A r k * embedMatrix e B k c =
        if k = r then embedMatrix e B r c else 0 := by
      intro k
      rw [embedMatrix_apply_not_mem_left e A hr]
      by_cases hkr : k = r
      · subst hkr; simp
      · have hrk : r ≠ k := Ne.symm hkr
        simp [hkr, hrk]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      embedMatrix_apply_not_mem_left e B hr]

lemma embedMatrix_unitary {p n : ℕ} (e : Fin p ↪ Fin n) {A : Matrix (Fin p) (Fin p) ℂ}
    (hA : Aᴴ * A = 1) : (embedMatrix e A)ᴴ * embedMatrix e A = 1 := by
  rw [embedMatrix_conjTranspose, ← embedMatrix_mul, hA, embedMatrix_one]

lemma continuous_embedMatrix {p n : ℕ} (e : Fin p ↪ Fin n) :
    Continuous (embedMatrix e) := by
  refine continuous_pi fun r => continuous_pi fun c => ?_
  unfold embedMatrix
  split_ifs with hr hc
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

lemma embedMatrix_mulVec_apply_not_mem {p n : ℕ} (e : Fin p ↪ Fin n)
    (A : Matrix (Fin p) (Fin p) ℂ) (v : Fin n → ℂ) {r : Fin n} (hr : r ∉ Set.range e) :
    (embedMatrix e A *ᵥ v) r = v r := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ c : Fin n, embedMatrix e A r c * v c = if c = r then v r else 0 := by
    intro c
    rw [embedMatrix_apply_not_mem_left e A hr]
    by_cases hcr : c = r
    · subst hcr; simp
    · simp [hcr, Ne.symm hcr]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma embedMatrix_mulVec_single_not_mem {p n : ℕ} (e : Fin p ↪ Fin n)
    (A : Matrix (Fin p) (Fin p) ℂ) {c : Fin n} (hc : c ∉ Set.range e) :
    embedMatrix e A *ᵥ Pi.single c (1 : ℂ) = Pi.single c 1 := by
  funext r
  rw [Matrix.mulVec_single, op_smul_eq_smul, Pi.smul_apply, smul_eq_mul, one_mul]
  change embedMatrix e A r c = Pi.single (M := fun _ => ℂ) c (1 : ℂ) r
  rw [embedMatrix_apply_not_mem_right e A r hc]
  by_cases hrc : r = c
  · subst hrc; simp
  · simp [hrc]

end GrassmannianCW
end BlackadarHandelman
