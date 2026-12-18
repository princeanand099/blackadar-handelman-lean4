import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.CStarAlgebra.lpSpace
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.PNat.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Metrizable.Basic

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra

namespace BlackadarHandelman

/-! ### 1. Complex Grassmannian `Gr(k, n)` and Homogeneous Building Blocks `B_k` -/

/-- The complex Grassmannian `Gr(k, n)` of `k`-dimensional subspaces of `ℂⁿ`, realized
concretely as the space of rank-`k` orthogonal projections in `CStarMatrix (Fin n) (Fin n) ℂ`
(equipped with the subspace topology). -/
abbrev Gr (k n : ℕ) : Type :=
  { p : CStarMatrix (Fin n) (Fin n) ℂ //
      IsStarProjection p ∧ Matrix.trace (CStarMatrix.ofMatrix.symm p) = (k : ℂ) }

/-- Every orthogonal projection in a C*-algebra has norm at most `1`. -/
lemma norm_le_one_of_isStarProjection {A : Type*} [NonUnitalCStarAlgebra A] {p : A}
    (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ * ‖p‖ = ‖p‖ := by
    calc ‖p‖ * ‖p‖ = ‖star p * p‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖p * p‖ := by rw [hp.isSelfAdjoint.star_eq]
      _ = ‖p‖ := by rw [hp.isIdempotentElem.eq]
  by_contra h
  push Not at h
  have hpos : 0 < ‖p‖ := lt_trans zero_lt_one h
  nlinarith

/-- The complex Grassmannian `Gr(k, n)` is compact. -/
instance instCompactSpaceGr (k n : ℕ) : CompactSpace (Gr k n) := by
  have hcomp : IsCompact { p : CStarMatrix (Fin n) (Fin n) ℂ |
      IsStarProjection p ∧ Matrix.trace (CStarMatrix.ofMatrix.symm p) = (k : ℂ) } := by
    have hproper : ProperSpace (CStarMatrix (Fin n) (Fin n) ℂ) := by
      haveI : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
        CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
      infer_instance
    refine IsCompact.of_isClosed_subset
      (isCompact_closedBall (0 : CStarMatrix (Fin n) (Fin n) ℂ) 1) ?_ ?_
    · have h1 : IsClosed { p : CStarMatrix (Fin n) (Fin n) ℂ | p * p = p } :=
        isClosed_eq (continuous_mul.comp (continuous_id.prodMk continuous_id)) continuous_id
      have h2 : IsClosed { p : CStarMatrix (Fin n) (Fin n) ℂ | star p = p } :=
        isClosed_eq continuous_star continuous_id
      have htr : Continuous (fun p : CStarMatrix (Fin n) (Fin n) ℂ =>
          Matrix.trace (CStarMatrix.ofMatrix.symm p)) := by
        simp only [Matrix.trace, Matrix.diag]
        exact continuous_finset_sum _ fun i _ =>
          (continuous_apply i).comp ((continuous_apply i).comp CStarMatrix.ofMatrixL.symm.continuous)
      have h3 : IsClosed { p : CStarMatrix (Fin n) (Fin n) ℂ |
          Matrix.trace (CStarMatrix.ofMatrix.symm p) = (k : ℂ) } :=
        isClosed_eq htr continuous_const
      convert (h1.inter h2).inter h3 using 1
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, isStarProjection_iff, IsIdempotentElem,
        IsSelfAdjoint]
    · intro p hp
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_one_of_isStarProjection hp.1
  exact isCompact_iff_compactSpace.mp hcomp

/-- Matrix dimension `n_k := (r_k + 1) * k` for the `k`-th homogeneous summand. -/
def blockDim (r : ℕ+ → ℕ+) (k : ℕ+) : ℕ :=
  ((r k : ℕ) + 1) * (k : ℕ)

/-- The `k`-th homogeneous C*-algebra `B_k := C(Gr(k, n_k), M_{n_k}(ℂ))`. -/
abbrev B (r : ℕ+ → ℕ+) (k : ℕ+) : Type :=
  C(Gr (k : ℕ) (blockDim r k), CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ)

/-- The tautological projection `q_k ∈ B_k` sending `V ∈ Gr(k, n_k)` to `P_V`. -/
def tautProj (r : ℕ+ → ℕ+) (k : ℕ+) : B r k :=
  ⟨Subtype.val, continuous_subtype_val⟩

lemma tautProj_isStarProjection (r : ℕ+ → ℕ+) (k : ℕ+) :
    IsStarProjection (tautProj r k) := by
  refine ⟨?_, ?_⟩
  · ext V i j
    exact congrArg (fun M : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ => M i j)
      V.2.1.isIdempotentElem.eq
  · ext V i j
    exact congrArg (fun M : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ => M i j)
      V.2.1.isSelfAdjoint.star_eq

/-! ### 2. The `c₀`-Direct Sum `I`, Unitization `A = Ĩ`, and Distinguished Elements -/

/-- The `c₀`-direct sum `I = c₀-⨁_{k ≥ 1} B_k` as a non-unital *-subalgebra of `lp (B r) ∞`. -/
noncomputable def c0Subalgebra (r : ℕ+ → ℕ+) : NonUnitalStarSubalgebra ℂ (lp (B r) ∞) where
  carrier := { x : lp (B r) ∞ | Filter.Tendsto (fun k : ℕ+ => ‖x k‖) Filter.atTop (𝓝 0) }
  add_mem' {x y} hx hy := by
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => norm_add_le (x k) (y k)) ?_
    simpa using hx.add hy
  zero_mem' := by
    simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  mul_mem' {x y} hx hy := by
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => norm_mul_le (x k) (y k)) ?_
    simpa using hx.mul hy
  smul_mem' c {x} hx := by
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => (norm_smul c (x k)).le) ?_
    simpa using hx.const_mul ‖c‖
  star_mem' {x} hx := by
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hx
    show ‖(star x) k‖ ≤ ‖x k‖
    rw [lp.coeFn_star, Pi.star_apply, norm_star]

instance isClosed_c0Subalgebra (r : ℕ+ → ℕ+) :
    IsClosed (c0Subalgebra r : Set (lp (B r) ∞)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hx' : ¬ Filter.Tendsto (fun k : ℕ+ => ‖x k‖) Filter.atTop (𝓝 0) := hx
  rw [Metric.tendsto_atTop] at hx'
  push Not at hx'
  obtain ⟨ε, hε, hfreq⟩ := hx'
  refine ⟨ε / 2, half_pos hε, fun y hy => ?_⟩
  intro hy_mem
  have hyT : Filter.Tendsto (fun k : ℕ+ => ‖y k‖) Filter.atTop (𝓝 0) := hy_mem
  rw [Metric.tendsto_atTop] at hyT
  obtain ⟨K, hK⟩ := hyT (ε / 2) (half_pos hε)
  obtain ⟨k, hk, hxk⟩ := hfreq K
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hxk
  have hyk : ‖y k‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK k hk
  have hxy : ‖x k - y k‖ < ε / 2 :=
    lt_of_le_of_lt (lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) k)
      (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy)
  have htri : ‖x k‖ ≤ ‖x k - y k‖ + ‖y k‖ := by
    calc ‖x k‖ = ‖(x k - y k) + y k‖ := by abel_nf
      _ ≤ ‖x k - y k‖ + ‖y k‖ := norm_add_le _ _
  linarith

/-- The non-unital C*-algebra `I = c₀-⨁_{k ≥ 1} B_k`. -/
def IdealI (r : ℕ+ → ℕ+) : Type := c0Subalgebra r

noncomputable instance instNonUnitalCStarAlgebraIdealI (r : ℕ+ → ℕ+) :
    NonUnitalCStarAlgebra (IdealI r) :=
  inferInstanceAs (NonUnitalCStarAlgebra (c0Subalgebra r))

noncomputable instance instPartialOrderIdealI (r : ℕ+ → ℕ+) : PartialOrder (IdealI r) :=
  CStarAlgebra.spectralOrder (IdealI r)

instance instStarOrderedRingIdealI (r : ℕ+ → ℕ+) : StarOrderedRing (IdealI r) :=
  CStarAlgebra.spectralOrderedRing (IdealI r)

/-- The minimal unitization `A = Ĩ = Unitization ℂ I`. -/
abbrev AlgebraA (r : ℕ+ → ℕ+) : Type := Unitization ℂ (IdealI r)

/-- Embedding of a single summand `B_k` into `I`. -/
noncomputable def singleI (r : ℕ+ → ℕ+) (k : ℕ+) (x : B r k) : IdealI r := by
  classical
  let f : ∀ j : ℕ+, B r j := fun j => if h : j = k then h ▸ x else 0
  have hf_lp : Memℓp f ∞ := by
    rw [memℓp_infty_iff]
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp [f]
    by_cases h : j = k
    · subst h; simp
    · simp [h, norm_nonneg]
  have hf_c0 : Filter.Tendsto (fun j : ℕ+ => ‖f j‖) Filter.atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with j hj
    have hne : j ≠ k := by
      intro h
      rw [h] at hj
      have : (k : ℕ) + 1 ≤ (k : ℕ) := hj
      omega
    dsimp [f]
    simp [hne]
  exact ⟨⟨f, hf_lp⟩, hf_c0⟩

/-- Embedding of a single summand `B_k` into `A = Ĩ`. -/
noncomputable def singleA (r : ℕ+ → ℕ+) (k : ℕ+) (x : B r k) : AlgebraA r :=
  Unitization.inr (singleI r k x)

/-- The central projection `e_k ∈ I ⊂ A`, the unit of the `k`-th summand `B_k`. -/
noncomputable def unitSummand (r : ℕ+ → ℕ+) (k : ℕ+) : AlgebraA r :=
  singleA r k 1

/-- The tautological projection `q_k ∈ B_k ⊂ I ⊂ A`. -/
noncomputable def tautProjA (r : ℕ+ → ℕ+) (k : ℕ+) : AlgebraA r :=
  singleA r k (tautProj r k)

/-- The damped positive contraction `a_N = (0, …, 0, (1/N)q_N, (1/(N+1))q_{N+1}, …) ∈ I`. -/
noncomputable def aElemI (r : ℕ+ → ℕ+) (N : ℕ+) : IdealI r := by
  let f : ∀ k : ℕ+, B r k := fun k => if N ≤ k then ((1 : ℂ) / (k : ℂ)) • tautProj r k else 0
  have hf_lp : Memℓp f ∞ := by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [f]
    split_ifs with h
    · rw [norm_smul, norm_div, norm_one, Complex.norm_natCast]
      have hq : ‖tautProj r k‖ ≤ 1 :=
        norm_le_one_of_isStarProjection (tautProj_isStarProjection r k)
      have hk : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast k.pos
      calc (1 : ℝ) / (k : ℕ) * ‖tautProj r k‖ ≤ 1 / 1 * 1 := by gcongr
        _ = 1 := by norm_num
    · simp
  have hf_c0 : Filter.Tendsto (fun k : ℕ+ => ‖f k‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k : ℕ+ => (1 : ℝ) / (k : ℕ)) (fun k => norm_nonneg _) (fun k => ?_) ?_
    · show ‖f k‖ ≤ (1 : ℝ) / (k : ℕ)
      dsimp [f]
      split_ifs with h
      · rw [norm_smul, norm_div, norm_one, Complex.norm_natCast]
        have hq : ‖tautProj r k‖ ≤ 1 :=
          norm_le_one_of_isStarProjection (tautProj_isStarProjection r k)
        calc (1 : ℝ) / (k : ℕ) * ‖tautProj r k‖ ≤ (1 : ℝ) / (k : ℕ) * 1 := by gcongr
          _ = (1 : ℝ) / (k : ℕ) := mul_one _
      · simp
    · exact tendsto_one_div_atTop_nhds_zero_nat.comp
        (Filter.tendsto_atTop_atTop.mpr fun n => ⟨⟨max n 1, by positivity⟩, fun k hk =>
          le_trans (le_max_left n 1) hk⟩)
  exact ⟨⟨f, hf_lp⟩, hf_c0⟩

/-- Square root of `a_N` in `I`, witnessing `0 ≤ a_N`. -/
noncomputable def aElemSqrtI (r : ℕ+ → ℕ+) (N : ℕ+) : IdealI r := by
  let f : ∀ k : ℕ+, B r k := fun k =>
    if N ≤ k then ((1 : ℂ) / (Real.sqrt (k : ℕ) : ℂ)) • tautProj r k else 0
  have hf_lp : Memℓp f ∞ := by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [f]
    split_ifs with h
    · rw [norm_smul, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hq : ‖tautProj r k‖ ≤ 1 :=
        norm_le_one_of_isStarProjection (tautProj_isStarProjection r k)
      have hk : (1 : ℝ) ≤ Real.sqrt (k : ℕ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        norm_num
        exact_mod_cast k.pos
      calc (1 : ℝ) / Real.sqrt (k : ℕ) * ‖tautProj r k‖ ≤ 1 / 1 * 1 := by gcongr
        _ = 1 := by norm_num
    · simp
  have hf_c0 : Filter.Tendsto (fun k : ℕ+ => ‖f k‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k : ℕ+ => (1 : ℝ) / Real.sqrt (k : ℕ)) (fun k => norm_nonneg _) (fun k => ?_) ?_
    · show ‖f k‖ ≤ (1 : ℝ) / Real.sqrt (k : ℕ)
      dsimp [f]
      split_ifs with h
      · rw [norm_smul, norm_div, norm_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hq : ‖tautProj r k‖ ≤ 1 :=
          norm_le_one_of_isStarProjection (tautProj_isStarProjection r k)
        calc (1 : ℝ) / Real.sqrt (k : ℕ) * ‖tautProj r k‖
            ≤ (1 : ℝ) / Real.sqrt (k : ℕ) * 1 := by gcongr
          _ = (1 : ℝ) / Real.sqrt (k : ℕ) := mul_one _
      · simp
    · have hsqrt : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt n) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact hsqrt.comp (Filter.tendsto_atTop_atTop.mpr fun n =>
        ⟨⟨max n 1, by positivity⟩, fun k hk => le_trans (le_max_left n 1) hk⟩)
  exact ⟨⟨f, hf_lp⟩, hf_c0⟩

lemma star_aElemSqrtI_mul_self (r : ℕ+ → ℕ+) (N : ℕ+) :
    star (aElemSqrtI r N) * aElemSqrtI r N = aElemI r N := by
  apply Subtype.ext
  ext k V i j
  change (star ((aElemSqrtI r N).1 k) * ((aElemSqrtI r N).1 k)) V i j = ((aElemI r N).1 k) V i j
  simp only [aElemSqrtI, aElemI]
  split_ifs with h
  · have hq := tautProj_isStarProjection r k
    have hmul : star (((1 : ℂ) / (Real.sqrt (k : ℕ) : ℂ)) • tautProj r k) *
        (((1 : ℂ) / (Real.sqrt (k : ℕ) : ℂ)) • tautProj r k) =
        ((1 : ℂ) / (k : ℂ)) • tautProj r k := by
      rw [star_smul, smul_mul_smul_comm, hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
      congr 1
      simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
        Complex.ofReal_natCast]
    exact congrArg (fun f : B r k => f V i j) hmul
  · simp

lemma aElemI_nonneg (r : ℕ+ → ℕ+) (N : ℕ+) : 0 ≤ aElemI r N := by
  rw [← star_aElemSqrtI_mul_self r N]
  exact star_mul_self_nonneg _

/-- The positive contraction `a_N ∈ I_+ ⊂ A_+`. -/
noncomputable def aElem (r : ℕ+ → ℕ+) (N : ℕ+) : AlgebraA r :=
  Unitization.inr (aElemI r N)

lemma aElem_nonneg (r : ℕ+ → ℕ+) (N : ℕ+) : 0 ≤ aElem r N :=
  Unitization.inr_nonneg (aElemI r N) (aElemI_nonneg r N)

/-- The character at infinity `χ_∞ : A → A / I ≅ ℂ`. -/
noncomputable def charInfty (r : ℕ+ → ℕ+) : AlgebraA r →⋆ₐ[ℂ] ℂ :=
  { Unitization.fstHom ℂ (IdealI r) with
    map_star' := fun _ => rfl }

/-! ### 3. Positive Finite Matrices `M_∞(A)_+`, Cuntz Subequivalence, `DF(A)`, `LDF(A)` -/

/-- Complex-valued continuous functional calculus helper for non-negative real functions
on a positive element `a ≥ 0` in any unital C*-algebra `B` (works seamlessly on `CStarMatrix`). -/
noncomputable def posCfc {B : Type*} [CStarAlgebra B] (f : ℝ → ℝ) (a : B) : B :=
  cfc (fun z : ℂ => (f z.re : ℂ)) a

lemma posCfc_nonneg {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ t, 0 ≤ f t) {a : B} (ha : 0 ≤ a) :
    0 ≤ posCfc f a := by
  unfold posCfc
  have hnorm : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  have hcont : ContinuousOn (fun z : ℂ => (f z.re : ℂ)) (spectrum ℂ a) :=
    (Complex.continuous_ofReal.comp (hf_cont.comp Complex.continuous_re)).continuousOn
  have hsqrt_cont : ContinuousOn (fun z : ℂ => (Real.sqrt (f z.re) : ℂ)) (spectrum ℂ a) :=
    (Complex.continuous_ofReal.comp
      ((Real.continuous_sqrt.comp hf_cont).comp Complex.continuous_re)).continuousOn
  have hmul : star (cfc (fun z : ℂ => (Real.sqrt (f z.re) : ℂ)) a) *
      cfc (fun z : ℂ => (Real.sqrt (f z.re) : ℂ)) a = cfc (fun z : ℂ => (f z.re : ℂ)) a := by
    rw [← cfc_star (R := ℂ), ← cfc_mul (R := ℂ) _ _ a (hsqrt_cont.star) hsqrt_cont]
    refine cfc_congr fun z _ => ?_
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hf_nonneg z.re)]
  rw [← hmul]
  exact star_mul_self_nonneg _

lemma posCfc_sqrt_mul_self {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {a : B} (ha : 0 ≤ a) :
    star (posCfc (fun t => Real.sqrt (max t 0)) a) * posCfc (fun t => Real.sqrt (max t 0)) a = a := by
  unfold posCfc
  have hnorm : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  have hsqrt_cont : ContinuousOn (fun z : ℂ => (Real.sqrt (max z.re 0) : ℂ)) (spectrum ℂ a) :=
    (Complex.continuous_ofReal.comp
      ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).comp
        Complex.continuous_re)).continuousOn
  rw [← cfc_star (R := ℂ), ← cfc_mul (R := ℂ) _ _ a (hsqrt_cont.star) hsqrt_cont]
  calc cfc (fun z : ℂ => star (Real.sqrt (max z.re 0) : ℂ) * (Real.sqrt (max z.re 0) : ℂ)) a
      = cfc (id : ℂ → ℂ) a := by
        refine cfc_congr fun z hz => ?_
        have hre : 0 ≤ z.re ∧ z.im = 0 := by
          have hz' : (0 : ℂ) ≤ z := spectrum_nonneg_of_nonneg ha hz
          exact ⟨(Complex.nonneg_iff.mp hz').1, (Complex.nonneg_iff.mp hz').2.symm⟩
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          max_eq_left hre.1, Real.mul_self_sqrt hre.1, id_eq]
        exact Complex.ext (by simp) (by simp [hre.2])
    _ = a := cfc_id' ℂ a

/-- The positive cone `M_∞(A)_+` represented as finite positive square matrices (`p ≥ 1`). -/
def PosMat (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Type _ :=
  Σ p : ℕ+, { a : CStarMatrix (Fin p) (Fin p) A // 0 ≤ a }

namespace PosMat

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Embed a positive element `a ∈ A_+` as a `1 × 1` positive matrix. -/
noncomputable def ofElem (a : A) (ha : 0 ≤ a) : PosMat A :=
  ⟨1, ⟨(CStarMatrix.toOneByOne (Fin 1) ℂ A a : CStarMatrix (Fin 1) (Fin 1) A), by
    have h0 : (0 : CStarMatrix (Fin 1) (Fin 1) A) ≤ CStarMatrix.toOneByOne (Fin 1) ℂ A a := by
      let e := CStarMatrix.toOneByOne (Fin 1) ℂ A
      have hsq : star (posCfc (fun t => Real.sqrt (max t 0)) a) *
          posCfc (fun t => Real.sqrt (max t 0)) a = a := posCfc_sqrt_mul_self ha
      change 0 ≤ e a
      rw [← hsq, map_mul]; change 0 ≤ e.toFun (star _) * _; rw [e.map_star']
      exact star_mul_self_nonneg _
    exact h0⟩⟩

/-- The zero element of `M_∞(A)_+` (represented as `0 ∈ M_1(A)_+`). -/
def zero (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : PosMat A :=
  ⟨1, ⟨0, le_rfl⟩⟩

/-- The unit `1_A ∈ M_1(A)_+`. -/
def one (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : PosMat A :=
  ⟨1, ⟨1, zero_le_one⟩⟩

/-- Block diagonal of two square `CStarMatrix` elements on `Fin (p + q)`. -/
def blockDiag {p q : ℕ+} (a : CStarMatrix (Fin p) (Fin p) A)
    (b : CStarMatrix (Fin q) (Fin q) A) :
    CStarMatrix (Fin ((p : ℕ) + (q : ℕ))) (Fin ((p : ℕ) + (q : ℕ))) A :=
  CStarMatrix.ofMatrix fun i j =>
    Fin.addCases
      (fun i₁ => Fin.addCases (fun j₁ => a i₁ j₁) (fun _ => 0) j)
      (fun i₂ => Fin.addCases (fun _ => 0) (fun j₂ => b i₂ j₂) j)
      i

@[simp] lemma blockDiag_apply {p q : ℕ+} (a : CStarMatrix (Fin p) (Fin p) A)
    (b : CStarMatrix (Fin q) (Fin q) A)
    (i j : Fin ((p : ℕ) + (q : ℕ))) :
    blockDiag a b i j =
      Fin.addCases
        (fun i₁ => Fin.addCases (fun j₁ => a i₁ j₁) (fun _ => 0) j)
        (fun i₂ => Fin.addCases (fun _ => 0) (fun j₂ => b i₂ j₂) j)
        i := rfl

lemma blockDiag_star {p q : ℕ+} (a : CStarMatrix (Fin p) (Fin p) A)
    (b : CStarMatrix (Fin q) (Fin q) A) :
    star (blockDiag a b) = blockDiag (star a) (star b) := by
  ext i j
  change star (blockDiag a b j i) = blockDiag (star a) (star b) i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp only [blockDiag_apply, Fin.addCases_left, Fin.addCases_right, star_zero] <;>
    rfl

lemma blockDiag_mul {p q : ℕ+} (a₁ a₂ : CStarMatrix (Fin p) (Fin p) A)
    (b₁ b₂ : CStarMatrix (Fin q) (Fin q) A) :
    blockDiag a₁ b₁ * blockDiag a₂ b₂ = blockDiag (a₁ * a₂) (b₁ * b₂) := by
  ext i j
  change ∑ k : Fin ((p : ℕ) + (q : ℕ)), blockDiag a₁ b₁ i k * blockDiag a₂ b₂ k j =
    blockDiag (a₁ * a₂) (b₁ * b₂) i j
  rw [Fin.sum_univ_add]
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp only [blockDiag_apply, Fin.addCases_left, Fin.addCases_right,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add] <;>
    rfl

lemma blockDiag_nonneg {p q : ℕ+} {a : CStarMatrix (Fin p) (Fin p) A}
    {b : CStarMatrix (Fin q) (Fin q) A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ blockDiag a b := by
  have ha' := posCfc_sqrt_mul_self ha
  have hb' := posCfc_sqrt_mul_self hb
  have h : blockDiag a b =
      star (blockDiag (posCfc (fun t => Real.sqrt (max t 0)) a)
                      (posCfc (fun t => Real.sqrt (max t 0)) b)) *
           (blockDiag (posCfc (fun t => Real.sqrt (max t 0)) a)
                      (posCfc (fun t => Real.sqrt (max t 0)) b)) := by
    rw [blockDiag_star, blockDiag_mul, ha', hb']
  rw [h]
  exact star_mul_self_nonneg _

/-- Direct sum `a ⊕ b = diag(a, b)` in `M_∞(A)_+`. -/
def oplus (a b : PosMat A) : PosMat A :=
  ⟨a.1 + b.1, ⟨blockDiag a.2.1 b.2.1, blockDiag_nonneg a.2.2 b.2.2⟩⟩

/-- The cut-down `(a - ε)_+ := f_ε(a)` via continuous functional calculus, where
`f_ε(t) = max (t - ε) 0`. -/
noncomputable def cutDown (a : PosMat A) (ε : ℝ) : PosMat A :=
  ⟨a.1, ⟨posCfc (fun t : ℝ => max (t - ε) 0) a.2.1,
    posCfc_nonneg ((continuous_id.sub continuous_const).max continuous_const)
      (fun _ => le_max_right _ _) a.2.2⟩⟩

end PosMat

/-- The positive contraction `a_N` viewed in `M_∞(A)_+`. -/
noncomputable def aElemPos (r : ℕ+ → ℕ+) (N : ℕ+) : PosMat (AlgebraA r) :=
  PosMat.ofElem (aElem r N) (aElem_nonneg r N)

/-- Cuntz subequivalence `a ≾ b` on `M_∞(A)_+`: for every `ε > 0`, there exists a
rectangular matrix `x ∈ M_{q, p}(A)` such that `‖x^* b x - a‖ < ε`. -/
def CuntzSubequiv {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a b : PosMat A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : CStarMatrix (Fin b.1) (Fin a.1) A,
    ‖x.conjTranspose * b.2.1 * x - a.2.1‖ < ε

/-- Normalized dimension functions `DF(A)` on a unital C*-algebra `A`. -/
structure DimFunc (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] where
  toFun : PosMat A → ℝ
  nonneg' : ∀ a, 0 ≤ toFun a
  map_zero' : toFun (PosMat.zero A) = 0
  map_one' : toFun (PosMat.one A) = 1
  map_oplus' : ∀ a b, toFun (a.oplus b) = toFun a + toFun b
  mono' : ∀ {a b}, CuntzSubequiv a b → toFun a ≤ toFun b

instance instFunLikeDimFunc {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    FunLike (DimFunc A) (PosMat A) ℝ where
  coe d := d.toFun
  coe_injective d₁ d₂ h := by cases d₁; cases d₂; congr

/-- Topology of pointwise convergence on `DF(A)`. -/
instance instTopologicalSpaceDimFunc {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : TopologicalSpace (DimFunc A) :=
  TopologicalSpace.induced (fun d : DimFunc A => (d : PosMat A → ℝ)) Pi.topologicalSpace

/-- Lower-semicontinuous regularization `d̄(a) := sup_{ε > 0} d((a - ε)_+)`. -/
noncomputable def DimFunc.reg {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (d : DimFunc A) (a : PosMat A) : ℝ :=
  sSup { t : ℝ | ∃ ε : ℝ, 0 < ε ∧ t = d (PosMat.cutDown a ε) }

/-- The subset `LDF(A) ⊆ DF(A)` of lower-semicontinuous normalized dimension functions. -/
def LDF (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Set (DimFunc A) :=
  { d : DimFunc A | ∀ a : PosMat A, d a = d.reg a }

/-- Membership in the algebraic direct sum `⨁_{k ≥ 1} M_∞(B_k)_+ ⊆ M_∞(A)_+`. -/
def InAlgDirectSum {r : ℕ+ → ℕ+} (a : PosMat (AlgebraA r)) : Prop :=
  ∃ M : ℕ+, ∀ i j : Fin a.1,
    (a.2.1 i j).fst = 0 ∧ ∀ k : ℕ+, M < k → ((a.2.1 i j).snd.1 : lp (B r) ∞) k = 0

/-! ### 4. Normalized 2-Quasitraces `QT_1(A)`, Tracial States `T_1(A)`, and `d_τ` -/

/-- A (1-)quasitrace on a unital C*-algebra `A`. -/
def IsQuasitrace {A : Type*} [CStarAlgebra A] (τ : A → ℂ) : Prop :=
  (∀ x : A, τ (star x * x) = τ (x * star x)) ∧
  (∀ x : A, 0 ≤ τ (star x * x)) ∧
  (∀ a b : A, IsSelfAdjoint a → IsSelfAdjoint b →
    τ (a + Complex.I • b) = τ a + Complex.I * τ b) ∧
  (∀ (S : StarSubalgebra ℂ A), IsClosed (S : Set A) →
    (∀ x y : S, x * y = y * x) →
    (∀ x y : S, τ ((x : A) + (y : A)) = τ x + τ y) ∧
    (∀ (c : ℂ) (x : S), τ (c • (x : A)) = c * τ x))

/-- The space `QT_1(A)` of normalized 2-quasitraces on a unital C*-algebra `A`. -/
structure QT1 (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] where
  toFun : A → ℂ
  map_one' : toFun 1 = 1
  isQuasitrace' : IsQuasitrace toFun
  extends_to_M2' : ∃ τ₂ : CStarMatrix (Fin 2) (Fin 2) A → ℂ,
    IsQuasitrace τ₂ ∧ τ₂ 1 = 2 ∧
    ∀ x : A, τ₂ (CStarMatrix.ofMatrix fun i j => if i = 0 ∧ j = 0 then x else 0) = toFun x

instance instFunLikeQT1 {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    FunLike (QT1 A) A ℂ where
  coe τ := τ.toFun
  coe_injective τ₁ τ₂ h := by cases τ₁; cases τ₂; congr

/-- Predicate that a function `τ : A → ℂ` is a tracial state (`τ ∈ T_1(A)`). -/
def IsTracialState {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A → ℂ) : Prop :=
  (∀ x y : A, τ (x + y) = τ x + τ y) ∧
  (∀ (c : ℂ) (x : A), τ (c • x) = c * τ x) ∧
  (∀ x : A, 0 ≤ x → 0 ≤ τ x) ∧
  τ 1 = 1 ∧
  (∀ x y : A, τ (x * y) = τ (y * x))

/-- Unnormalized matrix extension of `τ : A → ℂ` to `M_p(A)` via `τ((a_{ij})) = ∑_i τ(a_{ii})`. -/
def traceMat {A : Type*} (τ : A → ℂ) {p : ℕ+} (M : CStarMatrix (Fin p) (Fin p) A) : ℂ :=
  ∑ i : Fin p, τ (M i i)

/-- The lower-semicontinuous dimension function `d_τ(a) := lim_{n → ∞} τ(a^{1/n})`
associated with `τ : A → ℂ`. -/
noncomputable def dimOfQuasitrace {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A → ℂ) (a : PosMat A) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ =>
    (traceMat τ (posCfc (fun t : ℝ => Real.rpow (max t 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) a.2.1)).re

/-! ### 5. Structural Predicates for Theorem 1.1(i) -/

/-- A unital C*-algebra `A` is nuclear (Choi--Effros / Kirchberg CPAP). -/
def IsNuclear (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ (F : Finset A) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ)
      (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A),
      (∀ x : A, ‖φ x‖ ≤ ‖x‖) ∧
      (∀ y : CStarMatrix (Fin n) (Fin n) ℂ, ‖ψ y‖ ≤ ‖y‖) ∧
      ∀ a ∈ F, ‖ψ (φ a) - a‖ < ε

/-- Irreducibility of a unital *-representation `π : A → B(H)` on a complex Hilbert space `H`. -/
def IsIrreducibleRep {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  Nontrivial H ∧
  ∀ (K : Submodule ℂ H), IsClosed (K : Set H) →
    (∀ a : A, ∀ v ∈ K, π a v ∈ K) → K = ⊥ ∨ K = ⊤

/-- A unital C*-algebra `A` is CCR (liminal, hence Type I): every irreducible
*-representation maps `A` into compact operators. -/
def IsCCR (A : Type) [CStarAlgebra A] : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
    IsIrreducibleRep π → ∀ a : A, IsCompactOperator (π a)

/-- A unital C*-algebra `A` is residually finite-dimensional (RFD): its finite-dimensional
unital *-representations separate points. -/
def IsResiduallyFiniteDimensional (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ a : A, a ≠ 0 → ∃ (d : ℕ) (π : A →⋆ₐ[ℂ] CStarMatrix (Fin d) (Fin d) ℂ), π a ≠ 0

/-- A unital C*-algebra `A` is stably finite: every isometry in `M_p(A)` is unitary. -/
def IsStablyFinite (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ (p : ℕ+) (v : CStarMatrix (Fin p) (Fin p) A), star v * v = 1 → v * star v = 1

/-- A unital C*-algebra `A` is approximately homogeneous (AH): it is the closure of an
increasing sequence of unital C*-subalgebras, each *-isomorphic to a finite direct sum of
homogeneous C*-algebras `C(X_j, M_{d_j}(ℂ))` over finite CW complexes `X_j` (compact,
Hausdorff, metrizable). -/
def IsAH (A : Type) [CStarAlgebra A] : Prop :=
  ∃ A_seq : ℕ → StarSubalgebra ℂ A,
    (∀ m, IsClosed (A_seq m : Set A)) ∧
    Monotone A_seq ∧
    Dense (⋃ m : ℕ, (A_seq m : Set A)) ∧
    ∀ m : ℕ, ∃ (L : ℕ) (X : Fin L → Type)
      (_ : ∀ j, TopologicalSpace (X j))
      (_ : ∀ j, CompactSpace (X j))
      (_ : ∀ j, T2Space (X j))
      (_ : ∀ j, TopologicalSpace.MetrizableSpace (X j))
      (_ : ∀ j, Topology.CWComplex (Set.univ : Set (X j)))
      (_ : ∀ j, Topology.RelCWComplex.Finite (Set.univ : Set (X j)))
      (d : Fin L → ℕ+),
      Nonempty ((A_seq m) ≃⋆ₐ[ℂ] (∀ j : Fin L, C(X j, CStarMatrix (Fin (d j)) (Fin (d j)) ℂ)))

end BlackadarHandelman
