import ChallengeDefs
import BlackadarHandelman.Quasitraces.Monotonicity
import BlackadarHandelman.Quasitraces.Traciality

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra
open BlackadarHandelman
open BlackadarHandelman.Quasitraces

namespace BlackadarHandelman.Quasitraces

/-! ### Part C: Lemma 4.2, Proposition 4.3, and Theorem 1.1(ii) -/

section PartC

variable (r : ℕ+ → ℕ+)

/-- **Lemma 4.2**: `τ(q_k) = τ(e_k) / (r_k + 1)` for every `τ ∈ QT_1(A)` and `k ≥ 1`. -/
theorem qt1_tautProjA (τ : QT1 (AlgebraA r)) (k : ℕ+) :
    τ (tautProjA r k) = τ (unitSummand r k) / ((r k : ℕ) + 1 : ℂ) := by
  have hτ : IsQuasitrace (⇑τ) := τ.isQuasitrace'
  have htr : traceConst r k (tautProj r k) = ((k : ℕ) : ℂ) • (1 : B r k) := by
    ext V i j
    change (Matrix.trace (CStarMatrix.ofMatrix.symm V.1)) * (if i = j then (1 : ℂ) else 0) =
      ((k : ℕ) : ℂ) * (if i = j then (1 : ℂ) else 0)
    rw [V.2.2]
  rw [tautProjA, isQuasitrace_singleA_traceConst_sa r hτ k
    (tautProj_isStarProjection r k).isSelfAdjoint, htr, singleA_smul,
    show singleA r k 1 = unitSummand r k from rfl,
    isQuasitrace_smul_sa hτ _ (unitSummand_isStarProjection r k).isSelfAdjoint]
  change (1 / ((((r k : ℕ) + 1) * (k : ℕ) : ℕ) : ℂ)) * (((k : ℕ) : ℂ) * τ (unitSummand r k)) = _
  have hk_ne : ((k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  push_cast
  field_simp [hk_ne]

private lemma norm_smul_tautProj_le (k : ℕ+) {c : ℝ} (hc : 0 ≤ c) :
    ‖((c : ℂ) • tautProj r k : B r k)‖ ≤ c := by
  refine (ContinuousMap.norm_le _ hc).mpr fun V => ?_
  change ‖(c : ℂ) • V.1‖ ≤ c
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  exact mul_le_of_le_one_right hc (norm_le_one_of_isStarProjection V.2.1)

/-- The explicit `(n + 1)`-th positive root of `aElemI r N` in `IdealI r`. -/
noncomputable def aElemRpowI (N : ℕ+) (n : ℕ) : IdealI r := by
  let p : ℝ := (1 : ℝ) / ((n + 1 : ℕ) : ℝ)
  let f : ∀ k : ℕ+, B r k := fun k =>
    if N ≤ k then ((((1 : ℝ) / (k : ℕ)) ^ p : ℝ) : ℂ) • tautProj r k else 0
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hf_le : ∀ k : ℕ+, ‖f k‖ ≤ ((1 : ℝ) / (k : ℕ)) ^ p := fun k => by
    dsimp [f]
    split_ifs with h
    · exact norm_smul_tautProj_le r k (Real.rpow_nonneg (by positivity) _)
    · exact (ContinuousMap.norm_le _ (Real.rpow_nonneg (by positivity) _)).mpr fun V => by
        change ‖(0 : CStarMatrix _ _ ℂ)‖ ≤ _; rw [norm_zero]; exact Real.rpow_nonneg (by positivity) _
  have hf_lp : Memℓp f ∞ := by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk1 : (1 : ℝ) / (k : ℕ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast k.pos) (by positivity)
    exact (hf_le k).trans (Real.rpow_le_one (by positivity) hk1 hp_pos.le)
  have hf_c0 : Filter.Tendsto (fun k : ℕ+ => ‖f k‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k : ℕ+ => ((1 : ℝ) / (k : ℕ)) ^ p)
      (fun k => norm_nonneg (f k)) hf_le ?_
    have h1 : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) / (m : ℝ)) ^ p) Filter.atTop (𝓝 (0 ^ p)) :=
      (Real.continuousAt_rpow_const 0 p (Or.inr hp_pos.le)).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
    rw [Real.zero_rpow hp_pos.ne'] at h1
    exact h1.comp (Filter.tendsto_atTop_atTop.mpr fun m =>
      ⟨⟨max m 1, by positivity⟩, fun k hk => le_trans (le_max_left m 1) hk⟩)
  exact ⟨⟨f, hf_lp⟩, hf_c0⟩

lemma aElemRpowI_nonneg (N : ℕ+) (n : ℕ) : 0 ≤ aElemRpowI r N n := by
  let a2 := aElemRpowI r N (2 * n + 1)
  have hmul : star a2 * a2 = aElemRpowI r N n := by
    apply Subtype.ext; ext k V i j
    change (star ((a2.1 : lp (B r) ∞) k) * ((a2.1 : lp (B r) ∞) k)) V i j =
      ((aElemRpowI r N n).1 : lp (B r) ∞) k V i j
    simp only [a2, aElemRpowI]
    split_ifs with h
    · have hq := tautProj_isStarProjection r k
      have hm : star (((((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((2 * n + 1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • tautProj r k) *
          (((((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((2 * n + 1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • tautProj r k) =
          ((((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • tautProj r k := by
        rw [star_smul, smul_mul_smul_comm, hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
        congr 1
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        rw [← Real.rpow_add (by positivity)]
        congr 1; push_cast; field_simp; ring
      exact congrArg (fun f : B r k => f V i j) hm
    · simp
  rw [← hmul]; exact star_mul_self_nonneg _

/-- Helper: `m`-th power of `aElemRpowI r N n` in `IdealI r` for `m ≥ 1`. -/
noncomputable def aElemRpowPowI (N : ℕ+) (n m : ℕ) (hm : 0 < m) : IdealI r := by
  let p : ℝ := (m : ℝ) / ((n + 1 : ℕ) : ℝ)
  let f : ∀ k : ℕ+, B r k := fun k =>
    if N ≤ k then ((((1 : ℝ) / (k : ℕ)) ^ p : ℝ) : ℂ) • tautProj r k else 0
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hf_le : ∀ k : ℕ+, ‖f k‖ ≤ ((1 : ℝ) / (k : ℕ)) ^ p := fun k => by
    dsimp [f]
    split_ifs with h
    · exact norm_smul_tautProj_le r k (Real.rpow_nonneg (by positivity) _)
    · exact (ContinuousMap.norm_le _ (Real.rpow_nonneg (by positivity) _)).mpr fun V => by
        change ‖(0 : CStarMatrix _ _ ℂ)‖ ≤ _; rw [norm_zero]; exact Real.rpow_nonneg (by positivity) _
  have hf_lp : Memℓp f ∞ := by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk1 : (1 : ℝ) / (k : ℕ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast k.pos) (by positivity)
    exact (hf_le k).trans (Real.rpow_le_one (by positivity) hk1 hp_pos.le)
  have hf_c0 : Filter.Tendsto (fun k : ℕ+ => ‖f k‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k : ℕ+ => ((1 : ℝ) / (k : ℕ)) ^ p)
      (fun k => norm_nonneg (f k)) hf_le ?_
    have h1 : Filter.Tendsto (fun j : ℕ => ((1 : ℝ) / (j : ℝ)) ^ p) Filter.atTop (𝓝 (0 ^ p)) :=
      (Real.continuousAt_rpow_const 0 p (Or.inr hp_pos.le)).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
    rw [Real.zero_rpow hp_pos.ne'] at h1
    exact h1.comp (Filter.tendsto_atTop_atTop.mpr fun j =>
      ⟨⟨max j 1, by positivity⟩, fun k hk => le_trans (le_max_left j 1) hk⟩)
  exact ⟨⟨f, hf_lp⟩, hf_c0⟩

lemma aElemRpow_pow (N : ℕ+) (n : ℕ) :
    (Unitization.inr (aElemRpowI r N n) : AlgebraA r) ^ (n + 1) = aElem r N := by
  have hpow : ∀ m : ℕ, (hm : 0 < m) →
      (Unitization.inr (aElemRpowI r N n) : AlgebraA r) ^ m =
      Unitization.inr (aElemRpowPowI r N n m hm) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp only [Nat.zero_add, pow_one]; congr 1
        refine idealI_ext r fun k => ?_
        change (if N ≤ k then ((((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • tautProj r k else 0) =
          if N ≤ k then ((((1 : ℝ) / (k : ℕ)) ^ (((1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • tautProj r k else 0
        rw [Nat.cast_one]
      · rw [pow_succ, ih hm', ← Unitization.inr_mul]
        congr 1; apply Subtype.ext; ext k V i j
        change (((aElemRpowPowI r N n m hm').1 : lp (B r) ∞) k * ((aElemRpowI r N n).1 : lp (B r) ∞) k) V i j =
          ((aElemRpowPowI r N n (m + 1) hm).1 : lp (B r) ∞) k V i j
        simp only [aElemRpowPowI, aElemRpowI]
        split_ifs with h
        · have hq := tautProj_isStarProjection r k
          have hm1 : ((((1 : ℝ) / (k : ℕ)) ^ ((m : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • tautProj r k *
              (((((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • tautProj r k) =
              ((((1 : ℝ) / (k : ℕ)) ^ (((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • tautProj r k := by
            rw [smul_mul_smul_comm, hq.isIdempotentElem.eq]; congr 1
            rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]; congr 2; push_cast; ring
          exact congrArg (fun f : B r k => f V i j) hm1
        · simp
  rw [hpow (n + 1) (Nat.succ_pos n)]
  dsimp only [aElem]; congr 1; apply Subtype.ext; ext k V i j
  change ((aElemRpowPowI r N n (n + 1) (Nat.succ_pos n)).1 : lp (B r) ∞) k V i j =
    ((aElemI r N).1 : lp (B r) ∞) k V i j
  simp only [aElemRpowPowI, aElemI]
  split_ifs with h
  · rw [div_self (by positivity), Real.rpow_one]; push_cast; rfl
  · rfl

lemma posCfc_rpow_aElem (N : ℕ+) (n : ℕ) :
    posCfc (fun t : ℝ => Real.rpow (max t 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) (aElem r N) =
      Unitization.inr (aElemRpowI r N n) := by
  let b : AlgebraA r := Unitization.inr (aElemRpowI r N n)
  have hb_nn : 0 ≤ b := Unitization.inr_nonneg _ (aElemRpowI_nonneg r N n)
  have hb_pow : b ^ (n + 1) = aElem r N := aElemRpow_pow r N n
  have hnorm : IsStarNormal b := hb_nn.isSelfAdjoint.isStarNormal
  have hpow_cfc : b ^ (n + 1) = cfc (fun z : ℂ => z ^ (n + 1)) b := by
    rw [cfc_pow_id (R := ℂ) b (n + 1)]
  rw [← hb_pow, hpow_cfc]
  unfold posCfc
  have hcont_f : ContinuousOn (fun z : ℂ => (Real.rpow (max z.re 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℂ))
      ((fun z : ℂ => z ^ (n + 1)) '' spectrum ℂ b) :=
    (Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const (by positivity)).comp
        ((continuous_id.max continuous_const).comp Complex.continuous_re))).continuousOn
  have hcont_g : ContinuousOn (fun z : ℂ => z ^ (n + 1)) (spectrum ℂ b) :=
    (continuous_pow (n + 1)).continuousOn
  rw [← cfc_comp (R := ℂ) _ _ b hnorm hcont_f hcont_g]
  calc cfc ((fun z : ℂ => (Real.rpow (max z.re 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℂ)) ∘
        fun z : ℂ => z ^ (n + 1)) b
      = cfc (id : ℂ → ℂ) b := by
        refine cfc_congr fun z hz => ?_
        have hz' := Complex.nonneg_iff.mp (spectrum_nonneg_of_nonneg hb_nn hz)
        have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hz'.2.symm
        simp only [Function.comp_apply, id_eq]
        rw [hz_eq, ← Complex.ofReal_pow, Complex.ofReal_re,
          max_eq_left (pow_nonneg hz'.1 (n + 1)), ← Real.rpow_natCast]
        change (((z.re ^ ((n + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) = (z.re : ℂ)
        rw [← Real.rpow_mul hz'.1, mul_one_div_cancel (by positivity), Real.rpow_one]
    _ = b := cfc_id' ℂ b

/-- For any `τ : QT1 (AlgebraA r)`, the weights `(τ (unitSummand r k)).re` are nonnegative and summable with sum ≤ 1. -/
lemma qt1_unitSummand_summable (τ : QT1 (AlgebraA r)) :
    Summable (fun k : ℕ+ => (τ (unitSummand r k)).re) ∧
    (∑' k : ℕ+, (τ (unitSummand r k)).re) ≤ 1 := by
  have hτ : IsQuasitrace (⇑τ) := τ.isQuasitrace'
  have hτ1 : τ 1 = 1 := τ.map_one'
  have hlin := qt1_isTracialState r τ
  have hnn : ∀ k : ℕ+, 0 ≤ (τ (unitSummand r k)).re := fun k =>
    isQuasitrace_re_nonneg_of_nonneg hτ (unitSummand_isStarProjection r k).nonneg
  have hsum_add : ∀ s : Finset ℕ+, τ (∑ k ∈ s, unitSummand r k) = ∑ k ∈ s, τ (unitSummand r k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [isQuasitrace_zero hτ]
    | @insert a s' ha ih => rw [Finset.sum_insert ha, hlin.1, ih, Finset.sum_insert ha]
  have hfin : ∀ s : Finset ℕ+, (∑ k ∈ s, (τ (unitSummand r k)).re) ≤ 1 := fun s => by
    have hproj : IsStarProjection (1 - ∑ k ∈ s, unitSummand r k) := by
      have hsum_proj : IsStarProjection (∑ k ∈ s, unitSummand r k) := by
        refine ⟨?_, isSelfAdjoint_sum s _ fun k _ => (unitSummand_isStarProjection r k).isSelfAdjoint⟩
        change (∑ k ∈ s, unitSummand r k) * (∑ j ∈ s, unitSummand r j) = ∑ k ∈ s, unitSummand r k
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single k]
        · exact (unitSummand_isStarProjection r k).isIdempotentElem.eq
        · intro j _ hjk; exact singleA_mul_ne r (Ne.symm hjk) 1 1
        · intro hkn; exact absurd hk hkn
      refine ⟨?_, (IsSelfAdjoint.one _).sub hsum_proj.isSelfAdjoint⟩
      change (1 - ∑ k ∈ s, unitSummand r k) * (1 - ∑ k ∈ s, unitSummand r k) = 1 - ∑ k ∈ s, unitSummand r k
      rw [sub_mul, one_mul, mul_sub, mul_one, hsum_proj.isIdempotentElem.eq]; abel
    have h0 : 0 ≤ (τ (1 - ∑ k ∈ s, unitSummand r k)).re :=
      isQuasitrace_re_nonneg_of_nonneg hτ hproj.nonneg
    have hsub : τ (1 - ∑ k ∈ s, unitSummand r k) = 1 - ∑ k ∈ s, τ (unitSummand r k) := by
      have h1 : τ (1 - ∑ k ∈ s, unitSummand r k) + τ (∑ k ∈ s, unitSummand r k) = τ 1 := by
        rw [← hlin.1, sub_add_cancel]
      rw [hsum_add s, hτ1] at h1
      exact eq_sub_of_add_eq h1
    rw [hsub, Complex.sub_re, Complex.one_re, Complex.re_sum] at h0
    linarith
  have hsumm : Summable (fun k : ℕ+ => (τ (unitSummand r k)).re) :=
    summable_of_sum_le hnn hfin
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin⟩

/-- Exact series expansion of `(τ (Unitization.inr (aElemRpowI r N n))).re`. -/
lemma qt1_aElemRpow_tsum (τ : QT1 (AlgebraA r)) (N : ℕ+) (n : ℕ) :
    HasSum (fun k : ℕ+ => if N ≤ k then
        ((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ((τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ)) else 0)
      (τ (Unitization.inr (aElemRpowI r N n))).re := by
  have hτ : IsQuasitrace (⇑τ) := τ.isQuasitrace'
  have hlin := qt1_isTracialState r τ
  let x : AlgebraA r := Unitization.inr (aElemRpowI r N n)
  let g : ℕ+ → ℝ := fun k => if N ≤ k then
      ((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        ((τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ)) else 0
  have hgnn : ∀ k, 0 ≤ g k := fun k => by
    dsimp [g]; split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (div_nonneg (isQuasitrace_re_nonneg_of_nonneg hτ
          (unitSummand_isStarProjection r k).nonneg) (by positivity))
    · exact le_rfl
  have hgle : ∀ k, g k ≤ (τ (unitSummand r k)).re := fun k => by
    dsimp [g]; split_ifs
    · have hk1 : (1 : ℝ) / (k : ℕ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast k.pos) (by positivity)
      have hrp : ((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one (by positivity) hk1 (by positivity)
      have hdiv : (τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ) ≤ (τ (unitSummand r k)).re :=
        div_le_self (isQuasitrace_re_nonneg_of_nonneg hτ
          (unitSummand_isStarProjection r k).nonneg) (by exact_mod_cast Nat.le_add_left 1 (r k : ℕ))
      exact le_trans (mul_le_of_le_one_left (div_nonneg (isQuasitrace_re_nonneg_of_nonneg hτ
        (unitSummand_isStarProjection r k).nonneg) (by positivity)) hrp) hdiv
    · exact isQuasitrace_re_nonneg_of_nonneg hτ (unitSummand_isStarProjection r k).nonneg
  have hsumm : Summable g := (qt1_unitSummand_summable r τ).1.of_nonneg_of_le hgnn hgle
  have hsum_τ_fin : ∀ s : Finset ℕ+,
      τ (∑ k ∈ s, singleA r k ((x.snd.1 : lp (B r) ∞) k)) =
        ∑ k ∈ s, τ (singleA r k ((x.snd.1 : lp (B r) ∞) k)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [isQuasitrace_zero hτ]
    | @insert a s' ha ih => rw [Finset.sum_insert ha, hlin.1, ih, Finset.sum_insert ha]
  have hpart : ∀ M : ℕ, (τ (truncA r M x)).re = ∑ k ∈ finPNat M, g k := fun M => by
    rw [truncA_eq_add_sum]
    have hfst0 : x.fst = 0 := rfl
    rw [hfst0, zero_smul, zero_add, hsum_τ_fin, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (τ (singleA r k (if N ≤ k then
        ((((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • tautProj r k else 0))).re = g k
    dsimp [g]
    split_ifs with hNk
    · rw [← Complex.coe_smul, singleA_smul r k ((((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) (tautProj r k),
        hlin.2.1, show singleA r k (tautProj r k) = tautProjA r k from rfl, qt1_tautProjA r τ k]
      have hdiv_re : (τ (unitSummand r k) / ((r k : ℕ) + 1 : ℂ)).re =
          (τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ) := by
        have : ((r k : ℕ) + 1 : ℂ) = (((r k : ℕ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.div_ofReal_re]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hdiv_re]
    · rw [singleA_zero, isQuasitrace_zero hτ, Complex.zero_re]
  have hlim1 : Filter.Tendsto (fun M => ∑ k ∈ finPNat M, g k) Filter.atTop (𝓝 (τ x).re) := by
    simp_rw [← hpart]
    exact (Complex.continuous_re.tendsto _).comp
      (((isQuasitrace_continuous hτ).tendsto x).comp (tendsto_truncA r x))
  have hlim2 : Filter.Tendsto (fun M => ∑ k ∈ finPNat M, g k) Filter.atTop (𝓝 (∑' k, g k)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhs := hsumm.hasSum
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhs
    obtain ⟨s, hs⟩ := hhs ε hε
    let M0 : ℕ := if hne : s.Nonempty then (s.max' hne : ℕ) else 0
    refine ⟨M0, fun M hM => hs (finPNat M) fun k hk => ?_⟩
    rw [mem_finPNat]
    have hne : s.Nonempty := ⟨k, hk⟩
    have hle : (k : ℕ) ≤ (s.max' hne : ℕ) := Finset.le_max' s k hk
    have hM0 : M0 = (s.max' hne : ℕ) := by simp [M0, hne]
    omega
  have htsum_eq : (τ x).re = ∑' k, g k := tendsto_nhds_unique hlim1 hlim2
  change HasSum g (τ x).re
  rw [htsum_eq]
  exact hsumm.hasSum

/-- Continuity of the 1×1 matrix embedding `CStarMatrix.toOneByOne`. -/
private lemma continuous_toOneByOne {A : Type*} [CStarAlgebra A] :
    Continuous (CStarMatrix.toOneByOne (Fin 1) ℂ A) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_id

/-- **Proposition 4.3 (Exact Formula)**: `d_τ(a_N) = ∑_{k ≥ N} τ(e_k) / (r_k + 1)`. -/
theorem qt1_hasSum_dimOfQuasitrace (τ : QT1 (AlgebraA r)) (N : ℕ+) :
    HasSum (fun k : ℕ+ => if N ≤ k then
        (τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ) else 0)
      (dimOfQuasitrace τ (aElemPos r N)) := by
  have hτ : IsQuasitrace (⇑τ) := τ.isQuasitrace'
  let f : ℕ+ → ℝ := fun k => if N ≤ k then (τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ) else 0
  have hf_nn : ∀ k, 0 ≤ f k := fun k => by
    dsimp [f]; split_ifs
    · exact div_nonneg (isQuasitrace_re_nonneg_of_nonneg hτ
        (unitSummand_isStarProjection r k).nonneg) (by positivity)
    · exact le_rfl
  have hf_le : ∀ k, f k ≤ (τ (unitSummand r k)).re := fun k => by
    dsimp [f]; split_ifs
    · exact div_le_self (isQuasitrace_re_nonneg_of_nonneg hτ
        (unitSummand_isStarProjection r k).nonneg) (by exact_mod_cast Nat.le_add_left 1 (r k : ℕ))
    · exact isQuasitrace_re_nonneg_of_nonneg hτ (unitSummand_isStarProjection r k).nonneg
  have hsumm_f : Summable f := (qt1_unitSummand_summable r τ).1.of_nonneg_of_le hf_nn hf_le
  have hseq_eq : ∀ n : ℕ,
      (traceMat τ (posCfc (fun t : ℝ => Real.rpow (max t 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)))
        (aElemPos r N).2.1)).re = (τ (Unitization.inr (aElemRpowI r N n))).re := fun n => by
    let e := CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r)
    have hmap : posCfc (fun t : ℝ => Real.rpow (max t 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)))
        (e (aElem r N)) =
        e (posCfc (fun t : ℝ => Real.rpow (max t 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) (aElem r N)) := by
      unfold posCfc
      have hcont : ContinuousOn (fun z : ℂ => (Real.rpow (max z.re 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℂ))
          (spectrum ℂ (aElem r N)) :=
        (Complex.continuous_ofReal.comp
          ((Real.continuous_rpow_const (by positivity)).comp
            ((continuous_id.max continuous_const).comp Complex.continuous_re))).continuousOn
      have hnorm : IsStarNormal (aElem r N) := (aElem_nonneg r N).isSelfAdjoint.isStarNormal
      exact (e.toStarAlgHom.map_cfc _ (aElem r N) hcont continuous_toOneByOne).symm
    change (∑ i : Fin 1, τ (posCfc (fun t : ℝ => Real.rpow (max t 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)))
      (e (aElem r N)) i i)).re = _
    rw [Fin.sum_univ_one, hmap, posCfc_rpow_aElem r N n]
    rfl
  have htend : Filter.Tendsto (fun n : ℕ =>
      (traceMat τ (posCfc (fun t : ℝ => Real.rpow (max t 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)))
        (aElemPos r N).2.1)).re) Filter.atTop (𝓝 (∑' k, f k)) := by
    simp_rw [hseq_eq]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhs := hsumm_f.hasSum
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhs
    obtain ⟨s, hs⟩ := hhs (ε / 3) (by positivity)
    have htail : (∑' k, f k) - ∑ k ∈ s, f k < ε / 3 := by
      have h1 := hs s (le_refl s)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsumm_f.sum_le_tsum s fun _ _ => hf_nn _))] at h1
      linarith
    have hfin_lim : Filter.Tendsto (fun n : ℕ => ∑ k ∈ s,
        (if N ≤ k then ((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ((τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ)) else 0)) Filter.atTop (𝓝 (∑ k ∈ s, f k)) := by
      refine tendsto_finsetSum s fun k _ => ?_
      dsimp [f]; split_ifs
      · have hpow : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)))
            Filter.atTop (𝓝 (((1 : ℝ) / (k : ℕ)) ^ (0 : ℝ))) :=
          (Real.continuousAt_const_rpow (by positivity)).tendsto.comp
            (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [Real.rpow_zero] at hpow
        simpa using hpow.mul_const ((τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ))
      · exact tendsto_const_nhds
    rw [Metric.tendsto_atTop] at hfin_lim
    obtain ⟨M, hM⟩ := hfin_lim (ε / 3) (by positivity)
    refine ⟨M, fun n hn => ?_⟩
    let gn : ℕ+ → ℝ := fun k => if N ≤ k then
        ((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ((τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ)) else 0
    have hgn_hs := qt1_aElemRpow_tsum r τ N n
    have hgn_eq : (τ (Unitization.inr (aElemRpowI r N n))).re = ∑' k, gn k := hgn_hs.tsum_eq.symm
    have hgn_le : ∀ k, gn k ≤ f k := fun k => by
      dsimp [gn, f]; split_ifs
      · have hk1 : (1 : ℝ) / (k : ℕ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast k.pos) (by positivity)
        have hrp : ((1 : ℝ) / (k : ℕ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ 1 :=
          Real.rpow_le_one (by positivity) hk1 (by positivity)
        exact mul_le_of_le_one_left (div_nonneg (isQuasitrace_re_nonneg_of_nonneg hτ
          (unitSummand_isStarProjection r k).nonneg) (by positivity)) hrp
      · exact le_rfl
    have hgn_nn : ∀ k, 0 ≤ gn k := fun k => by
      dsimp [gn]; split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (div_nonneg (isQuasitrace_re_nonneg_of_nonneg hτ
            (unitSummand_isStarProjection r k).nonneg) (by positivity))
      · exact le_rfl
    have hdiff_tail : (∑' k, gn k) - ∑ k ∈ s, gn k ≤ (∑' k, f k) - ∑ k ∈ s, f k := by
      have h1 : (∑' k, gn k) - ∑ k ∈ s, gn k = ∑' k : {k // k ∉ s}, gn k := by
        rw [← hgn_hs.summable.sum_add_tsum_subtype_compl s]; ring
      have h2 : (∑' k, f k) - ∑ k ∈ s, f k = ∑' k : {k // k ∉ s}, f k := by
        rw [← hsumm_f.sum_add_tsum_subtype_compl s]; ring
      rw [h1, h2]
      exact (hgn_hs.summable.subtype _).tsum_le_tsum (fun k => hgn_le k.1) (hsumm_f.subtype _)
    have hgn_tail_nn : 0 ≤ (∑' k, gn k) - ∑ k ∈ s, gn k :=
      sub_nonneg.mpr (hgn_hs.summable.sum_le_tsum s fun _ _ => hgn_nn _)
    have hf_tail_nn : 0 ≤ (∑' k, f k) - ∑ k ∈ s, f k :=
      sub_nonneg.mpr (hsumm_f.sum_le_tsum s fun _ _ => hf_nn _)
    have hfin_dist := hM n hn
    rw [Real.dist_eq] at hfin_dist ⊢
    rw [hgn_eq]
    have hsplit_abs : (∑' k, gn k) - (∑' k, f k) =
        ((∑' k, gn k) - ∑ k ∈ s, gn k) - ((∑' k, f k) - ∑ k ∈ s, f k) +
        ((∑ k ∈ s, gn k) - ∑ k ∈ s, f k) := by ring
    rw [hsplit_abs]
    calc |((∑' k, gn k) - ∑ k ∈ s, gn k) - ((∑' k, f k) - ∑ k ∈ s, f k) +
            ((∑ k ∈ s, gn k) - ∑ k ∈ s, f k)|
        ≤ |((∑' k, gn k) - ∑ k ∈ s, gn k) - ((∑' k, f k) - ∑ k ∈ s, f k)| +
            |(∑ k ∈ s, gn k) - ∑ k ∈ s, f k| := abs_add_le _ _
      _ ≤ (|(∑' k, gn k) - ∑ k ∈ s, gn k| + |(∑' k, f k) - ∑ k ∈ s, f k|) +
            |(∑ k ∈ s, gn k) - ∑ k ∈ s, f k| := by gcongr; exact abs_sub _ _
      _ < (ε / 3 + ε / 3) + ε / 3 := by
            rw [abs_of_nonneg hgn_tail_nn, abs_of_nonneg hf_tail_nn]
            linarith
      _ = ε := by ring
  rw [dimOfQuasitrace, htend.limUnder_eq]
  exact hsumm_f.hasSum

/-- **Proposition 4.3 (Supremum Bound)**: `d_τ(a_N) ≤ sup_{k ≥ N} 1 / (r_k + 1)`. -/
theorem qt1_dimOfQuasitrace_le_sSup (τ : QT1 (AlgebraA r)) (N : ℕ+) :
    dimOfQuasitrace τ (aElemPos r N) ≤
      sSup ((fun k : ℕ+ => (1 : ℝ) / ((r k : ℕ) + 1 : ℝ)) '' {k : ℕ+ | N ≤ k}) := by
  let S := sSup ((fun k : ℕ+ => (1 : ℝ) / ((r k : ℕ) + 1 : ℝ)) '' {k : ℕ+ | N ≤ k})
  have hbdd : BddAbove ((fun k : ℕ+ => (1 : ℝ) / ((r k : ℕ) + 1 : ℝ)) '' {k : ℕ+ | N ≤ k}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, _, rfl⟩
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_left 1 (r k : ℕ)) (by positivity)
  have hS_nn : 0 ≤ S := by
    have hmem : (1 : ℝ) / ((r N : ℕ) + 1 : ℝ) ∈
        (fun k : ℕ+ => (1 : ℝ) / ((r k : ℕ) + 1 : ℝ)) '' {k : ℕ+ | N ≤ k} :=
      ⟨N, show N ≤ N from le_rfl, rfl⟩
    exact le_trans (by positivity) (le_csSup hbdd hmem)
  have hhs := qt1_hasSum_dimOfQuasitrace r τ N
  obtain ⟨hsumm_e, htsum_e⟩ := qt1_unitSummand_summable r τ
  have hterm_le : ∀ k : ℕ+, (if N ≤ k then (τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ) else 0) ≤
      S * (τ (unitSummand r k)).re := fun k => by
    have he_nn := isQuasitrace_re_nonneg_of_nonneg τ.isQuasitrace'
      (unitSummand_isStarProjection r k).nonneg
    split_ifs with hNk
    · have hleS : (1 : ℝ) / ((r k : ℕ) + 1 : ℝ) ≤ S := le_csSup hbdd ⟨k, hNk, rfl⟩
      calc (τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ)
          = (1 / ((r k : ℕ) + 1 : ℝ)) * (τ (unitSummand r k)).re := by ring
        _ ≤ S * (τ (unitSummand r k)).re := mul_le_mul_of_nonneg_right hleS he_nn
    · exact mul_nonneg hS_nn he_nn
  calc dimOfQuasitrace τ (aElemPos r N)
      = ∑' k : ℕ+, (if N ≤ k then (τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ) else 0) :=
          hhs.tsum_eq.symm
    _ ≤ ∑' k : ℕ+, S * (τ (unitSummand r k)).re :=
          hhs.summable.tsum_le_tsum hterm_le (hsumm_e.mul_left S)
    _ = S * ∑' k : ℕ+, (τ (unitSummand r k)).re := tsum_mul_left
    _ ≤ S * 1 := mul_le_mul_of_nonneg_left htsum_e hS_nn
    _ = S := mul_one S

/-- **Theorem 1.1(ii)** matching the second conjunct of `BlackadarHandelman.theorem_1_1` verbatim. -/
theorem theorem_1_1_ii (r : ℕ+ → ℕ+) :
    ∀ τ : QT1 (AlgebraA r),
      IsTracialState τ ∧
      ∀ N : ℕ+,
        HasSum (fun k : ℕ+ => if N ≤ k then
            (τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ) else 0)
          (dimOfQuasitrace τ (aElemPos r N)) ∧
        dimOfQuasitrace τ (aElemPos r N) ≤
          sSup ((fun k : ℕ+ => (1 : ℝ) / ((r k : ℕ) + 1 : ℝ)) '' {k : ℕ+ | N ≤ k}) :=
  fun τ => ⟨qt1_isTracialState r τ, fun N =>
    ⟨qt1_hasSum_dimOfQuasitrace r τ N, qt1_dimOfQuasitrace_le_sSup r τ N⟩⟩

end PartC

end BlackadarHandelman.Quasitraces
