import ChallengeDefs
import BlackadarHandelman.CuntzBasics
import BlackadarHandelman.Quasitraces
import BlackadarHandelman.LdfQuasitrace
import BlackadarHandelman.SingularDimFunc.ObstructionAndRank
import BlackadarHandelman.SingularDimFunc.HahnBanach
import BlackadarHandelman.SingularDimFunc.CutDownHelpers
import Mathlib.Analysis.Matrix.Spectrum

open scoped ComplexOrder ENNReal NNReal Topology CStarAlgebra Matrix BigOperators

namespace BlackadarHandelman

section Proposition54

private lemma unitization_fst_sum {r : ℕ+ → ℕ+} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → AlgebraA r) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Unitization.fst_add, ih]

private lemma unitization_snd_sum {r : ℕ+ → ℕ+} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → AlgebraA r) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Unitization.snd_add, ih]

private lemma cstarMatrix_sum_apply {A : Type*} [Ring A] {p : ℕ+} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → CStarMatrix (Fin p) (Fin p) A) (r' s' : Fin p) :
    (∑ i ∈ s, g i) r' s' = ∑ i ∈ s, (g i) r' s' := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a) r' s' + (∑ x ∈ s, g x) r' s' = _
    rw [ih]

private lemma truncProj_fst (r : ℕ+ → ℕ+) (K : ℕ+) : (truncProj r K).fst = 0 := by
  dsimp [truncProj]
  rw [unitization_fst_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  simp [unitSummand, singleA]

private lemma truncProj_snd (r : ℕ+ → ℕ+) (K k : ℕ+) :
    ((truncProj r K).snd.1 : lp (B r) ∞) k = if k ≤ K then 1 else 0 := by
  dsimp [truncProj, unitSummand, singleA]
  have hsum_snd : (∑ m ∈ Quasitraces.finPNat K, (Unitization.inr (singleI r m 1) : AlgebraA r)).snd =
      ∑ m ∈ Quasitraces.finPNat K, singleI r m 1 := by
    rw [unitization_snd_sum]; rfl
  rw [hsum_snd]
  have hcoe : ∀ (s : Finset ℕ+), ((∑ m ∈ s, singleI r m (1 : B r m)).1 : lp (B r) ∞) k =
      ∑ m ∈ s, (singleI r m 1).1 k := by
    intro s; induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [hcoe]
  by_cases hkK : k ≤ K
  · rw [if_pos hkK, Finset.sum_eq_single k]
    · exact Quasitraces.singleI_apply_self r k 1
    · intro m _ hmk; exact Quasitraces.singleI_apply_ne r (Ne.symm hmk) 1
    · intro h; exact absurd (Quasitraces.mem_finPNat.mpr hkK) h
  · rw [if_neg hkK]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmk : m ≠ k := fun h => hkK (h ▸ Quasitraces.mem_finPNat.mp hm)
    exact Quasitraces.singleI_apply_ne r (Ne.symm hmk) 1

private lemma one_sub_truncProj_isStarProjection (r : ℕ+ → ℕ+) (K : ℕ+) :
    IsStarProjection (1 - truncProj r K) := by
  have hP := truncProj_isStarProjection r K
  refine ⟨?_, ?_⟩
  · change (1 - truncProj r K) * (1 - truncProj r K) = 1 - truncProj r K
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hP.isIdempotentElem]; abel
  · rw [IsSelfAdjoint, star_sub, star_one, hP.isSelfAdjoint.star_eq]

private lemma one_sub_truncProj_comm (r : ℕ+ → ℕ+) (K : ℕ+) (x : AlgebraA r) :
    (1 - truncProj r K) * x = x * (1 - truncProj r K) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, truncProj_comm]

private lemma truncProj_mul_inAlgDirectSum (r : ℕ+ → ℕ+) {p : ℕ+} (K : ℕ+)
    (X : CStarMatrix (Fin p) (Fin p) (AlgebraA r))
    (hX : 0 ≤ scalarMat p (truncProj r K) * X) :
    InAlgDirectSum ⟨p, scalarMat p (truncProj r K) * X, hX⟩ := by
  refine ⟨K, fun i j => ?_⟩
  dsimp only
  have hentry : (scalarMat p (truncProj r K) * X) i j = truncProj r K * X i j := by
    rw [scalarMat_mul]; rfl
  rw [hentry]
  constructor
  · change (truncProj r K).fst * (X i j).fst = 0; rw [truncProj_fst r K, zero_mul]
  · intro k hk
    have hP0 : ((truncProj r K).snd.1 : lp (B r) ∞) k = 0 := by
      rw [truncProj_snd r K k, if_neg (not_le.mpr hk)]
    change (truncProj r K).fst • ((X i j).snd.1 : lp (B r) ∞) k +
        (X i j).fst • ((truncProj r K).snd.1 : lp (B r) ∞) k +
        ((truncProj r K).snd.1 : lp (B r) ∞) k * ((X i j).snd.1 : lp (B r) ∞) k = 0
    rw [truncProj_fst r K, hP0]
    ext V a b; simp

private lemma tail_norm_small (r : ℕ+ → ℕ+) {p : ℕ+}
    (b : CStarMatrix (Fin p) (Fin p) (AlgebraA r))
    (hb_fst : ∀ i j : Fin p, (b i j).fst = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ+, ‖scalarMat p (1 - truncProj r K) * b * scalarMat p (1 - truncProj r K)‖ ≤ δ := by
  have h_entry : ∀ i j : Fin p, ∃ K_ij : ℕ+, ∀ k : ℕ+, K_ij < k →
      ‖((b i j).snd.1 : lp (B r) ∞) k‖ ≤ δ / ((p : ℕ) : ℝ) ^ 2 := by
    intro i j
    have htend := (b i j).snd.2
    have hpos : 0 < δ / ((p : ℕ) : ℝ) ^ 2 := by positivity
    have hev := Filter.Tendsto.eventually htend (Metric.ball_mem_nhds 0 hpos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K_ij, hK⟩ := hev
    refine ⟨K_ij, fun k hk => ?_⟩
    have hball := hK k hk.le
    generalize ((b i j).snd.1 : lp (B r) ∞) k = x at hball ⊢
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] at hball
    exact hball.le
  choose K_ij hK_ij using h_entry
  let K : ℕ+ := Finset.univ.sup (fun idx : Fin p × Fin p => K_ij idx.1 idx.2)
  refine ⟨K, ?_⟩
  let Q := scalarMat p (1 - truncProj r K)
  have hQ_proj := one_sub_truncProj_isStarProjection r K
  have hQ_comm := one_sub_truncProj_comm r K
  have hQbQ : Q * b * Q = CStarMatrix.ofMatrix fun i j => (1 - truncProj r K) * b i j := by
    rw [scalarMat_mul, mul_scalarMat]
    refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
    change ((1 - truncProj r K) * b i j) * (1 - truncProj r K) = (1 - truncProj r K) * b i j
    rw [mul_assoc, ← hQ_comm (b i j), ← mul_assoc, hQ_proj.isIdempotentElem]
  have hnorm_sum : ‖Q * b * Q‖ ≤ ∑ i : Fin p, ∑ j : Fin p, ‖(Q * b * Q) i j‖ := by
    let E_mat : Fin p → Fin p → AlgebraA r → CStarMatrix (Fin p) (Fin p) (AlgebraA r) :=
      fun i j x => CStarMatrix.ofMatrix fun r' s' => if r' = i ∧ s' = j then x else 0
    have hdecomp : Q * b * Q = ∑ i : Fin p, ∑ j : Fin p, E_mat i j ((Q * b * Q) i j) := by
      refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun r' s' => ?_)
      change (Q * b * Q) r' s' = (∑ i : Fin p, ∑ j : Fin p, E_mat i j ((Q * b * Q) i j)) r' s'
      rw [cstarMatrix_sum_apply]
      conv_rhs => arg 2; ext i; rw [cstarMatrix_sum_apply]
      rw [Finset.sum_eq_single r']
      · rw [Finset.sum_eq_single s']
        · change (Q * b * Q) r' s' = if r' = r' ∧ s' = s' then (Q * b * Q) r' s' else 0
          simp
        · intro j _ hjs
          change (if r' = r' ∧ s' = j then (Q * b * Q) r' j else 0) = 0
          simp [Ne.symm hjs]
        · intro h; exact absurd (Finset.mem_univ s') h
      · intro i _ hir
        refine Finset.sum_eq_zero fun j _ => ?_
        change (if r' = i ∧ s' = j then (Q * b * Q) i j else 0) = 0
        simp [Ne.symm hir]
      · intro h; exact absurd (Finset.mem_univ r') h
    have hE_norm : ∀ i j x, ‖E_mat i j x‖ ≤ ‖x‖ := by
      intro i j x
      have hsq : (E_mat i j x).conjTranspose * E_mat i j x = E_mat j j (star x * x) := by
        refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun r' s' => ?_)
        change ∑ l : Fin p, star (if l = i ∧ r' = j then x else 0) * (if l = i ∧ s' = j then x else 0) =
          if r' = j ∧ s' = j then star x * x else 0
        rw [Finset.sum_eq_single i]
        · by_cases hr : r' = j <;> by_cases hs : s' = j <;> simp [hr, hs]
        · intro l _ hli; simp [hli]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hdiag_norm : ‖E_mat j j (star x * x)‖ ≤ ‖star x * x‖ := by
        let φ_j : AlgebraA r →⋆ₐ[ℂ] CStarMatrix (Fin p) (Fin p) (AlgebraA r) :=
          { toFun := fun y => CStarMatrix.ofMatrix fun r' s' => if r' = s' then y else 0
            map_one' := by
              refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun r' s' => ?_)
              change (if r' = s' then (1 : AlgebraA r) else 0) = if r' = s' then 1 else 0
              rfl
            map_mul' := fun y z => by
              refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun r' s' => ?_)
              change (if r' = s' then y * z else 0) =
                ∑ l : Fin p, (if r' = l then y else 0) * (if l = s' then z else 0)
              rw [Finset.sum_eq_single r']
              · by_cases h : r' = s' <;> simp [h]
              · intro l _ hl; simp [Ne.symm hl]
              · intro h; exact absurd (Finset.mem_univ r') h
            map_zero' := by
              refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun r' s' => ?_)
              change (if r' = s' then (0 : AlgebraA r) else 0) = 0
              simp
            map_add' := fun y z => by
              refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun r' s' => ?_)
              change (if r' = s' then y + z else 0) =
                (if r' = s' then y else 0) + (if r' = s' then z else 0)
              split_ifs <;> simp
            commutes' := fun c => by
              rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
              refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun r' s' => ?_)
              change (if r' = s' then c • (1 : AlgebraA r) else 0) =
                c • (if r' = s' then (1 : AlgebraA r) else 0)
              split_ifs <;> simp
            map_star' := fun y => by
              refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun r' s' => ?_)
              change (if r' = s' then star y else 0) = star (if s' = r' then y else 0)
              by_cases h : r' = s'
              · subst h; simp
              · rw [if_neg h, if_neg (Ne.symm h), star_zero] }
        let P_j : CStarMatrix (Fin p) (Fin p) (AlgebraA r) := E_mat j j 1
        have hPj_proj : IsStarProjection P_j := by
          constructor
          · refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun r' s' => ?_)
            change ∑ l : Fin p, (if r' = j ∧ l = j then (1 : AlgebraA r) else 0) *
                (if l = j ∧ s' = j then 1 else 0) = if r' = j ∧ s' = j then 1 else 0
            rw [Finset.sum_eq_single j]
            · by_cases hr : r' = j <;> by_cases hs : s' = j <;> simp [hr, hs]
            · intro l _ hlj; simp [hlj]
            · intro h; exact absurd (Finset.mem_univ j) h
          · change P_j.conjTranspose = P_j
            refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun r' s' => ?_)
            change star (if s' = j ∧ r' = j then (1 : AlgebraA r) else 0) =
              if r' = j ∧ s' = j then 1 else 0
            by_cases hr : r' = j <;> by_cases hs : s' = j <;> simp [hr, hs]
        have hPj_norm : ‖P_j‖ ≤ 1 := by
          by_cases h0 : P_j = 0
          · simp [h0]
          · have h1 : ‖P_j‖ * ‖P_j‖ = ‖P_j‖ := by
              calc ‖P_j‖ * ‖P_j‖ = ‖star P_j * P_j‖ := (CStarRing.norm_star_mul_self).symm
                _ = ‖P_j * P_j‖ := by rw [hPj_proj.isSelfAdjoint.star_eq]
                _ = ‖P_j‖ := by rw [hPj_proj.isIdempotentElem]
            nlinarith [norm_pos_iff.mpr h0]
        have hmul_eq : E_mat j j (star x * x) = P_j * φ_j (star x * x) := by
          refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun r' s' => ?_)
          change (if r' = j ∧ s' = j then star x * x else 0) =
            ∑ l : Fin p, (if r' = j ∧ l = j then (1 : AlgebraA r) else 0) *
              (if l = s' then star x * x else 0)
          rw [Finset.sum_eq_single s']
          · by_cases hr : r' = j <;> by_cases hs : s' = j <;> simp [hr, hs]
          · intro l _ hls; simp [hls]
          · intro h; exact absurd (Finset.mem_univ s') h
        rw [hmul_eq]
        calc ‖P_j * φ_j (star x * x)‖ ≤ ‖P_j‖ * ‖φ_j (star x * x)‖ := norm_mul_le _ _
          _ ≤ 1 * ‖star x * x‖ := mul_le_mul hPj_norm (starAlgHom_norm_le φ_j _) (norm_nonneg _) zero_le_one
          _ = ‖star x * x‖ := one_mul _
      have h1 : ‖E_mat i j x‖ * ‖E_mat i j x‖ ≤ ‖x‖ * ‖x‖ := by
        calc ‖E_mat i j x‖ * ‖E_mat i j x‖
            = ‖(E_mat i j x).conjTranspose * E_mat i j x‖ := (CStarRing.norm_star_mul_self).symm
          _ = ‖E_mat j j (star x * x)‖ := by rw [hsq]
          _ ≤ ‖star x * x‖ := hdiag_norm
          _ = ‖x‖ * ‖x‖ := CStarRing.norm_star_mul_self
      nlinarith [norm_nonneg (E_mat i j x), norm_nonneg x]
    conv_lhs => rw [hdecomp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hE_norm i j _)
  refine hnorm_sum.trans ?_
  have hcard_p : (∑ _i : Fin p, ∑ _j : Fin p, δ / ((p : ℕ) : ℝ) ^ 2) = δ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp_ne : ((p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.pos.ne'
    field_simp [hp_ne]
  rw [← hcard_p]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hentry : (Q * b * Q) i j = (1 - truncProj r K) * b i j := by rw [hQbQ]; rfl
  rw [hentry]
  have hfst0 : ((1 - truncProj r K) * b i j).fst = 0 := by
    change (1 - truncProj r K).fst * (b i j).fst = 0
    rw [hb_fst i j, mul_zero]
  have hnorm_eq : ‖(1 - truncProj r K) * b i j‖ = ‖((1 - truncProj r K) * b i j).snd.1‖ := by
    have h1 : (1 - truncProj r K) * b i j = Unitization.inr ((1 - truncProj r K) * b i j).snd := by
      refine Unitization.ext hfst0 rfl
    rw [h1, Unitization.norm_inr]
    rfl
  rw [hnorm_eq]
  refine lp.norm_le_of_forall_le (by positivity) fun k => ?_
  have hk_eval : (((1 - truncProj r K) * b i j).snd.1 : lp (B r) ∞) k =
      if k ≤ K then 0 else ((b i j).snd.1 : lp (B r) ∞) k := by
    have hy : ((truncProj r K).snd.1 : lp (B r) ∞) k = if k ≤ K then 1 else 0 := truncProj_snd r K k
    have h1 : (((1 - truncProj r K) * b i j).snd.1 : lp (B r) ∞) k =
        (1 - (truncProj r K).fst) • ((b i j).snd.1 : lp (B r) ∞) k +
        (b i j).fst • (0 - ((truncProj r K).snd.1 : lp (B r) ∞) k) +
        (0 - ((truncProj r K).snd.1 : lp (B r) ∞) k) * ((b i j).snd.1 : lp (B r) ∞) k := rfl
    rw [h1, truncProj_fst r K, hb_fst i j, hy]
    by_cases hkK : k ≤ K
    · rw [if_pos hkK, if_pos hkK]
      ext V a b'; simp
    · rw [if_neg hkK, if_neg hkK]
      ext V a b'; simp
  rw [hk_eval]
  by_cases hkK : k ≤ K
  · rw [if_pos hkK]
    exact le_trans (le_of_eq (norm_zero (E := B r k))) (by positivity)
  · rw [if_neg hkK]
    have hgt : K_ij i j < k := lt_of_le_of_lt
      (Finset.le_sup (f := fun idx : Fin p × Fin p => K_ij idx.1 idx.2) (Finset.mem_univ (i, j)))
      (not_le.mp hkK)
    exact hK_ij i j k hgt

private lemma eigenvalue_le_norm {p : ℕ+}
    (M : CStarMatrix (Fin p) (Fin p) ℂ) (hM : 0 ≤ M)
    (hHerm : (CStarMatrix.ofMatrix.symm M).IsHermitian) (i : Fin p) :
    hHerm.eigenvalues i ≤ ‖M‖ := by
  let U_mat : Matrix (Fin p) (Fin p) ℂ := hHerm.eigenvectorUnitary
  let D_M : CStarMatrix (Fin p) (Fin p) ℂ :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun j => (hHerm.eigenvalues j : ℂ))
  have hM_spec : M = CStarMatrix.ofMatrix U_mat * D_M * (CStarMatrix.ofMatrix U_mat).conjTranspose := by
    apply CStarMatrix.ofMatrix.symm.injective; exact hHerm.spectral_theorem
  have hU_mul' : (CStarMatrix.ofMatrix U_mat).conjTranspose * CStarMatrix.ofMatrix U_mat = 1 :=
    congrArg CStarMatrix.ofMatrix (Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2)
  have hM_le_norm : M ≤ ((‖M‖ : ℝ) : ℂ) • 1 :=
    Quasitraces.isSelfAdjoint_le_norm_smul_one hM.isSelfAdjoint
  have hN_nn : 0 ≤ ((‖M‖ : ℝ) : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) ℂ) - M :=
    sub_nonneg.mpr hM_le_norm
  let B : CStarMatrix (Fin p) (Fin p) ℂ :=
    posCfc (fun t => Real.sqrt (max t 0)) (((‖M‖ : ℝ) : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) ℂ) - M)
  have hB_sq : star B * B = ((‖M‖ : ℝ) : ℂ) • 1 - M := posCfc_sqrt_mul_self hN_nn
  have hU_conj : (CStarMatrix.ofMatrix U_mat).conjTranspose * (((‖M‖ : ℝ) : ℂ) • 1 - M) *
      CStarMatrix.ofMatrix U_mat =
      CStarMatrix.ofMatrix (Matrix.diagonal fun j => ((‖M‖ - hHerm.eigenvalues j : ℝ) : ℂ)) := by
    have hUMU : (CStarMatrix.ofMatrix U_mat).conjTranspose * M * CStarMatrix.ofMatrix U_mat = D_M := by
      rw [hM_spec]
      calc (CStarMatrix.ofMatrix U_mat).conjTranspose *
            (CStarMatrix.ofMatrix U_mat * D_M * (CStarMatrix.ofMatrix U_mat).conjTranspose) *
            CStarMatrix.ofMatrix U_mat
          = ((CStarMatrix.ofMatrix U_mat).conjTranspose * CStarMatrix.ofMatrix U_mat) * D_M *
            ((CStarMatrix.ofMatrix U_mat).conjTranspose * CStarMatrix.ofMatrix U_mat) := by noncomm_ring
        _ = D_M := by rw [hU_mul', one_mul, mul_one]
    rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hU_mul', hUMU]
    refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun r' s' => ?_)
    change ((‖M‖ : ℝ) : ℂ) * (if r' = s' then (1 : ℂ) else 0) -
        Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) r' s' =
      Matrix.diagonal (fun k => ((‖M‖ - hHerm.eigenvalues k : ℝ) : ℂ)) r' s'
    simp only [Matrix.diagonal_apply]
    split_ifs <;> simp
  let X : CStarMatrix (Fin p) (Fin p) ℂ := B * CStarMatrix.ofMatrix U_mat
  have hBU : (star X * X) i i = ((‖M‖ - hHerm.eigenvalues i : ℝ) : ℂ) := by
    have h1 : star X * X =
        (CStarMatrix.ofMatrix U_mat).conjTranspose * (star B * B) * CStarMatrix.ofMatrix U_mat := by
      dsimp [X]; rw [star_mul]; noncomm_ring
    rw [h1, hB_sq, hU_conj]
    change Matrix.diagonal (fun j => ((‖M‖ - hHerm.eigenvalues j : ℝ) : ℂ)) i i = _
    simp
  have hre_nn : 0 ≤ ((star X * X) i i).re := by
    change 0 ≤ (∑ k : Fin p, star (X k i) * X k i).re
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  rw [hBU, Complex.ofReal_re] at hre_nn
  linarith

private lemma self_le_cutDown_add_smul {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {Y : A} (hY : 0 ≤ Y) (ε : ℝ) :
    Y ≤ posCfc (fun s => max (s - ε) 0) Y + (ε : ℂ) • 1 := by
  have h1 : posCfc (fun s => max (s - ε) 0) Y + (ε : ℂ) • 1 =
      posCfc (fun s => max (s - ε) 0 + ε) Y := by
    have ha := posCfc_add (f := fun s => max (s - ε) 0) (g := fun _ => ε)
      ((continuous_id.sub continuous_const).max continuous_const) continuous_const hY
    rw [posCfc_const ε hY] at ha
    exact ha.symm
  rw [h1]
  refine sub_nonneg.mp ?_
  have hs := posCfc_sub (f := fun s => max (s - ε) 0 + ε) (g := id)
    (((continuous_id.sub continuous_const).max continuous_const).add continuous_const)
    continuous_id hY
  rw [posCfc_id hY] at hs
  rw [← hs]
  exact posCfc_nonneg
    ((((continuous_id.sub continuous_const).max continuous_const).add continuous_const).sub continuous_id)
    (fun t => by dsimp; linarith [le_max_left (t - ε) 0]) hY

private lemma posCfc_cutDown_smul_proj {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {P : A} (hP : IsStarProjection P) {lam : ℝ} (hlam : 0 < lam) :
    posCfc (fun s => max (s - 3 * (lam / 4)) 0) ((lam : ℂ) • P) =
      ((lam / 4 : ℝ) : ℂ) • P := by
  let c : ℂ := lam
  change posCfc (fun s => max (s - 3 * (lam / 4)) 0) (c • P) = ((lam / 4 : ℝ) : ℂ) • P
  have hlamP_nn : 0 ≤ c • P := by
    simpa only [smul_zero] using Quasitraces.smul_le_smul_of_nonneg hlam.le hP.nonneg
  have hlin : posCfc (fun s => max (s - 3 * (lam / 4)) 0) (c • P) =
      posCfc (fun s => (1 / 4 : ℝ) * s) (c • P) := by
    have hspec_sub : spectrum ℂ (c • P) ⊆ {0, c} := by
      intro z hz
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      obtain ⟨hz0, hzlam⟩ := hnot
      let inv_el : A := z⁻¹ • (1 - P) + (z - c)⁻¹ • P
      have hinv_l : inv_el * (z • 1 - c • P) = 1 := by
        have hP2 : P * P = P := hP.isIdempotentElem
        have h1P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP2, sub_self]
        dsimp [inv_el]
        rw [add_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm,
          smul_mul_smul_comm, smul_mul_smul_comm, mul_one, h1P, smul_zero, sub_zero,
          mul_one, hP2, ← sub_smul, inv_mul_cancel₀ hz0, ← mul_sub,
          inv_mul_cancel₀ (sub_ne_zero.mpr hzlam), one_smul, one_smul]
        abel
      have hinv_r : (z • 1 - c • P) * inv_el = 1 := by
        have hP2 : P * P = P := hP.isIdempotentElem
        have hP1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP2, sub_self]
        dsimp [inv_el]
        rw [mul_add, sub_mul, sub_mul, smul_mul_smul_comm, smul_mul_smul_comm,
          smul_mul_smul_comm, smul_mul_smul_comm, one_mul, hP1, smul_zero, sub_zero,
          one_mul, hP2, ← sub_smul, mul_inv_cancel₀ hz0, ← sub_mul,
          mul_inv_cancel₀ (sub_ne_zero.mpr hzlam), one_smul, one_smul]
        abel
      have hunit : IsUnit (algebraMap ℂ A z - c • P) := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact ⟨⟨z • 1 - c • P, inv_el, hinv_r, hinv_l⟩, rfl⟩
      exact hz hunit
    rw [posCfc, posCfc]
    refine cfc_congr fun z hz => ?_
    rcases hspec_sub hz with rfl | rfl
    · simp; linarith
    · dsimp [c]; rw [max_eq_left (by linarith : (0 : ℝ) ≤ lam - 3 * (lam / 4))]
      congr 1; ring
  have hmul : posCfc (fun s => (1 / 4 : ℝ) * s) (c • P) =
      posCfc (fun _ : ℝ => (1 / 4 : ℝ)) (c • P) * posCfc id (c • P) :=
    posCfc_mul (f := fun _ : ℝ => (1 / 4 : ℝ)) (g := id) continuous_const continuous_id hlamP_nn
  rw [posCfc_const (1 / 4 : ℝ) hlamP_nn, posCfc_id hlamP_nn] at hmul
  have hsc : ((1 / 4 : ℝ) : ℂ) * c = ((lam / 4 : ℝ) : ℂ) := by
    dsimp [c]; rw [← Complex.ofReal_mul]; congr 1; ring
  rw [hlin, hmul, smul_mul_assoc, one_mul, smul_smul, hsc]

private lemma dimFunc_aElem_eq_one (r : ℕ+ → ℕ+) (d : DimFunc (AlgebraA r))
    (hd_a1 : d (aElemPos r 1) = 1)
    (hd_dir : ∀ a : PosMat (AlgebraA r), InAlgDirectSum a → d a = 0)
    (N : ℕ+) : d (aElemPos r N) = 1 := by
  let S_lt : Finset ℕ+ := (Quasitraces.finPNat N).filter (fun k => k < N)
  let tail : AlgebraA r := ∑ k ∈ S_lt, ((1 : ℂ) / (k : ℂ)) • tautProjA r k
  have htail_nn : 0 ≤ tail := by
    refine Finset.sum_nonneg fun k _ => ?_
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / (k : ℕ) := by positivity
    have hq_nn : 0 ≤ tautProjA r k :=
      Quasitraces.singleA_nonneg_of_pointwise r fun V => V.2.1.nonneg
    have hsmul : ((1 : ℂ) / (k : ℂ)) • tautProjA r k =
        (((1 : ℝ) / (k : ℕ) : ℝ) : ℂ) • tautProjA r k := by
      congr 1; push_cast; rfl
    rw [hsmul]
    simpa only [smul_zero] using Quasitraces.smul_le_smul_of_nonneg hpos hq_nn
  have htail_fst : tail.fst = 0 := by
    dsimp [tail]
    rw [unitization_fst_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [tautProjA, singleA]
  have htail_snd_eval : ∀ k : ℕ+, (tail.snd.1 : lp (B r) ∞) k =
      ∑ m ∈ S_lt, ((1 : ℂ) / (m : ℂ)) • (singleI r m (tautProj r m)).1 k := by
    intro k
    dsimp [tail, tautProjA, singleA]
    have hsum_snd : (∑ m ∈ S_lt, ((1 : ℂ) / (m : ℂ)) • (Unitization.inr (singleI r m (tautProj r m)) : AlgebraA r)).snd =
        ∑ m ∈ S_lt, ((1 : ℂ) / (m : ℂ)) • singleI r m (tautProj r m) := by
      rw [unitization_snd_sum]
      refine Finset.sum_congr rfl fun m _ => by simp
    rw [hsum_snd]
    change ((∑ m ∈ S_lt, ((1 : ℂ) / (m : ℂ)) • singleI r m (tautProj r m)).1 : lp (B r) ∞) k = _
    have hcoe : ∀ (s : Finset ℕ+), ((∑ m ∈ s, ((1 : ℂ) / (m : ℂ)) • singleI r m (tautProj r m)).1 : lp (B r) ∞) k =
        ∑ m ∈ s, ((1 : ℂ) / (m : ℂ)) • (singleI r m (tautProj r m)).1 k := by
      intro s; induction s using Finset.induction_on with
      | empty => simp; rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    exact hcoe S_lt
  have ha1_eq : aElem r 1 = aElem r N + tail := by
    refine Unitization.ext ?_ (Quasitraces.idealI_ext r fun k => ?_)
    · change (0 : ℂ) = 0 + tail.fst
      rw [htail_fst, add_zero]
    · ext V i j
      have htail_eval : ((tail.snd.1 : lp (B r) ∞) k) V =
          if k < N then ((1 : ℂ) / (k : ℂ)) • V.1 else 0 := by
        rw [htail_snd_eval k]
        by_cases hk : k < N
        · have hkS : k ∈ S_lt := Finset.mem_filter.mpr
            ⟨Quasitraces.mem_finPNat.mpr hk.le, hk⟩
          rw [if_pos hk, Finset.sum_eq_single k]
          · rw [Quasitraces.singleI_apply_self]; rfl
          · intro m _ hmk; rw [Quasitraces.singleI_apply_ne r (Ne.symm hmk), smul_zero]
          · intro h; exact absurd hkS h
        · rw [if_neg hk]
          have hsum0 : (∑ m ∈ S_lt, ((1 : ℂ) / (m : ℂ)) • (singleI r m (tautProj r m)).1 k) = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            have hmk : m ≠ k := fun h => hk (h ▸ (Finset.mem_filter.mp hm).2)
            rw [Quasitraces.singleI_apply_ne r (Ne.symm hmk), smul_zero]
          rw [hsum0]; rfl
      change (((aElemI r 1).1 k) V) i j =
        (((aElemI r N).1 k) V + ((tail.snd.1 : lp (B r) ∞) k) V) i j
      rw [htail_eval]
      dsimp [aElemI]
      rw [if_pos k.one_le]
      by_cases hNk : N ≤ k
      · rw [if_pos hNk, if_neg (not_lt.mpr hNk)]
        change (((1 : ℂ) / (k : ℂ)) • V.1) i j = (((1 : ℂ) / (k : ℂ)) • V.1) i j + 0
        rw [add_zero]
      · rw [if_neg hNk, if_pos (not_le.mp hNk)]
        change (((1 : ℂ) / (k : ℂ)) • V.1) i j = 0 + (((1 : ℂ) / (k : ℂ)) • V.1) i j
        rw [zero_add]
  have htail_dir : InAlgDirectSum (PosMat.ofElem tail htail_nn) := by
    refine ⟨N, fun i j => ?_⟩
    fin_cases i; fin_cases j
    constructor
    · exact htail_fst
    · intro k hk
      ext V a b
      have hsum0 : (∑ m ∈ S_lt, ((1 : ℂ) / (m : ℂ)) • (singleI r m (tautProj r m)).1 k) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmk : m ≠ k := ne_of_lt (lt_trans (Finset.mem_filter.mp hm).2 hk)
        rw [Quasitraces.singleI_apply_ne r (Ne.symm hmk), smul_zero]
      change ((tail.snd.1 : lp (B r) ∞) k) V a b = 0
      rw [htail_snd_eval k, hsum0]; rfl
  have hle1 : CuntzSubequiv (aElemPos r N) (aElemPos r 1) := by
    refine CuntzSubequiv.of_le (aElemPos r N).2.2 (aElemPos r 1).2.2 ?_
    change CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (aElem r N) ≤
      CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (aElem r 1)
    rw [ha1_eq, map_add]
    have h0 : 0 ≤ CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) tail := by
      let f : AlgebraA r →⋆ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) (AlgebraA r) :=
        (CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r)).toStarAlgHom
      change 0 ≤ f tail
      rw [← posCfc_sqrt_mul_self htail_nn, map_mul, map_star]
      exact star_mul_self_nonneg _
    exact le_add_of_nonneg_right h0
  have hle2 : CuntzSubequiv (aElemPos r 1) ((aElemPos r N).oplus (PosMat.ofElem tail htail_nn)) := by
    let aN : CStarMatrix (Fin 1) (Fin 1) (AlgebraA r) := (aElemPos r N).2.1
    let tM : CStarMatrix (Fin 1) (Fin 1) (AlgebraA r) := (PosMat.ofElem tail htail_nn).2.1
    have hadd := CuntzSubequiv.add_le_oplus (p := 1) (a := aN) (b := tM)
      (aElemPos r N).2.2 (PosMat.ofElem tail htail_nn).2.2
    have heq : aElemPos r 1 = ⟨1, aN + tM, add_nonneg (aElemPos r N).2.2 (PosMat.ofElem tail htail_nn).2.2⟩ := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      change CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (aElem r 1) =
        CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (aElem r N) +
        CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) tail
      rw [ha1_eq, map_add]
    rw [heq]
    exact hadd
  have hd_le : d (aElemPos r N) ≤ 1 := by rw [← hd_a1]; exact d.mono hle1
  have hd_ge : 1 ≤ d (aElemPos r N) := by
    have := d.mono hle2
    rw [hd_a1, d.map_oplus, hd_dir _ htail_dir, add_zero] at this
    exact this
  linarith

private lemma spectral_proj_isStarProjection (r : ℕ+ → ℕ+) {p : ℕ+}
    (S : Finset (Fin p)) (U_mat : Matrix (Fin p) (Fin p) ℂ)
    (hU : U_mat ∈ Matrix.unitaryGroup (Fin p) ℂ) :
    IsStarProjection (mapMatStarAlgHom (scalarStarAlgHom r)
      (CStarMatrix.ofMatrix U_mat *
        CStarMatrix.ofMatrix (Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0) *
        (CStarMatrix.ofMatrix U_mat).conjTranspose)) := by
  let D_S : CStarMatrix (Fin p) (Fin p) ℂ :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0)
  let E_SC : CStarMatrix (Fin p) (Fin p) ℂ :=
    CStarMatrix.ofMatrix U_mat * D_S * (CStarMatrix.ofMatrix U_mat).conjTranspose
  have hU_mul' : (CStarMatrix.ofMatrix U_mat).conjTranspose * CStarMatrix.ofMatrix U_mat = 1 :=
    congrArg CStarMatrix.ofMatrix (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hD_proj : IsStarProjection D_S := by
    constructor
    · refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
      change ∑ l : Fin p, (Matrix.diagonal (fun k => if k ∈ S then (1 : ℂ) else 0) i l) *
          (Matrix.diagonal (fun k => if k ∈ S then (1 : ℂ) else 0) l j) =
          Matrix.diagonal (fun k => if k ∈ S then (1 : ℂ) else 0) i j
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.diagonal_apply]; split_ifs <;> simp
      · intro l _ hli; simp [Matrix.diagonal_apply, Ne.symm hli]
      · intro h; exact absurd (Finset.mem_univ i) h
    · change D_S.conjTranspose = D_S
      refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
      change star (Matrix.diagonal (fun k => if k ∈ S then (1 : ℂ) else 0) j i) =
        Matrix.diagonal (fun k => if k ∈ S then (1 : ℂ) else 0) i j
      simp only [Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; split_ifs <;> simp
      · rw [if_neg (Ne.symm hij), if_neg hij, star_zero]
  have hprojC : IsStarProjection E_SC := by
    constructor
    · change E_SC * E_SC = E_SC
      dsimp [E_SC]
      calc (CStarMatrix.ofMatrix U_mat * D_S * (CStarMatrix.ofMatrix U_mat).conjTranspose) *
            (CStarMatrix.ofMatrix U_mat * D_S * (CStarMatrix.ofMatrix U_mat).conjTranspose)
          = CStarMatrix.ofMatrix U_mat * D_S * ((CStarMatrix.ofMatrix U_mat).conjTranspose * CStarMatrix.ofMatrix U_mat) *
            D_S * (CStarMatrix.ofMatrix U_mat).conjTranspose := by noncomm_ring
        _ = CStarMatrix.ofMatrix U_mat * (D_S * D_S) * (CStarMatrix.ofMatrix U_mat).conjTranspose := by
            rw [hU_mul', mul_one]; noncomm_ring
        _ = _ := by rw [hD_proj.isIdempotentElem]
    · dsimp [E_SC]
      change star (CStarMatrix.ofMatrix U_mat * D_S * star (CStarMatrix.ofMatrix U_mat)) = _
      rw [star_mul, star_mul, star_star, hD_proj.isSelfAdjoint.star_eq]; noncomm_ring
  let inlMat := mapMatStarAlgHom (scalarStarAlgHom r) (p := p)
  refine ⟨?_, ?_⟩
  · change inlMat E_SC * inlMat E_SC = inlMat E_SC
    rw [← map_mul, hprojC.isIdempotentElem]
  · rw [IsSelfAdjoint, ← map_star, hprojC.isSelfAdjoint.star_eq]

private lemma dimFunc_reg_le_posEigCount (r : ℕ+ → ℕ+) (d : DimFunc (AlgebraA r))
    (hd_dir : ∀ a : PosMat (AlgebraA r), InAlgDirectSum a → d a = 0)
    (a : PosMat (AlgebraA r))
    (hM : 0 ≤ mapMatStarAlgHom (charInfty r) a.2.1) :
    d.reg a ≤ (posEigCount (mapMatStarAlgHom (charInfty r) a.2.1) hM : ℝ) := by
  let p := a.1
  let M : CStarMatrix (Fin p) (Fin p) ℂ := mapMatStarAlgHom (charInfty r) a.2.1
  let hHerm : (CStarMatrix.ofMatrix.symm M).IsHermitian :=
    congrArg CStarMatrix.ofMatrix.symm hM.isSelfAdjoint
  let S : Finset (Fin p) := Finset.univ.filter (fun i : Fin p => 0 < hHerm.eigenvalues i)
  change d.reg a ≤ (S.card : ℝ)
  let inlMat := mapMatStarAlgHom (scalarStarAlgHom r) (p := p)
  let M_A : CStarMatrix (Fin p) (Fin p) (AlgebraA r) := inlMat M
  let b : CStarMatrix (Fin p) (Fin p) (AlgebraA r) := a.2.1 - M_A
  have hb_fst : ∀ i j : Fin p, (b i j).fst = 0 := fun i j => sub_self _
  let U_mat : Matrix (Fin p) (Fin p) ℂ := hHerm.eigenvectorUnitary
  let D_S : CStarMatrix (Fin p) (Fin p) ℂ :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0)
  let E_SC : CStarMatrix (Fin p) (Fin p) ℂ :=
    CStarMatrix.ofMatrix U_mat * D_S * (CStarMatrix.ofMatrix U_mat).conjTranspose
  let E_S : CStarMatrix (Fin p) (Fin p) (AlgebraA r) := inlMat E_SC
  have hES_proj : IsStarProjection E_S :=
    spectral_proj_isStarProjection r S U_mat hHerm.eigenvectorUnitary.2
  have hE_S_nn : 0 ≤ E_S := hES_proj.nonneg
  have hd_ES : d ⟨p, E_S, hE_S_nn⟩ = (S.card : ℝ) :=
    dimFunc_lift_spectral_proj r d S U_mat hHerm.eigenvectorUnitary.2
  refine csSup_le (d.reg_nonempty a) ?_
  rintro t ⟨ε, hε, rfl⟩
  obtain ⟨K, hK⟩ := tail_norm_small r b hb_fst (ε / 2) (by positivity)
  let Ph := scalarMat p (truncProj r K)
  let Qh := scalarMat p (1 - truncProj r K)
  have hP_proj : IsStarProjection Ph := scalarMat_isStarProjection (truncProj_isStarProjection r K)
  have hQ_proj : IsStarProjection Qh := scalarMat_isStarProjection (one_sub_truncProj_isStarProjection r K)
  have hP_comm : ∀ X, Ph * X = X * Ph := scalarMat_comm (truncProj_comm r K)
  have hQ_comm : ∀ X, Qh * X = X * Qh := scalarMat_comm (one_sub_truncProj_comm r K)
  have hPQ_add : Ph + Qh = 1 := by dsimp [Ph, Qh]; rw [scalarMat_one_sub]; abel
  let c : CStarMatrix (Fin p) (Fin p) (AlgebraA r) := (a.cutDown ε).2.1
  have hc_nn : 0 ≤ c := (a.cutDown ε).2.2
  have hPc_nn : 0 ≤ Ph * c := by
    have : Ph * c = star Ph * c * Ph := by
      rw [hP_proj.isSelfAdjoint.star_eq, mul_assoc, ← hP_comm c, ← mul_assoc, hP_proj.isIdempotentElem]
    rw [this]; exact Quasitraces.star_mul_mul_nonneg hc_nn Ph
  have hQc_nn : 0 ≤ Qh * c := by
    have : Qh * c = star Qh * c * Qh := by
      rw [hQ_proj.isSelfAdjoint.star_eq, mul_assoc, ← hQ_comm c, ← mul_assoc, hQ_proj.isIdempotentElem]
    rw [this]; exact Quasitraces.star_mul_mul_nonneg hc_nn Qh
  have hc_split : c = Ph * c + Qh * c := by rw [← add_mul, hPQ_add, one_mul]
  have hsub_add : CuntzSubequiv (a.cutDown ε)
      (PosMat.oplus ⟨p, Ph * c, hPc_nn⟩ ⟨p, Qh * c, hQc_nn⟩) := by
    have h := CuntzSubequiv.add_le_oplus hPc_nn hQc_nn
    have heq : a.cutDown ε = ⟨p, Ph * c + Qh * c, add_nonneg hPc_nn hQc_nn⟩ :=
      Sigma.ext rfl (heq_of_eq (Subtype.ext hc_split))
    rw [heq]; exact h
  have hd_Pc : d ⟨p, Ph * c, hPc_nn⟩ = 0 := hd_dir _ (truncProj_mul_inAlgDirectSum r K c hPc_nn)
  have hQa_nn : 0 ≤ Qh * a.2.1 := by
    have : Qh * a.2.1 = star Qh * a.2.1 * Qh := by
      rw [hQ_proj.isSelfAdjoint.star_eq, mul_assoc, ← hQ_comm a.2.1, ← mul_assoc, hQ_proj.isIdempotentElem]
    rw [this]; exact Quasitraces.star_mul_mul_nonneg a.2.2 Qh
  have hQc_eq : Qh * c = posCfc (fun s => max (s - ε) 0) (Qh * a.2.1) :=
    central_proj_mul_posCfc hQ_proj hQ_comm a.2.2
      ((continuous_id.sub continuous_const).max continuous_const)
      (max_eq_right (by linarith : (0 : ℝ) - ε ≤ 0))
  have hM_le_ES : M ≤ ((‖M‖ + 1 : ℝ) : ℂ) • E_SC := by
    let D_M : CStarMatrix (Fin p) (Fin p) ℂ :=
      CStarMatrix.ofMatrix (Matrix.diagonal fun i => (hHerm.eigenvalues i : ℂ))
    have hM_spec : M = CStarMatrix.ofMatrix U_mat * D_M * (CStarMatrix.ofMatrix U_mat).conjTranspose := by
      apply CStarMatrix.ofMatrix.symm.injective; exact hHerm.spectral_theorem
    have hD_le : D_M ≤ ((‖M‖ + 1 : ℝ) : ℂ) • D_S := by
      have hsub_nn : 0 ≤ ((‖M‖ + 1 : ℝ) : ℂ) • D_S - D_M := by
        have hdiag_diff : ((‖M‖ + 1 : ℝ) : ℂ) • D_S - D_M =
            CStarMatrix.ofMatrix (Matrix.diagonal fun i =>
              ((((if i ∈ S then ‖M‖ + 1 else 0) - hHerm.eigenvalues i : ℝ)) : ℂ)) := by
          refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
          change ((‖M‖ + 1 : ℝ) : ℂ) * Matrix.diagonal (fun k => if k ∈ S then (1 : ℂ) else 0) i j -
              Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) i j =
            Matrix.diagonal (fun k => ((((if k ∈ S then ‖M‖ + 1 else 0) - hHerm.eigenvalues k : ℝ)) : ℂ)) i j
          simp only [Matrix.diagonal_apply]
          split_ifs <;> simp
        rw [hdiag_diff]
        let sq_v : Fin p → ℂ := fun i =>
          ((Real.sqrt ((if i ∈ S then ‖M‖ + 1 else 0) - hHerm.eigenvalues i) : ℝ) : ℂ)
        have hnn_entry : ∀ i : Fin p, 0 ≤ (if i ∈ S then ‖M‖ + 1 else 0) - hHerm.eigenvalues i := by
          intro i
          by_cases hiS : i ∈ S
          · rw [if_pos hiS]; linarith [eigenvalue_le_norm M hM hHerm i]
          · rw [if_neg hiS]
            have hle0 : hHerm.eigenvalues i ≤ 0 :=
              not_lt.mp (fun h => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            linarith
        have hsq : star (CStarMatrix.ofMatrix (Matrix.diagonal sq_v)) *
            CStarMatrix.ofMatrix (Matrix.diagonal sq_v) =
            CStarMatrix.ofMatrix (Matrix.diagonal fun i =>
              ((((if i ∈ S then ‖M‖ + 1 else 0) - hHerm.eigenvalues i : ℝ)) : ℂ)) := by
          refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
          change ∑ l : Fin p, star (Matrix.diagonal sq_v l i) * Matrix.diagonal sq_v l j =
            Matrix.diagonal (fun k => ((((if k ∈ S then ‖M‖ + 1 else 0) - hHerm.eigenvalues k : ℝ)) : ℂ)) i j
          simp only [Matrix.diagonal_apply]
          rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij
              simp only [ite_true, sq_v, Complex.star_def, Complex.conj_ofReal,
                ← Complex.ofReal_mul, Real.mul_self_sqrt (hnn_entry i)]
            · rw [if_neg hij, if_neg hij, mul_zero]
          · intro l _ hli; rw [if_neg hli, star_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [← hsq]; exact star_mul_self_nonneg _
      exact sub_nonneg.mp hsub_nn
    have hconj := Quasitraces.conjugate_le_conjugate hD_le (CStarMatrix.ofMatrix U_mat).conjTranspose
    have hstar : star (CStarMatrix.ofMatrix U_mat).conjTranspose = CStarMatrix.ofMatrix U_mat := star_star _
    rw [hstar, ← hM_spec, mul_smul_comm, smul_mul_assoc] at hconj
    exact hconj
  have hMA_le_ES : M_A ≤ ((‖M‖ + 1 : ℝ) : ℂ) • E_S := by
    have hdiff_nn : 0 ≤ inlMat (((‖M‖ + 1 : ℝ) : ℂ) • E_SC - M) := by
      have hsub : 0 ≤ ((‖M‖ + 1 : ℝ) : ℂ) • E_SC - M := sub_nonneg.mpr hM_le_ES
      rw [← posCfc_sqrt_mul_self hsub, map_mul, map_star]
      exact star_mul_self_nonneg _
    rw [map_sub, map_smul] at hdiff_nn
    exact sub_nonneg.mp hdiff_nn
  have hQa_le : Qh * a.2.1 ≤ ((‖M‖ + 1 : ℝ) : ℂ) • E_S + ((ε / 2 : ℝ) : ℂ) • 1 := by
    have hdecomp_Qa : Qh * a.2.1 = star Qh * M_A * Qh + Qh * b * Qh := by
      have ha_eq : a.2.1 = M_A + b := (add_sub_cancel M_A a.2.1).symm
      rw [hQ_proj.isSelfAdjoint.star_eq, ha_eq, mul_add]
      congr 1
      · rw [mul_assoc, ← hQ_comm M_A, ← mul_assoc, hQ_proj.isIdempotentElem]
      · rw [mul_assoc, ← hQ_comm b, ← mul_assoc, hQ_proj.isIdempotentElem]
    rw [hdecomp_Qa]
    have h1 : star Qh * M_A * Qh ≤ ((‖M‖ + 1 : ℝ) : ℂ) • E_S := by
      have hconj := Quasitraces.conjugate_le_conjugate hMA_le_ES Qh
      rw [mul_smul_comm, smul_mul_assoc] at hconj
      refine le_trans hconj ?_
      have hQES_le : star Qh * E_S * Qh ≤ E_S := by
        have hdiff : E_S - star Qh * E_S * Qh = star Ph * E_S * Ph := by
          rw [hQ_proj.isSelfAdjoint.star_eq, hP_proj.isSelfAdjoint.star_eq,
            mul_assoc, ← hQ_comm E_S, ← mul_assoc, hQ_proj.isIdempotentElem,
            mul_assoc, ← hP_comm E_S, ← mul_assoc, hP_proj.isIdempotentElem]
          have : Ph = 1 - Qh := by rw [← hPQ_add]; abel
          rw [this, sub_mul, one_mul]
        exact sub_nonneg.mp (by rw [hdiff]; exact Quasitraces.star_mul_mul_nonneg hE_S_nn Ph)
      exact Quasitraces.smul_le_smul_of_nonneg (by positivity) hQES_le
    have h2 : Qh * b * Qh ≤ ((ε / 2 : ℝ) : ℂ) • 1 := by
      have hb_sa : IsSelfAdjoint (Qh * b * Qh) := by
        have hb_sa0 : IsSelfAdjoint b := a.2.2.isSelfAdjoint.sub (by
          rw [IsSelfAdjoint]; dsimp [M_A]; rw [← map_star, hM.isSelfAdjoint.star_eq])
        change star (Qh * b * Qh) = Qh * b * Qh
        rw [star_mul, star_mul, hQ_proj.isSelfAdjoint.star_eq, hb_sa0.star_eq, mul_assoc]
      exact le_trans (Quasitraces.isSelfAdjoint_le_norm_smul_one hb_sa)
        (Quasitraces.smul_one_le_smul_one hK)
    exact add_le_add h1 h2
  have hscale_nn : 0 ≤ ((‖M‖ + 1 : ℝ) : ℂ) • E_S := by
    simpa only [smul_zero] using Quasitraces.smul_le_smul_of_nonneg (by positivity : (0 : ℝ) ≤ ‖M‖ + 1) hE_S_nn
  have hcut_sub := cutDown_cuntz_le_of_le_add_smul (Qh * a.2.1) (((‖M‖ + 1 : ℝ) : ℂ) • E_S)
    hQa_nn hscale_nn (by linarith : ε / 2 ≤ ε) hQa_le
  have hQc_sub_ES : CuntzSubequiv ⟨p, Qh * c, hQc_nn⟩ ⟨p, E_S, hE_S_nn⟩ := by
    have h1 : CuntzSubequiv ⟨p, Qh * c, hQc_nn⟩ ⟨p, ((‖M‖ + 1 : ℝ) : ℂ) • E_S, hscale_nn⟩ := by
      have heq : (⟨p, Qh * c, hQc_nn⟩ : PosMat (AlgebraA r)) = PosMat.cutDown ⟨p, Qh * a.2.1, hQa_nn⟩ ε :=
        Sigma.ext rfl (heq_of_eq (Subtype.ext hQc_eq))
      rw [heq]; exact hcut_sub
    have h2 : CuntzSubequiv ⟨p, ((‖M‖ + 1 : ℝ) : ℂ) • E_S, hscale_nn⟩ ⟨p, E_S, hE_S_nn⟩ := by
      have hsc := CuntzSubequiv.smul_le (by positivity : (0 : ℝ) ≤ ‖M‖ + 1) (⟨p, E_S, hE_S_nn⟩ : PosMat (AlgebraA r))
      have heq : (⟨p, ((‖M‖ + 1 : ℝ) : ℂ) • E_S, hscale_nn⟩ : PosMat (AlgebraA r)) =
          PosMat.smul (‖M‖ + 1) (by positivity) ⟨p, E_S, hE_S_nn⟩ := by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        change ((‖M‖ + 1 : ℝ) : ℂ) • E_S = (‖M‖ + 1 : ℝ) • E_S
        exact (Complex.coe_smul (‖M‖ + 1) E_S).symm
      rw [heq]; exact hsc
    exact CuntzSubequiv.trans h1 h2
  calc d (a.cutDown ε)
      ≤ d (PosMat.oplus ⟨p, Ph * c, hPc_nn⟩ ⟨p, Qh * c, hQc_nn⟩) := d.mono hsub_add
    _ = d ⟨p, Ph * c, hPc_nn⟩ + d ⟨p, Qh * c, hQc_nn⟩ := d.map_oplus _ _
    _ = d ⟨p, Qh * c, hQc_nn⟩ := by rw [hd_Pc, zero_add]
    _ ≤ d ⟨p, E_S, hE_S_nn⟩ := d.mono hQc_sub_ES
    _ = (S.card : ℝ) := hd_ES

private lemma posEigCount_le_dimFunc_reg (r : ℕ+ → ℕ+) (d : DimFunc (AlgebraA r))
    (hd_dir : ∀ a : PosMat (AlgebraA r), InAlgDirectSum a → d a = 0)
    (a : PosMat (AlgebraA r))
    (hM : 0 ≤ mapMatStarAlgHom (charInfty r) a.2.1) :
    (posEigCount (mapMatStarAlgHom (charInfty r) a.2.1) hM : ℝ) ≤ d.reg a := by
  let p := a.1
  let M : CStarMatrix (Fin p) (Fin p) ℂ := mapMatStarAlgHom (charInfty r) a.2.1
  let hHerm : (CStarMatrix.ofMatrix.symm M).IsHermitian :=
    congrArg CStarMatrix.ofMatrix.symm hM.isSelfAdjoint
  let S : Finset (Fin p) := Finset.univ.filter (fun i : Fin p => 0 < hHerm.eigenvalues i)
  change (S.card : ℝ) ≤ d.reg a
  by_cases hS_empty : S = ∅
  · rw [hS_empty, Finset.card_empty, Nat.cast_zero]
    exact d.reg_nonneg a
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    let inlMat := mapMatStarAlgHom (scalarStarAlgHom r) (p := p)
    let M_A : CStarMatrix (Fin p) (Fin p) (AlgebraA r) := inlMat M
    let b : CStarMatrix (Fin p) (Fin p) (AlgebraA r) := a.2.1 - M_A
    have hb_fst : ∀ i j : Fin p, (b i j).fst = 0 := fun i j => sub_self _
    let U_mat : Matrix (Fin p) (Fin p) ℂ := hHerm.eigenvectorUnitary
    let D_S : CStarMatrix (Fin p) (Fin p) ℂ :=
      CStarMatrix.ofMatrix (Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0)
    let E_SC : CStarMatrix (Fin p) (Fin p) ℂ :=
      CStarMatrix.ofMatrix U_mat * D_S * (CStarMatrix.ofMatrix U_mat).conjTranspose
    let E_S : CStarMatrix (Fin p) (Fin p) (AlgebraA r) := inlMat E_SC
    have hES_proj : IsStarProjection E_S :=
      spectral_proj_isStarProjection r S U_mat hHerm.eigenvectorUnitary.2
    have hE_S_nn : 0 ≤ E_S := hES_proj.nonneg
    have hd_ES : d ⟨p, E_S, hE_S_nn⟩ = (S.card : ℝ) :=
      dimFunc_lift_spectral_proj r d S U_mat hHerm.eigenvectorUnitary.2
    let lamMin : ℝ := S.inf' hS_ne hHerm.eigenvalues
    have hlam_pos : 0 < lamMin := (Finset.lt_inf'_iff hS_ne).mpr fun i hi =>
      (Finset.mem_filter.mp hi).2
    let ε : ℝ := lamMin / 4
    have hε : 0 < ε := by positivity
    obtain ⟨K, hK⟩ := tail_norm_small r b hb_fst ε hε
    let Ph := scalarMat p (truncProj r K)
    let Qh := scalarMat p (1 - truncProj r K)
    have hP_proj : IsStarProjection Ph := scalarMat_isStarProjection (truncProj_isStarProjection r K)
    have hQ_proj : IsStarProjection Qh := scalarMat_isStarProjection (one_sub_truncProj_isStarProjection r K)
    have hP_comm : ∀ X, Ph * X = X * Ph := scalarMat_comm (truncProj_comm r K)
    have hQ_comm : ∀ X, Qh * X = X * Qh := scalarMat_comm (one_sub_truncProj_comm r K)
    have hPQ_add : Ph + Qh = 1 := by dsimp [Ph, Qh]; rw [scalarMat_one_sub]; abel
    have hES_le_M : (lamMin : ℂ) • E_SC ≤ M := by
      let D_M : CStarMatrix (Fin p) (Fin p) ℂ :=
        CStarMatrix.ofMatrix (Matrix.diagonal fun i => (hHerm.eigenvalues i : ℂ))
      have hM_spec : M = CStarMatrix.ofMatrix U_mat * D_M * (CStarMatrix.ofMatrix U_mat).conjTranspose := by
        apply CStarMatrix.ofMatrix.symm.injective; exact hHerm.spectral_theorem
      have hD_le : (lamMin : ℂ) • D_S ≤ D_M := by
        have hsub_nn : 0 ≤ D_M - (lamMin : ℂ) • D_S := by
          have hdiag_diff : D_M - (lamMin : ℂ) • D_S =
              CStarMatrix.ofMatrix (Matrix.diagonal fun i =>
                (((hHerm.eigenvalues i - if i ∈ S then lamMin else 0 : ℝ)) : ℂ)) := by
            refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
            change Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) i j -
                (lamMin : ℂ) * Matrix.diagonal (fun k => if k ∈ S then (1 : ℂ) else 0) i j =
              Matrix.diagonal (fun k => (((hHerm.eigenvalues k - if k ∈ S then lamMin else 0 : ℝ)) : ℂ)) i j
            simp only [Matrix.diagonal_apply]
            split_ifs <;> simp
          rw [hdiag_diff]
          have hnn_entry : ∀ i : Fin p, 0 ≤ hHerm.eigenvalues i - if i ∈ S then lamMin else 0 := by
            intro i
            by_cases hiS : i ∈ S
            · rw [if_pos hiS]; linarith [Finset.inf'_le hHerm.eigenvalues hiS]
            · rw [if_neg hiS, sub_zero]; exact eigenvalues_nonneg_of_nonneg M hM hHerm i
          let sq_v : Fin p → ℂ := fun i =>
            ((Real.sqrt (hHerm.eigenvalues i - if i ∈ S then lamMin else 0) : ℝ) : ℂ)
          have hsq : star (CStarMatrix.ofMatrix (Matrix.diagonal sq_v)) *
              CStarMatrix.ofMatrix (Matrix.diagonal sq_v) =
              CStarMatrix.ofMatrix (Matrix.diagonal fun i =>
                (((hHerm.eigenvalues i - if i ∈ S then lamMin else 0 : ℝ)) : ℂ)) := by
            refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
            change ∑ l : Fin p, star (Matrix.diagonal sq_v l i) * Matrix.diagonal sq_v l j =
              Matrix.diagonal (fun k => (((hHerm.eigenvalues k - if k ∈ S then lamMin else 0 : ℝ)) : ℂ)) i j
            simp only [Matrix.diagonal_apply]
            rw [Finset.sum_eq_single i]
            · by_cases hij : i = j
              · subst hij
                simp only [ite_true, sq_v, Complex.star_def, Complex.conj_ofReal,
                  ← Complex.ofReal_mul, Real.mul_self_sqrt (hnn_entry i)]
              · rw [if_neg hij, if_neg hij, mul_zero]
            · intro l _ hli; rw [if_neg hli, star_zero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [← hsq]; exact star_mul_self_nonneg _
        exact sub_nonneg.mp hsub_nn
      have hconj := Quasitraces.conjugate_le_conjugate hD_le (CStarMatrix.ofMatrix U_mat).conjTranspose
      have hstar : star (CStarMatrix.ofMatrix U_mat).conjTranspose = CStarMatrix.ofMatrix U_mat := star_star _
      rw [hstar, ← hM_spec, mul_smul_comm, smul_mul_assoc] at hconj
      exact hconj
    have hES_le_MA : (lamMin : ℂ) • E_S ≤ M_A := by
      have hdiff_nn : 0 ≤ inlMat (M - (lamMin : ℂ) • E_SC) := by
        have hsub : 0 ≤ M - (lamMin : ℂ) • E_SC := sub_nonneg.mpr hES_le_M
        rw [← posCfc_sqrt_mul_self hsub, map_mul, map_star]
        exact star_mul_self_nonneg _
      rw [map_sub, map_smul] at hdiff_nn
      exact sub_nonneg.mp hdiff_nn
    have hQa_nn : 0 ≤ Qh * a.2.1 := by
      have : Qh * a.2.1 = star Qh * a.2.1 * Qh := by
        rw [hQ_proj.isSelfAdjoint.star_eq, mul_assoc, ← hQ_comm a.2.1, ← mul_assoc, hQ_proj.isIdempotentElem]
      rw [this]; exact Quasitraces.star_mul_mul_nonneg a.2.2 Qh
    have hQES_proj : IsStarProjection (Qh * E_S) := by
      constructor
      · change (Qh * E_S) * (Qh * E_S) = Qh * E_S
        calc (Qh * E_S) * (Qh * E_S) = Qh * (E_S * Qh) * E_S := by noncomm_ring
          _ = Qh * (Qh * E_S) * E_S := by rw [hQ_comm E_S]
          _ = (Qh * Qh) * (E_S * E_S) := by noncomm_ring
          _ = Qh * E_S := by rw [hQ_proj.isIdempotentElem, hES_proj.isIdempotentElem]
      · rw [IsSelfAdjoint, star_mul, hQ_proj.isSelfAdjoint.star_eq, hES_proj.isSelfAdjoint.star_eq, hQ_comm]
    have hQES_nn : 0 ≤ Qh * E_S := hQES_proj.nonneg
    have hlamQES_nn : 0 ≤ (lamMin : ℂ) • (Qh * E_S) := by
      simpa only [smul_zero] using Quasitraces.smul_le_smul_of_nonneg hlam_pos.le hQES_nn
    let c_eps : CStarMatrix (Fin p) (Fin p) (AlgebraA r) := (a.cutDown ε).2.1
    have hQcut_nn : 0 ≤ Qh * c_eps := by
      have : Qh * c_eps = star Qh * c_eps * Qh := by
        rw [hQ_proj.isSelfAdjoint.star_eq, mul_assoc, ← hQ_comm c_eps, ← mul_assoc, hQ_proj.isIdempotentElem]
      rw [this]; exact Quasitraces.star_mul_mul_nonneg (a.cutDown ε).2.2 Qh
    have hQa_le_cut : Qh * a.2.1 ≤ Qh * c_eps + (ε : ℂ) • 1 := by
      have hQc_eq : Qh * c_eps = posCfc (fun s => max (s - ε) 0) (Qh * a.2.1) :=
        central_proj_mul_posCfc hQ_proj hQ_comm a.2.2
          ((continuous_id.sub continuous_const).max continuous_const)
          (max_eq_right (by linarith : (0 : ℝ) - ε ≤ 0))
      rw [hQc_eq]
      exact self_le_cutDown_add_smul hQa_nn ε
    have hlamQES_le : (lamMin : ℂ) • (Qh * E_S) ≤ Qh * c_eps + ((2 * ε : ℝ) : ℂ) • 1 := by
      have h1 : (lamMin : ℂ) • (Qh * E_S) ≤ star Qh * M_A * Qh := by
        have hQES_eq : star Qh * ((lamMin : ℂ) • E_S) * Qh = (lamMin : ℂ) • (Qh * E_S) := by
          rw [mul_smul_comm, smul_mul_assoc, hQ_proj.isSelfAdjoint.star_eq,
            mul_assoc, ← hQ_comm E_S, ← mul_assoc, hQ_proj.isIdempotentElem]
        rw [← hQES_eq]
        exact Quasitraces.conjugate_le_conjugate hES_le_MA Qh
      have h2 : star Qh * M_A * Qh ≤ Qh * a.2.1 + (ε : ℂ) • 1 := by
        have hQM : star Qh * M_A * Qh = Qh * M_A := by
          rw [hQ_proj.isSelfAdjoint.star_eq, mul_assoc, ← hQ_comm M_A, ← mul_assoc, hQ_proj.isIdempotentElem]
        have hQb : Qh * b * Qh = Qh * b := by
          rw [mul_assoc, ← hQ_comm b, ← mul_assoc, hQ_proj.isIdempotentElem]
        have hdecomp : Qh * a.2.1 - star Qh * M_A * Qh = Qh * b * Qh := by
          have ha_eq : a.2.1 = M_A + b := (add_sub_cancel M_A a.2.1).symm
          rw [hQM, hQb, ha_eq, mul_add]
          abel
        have hb_sa : IsSelfAdjoint (Qh * b * Qh) := by
          have hb_sa0 : IsSelfAdjoint b := a.2.2.isSelfAdjoint.sub (by
            rw [IsSelfAdjoint]; dsimp [M_A]; rw [← map_star, hM.isSelfAdjoint.star_eq])
          change star (Qh * b * Qh) = Qh * b * Qh
          rw [star_mul, star_mul, hQ_proj.isSelfAdjoint.star_eq, hb_sa0.star_eq, mul_assoc]
        have hneg_le : -((ε : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) (AlgebraA r))) ≤ Qh * b * Qh := by
          have h_neg := Quasitraces.neg_norm_smul_one_le_isSelfAdjoint hb_sa
          have h_eps : ((-ε : ℝ) : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) (AlgebraA r)) ≤
              ((-‖Qh * b * Qh‖ : ℝ) : ℂ) • 1 :=
            Quasitraces.smul_one_le_smul_one (neg_le_neg hK)
          have h_eq : ((-ε : ℝ) : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) (AlgebraA r)) =
              -((ε : ℂ) • 1) := by rw [Complex.ofReal_neg, neg_smul]
          rw [← h_eq]
          exact le_trans h_eps h_neg
        rw [← hdecomp] at hneg_le
        have hstep := add_le_add hneg_le (le_refl (star Qh * M_A * Qh + (ε : ℂ) • 1))
        have hlhs : -((ε : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) (AlgebraA r))) +
            (star Qh * M_A * Qh + (ε : ℂ) • 1) = star Qh * M_A * Qh := by abel
        have hrhs : (Qh * a.2.1 - star Qh * M_A * Qh) +
            (star Qh * M_A * Qh + (ε : ℂ) • 1) = Qh * a.2.1 + (ε : ℂ) • 1 := by abel
        rw [hlhs, hrhs] at hstep
        exact hstep
      calc (lamMin : ℂ) • (Qh * E_S) ≤ star Qh * M_A * Qh := h1
        _ ≤ Qh * a.2.1 + (ε : ℂ) • 1 := h2
        _ ≤ (Qh * c_eps + (ε : ℂ) • 1) + (ε : ℂ) • 1 := add_le_add hQa_le_cut le_rfl
        _ = Qh * c_eps + ((2 * ε : ℝ) : ℂ) • 1 := by
            rw [add_assoc, ← add_smul]; congr 2; push_cast; ring
    have hcut_sub := cutDown_cuntz_le_of_le_add_smul ((lamMin : ℂ) • (Qh * E_S)) (Qh * c_eps)
      hlamQES_nn hQcut_nn (by linarith : 2 * ε ≤ 3 * ε) hlamQES_le
    have hcut_proj : posCfc (fun s => max (s - 3 * ε) 0) ((lamMin : ℂ) • (Qh * E_S)) = (ε : ℂ) • (Qh * E_S) :=
      posCfc_cutDown_smul_proj hQES_proj hlam_pos
    have hQES_sub_cut : CuntzSubequiv ⟨p, Qh * E_S, hQES_nn⟩ (a.cutDown ε) := by
      have h1 : CuntzSubequiv ⟨p, Qh * E_S, hQES_nn⟩ (PosMat.cutDown ⟨p, (lamMin : ℂ) • (Qh * E_S), hlamQES_nn⟩ (3 * ε)) := by
        have hsc := CuntzSubequiv.le_smul hε (⟨p, Qh * E_S, hQES_nn⟩ : PosMat (AlgebraA r))
        have heq : PosMat.cutDown ⟨p, (lamMin : ℂ) • (Qh * E_S), hlamQES_nn⟩ (3 * ε) =
            PosMat.smul ε hε.le ⟨p, Qh * E_S, hQES_nn⟩ := by
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          change posCfc (fun s => max (s - 3 * ε) 0) ((lamMin : ℂ) • (Qh * E_S)) = ε • (Qh * E_S)
          rw [hcut_proj]
          exact (Complex.coe_smul ε (Qh * E_S)).symm
        rw [heq]; exact hsc
      have h2 : CuntzSubequiv ⟨p, Qh * c_eps, hQcut_nn⟩ (a.cutDown ε) := by
        intro η hη
        refine ⟨Qh, ?_⟩
        have : Qh.conjTranspose * c_eps * Qh = Qh * c_eps := by
          change star Qh * c_eps * Qh = Qh * c_eps
          rw [hQ_proj.isSelfAdjoint.star_eq, mul_assoc, ← hQ_comm c_eps, ← mul_assoc, hQ_proj.isIdempotentElem]
        change ‖Qh.conjTranspose * c_eps * Qh - Qh * c_eps‖ < η
        rw [this, sub_self, norm_zero]; exact hη
      exact CuntzSubequiv.trans h1 (CuntzSubequiv.trans hcut_sub h2)
    have hPES_nn : 0 ≤ Ph * E_S := by
      have : Ph * E_S = star Ph * E_S * Ph := by
        rw [hP_proj.isSelfAdjoint.star_eq, mul_assoc, ← hP_comm E_S, ← mul_assoc, hP_proj.isIdempotentElem]
      rw [this]; exact Quasitraces.star_mul_mul_nonneg hE_S_nn Ph
    have hES_split : E_S = Ph * E_S + Qh * E_S := by rw [← add_mul, hPQ_add, one_mul]
    have hES_sub : CuntzSubequiv ⟨p, E_S, hE_S_nn⟩
        (PosMat.oplus ⟨p, Ph * E_S, hPES_nn⟩ ⟨p, Qh * E_S, hQES_nn⟩) := by
      have h := CuntzSubequiv.add_le_oplus hPES_nn hQES_nn
      have heq : (⟨p, E_S, hE_S_nn⟩ : PosMat (AlgebraA r)) =
          ⟨p, Ph * E_S + Qh * E_S, add_nonneg hPES_nn hQES_nn⟩ :=
        Sigma.ext rfl (heq_of_eq (Subtype.ext hES_split))
      rw [heq]; exact h
    have hd_PES : d ⟨p, Ph * E_S, hPES_nn⟩ = 0 := hd_dir _ (truncProj_mul_inAlgDirectSum r K E_S hPES_nn)
    calc (S.card : ℝ) = d ⟨p, E_S, hE_S_nn⟩ := hd_ES.symm
      _ ≤ d (PosMat.oplus ⟨p, Ph * E_S, hPES_nn⟩ ⟨p, Qh * E_S, hQES_nn⟩) := d.mono hES_sub
      _ = d ⟨p, Ph * E_S, hPES_nn⟩ + d ⟨p, Qh * E_S, hQES_nn⟩ := d.map_oplus _ _
      _ = d ⟨p, Qh * E_S, hQES_nn⟩ := by rw [hd_PES, zero_add]
      _ ≤ d (a.cutDown ε) := d.mono hQES_sub_cut
      _ ≤ d.reg a := le_csSup (d.reg_bddAbove a) ⟨ε, hε, rfl⟩

/-- **Proposition 5.4 (Theorem 1.1(iii))**: Assuming `GrassmannianObstruction r`, there exists a
singular dimension function `d : DimFunc (AlgebraA r)` satisfying:
1. `∀ N : ℕ+, d (aElemPos r N) = 1`;
2. `∀ a : PosMat (AlgebraA r), InAlgDirectSum a → d a = 0`;
3. `∀ a : PosMat (AlgebraA r), d.reg a = dimOfQuasitrace (charInfty r) a`. -/
theorem exists_singular_dimFunc (r : ℕ+ → ℕ+) (h_obs : GrassmannianObstruction r) :
    ∃ d : DimFunc (AlgebraA r),
      (∀ N : ℕ+, d (aElemPos r N) = 1) ∧
      (∀ a : PosMat (AlgebraA r), InAlgDirectSum a → d a = 0) ∧
      (∀ a : PosMat (AlgebraA r), d.reg a = dimOfQuasitrace (charInfty r) a) := by
  obtain ⟨d, hd_a1, hd_dir⟩ := exists_dimFunc_aElem_one_vanishing_directSum r h_obs
  refine ⟨d, dimFunc_aElem_eq_one r d hd_a1 hd_dir, hd_dir, fun a => ?_⟩
  have hM : 0 ≤ mapMatStarAlgHom (charInfty r) a.2.1 := by
    rw [← posCfc_sqrt_mul_self a.2.2, map_mul, map_star]
    exact star_mul_self_nonneg _
  have hdim_eq := dimOfQuasitrace_charInfty_eq_posEigCount r a
  dsimp only at hdim_eq
  rw [hdim_eq]
  exact le_antisymm
    (dimFunc_reg_le_posEigCount r d hd_dir a hM)
    (posEigCount_le_dimFunc_reg r d hd_dir a hM)

/-- **Non-Density of `LDF (AlgebraA r)`**: Assuming `GrassmannianObstruction r`, `LDF (AlgebraA r)`
is NOT dense in `DF (AlgebraA r)` in the topology of pointwise convergence. -/
theorem not_dense_ldf_of_singular (r : ℕ+ → ℕ+) (h_obs : GrassmannianObstruction r) :
    ¬ Dense (LDF (AlgebraA r)) := by
  intro hdense
  obtain ⟨d, hd_a, _, _⟩ := exists_singular_dimFunc r h_obs
  let U : Set (DimFunc (AlgebraA r)) := { d' | (3 : ℝ) / 4 < d' (aElemPos r 1) }
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun d' : DimFunc (AlgebraA r) => d' (aElemPos r 1)) :=
      (continuous_apply (aElemPos r 1)).comp continuous_induced_dom
    exact isOpen_lt continuous_const hcont
  have hU_ne : U.Nonempty := ⟨d, by change (3 : ℝ) / 4 < d (aElemPos r 1); rw [hd_a 1]; norm_num⟩
  obtain ⟨d', hd'_U, hd'_ldf⟩ := hdense.inter_open_nonempty U hU_open hU_ne
  have hle : d' (aElemPos r 1) ≤ 1 / 2 := LdfQuasitrace.ldf_aElemPos_le_half r hd'_ldf 1
  have hgt : (3 : ℝ) / 4 < d' (aElemPos r 1) := hd'_U
  linarith

end Proposition54

end BlackadarHandelman
