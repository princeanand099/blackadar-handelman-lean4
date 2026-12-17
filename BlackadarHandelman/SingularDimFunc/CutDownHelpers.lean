import ChallengeDefs
import BlackadarHandelman.CuntzBasics
import BlackadarHandelman.Quasitraces
import BlackadarHandelman.SingularDimFunc.ObstructionAndRank
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.ContinuousMap.Weierstrass

open scoped ComplexOrder ENNReal NNReal Topology CStarAlgebra Matrix BigOperators

namespace BlackadarHandelman

lemma cuntz_le_sq {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {p : ℕ+} (z : CStarMatrix (Fin p) (Fin p) A) (hz : 0 ≤ z) :
    CuntzSubequiv ⟨p, z, hz⟩ ⟨p, z * z, by
      have : z * z = star z * z := by rw [hz.isSelfAdjoint.star_eq]
      rw [this]; exact star_mul_self_nonneg z⟩ := by
  intro ε hε
  let η : ℝ := ε / 2
  have hη : 0 < η := by positivity
  let g : ℝ → ℝ := fun s => (Real.sqrt (max s 0 + η))⁻¹
  have hg_cont : Continuous g :=
    (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).inv₀
      (fun s => ne_of_gt (Real.sqrt_pos.mpr (by dsimp; linarith [le_max_right s 0])))
  let v : CStarMatrix (Fin p) (Fin p) A := posCfc g z
  refine ⟨v, ?_⟩
  have hv_star : v.conjTranspose = v := posCfc_star g z
  have hprod : v.conjTranspose * (z * z) * v =
      posCfc (fun s => (g s * (s * s)) * g s) z := by
    have hzz : z * z = posCfc (fun s : ℝ => s * s) z := by
      calc z * z = posCfc id z * posCfc id z := by rw [posCfc_id hz]
        _ = posCfc (fun s : ℝ => s * s) z := (posCfc_mul continuous_id continuous_id hz).symm
    rw [hv_star, hzz]
    have h1 : v * posCfc (fun s : ℝ => s * s) z = posCfc (fun s : ℝ => g s * (s * s)) z :=
      (posCfc_mul hg_cont (continuous_id.mul continuous_id) hz).symm
    rw [h1]
    exact (posCfc_mul (hg_cont.mul (continuous_id.mul continuous_id)) hg_cont hz).symm
  change ‖v.conjTranspose * (z * z) * v - z‖ < ε
  rw [hprod]
  have hsub_cfc : posCfc (fun s : ℝ => g s * (s * s) * g s) z - z =
      posCfc (fun s : ℝ => g s * (s * s) * g s - s) z := by
    calc posCfc (fun s : ℝ => g s * (s * s) * g s) z - z
        = posCfc (fun s : ℝ => g s * (s * s) * g s) z - posCfc id z := by rw [posCfc_id hz]
      _ = posCfc (fun s : ℝ => g s * (s * s) * g s - s) z :=
          (posCfc_sub ((hg_cont.mul (continuous_id.mul continuous_id)).mul hg_cont)
            continuous_id hz).symm
  rw [hsub_cfc]
  have hnorm : ‖posCfc (fun s : ℝ => g s * (s * s) * g s - s) z‖ ≤ η :=
    norm_posCfc_le (f := fun s : ℝ => g s * (s * s) * g s - s)
      (ha := hz) (M := η) (hM := hη.le) (hbound := fun t ht => by
        dsimp [g]
        rw [max_eq_left ht.1]
        have hden : 0 < t + η := by linarith [ht.1]
        have hsq : (Real.sqrt (t + η))⁻¹ * (t * t) * (Real.sqrt (t + η))⁻¹ - t = -(t * η / (t + η)) := by
          have h1 : (Real.sqrt (t + η))⁻¹ * (Real.sqrt (t + η))⁻¹ = (t + η)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt hden.le]
          calc (Real.sqrt (t + η))⁻¹ * (t * t) * (Real.sqrt (t + η))⁻¹ - t
              = t * t * ((Real.sqrt (t + η))⁻¹ * (Real.sqrt (t + η))⁻¹) - t := by ring
            _ = t * t * (t + η)⁻¹ - t := by rw [h1]
            _ = -(t * η / (t + η)) := by field_simp [hden.ne']; ring
        rw [hsq, abs_neg, abs_of_nonneg (by have := ht.1; positivity)]
        rw [div_le_iff₀ hden]; nlinarith [ht.1])
  have hη_lt : η < ε := by dsimp [η]; linarith
  linarith

/-- **Key 15-line Cuntz Cut-Down Lemma**: If `0 ≤ x`, `0 ≤ y`, `x ≤ y + δ • 1`, and `δ ≤ ε`,
then `(x - ε)_+ ≾ y`. -/
lemma cutDown_cuntz_le_of_le_add_smul {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p : ℕ+}
    (x y : CStarMatrix (Fin p) (Fin p) A) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {δ ε : ℝ} (hδε : δ ≤ ε)
    (hle : x ≤ y + (δ : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) A)) :
    CuntzSubequiv (PosMat.cutDown ⟨p, x, hx⟩ ε) ⟨p, y, hy⟩ := by
  have hsub_le : x - (ε : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) A) ≤ y := by
    have h1 : (δ : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) A) ≤ (ε : ℂ) • 1 :=
      Quasitraces.smul_one_le_smul_one hδε
    have h2 : x ≤ y + (ε : ℂ) • 1 := le_trans hle (add_le_add_right h1 y)
    exact sub_le_iff_le_add.mpr h2
  let f_cut : ℝ → ℝ := fun s => max (s - ε) 0
  let w_fun : ℝ → ℝ := fun s => Real.sqrt (max (s - ε) 0)
  have hf_cont : Continuous f_cut := (continuous_id.sub continuous_const).max continuous_const
  have hw_cont : Continuous w_fun := Real.continuous_sqrt.comp hf_cont
  let w : CStarMatrix (Fin p) (Fin p) A := posCfc w_fun x
  have hw_sa : IsSelfAdjoint w := posCfc_star w_fun x
  have hconj : star w * (x - (ε : ℂ) • 1) * w ≤ star w * y * w :=
    Quasitraces.conjugate_le_conjugate hsub_le w
  -- `star w * (x - ε • 1) * w = (posCfc f_cut x) * (posCfc f_cut x)`!
  have hlhs : star w * (x - (ε : ℂ) • 1) * w = posCfc f_cut x * posCfc f_cut x := by
    rw [hw_sa.star_eq]
    have hx_sub : x - (ε : ℂ) • (1 : CStarMatrix (Fin p) (Fin p) A) =
        posCfc (fun s => s - ε) x := by
      have h1 := posCfc_sub continuous_id (continuous_const (y := ε)) hx
      rw [posCfc_id hx, posCfc_const ε hx] at h1
      exact h1.symm
    rw [hx_sub]
    have hm1 : w * posCfc (fun s => s - ε) x = posCfc (fun s => w_fun s * (s - ε)) x :=
      (posCfc_mul hw_cont (continuous_id.sub continuous_const) hx).symm
    have hm2 : posCfc (fun s => w_fun s * (s - ε)) x * w =
        posCfc (fun s => w_fun s * (s - ε) * w_fun s) x :=
      (posCfc_mul (hw_cont.mul (continuous_id.sub continuous_const)) hw_cont hx).symm
    have hm3 : posCfc f_cut x * posCfc f_cut x = posCfc (fun s => f_cut s * f_cut s) x :=
      (posCfc_mul hf_cont hf_cont hx).symm
    rw [hm1, hm2, hm3]
    refine posCfc_congr hx (fun t _ => ?_)
    dsimp [w_fun, f_cut]
    by_cases ht : t ≤ ε
    · have : max (t - ε) 0 = 0 := max_eq_right (by linarith)
      simp [this]
    · push Not at ht
      have hpos : 0 ≤ t - ε := by linarith
      rw [max_eq_left hpos]
      calc Real.sqrt (t - ε) * (t - ε) * Real.sqrt (t - ε)
          = (Real.sqrt (t - ε) * Real.sqrt (t - ε)) * (t - ε) := by ring
        _ = (t - ε) * (t - ε) := by rw [Real.mul_self_sqrt hpos]
  rw [hlhs] at hconj
  have hcut_nn : 0 ≤ posCfc f_cut x :=
    posCfc_nonneg hf_cont (fun _ => le_max_right _ _) hx
  have hsq_nn : 0 ≤ posCfc f_cut x * posCfc f_cut x := by
    have : posCfc f_cut x * posCfc f_cut x = star (posCfc f_cut x) * posCfc f_cut x := by
      rw [hcut_nn.isSelfAdjoint.star_eq]
    rw [this]; exact star_mul_self_nonneg _
  have hwyw_nn : 0 ≤ star w * y * w := Quasitraces.star_mul_mul_nonneg hy w
  have h1 : CuntzSubequiv (PosMat.cutDown ⟨p, x, hx⟩ ε) ⟨p, posCfc f_cut x * posCfc f_cut x, hsq_nn⟩ :=
    cuntz_le_sq (posCfc f_cut x) hcut_nn
  have h2 : CuntzSubequiv ⟨p, posCfc f_cut x * posCfc f_cut x, hsq_nn⟩ ⟨p, star w * y * w, hwyw_nn⟩ :=
    CuntzSubequiv.of_le hsq_nn hwyw_nn hconj
  have h3 : CuntzSubequiv ⟨p, star w * y * w, hwyw_nn⟩ ⟨p, y, hy⟩ := by
    intro η hη
    refine ⟨w, ?_⟩
    change ‖star w * y * w - star w * y * w‖ < η
    simpa using hη
  exact CuntzSubequiv.trans h1 (CuntzSubequiv.trans h2 h3)

/-- Central truncation projection `P_K = ∑_{k=1}^K unitSummand r k` in `AlgebraA r`. -/
noncomputable def truncProj (r : ℕ+ → ℕ+) (K : ℕ+) : AlgebraA r :=
  ∑ k ∈ Quasitraces.finPNat K, unitSummand r k

lemma truncProj_isStarProjection (r : ℕ+ → ℕ+) (K : ℕ+) :
    IsStarProjection (truncProj r K) := by
  have hmul : truncProj r K * truncProj r K = truncProj r K := by
    dsimp [truncProj]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · exact (Quasitraces.unitSummand_isStarProjection r k).isIdempotentElem
    · intro j _ hjk
      exact Quasitraces.singleA_mul_ne r (Ne.symm hjk) _ _
    · intro h; exact absurd hk h
  have hsa : IsSelfAdjoint (truncProj r K) := by
    dsimp [truncProj]; rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun k _ => (Quasitraces.unitSummand_isStarProjection r k).isSelfAdjoint
  exact ⟨hmul, hsa⟩

lemma truncProj_comm (r : ℕ+ → ℕ+) (K : ℕ+) (x : AlgebraA r) :
    truncProj r K * x = x * truncProj r K := by
  have hcomm_one : ∀ k : ℕ+, unitSummand r k * x = x * unitSummand r k := by
    intro k
    refine Unitization.ext ?_ (Quasitraces.idealI_ext r fun j => ?_)
    · change (0 : ℂ) * x.fst = x.fst * (0 : ℂ); ring
    · change (0 : ℂ) • x.snd.1 j + x.fst • (singleI r k 1).1 j + (singleI r k 1).1 j * x.snd.1 j =
        x.fst • (singleI r k 1).1 j + (0 : ℂ) • x.snd.1 j + x.snd.1 j * (singleI r k 1).1 j
      rw [zero_smul, zero_add, add_zero]
      by_cases hjk : j = k
      · subst hjk
        rw [Quasitraces.singleI_apply_self]
        let y : B r j := x.snd.1 j
        exact congrArg (x.fst • (1 : B r j) + ·) ((one_mul y).trans (mul_one y).symm)
      · rw [Quasitraces.singleI_apply_ne r hjk]
        let y : B r j := x.snd.1 j
        exact congrArg (x.fst • (0 : B r j) + ·) ((zero_mul y).trans (mul_zero y).symm)
  dsimp [truncProj]
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => hcomm_one k

/-- For `a : PosMat (AlgebraA r)` and central projection `P`, `P̂ * a * P̂` is positive and
`a = P̂ * a * P̂ + (1 - P̂) * a * (1 - P̂)`. -/
noncomputable def scalarMat {A : Type*} [Ring A] (p : ℕ+) (c : A) :
    CStarMatrix (Fin p) (Fin p) A :=
  CStarMatrix.ofMatrix fun i j => if i = j then c else 0

lemma scalarMat_mul {A : Type*} [Ring A] (p : ℕ+) (c : A) (M : CStarMatrix (Fin p) (Fin p) A) :
    scalarMat p c * M = CStarMatrix.ofMatrix fun i j => c * M i j := by
  refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
  change ∑ l : Fin p, (if i = l then c else 0) * M l j = c * M i j
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli; rw [if_neg (Ne.symm hli), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma mul_scalarMat {A : Type*} [Ring A] (p : ℕ+) (M : CStarMatrix (Fin p) (Fin p) A) (c : A) :
    M * scalarMat p c = CStarMatrix.ofMatrix fun i j => M i j * c := by
  refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
  change ∑ l : Fin p, M i l * (if l = j then c else 0) = M i j * c
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj; rw [if_neg hlj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma scalarMat_isStarProjection {A : Type*} [CStarAlgebra A] {p : ℕ+} {c : A}
    (hc : IsStarProjection c) : IsStarProjection (scalarMat p c) := by
  constructor
  · change scalarMat p c * scalarMat p c = scalarMat p c
    rw [scalarMat_mul]
    refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
    change c * (if i = j then c else 0) = if i = j then c else 0
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; exact hc.isIdempotentElem
    · simp [hij]
  · change (scalarMat p c).conjTranspose = scalarMat p c
    refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
    change star (if j = i then c else 0) = if i = j then c else 0
    by_cases hij : i = j
    · subst hij; simp [hc.isSelfAdjoint.star_eq]
    · rw [if_neg (Ne.symm hij), if_neg hij, star_zero]

lemma scalarMat_comm {A : Type*} [Ring A] {p : ℕ+} {c : A}
    (hc : ∀ x : A, c * x = x * c) (M : CStarMatrix (Fin p) (Fin p) A) :
    scalarMat p c * M = M * scalarMat p c := by
  rw [scalarMat_mul, mul_scalarMat]
  refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
  change c * M i j = M i j * c
  exact hc _

lemma scalarMat_one_sub {A : Type*} [Ring A] (p : ℕ+) (c : A) :
    scalarMat p (1 - c) = 1 - scalarMat p c := by
  refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
  change (if i = j then 1 - c else 0) = (if i = j then 1 else 0) - (if i = j then c else 0)
  by_cases hij : i = j <;> simp [hij]

/-- For a central star projection `P` and `0 ≤ M`, `P * posCfc f M = posCfc f (P * M)` when `f 0 = 0`. -/
lemma central_proj_mul_posCfc {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {P M : A}
    (hP : IsStarProjection P) (hcomm : ∀ x : A, P * x = x * P)
    (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    P * posCfc f M = posCfc f (P * M) := by
  -- Both sides agree when multiplied by `P` and by `1 - P`!
  -- Actually even simpler: define `φ : A →⋆ₐ[ℂ] ...`? No, just use `posCfc_mul`?
  -- Wait: `P * M` and `(1 - P) * M` commute, and `M = P * M + (1 - P) * M`!
  -- Use polynomial approximation on `[0, ‖M‖]` (Weierstrass), or check on `C(X, ℂ)` via `cfc`!
  -- Wait: `x ↦ P * x` is a `NonUnitalStarAlgHom` on `A`! Does Mathlib have `cfc_map` or `map_cfc`?
  -- Even simpler: prove directly by approximating `f` uniformly on `[0, max ‖M‖ ‖P * M‖]` by
  -- polynomials `q` with `q 0 = 0`!
  -- Wait: for `q(t) = ∑_{j=1}^d c_j t^j`, `P * (M^j) = (P * M)^j` for all `j ≥ 1`!
  -- Let's prove `∀ ε > 0, ‖P * posCfc f M - posCfc f (P * M)‖ < ε` via Stone-Weierstrass (`polynomialFunctions`)!
  have hPM_nn : 0 ≤ P * M := by
    have : P * M = star P * M * P := by
      rw [hP.isSelfAdjoint.star_eq, mul_assoc, ← hcomm M, ← mul_assoc, hP.isIdempotentElem]
    rw [this]; exact Quasitraces.star_mul_mul_nonneg hM P
  have hpow : ∀ n : ℕ, 1 ≤ n → P * M ^ n = (P * M) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · simp
      · have ih' := ih (Nat.succ_pos m)
        calc P * M ^ (m + 2) = P * (M ^ (m + 1) * M) := by rw [pow_succ]
          _ = (P * M ^ (m + 1)) * M := (mul_assoc _ _ _).symm
          _ = (P * P) * M ^ (m + 1) * M := by rw [hP.isIdempotentElem]
          _ = P * (M ^ (m + 1) * P) * M := by rw [mul_assoc P P, hcomm (M ^ (m + 1))]
          _ = (P * M ^ (m + 1)) * (P * M) := by simp only [mul_assoc]
          _ = (P * M) ^ (m + 1) * (P * M) := by rw [ih']
          _ = (P * M) ^ (m + 2) := (pow_succ _ _).symm
  have hP_norm : ‖P‖ ≤ 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · have h1 : ‖P‖ * ‖P‖ = ‖P‖ := by
        calc ‖P‖ * ‖P‖ = ‖star P * P‖ := (CStarRing.norm_star_mul_self).symm
          _ = ‖P * P‖ := by rw [hP.isSelfAdjoint.star_eq]
          _ = ‖P‖ := by rw [hP.isIdempotentElem]
      have hpos : 0 < ‖P‖ := norm_pos_iff.mpr h0
      nlinarith
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_eq_norm]
  let R : ℝ := max ‖M‖ ‖P * M‖ + 1
  have hR_pos : 0 < R := by positivity
  -- Approximate `f` on `Set.Icc 0 R` within `ε / 4` by a polynomial `p : Polynomial ℝ`
  have hcont_on : ContinuousOn f (Set.Icc 0 R) := hf.continuousOn
  obtain ⟨poly, hpoly⟩ := exists_polynomial_near_of_continuousOn 0 R f hcont_on (ε / 4) (by positivity)
  -- Shift `poly` by `-poly.eval 0` so `q 0 = 0` and error on `[0, R]` is `≤ ε / 2`!
  let q : Polynomial ℝ := poly - Polynomial.C (poly.eval 0)
  have hq0 : q.eval 0 = 0 := by simp [q]
  have hq_err : ∀ t ∈ Set.Icc 0 R, |f t - q.eval t| ≤ ε / 2 := by
    intro t ht
    have h1 : |f t - poly.eval t| < ε / 4 := by rw [abs_sub_comm]; exact hpoly t ht
    have h0 : |poly.eval 0| < ε / 4 := by simpa [hf0] using hpoly 0 ⟨le_rfl, hR_pos.le⟩
    have hsplit : f t - q.eval t = (f t - poly.eval t) + poly.eval 0 := by
      simp [q]; ring
    rw [hsplit]
    calc |(f t - poly.eval t) + poly.eval 0|
        ≤ |f t - poly.eval t| + |poly.eval 0| := abs_add_le _ _
      _ ≤ ε / 4 + ε / 4 := by linarith
      _ = ε / 2 := by ring
  -- `P * posCfc (fun t => q.eval t) M = posCfc (fun t => q.eval t) (P * M)`
  have hpoly_eq : P * posCfc (fun t => q.eval t) M = posCfc (fun t => q.eval t) (P * M) := by
    -- Expand `q.eval t = ∑ i ∈ q.support, q.coeff i * t ^ i` (with `i ≥ 1` since `q.coeff 0 = 0`)
    have hq_coeff0 : q.coeff 0 = 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero] at hq0
    have hcfc_eval : ∀ (X : A) (hX : 0 ≤ X),
        posCfc (fun t => q.eval t) X = ∑ i ∈ q.support, (q.coeff i : ℂ) • X ^ i := by
      intro X hX
      have hfn : (fun t : ℝ => q.eval t) = fun t => ∑ i ∈ q.support, q.coeff i * t ^ i := by
        ext t; exact Polynomial.eval_eq_sum
      rw [hfn]
      -- Induction on finite sum of monomials
      have hpow_cfc : ∀ n : ℕ, posCfc (fun t : ℝ => t ^ n) X = X ^ n := by
        intro n
        induction n with
        | zero => simpa using posCfc_const (1 : ℝ) hX
        | succ k ihk =>
          simp_rw [pow_succ]
          have hpm := posCfc_mul (f := fun t : ℝ => t ^ k) (g := id)
            (continuous_pow k) continuous_id hX
          change posCfc (fun t : ℝ => t ^ k * id t) X = X ^ k * X
          rw [hpm, ihk, posCfc_id hX]
      have hsum : ∀ (S : Finset ℕ),
          posCfc (fun t : ℝ => ∑ i ∈ S, q.coeff i * t ^ i) X =
            ∑ i ∈ S, (q.coeff i : ℂ) • X ^ i := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [posCfc_zero]
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hadd := posCfc_add (f := fun t : ℝ => q.coeff a * t ^ a)
            (g := fun t : ℝ => ∑ i ∈ s, q.coeff i * t ^ i)
            (continuous_const.mul (continuous_pow a))
            (continuous_finsetSum s fun i _ => continuous_const.mul (continuous_pow i)) hX
          rw [hadd, ih]
          congr 1
          have hmul := posCfc_mul (f := fun _ : ℝ => q.coeff a) (g := fun t : ℝ => t ^ a)
            continuous_const (continuous_pow a) hX
          rw [hmul, posCfc_const (q.coeff a) hX, hpow_cfc a, smul_mul_assoc, one_mul]
      exact hsum q.support
    rw [hcfc_eval M hM, hcfc_eval (P * M) hPM_nn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_pos : 1 ≤ i := by
      have : i ≠ 0 := fun h => by
        subst h; exact Polynomial.mem_support_iff.mp hi hq_coeff0
      omega
    rw [mul_smul_comm, hpow i hi_pos]
  have h1 : ‖posCfc f M - posCfc (fun t => q.eval t) M‖ ≤ ε / 2 := by
    rw [← posCfc_sub hf q.continuous hM]
    exact norm_posCfc_le (ha := hM) (M := ε / 2) (hM := by positivity)
      (hbound := fun t ht => hq_err t ⟨ht.1, by linarith [ht.2, le_max_left ‖M‖ ‖P * M‖]⟩)
  have h2 : ‖posCfc f (P * M) - posCfc (fun t => q.eval t) (P * M)‖ ≤ ε / 2 := by
    rw [← posCfc_sub hf q.continuous hPM_nn]
    exact norm_posCfc_le (ha := hPM_nn) (M := ε / 2) (hM := by positivity)
      (hbound := fun t ht => hq_err t ⟨ht.1, by linarith [ht.2, le_max_right ‖M‖ ‖P * M‖]⟩)
  calc ‖P * posCfc f M - posCfc f (P * M)‖
      = ‖P * (posCfc f M - posCfc (fun t => q.eval t) M) -
          (posCfc f (P * M) - posCfc (fun t => q.eval t) (P * M))‖ := by
        congr 1; rw [mul_sub, hpoly_eq]; abel
    _ ≤ ‖P * (posCfc f M - posCfc (fun t => q.eval t) M)‖ +
          ‖posCfc f (P * M) - posCfc (fun t => q.eval t) (P * M)‖ := norm_sub_le _ _
    _ ≤ ‖P‖ * ‖posCfc f M - posCfc (fun t => q.eval t) M‖ +
          ‖posCfc f (P * M) - posCfc (fun t => q.eval t) (P * M)‖ := by
        gcongr; exact norm_mul_le _ _
    _ ≤ 1 * (ε / 2) + ε / 2 := by gcongr
    _ = ε := by ring

/-- The canonical unital `⋆`-algebra homomorphism `ℂ →⋆ₐ[ℂ] AlgebraA r`. -/
noncomputable def scalarStarAlgHom (r : ℕ+ → ℕ+) : ℂ →⋆ₐ[ℂ] AlgebraA r where
  toFun c := Unitization.inl c
  map_one' := rfl
  map_mul' a b := by simp [Unitization.inl_mul]
  map_zero' := rfl
  map_add' a b := by simp [Unitization.inl_add]
  commutes' _ := rfl
  map_star' a := Unitization.inl_star a

/-- Spectral projection `E₁` of a positive complex matrix `M` onto its positive eigenspace,
lifted to `M_p(AlgebraA r)` via `scalarStarAlgHom r`, satisfies `d(E₁) = rank(M)` for every
`d : DimFunc (AlgebraA r)`. -/
lemma dimFunc_lift_spectral_proj (r : ℕ+ → ℕ+) (d : DimFunc (AlgebraA r))
    {p : ℕ+} (S : Finset (Fin p)) (U : Matrix (Fin p) (Fin p) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin p) ℂ) :
    let inlMat := mapMatStarAlgHom (scalarStarAlgHom r) (p := p)
    let D_S : CStarMatrix (Fin p) (Fin p) ℂ :=
      CStarMatrix.ofMatrix (Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0)
    let E_S : CStarMatrix (Fin p) (Fin p) (AlgebraA r) :=
      inlMat (CStarMatrix.ofMatrix U * D_S * (CStarMatrix.ofMatrix U).conjTranspose)
    have hE_nn : 0 ≤ E_S := by
      have hD_proj : IsStarProjection D_S := by
        constructor
        · change D_S * D_S = D_S
          refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
          change ∑ l : Fin p, (if i = l then if i ∈ S then (1 : ℂ) else 0 else 0) *
              (if l = j then if l ∈ S then 1 else 0 else 0) =
            if i = j then if i ∈ S then 1 else 0 else 0
          rw [Finset.sum_eq_single i]
          · by_cases hij : i = j <;> by_cases hiS : i ∈ S <;> simp [hij, hiS]
          · intro l _ hli; rw [if_neg (Ne.symm hli), zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
        · change D_S.conjTranspose = D_S
          refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
          change star (if j = i then if j ∈ S then (1 : ℂ) else 0 else 0) =
            if i = j then if i ∈ S then 1 else 0 else 0
          by_cases hij : i = j
          · subst hij; by_cases hiS : i ∈ S <;> simp [hiS]
          · rw [if_neg (Ne.symm hij), if_neg hij, star_zero]
      have hU_mul : CStarMatrix.ofMatrix U * (CStarMatrix.ofMatrix U).conjTranspose = 1 :=
        congrArg CStarMatrix.ofMatrix (Matrix.mem_unitaryGroup_iff.mp hU)
      have hU_mul' : (CStarMatrix.ofMatrix U).conjTranspose * CStarMatrix.ofMatrix U = 1 :=
        congrArg CStarMatrix.ofMatrix (Matrix.mem_unitaryGroup_iff'.mp hU)
      have hprojC : IsStarProjection (CStarMatrix.ofMatrix U * D_S * (CStarMatrix.ofMatrix U).conjTranspose) := by
        constructor
        · calc (CStarMatrix.ofMatrix U * D_S * (CStarMatrix.ofMatrix U).conjTranspose) *
                (CStarMatrix.ofMatrix U * D_S * (CStarMatrix.ofMatrix U).conjTranspose)
              = CStarMatrix.ofMatrix U * D_S * ((CStarMatrix.ofMatrix U).conjTranspose * CStarMatrix.ofMatrix U) *
                D_S * (CStarMatrix.ofMatrix U).conjTranspose := by noncomm_ring
            _ = CStarMatrix.ofMatrix U * (D_S * D_S) * (CStarMatrix.ofMatrix U).conjTranspose := by
                rw [hU_mul', mul_one]; noncomm_ring
            _ = _ := by rw [hD_proj.isIdempotentElem]
        · change star (CStarMatrix.ofMatrix U * D_S * star (CStarMatrix.ofMatrix U)) = _
          rw [star_mul, star_mul, star_star, hD_proj.isSelfAdjoint.star_eq]; noncomm_ring
      have hE_proj : IsStarProjection E_S :=
        ⟨by change E_S * E_S = E_S; rw [← map_mul, hprojC.isIdempotentElem],
         by rw [IsSelfAdjoint, ← map_star, hprojC.isSelfAdjoint.star_eq]⟩
      exact hE_proj.nonneg
    d ⟨p, E_S, hE_nn⟩ = (S.card : ℝ) := by
  intro inlMat D_S E_S hE_nn
  -- Step 1: `E_S` is unitarily equivalent (hence Cuntz equivalent) to `inlMat D_S`
  let U_A : CStarMatrix (Fin p) (Fin p) (AlgebraA r) := inlMat (CStarMatrix.ofMatrix U)
  have hUA_mul : U_A.conjTranspose * U_A = 1 := by
    change star (inlMat (CStarMatrix.ofMatrix U)) * inlMat (CStarMatrix.ofMatrix U) = 1
    rw [← map_star, ← map_mul]
    have : star (CStarMatrix.ofMatrix U) * CStarMatrix.ofMatrix U = 1 :=
      congrArg CStarMatrix.ofMatrix (Matrix.mem_unitaryGroup_iff'.mp hU)
    rw [this, map_one]
  have hUA_mul' : U_A * U_A.conjTranspose = 1 := by
    change inlMat (CStarMatrix.ofMatrix U) * star (inlMat (CStarMatrix.ofMatrix U)) = 1
    rw [← map_star, ← map_mul]
    have : CStarMatrix.ofMatrix U * star (CStarMatrix.ofMatrix U) = 1 :=
      congrArg CStarMatrix.ofMatrix (Matrix.mem_unitaryGroup_iff.mp hU)
    rw [this, map_one]
  have hDS_nn : 0 ≤ inlMat D_S := by
    have : inlMat D_S = star (inlMat D_S) * inlMat D_S := by
      rw [← map_star, ← map_mul]; congr 1
      refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
      change (if i = j then if i ∈ S then (1 : ℂ) else 0 else 0) =
        ∑ l : Fin p, star (if l = i then if l ∈ S then (1 : ℂ) else 0 else 0) *
          (if l = j then if l ∈ S then 1 else 0 else 0)
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> by_cases hiS : i ∈ S <;> simp [hij, hiS]
      · intro l _ hli; rw [if_neg hli, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [this]; exact star_mul_self_nonneg _
  have hES_eq : E_S = U_A * inlMat D_S * U_A.conjTranspose := by
    change inlMat (CStarMatrix.ofMatrix U * D_S * star (CStarMatrix.ofMatrix U)) = _
    rw [map_mul, map_mul, map_star]; rfl
  have h1 : CuntzSubequiv ⟨p, E_S, hE_nn⟩ ⟨p, inlMat D_S, hDS_nn⟩ := by
    intro ε hε; refine ⟨U_A.conjTranspose, ?_⟩
    have : U_A.conjTranspose.conjTranspose = U_A := star_star U_A
    change ‖U_A.conjTranspose.conjTranspose * inlMat D_S * U_A.conjTranspose - E_S‖ < ε
    rw [this, hES_eq, sub_self, norm_zero]; exact hε
  have h2 : CuntzSubequiv ⟨p, inlMat D_S, hDS_nn⟩ ⟨p, E_S, hE_nn⟩ := by
    intro ε hε; refine ⟨U_A, ?_⟩
    have hconj : U_A.conjTranspose * E_S * U_A = inlMat D_S := by
      rw [hES_eq]
      calc U_A.conjTranspose * (U_A * inlMat D_S * U_A.conjTranspose) * U_A
          = (U_A.conjTranspose * U_A) * inlMat D_S * (U_A.conjTranspose * U_A) := by noncomm_ring
        _ = inlMat D_S := by rw [hUA_mul, one_mul, mul_one]
    rw [hconj, sub_self, norm_zero]; exact hε
  rw [d.congr h1 h2]
  -- Step 2: `inlMat D_S` is Cuntz equivalent to `(PosMat.one (AlgebraA r)).nsmul S.card`!
  -- Write `inlMat D_S` as a permutation-conjugate of `diag(1, ..., 1, 0, ..., 0)` or directly
  -- construct the partial isometry `V : CStarMatrix (Fin (nsmul S.card).1) (Fin p)`!
  -- Actually, even simpler: prove by induction on `S`? No, just build the rectangular partial isometry
  -- between `inlMat D_S` and `((PosMat.one (AlgebraA r)).nsmul S.card)` in 15 lines!
  have hsz_gen : ∀ m : ℕ, ((PosMat.one (AlgebraA r)).nsmul m).1.val = m + 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => change 1 + ((PosMat.one (AlgebraA r)).nsmul m).1.val = m + 1 + 1; omega
  have hsz : ((PosMat.one (AlgebraA r)).nsmul S.card).1.val = S.card + 1 := hsz_gen S.card
  have hnsmul_entry : ∀ (m : ℕ) (i j : Fin ((PosMat.one (AlgebraA r)).nsmul m).1),
      ((PosMat.one (AlgebraA r)).nsmul m).2.1 i j = if i = j ∧ i.val < m then 1 else 0 := by
    intro m
    induction m with
    | zero =>
      intro i j
      change (0 : AlgebraA r) = if i = j ∧ i.val < 0 then 1 else 0
      simp
    | succ m ih =>
      intro i j
      change PosMat.blockDiag (PosMat.one (AlgebraA r)).2.1
        ((PosMat.one (AlgebraA r)).nsmul m).2.1 i j = _
      erw [blockDiag_apply]
      by_cases hi : i.val < ((PosMat.one (AlgebraA r)).1 : ℕ)
      · by_cases hj : j.val < ((PosMat.one (AlgebraA r)).1 : ℕ)
        · rw [dif_pos hi, dif_pos hj]
          have h11 : (PosMat.one (AlgebraA r)).2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ = 1 := by
            change (1 : CStarMatrix (Fin 1) (Fin 1) (AlgebraA r)) ⟨i.val, hi⟩ ⟨j.val, hj⟩ = 1
            rw [CStarMatrix.one_apply, if_pos (Fin.ext (by change i.val < 1 at hi; change j.val < 1 at hj; omega))]
          rw [h11, if_pos ⟨Fin.ext (by change i.val < 1 at hi; change j.val < 1 at hj; omega), by change i.val < 1 at hi; omega⟩]
        · rw [dif_pos hi, dif_neg hj, if_neg (fun h => hj (by rw [← h.1]; exact hi))]
      · by_cases hj : j.val < ((PosMat.one (AlgebraA r)).1 : ℕ)
        · rw [dif_neg hi, dif_pos hj, if_neg (fun h => hi (by rw [h.1]; exact hj))]
        · rw [dif_neg hi, dif_neg hj, ih]
          change ¬ i.val < 1 at hi; change ¬ j.val < 1 at hj
          refine if_congr ⟨?_, ?_⟩ rfl rfl
          · rintro ⟨h1, h2⟩
            have hval : i.val - 1 = j.val - 1 := congrArg Fin.val h1
            change i.val - 1 < m at h2
            exact ⟨Fin.ext (by omega), by omega⟩
          · rintro ⟨rfl, h2⟩
            exact ⟨Fin.ext rfl, by change i.val - 1 < m; omega⟩
  -- Enumerate `S` via `e : Fin S.card ≃ S`
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let V : CStarMatrix (Fin ((PosMat.one (AlgebraA r)).nsmul S.card).1) (Fin p) (AlgebraA r) :=
    CStarMatrix.ofMatrix fun a j =>
      if h : a.val < S.card then if (e ⟨a.val, h⟩).1 = j then 1 else 0 else 0
  have hV1 : V.conjTranspose * ((PosMat.one (AlgebraA r)).nsmul S.card).2.1 * V = inlMat D_S := by
    refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
    change ∑ l, (∑ m, star (if h : m.val < S.card then if (e ⟨m.val, h⟩).1 = i then (1 : AlgebraA r) else 0 else 0) *
        ((PosMat.one (AlgebraA r)).nsmul S.card).2.1 m l) *
      (if h : l.val < S.card then if (e ⟨l.val, h⟩).1 = j then 1 else 0 else 0) =
      scalarStarAlgHom r (if i = j then if i ∈ S then 1 else 0 else 0)
    have hinner : ∀ l : Fin ((PosMat.one (AlgebraA r)).nsmul S.card).1,
        (∑ m, star (if h : m.val < S.card then if (e ⟨m.val, h⟩).1 = i then (1 : AlgebraA r) else 0 else 0) *
          ((PosMat.one (AlgebraA r)).nsmul S.card).2.1 m l) *
        (if h : l.val < S.card then if (e ⟨l.val, h⟩).1 = j then 1 else 0 else 0) =
        if h : l.val < S.card then
          if (e ⟨l.val, h⟩).1 = i ∧ (e ⟨l.val, h⟩).1 = j then 1 else 0
        else 0 := by
      intro l
      rw [Finset.sum_eq_single l]
      · rw [hnsmul_entry S.card l l]
        by_cases hl : l.val < S.card
        · have hll : l = l ∧ l.val < S.card := ⟨rfl, hl⟩
          rw [if_pos hll, dif_pos hl, dif_pos hl, dif_pos hl]
          by_cases h1 : (e ⟨l.val, hl⟩).1 = i <;> by_cases h2 : (e ⟨l.val, hl⟩).1 = j <;> simp [h1, h2]
          by_cases hji : j = i <;> simp [hji]
        · simp [hl]
      · intro m _ hml
        rw [hnsmul_entry S.card m l, if_neg (fun h => hml h.1), mul_zero]
      · intro h; exact absurd (Finset.mem_univ l) h
    simp_rw [hinner]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      by_cases hiS : i ∈ S
      · rw [if_pos hiS, map_one]
        let idx : Fin ((PosMat.one (AlgebraA r)).nsmul S.card).1 :=
          ⟨(e.symm ⟨i, hiS⟩).val, by omega⟩
        rw [Finset.sum_eq_single idx]
        · have hlt : idx.val < S.card := (e.symm ⟨i, hiS⟩).isLt
          simp [idx, hlt]
        · intro l _ hne
          by_cases hl : l.val < S.card
          · rw [dif_pos hl, if_neg]
            rintro ⟨h1, _⟩
            apply hne; ext
            have heq : e ⟨l.val, hl⟩ = ⟨i, hiS⟩ := Subtype.ext h1
            have := congrArg (fun x => (e.symm x).val) heq
            simpa [idx] using this
          · rw [dif_neg hl]
        · intro h; exact absurd (Finset.mem_univ idx) h
      · rw [if_neg hiS, map_zero]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l.val < S.card
        · rw [dif_pos hl, if_neg]
          rintro ⟨h1, _⟩; exact hiS (h1 ▸ (e ⟨l.val, hl⟩).2)
        · rw [dif_neg hl]
    · rw [if_neg hij, map_zero]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l.val < S.card
      · rw [dif_pos hl, if_neg]; rintro ⟨h1, h2⟩; exact hij (h1.symm.trans h2)
      · rw [dif_neg hl]
  have hV2 : V * inlMat D_S * V.conjTranspose = ((PosMat.one (AlgebraA r)).nsmul S.card).2.1 := by
    refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun a b => ?_)
    change ∑ j : Fin p, (∑ m : Fin p,
        (if h : a.val < S.card then if (e ⟨a.val, h⟩).1 = m then (1 : AlgebraA r) else 0 else 0) *
        scalarStarAlgHom r (if m = j then if m ∈ S then 1 else 0 else 0)) *
      star (if h : b.val < S.card then if (e ⟨b.val, h⟩).1 = j then (1 : AlgebraA r) else 0 else 0) =
      ((PosMat.one (AlgebraA r)).nsmul S.card).2.1 a b
    rw [hnsmul_entry S.card a b]
    by_cases ha : a.val < S.card
    · by_cases hb : b.val < S.card
      · let i0 : Fin p := (e ⟨a.val, ha⟩).1
        rw [Finset.sum_eq_single i0]
        · rw [Finset.sum_eq_single i0]
          · simp only [dif_pos ha, dif_pos hb, if_pos rfl, if_pos (e ⟨a.val, ha⟩).2, map_one,
              one_mul, i0]
            by_cases hab : a = b
            · subst hab; simp [ha]
            · have hne : (e ⟨b.val, hb⟩).1 ≠ (e ⟨a.val, ha⟩).1 := by
                intro h
                have heq : (⟨b.val, hb⟩ : Fin S.card) = ⟨a.val, ha⟩ := e.injective (Subtype.ext h)
                exact hab (Fin.ext (congrArg Fin.val heq).symm)
              simp [hab, hne]
          · intro j _ hji
            rw [if_neg hji, map_zero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i0) h
        · intro j _ hji
          have : (∑ m : Fin p, (if h : a.val < S.card then if (e ⟨a.val, h⟩).1 = m then (1 : AlgebraA r) else 0 else 0) *
              scalarStarAlgHom r (if m = j then if m ∈ S then 1 else 0 else 0)) = 0 := by
            rw [Finset.sum_eq_single j]
            · rw [dif_pos ha, if_neg (Ne.symm hji), zero_mul]
            · intro m _ hmj; rw [if_neg hmj, map_zero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [this, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i0) h
      · have hab : ¬ (a = b ∧ a.val < S.card) := fun h => hb (h.1 ▸ ha)
        rw [if_neg hab]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hb]
    · have hab : ¬ (a = b ∧ a.val < S.card) := fun h => ha h.2
      rw [if_neg hab]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : (∑ m : Fin p, (if h : a.val < S.card then if (e ⟨a.val, h⟩).1 = m then (1 : AlgebraA r) else 0 else 0) *
          scalarStarAlgHom r (if m = j then if m ∈ S then 1 else 0 else 0)) = 0 :=
        Finset.sum_eq_zero fun m _ => by simp [ha]
      rw [this, zero_mul]
  have hsub1 : CuntzSubequiv ⟨p, inlMat D_S, hDS_nn⟩ ((PosMat.one (AlgebraA r)).nsmul S.card) := by
    intro ε hε; exact ⟨V, by rw [hV1, sub_self, norm_zero]; exact hε⟩
  have hsub2 : CuntzSubequiv ((PosMat.one (AlgebraA r)).nsmul S.card) ⟨p, inlMat D_S, hDS_nn⟩ := by
    intro ε hε; exact ⟨V.conjTranspose, by
      have : V.conjTranspose.conjTranspose = V :=
        CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => by
          change star (star (V i j)) = V i j; exact star_star _)
      rw [this, hV2, sub_self, norm_zero]; exact hε⟩
  rw [d.congr hsub1 hsub2, d.map_nsmul, d.map_one, mul_one]

end BlackadarHandelman
