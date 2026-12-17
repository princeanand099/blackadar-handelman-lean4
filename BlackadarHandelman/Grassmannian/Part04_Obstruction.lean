import ChallengeDefs
import BlackadarHandelman.Grassmannian.Part01_AtlasAndSmoothLift
import BlackadarHandelman.Grassmannian.Part02_ChernWeil
import BlackadarHandelman.Grassmannian.Part03a_PositivityAtZero
import BlackadarHandelman.Grassmannian.Part03b_Stokes
import BlackadarHandelman.SingularDimFunc.ObstructionAndRank

/-!
# Proposition 3.4: The Grassmannian Obstruction on `Gr(k, (r_k + 1)k)`

Assembles the smooth isometry lift (`Part01_AtlasAndSmoothLift`), the Chern–Weil transgression
identity (`Part02_ChernWeil`), pointwise strict positivity of `c_m(1 - P)^k` on every affine chart
(`Part03a_PositivityAtZero`), and Stokes' theorem on `Gr(k, k + m)` (`Part03b_Stokes`) to prove
`grassmannianObstruction_holds : ∀ r, GrassmannianObstruction r`.
-/

open scoped Matrix.Norms.Elementwise Topology BigOperators ComplexOrder Matrix
open Filter Set

namespace BlackadarHandelman

open Grassmannian ChernWeil

/-! ### Helper Lemmas -/

/-- Continuous `ℝ`-linear map from `CSM p q` to `Matrix (Fin p) (Fin q) ℂ` with the elementwise norm. -/
private noncomputable def csmToMatrixCLM (p q : ℕ) :
    CSM p q →L[ℝ] Matrix (Fin p) (Fin q) ℂ := by
  have : FiniteDimensional ℂ (CSM p q) := CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ (CSM p q) := FiniteDimensional.trans ℝ ℂ (CSM p q)
  exact LinearMap.toContinuousLinearMap
    { toFun := fun A => CStarMatrix.ofMatrix.symm A
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Entrywise identification of `ChernWeil.diagCopies` with the `divNat`/`modNat` block-diagonal
matrix `P_diag_ext`. -/
private lemma diagCopies_apply_eq_ite {E : Type*} {n : ℕ} (k : ℕ)
    (q : E → Matrix (Fin n) (Fin n) ℂ) (x : E) (i j : Fin (k * n)) :
    diagCopies k q x i j =
      if i.divNat = j.divNat then q x i.modNat j.modNat else 0 := by
  induction k with
  | zero => exact (Fin.cast (zero_mul n) i).elim0
  | succ k ih =>
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
      subst h; simp at i; exact i.elim0
    have hmul : (k + 1) * n = k * n + n := by ring
    change (Matrix.fromBlocks (diagCopies k q x) 0 0 (q x))
      (finSumFinEquiv.symm (finCongr (by ring : k * n + n = (k + 1) * n).symm i))
      (finSumFinEquiv.symm (finCongr (by ring : k * n + n = (k + 1) * n).symm j)) = _
    have hdiv_lt : ∀ t : Fin ((k + 1) * n), t.val < k * n ↔ t.divNat.val < k := fun t => by
      change t.val < k * n ↔ t.val / n < k
      rw [Nat.div_lt_iff_lt_mul hn]
    have hdiv_eq : ∀ t : Fin ((k + 1) * n), ¬ t.val < k * n → t.divNat.val = k := fun t ht => by
      have h1 : t.divNat.val < k + 1 := t.divNat.isLt
      have h2 : ¬ t.divNat.val < k := mt (hdiv_lt t).mpr ht
      omega
    have hsymm_lt : ∀ (t : Fin ((k + 1) * n)) (ht : t.val < k * n),
        finSumFinEquiv.symm (finCongr (by ring : k * n + n = (k + 1) * n).symm t) =
          Sum.inl ⟨t.val, ht⟩ := fun t ht => by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext; simp [finSumFinEquiv_apply_left]
    have hsymm_ge : ∀ (t : Fin ((k + 1) * n)) (ht : ¬ t.val < k * n),
        finSumFinEquiv.symm (finCongr (by ring : k * n + n = (k + 1) * n).symm t) =
          Sum.inr ⟨t.val - k * n, by have := t.isLt; omega⟩ := fun t ht => by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext; simp [finSumFinEquiv_apply_right]; omega
    by_cases hi : i.val < k * n <;> by_cases hj : j.val < k * n
    · rw [hsymm_lt i hi, hsymm_lt j hj, Matrix.fromBlocks_apply₁₁, ih]
      have hdiv_i : (⟨i.val, hi⟩ : Fin (k * n)).divNat.val = i.divNat.val := rfl
      have hdiv_j : (⟨j.val, hj⟩ : Fin (k * n)).divNat.val = j.divNat.val := rfl
      have hmod_i : (⟨i.val, hi⟩ : Fin (k * n)).modNat = i.modNat := Fin.ext rfl
      have hmod_j : (⟨j.val, hj⟩ : Fin (k * n)).modNat = j.modNat := Fin.ext rfl
      have hiff : (⟨i.val, hi⟩ : Fin (k * n)).divNat = (⟨j.val, hj⟩ : Fin (k * n)).divNat ↔
          i.divNat = j.divNat := by
        constructor <;> intro h <;> exact Fin.ext (by simpa [hdiv_i, hdiv_j] using congrArg Fin.val h)
      rw [hmod_i, hmod_j]; by_cases h : i.divNat = j.divNat <;> simp [h, hiff]
    · rw [hsymm_lt i hi, hsymm_ge j hj, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hne : i.divNat ≠ j.divNat := by
        intro heq
        have h1 : i.divNat.val < k := (hdiv_lt i).mp hi
        have h2 : j.divNat.val = k := hdiv_eq j hj
        have h3 := congrArg Fin.val heq
        omega
      simp [hne]
    · rw [hsymm_ge i hi, hsymm_lt j hj, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hne : i.divNat ≠ j.divNat := by
        intro heq
        have h1 : i.divNat.val = k := hdiv_eq i hi
        have h2 : j.divNat.val < k := (hdiv_lt j).mp hj
        have h3 := congrArg Fin.val heq
        omega
      simp [hne]
    · rw [hsymm_ge i hi, hsymm_ge j hj, Matrix.fromBlocks_apply₂₂]
      have heq : i.divNat = j.divNat := Fin.ext (by rw [hdiv_eq i hi, hdiv_eq j hj])
      have hmod_i : (⟨i.val - k * n, by have := i.isLt; omega⟩ : Fin n) = i.modNat := by
        ext; change i.val - k * n = i.val % n
        have hdiv : i.val / n = k := hdiv_eq i hi
        have hdm := Nat.div_add_mod i.val n
        rw [hdiv, mul_comm] at hdm; omega
      have hmod_j : (⟨j.val - k * n, by have := j.isLt; omega⟩ : Fin n) = j.modNat := by
        ext; change j.val - k * n = j.val % n
        have hdiv : j.val / n = k := hdiv_eq j hj
        have hdm := Nat.div_add_mod j.val n
        rw [hdiv, mul_comm] at hdm; omega
      simp [heq, hmod_i, hmod_j]

/-- The real part of the trace of any orthogonal projection is non-negative. -/
private lemma trace_re_nonneg_of_isStarProjection {n : ℕ} {P : CSM n n}
    (hP : IsStarProjection P) :
    0 ≤ (Matrix.trace (CStarMatrix.ofMatrix.symm P)).re := by
  have hPe : P.conjTranspose * P = P := by
    rw [← CStarMatrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hii : CStarMatrix.ofMatrix.symm P i i = ∑ j : Fin n, star (P j i) * P j i :=
    congrArg (fun M : CSM n n => M i i) hPe.symm
  rw [hii, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast
  exact sq_nonneg _

/-- `pullbackForm` depends only on the germ of the map at `x`. -/
private lemma pullbackForm_congr_nhds {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {p : ℕ}
    {f g : E' → E} {x : E'} (hfg : f =ᶠ[𝓝 x] g) (ω : Form E p) :
    pullbackForm f ω x = pullbackForm g ω x := by
  ext v
  simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    hfg.eq_of_nhds, hfg.fderiv_eq]

/-- `pullbackForm` commutes with `castForm`. -/
private lemma pullbackForm_castForm {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {p q : ℕ}
    (h : p = q) (f : E' → E) (ω : Form E p) (x : E') :
    pullbackForm f (castForm h ω) x = castAlt h (pullbackForm f ω x) := by
  subst h; rfl

/-! ### General Obstruction on `Gr(k, k + m)` -/

/-- **Proposition 3.4 on `Gr(k, k + m)`**: For any `k > 0` and `m > 0`, if there exists a
continuous map `x : Gr k (k + m) → M_{D(k+m), k(k+m)}(ℂ)` satisfying
`‖x(V)ᴴ x(V) - diag_k(V)‖ < 1/4` for all `V ∈ Gr k (k + m)`, then `k ≤ D`. -/
theorem grassmannianObstruction_km {k m D : ℕ} (hk : 0 < k) (hm : 0 < m)
    (x : Gr k (k + m) → CSM (D * (k + m)) (k * (k + m)))
    (hx_cont : Continuous x)
    (hx_approx : ∀ V : Gr k (k + m),
      ‖(x V).conjTranspose * x V - P_diag k (k + m) V‖ < 1 / 4) :
    k ≤ D := by
  by_contra hlt
  push Not at hlt
  -- 1. Lift the approximate partial isometry to an exact continuous partial isometry,
  --    then smooth it on an open neighborhood Ω ⊆ M_{k+m}(ℂ) of Gr(k, k + m).
  obtain ⟨W, hW_cont, hW_iso⟩ := exists_continuous_isometry_of_approx x hx_cont hx_approx
  obtain ⟨Ω, U, hΩ_open, hU_cd, hV_mem, hU_iso, hU_proj⟩ :=
    exists_smooth_isometry_of_continuous W hW_cont hW_iso
  obtain ⟨_hR_cd, hR_proj, hR_tr⟩ := smoothComplementProj hU_cd hU_iso hU_proj
  -- 2. Establish rank(R) = D*(k+m) - k^2 < m*k using non-negativity of trace(R) and D < k.
  have hkk_le : k * k ≤ D * (k + m) := by
    let V₀ : Gr k (k + m) := chart0 k m 0
    have hnn := trace_re_nonneg_of_isStarProjection (hR_proj V₀)
    rw [hR_tr V₀] at hnn
    simp only [Complex.sub_re, Complex.natCast_re] at hnn
    exact_mod_cast (sub_nonneg.mp hnn)
  have hrR_lt : D * (k + m) - k * k < m * k := by
    have hD1 : D + 1 ≤ k := hlt
    have h1 : D * (k + m) + (k + m) ≤ k * (k + m) := by
      calc D * (k + m) + (k + m) = (D + 1) * (k + m) := by ring
        _ ≤ k * (k + m) := Nat.mul_le_mul_right (k + m) hD1
    have h2 : k * (k + m) = k * k + m * k := by ring
    omega
  -- 3. Finite-dimensional instances on E_chart k m and the ambient matrix space.
  have : FiniteDimensional ℂ (E_chart k m) :=
    CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ (E_chart k m) := FiniteDimensional.trans ℝ ℂ (E_chart k m)
  have : FiniteDimensional ℂ (CSM (k + m) (k + m)) :=
    CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ (CSM (k + m) (k + m)) :=
    FiniteDimensional.trans ℝ ℂ (CSM (k + m) (k + m))
  -- 4. Ambient smooth maps q_amb, U_amb on Ω and chartwise maps qσ, Uσ on E_chart k m.
  let q_amb : CSM (k + m) (k + m) → Matrix (Fin (k + m)) (Fin (k + m)) ℂ :=
    fun A => CStarMatrix.ofMatrix.symm A
  let U_amb : CSM (k + m) (k + m) → Matrix (Fin (D * (k + m))) (Fin (k * (k + m))) ℂ :=
    fun A => CStarMatrix.ofMatrix.symm (U A)
  have hq_amb_cd : ContDiffOn ℝ (⊤ : ℕ∞) q_amb Ω :=
    (csmToMatrixCLM (k + m) (k + m)).contDiff.contDiffOn
  have hU_amb_cd : ContDiffOn ℝ (⊤ : ℕ∞) U_amb Ω :=
    ((csmToMatrixCLM (D * (k + m)) (k * (k + m))).contDiff.comp_contDiffOn hU_cd).of_le le_top
  have hchartPermVal_cd : ∀ σ : Equiv.Perm (Fin (k + m)), ContDiff ℝ ⊤ (chartPermVal σ) := fun σ =>
    (contDiff_conjGrVal (permUnitary σ)).comp (contDiff_chart0Val k m)
  let qσ : Equiv.Perm (Fin (k + m)) → E_chart k m → Matrix (Fin (k + m)) (Fin (k + m)) ℂ :=
    fun σ Z => q_amb (chartPermVal σ Z)
  let Uσ : Equiv.Perm (Fin (k + m)) → E_chart k m → Matrix (Fin (D * (k + m))) (Fin (k * (k + m))) ℂ :=
    fun σ Z => U_amb (chartPermVal σ Z)
  have hqσ_cd : ∀ σ, ContDiffOn ℝ (⊤ : ℕ∞) (qσ σ) Set.univ := fun σ =>
    hq_amb_cd.comp ((hchartPermVal_cd σ).of_le le_top).contDiffOn (fun Z _ => hV_mem (chartPerm σ Z))
  have hUσ_cd : ∀ σ, ContDiffOn ℝ (⊤ : ℕ∞) (Uσ σ) Set.univ := fun σ =>
    hU_amb_cd.comp ((hchartPermVal_cd σ).of_le le_top).contDiffOn (fun Z _ => hV_mem (chartPerm σ Z))
  -- 5. Define the chartwise transgression (2*m*k - 1)-forms η σ.
  have hdeg : 2 * (m * k) - 1 = 2 * m * k - 1 := by rw [mul_assoc]
  let η_raw : Equiv.Perm (Fin (k + m)) → Form (E_chart k m) (2 * (m * k) - 1) :=
    fun σ => obstructionTransgression (qσ σ) (Uσ σ) (m * k)
  let η : Equiv.Perm (Fin (k + m)) → Form (E_chart k m) (2 * m * k - 1) :=
    fun σ => castForm hdeg (η_raw σ)
  -- 6. Smoothness of η σ on E_chart k m.
  have hη_smooth : ∀ σ, ContDiff ℝ (⊤ : ℕ∞) (η σ) := fun σ =>
    contDiffOn_univ.mp (castForm_isSmoothOn hdeg
      (obstructionTransgression_isSmoothOn isOpen_univ (hqσ_cd σ) (hUσ_cd σ) (m * k)))
  -- 7. Chartwise pullback compatibility of η via the ambient transgression form on Ω.
  let η_amb : Form (CSM (k + m) (k + m)) (2 * (m * k) - 1) :=
    obstructionTransgression q_amb U_amb (m * k)
  have hη_raw_eq : ∀ σ Z, η_raw σ Z = pullbackForm (chartPermVal σ) η_amb Z := fun σ Z =>
    (obstructionTransgression_pullback isOpen_univ hΩ_open
      ((hchartPermVal_cd σ).of_le le_top).contDiffOn
      (fun W _ => hV_mem (chartPerm σ W)) hq_amb_cd hU_amb_cd (m * k) Z (Set.mem_univ Z)).symm
  have hη_compat : ∀ σ τ Z, chartPerm τ Z ∈ chartOpen σ →
      η τ Z = pullbackForm (fun W => chartInv σ (chartPermVal τ W)) (η σ) Z := by
    intro σ τ Z hZ
    let f : E_chart k m → E_chart k m := fun W => chartInv σ (chartPermVal τ W)
    let Ω_τσ : Set (E_chart k m) := { W | chartPerm τ W ∈ chartOpen σ }
    have hΩ_τσ_open : IsOpen Ω_τσ :=
      (isOpen_chartOpen σ).preimage ((hchartPermVal_cd τ).continuous.subtype_mk _)
    have hf_diff : DifferentiableAt ℝ f Z :=
      ((contDiffOn_transitionMap τ σ).differentiableOn (by simp)).differentiableAt
        (hΩ_τσ_open.mem_nhds hZ)
    have hσ_diff : DifferentiableAt ℝ (chartPermVal σ) (f Z) :=
      (hchartPermVal_cd σ).differentiable (by simp) (f Z)
    have hcomp_ev : (chartPermVal σ ∘ f) =ᶠ[𝓝 Z] chartPermVal τ := by
      filter_upwards [hΩ_τσ_open.mem_nhds hZ] with W hW
      exact congrArg Subtype.val (chartPerm_chartInv σ hW)
    have hraw_eq : η_raw τ Z = pullbackForm f (η_raw σ) Z := by
      have hpull_eq : pullbackForm f (η_raw σ) Z =
          pullbackForm f (pullbackForm (chartPermVal σ) η_amb) Z := by
        ext v
        simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        rw [hη_raw_eq σ (f Z)]
        rfl
      rw [hpull_eq, ← pullback_comp η_amb hf_diff hσ_diff,
        pullbackForm_congr_nhds hcomp_ev η_amb, ← hη_raw_eq τ Z]
    change castAlt hdeg (η_raw τ Z) = pullbackForm f (castForm hdeg (η_raw σ)) Z
    rw [pullbackForm_castForm, hraw_eq]
  -- 8. Exactness and strict positivity of d(η σ) on every chart.
  have hmk : 1 ≤ m * k := Nat.mul_pos hm hk
  have hpos : ∀ σ Z, 0 < ((ChernWeil.extDeriv (η σ) Z)
      (stdBasis_basis k m ∘ Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos two_pos hm) hk)))).re := by
    intro σ Z
    have hq_proj : ∀ W ∈ (Set.univ : Set (E_chart k m)), qσ σ W * qσ σ W = qσ σ W := fun W _ =>
      congrArg CStarMatrix.ofMatrix.symm (chartPerm σ W).2.1.isIdempotentElem.eq
    have hq_herm : ∀ W ∈ (Set.univ : Set (E_chart k m)), (qσ σ W).IsHermitian := fun W _ => by
      have hs := (chartPerm σ W).2.1.isSelfAdjoint.star_eq
      change (CStarMatrix.ofMatrix.symm (chartPermVal σ W))ᴴ = CStarMatrix.ofMatrix.symm (chartPermVal σ W)
      exact congrArg CStarMatrix.ofMatrix.symm hs
    have hQ_rank : ∀ W ∈ (Set.univ : Set (E_chart k m)),
        ∃ rQ ≤ m, Matrix.trace (1 - qσ σ W) = (rQ : ℂ) := fun W _ => by
      refine ⟨m, le_rfl, ?_⟩
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
      change ((k + m : ℕ) : ℂ) - Matrix.trace (CStarMatrix.ofMatrix.symm (chartPerm σ W).1) = (m : ℂ)
      rw [(chartPerm σ W).2.2]
      push_cast; ring
    have hUU : ∀ W ∈ (Set.univ : Set (E_chart k m)), (Uσ σ W)ᴴ * Uσ σ W = diagCopies k (qσ σ) W :=
      fun W _ => by
        have h1 : (Uσ σ W)ᴴ * Uσ σ W = CStarMatrix.ofMatrix.symm (P_diag k (k + m) (chartPerm σ W)) :=
          congrArg CStarMatrix.ofMatrix.symm (hU_iso (chartPerm σ W))
        rw [h1]
        ext i j
        rw [diagCopies_apply_eq_ite]
        rfl
    have hR_rank : ∀ W ∈ (Set.univ : Set (E_chart k m)),
        ∃ rR < m * k, Matrix.trace (1 - Uσ σ W * (Uσ σ W)ᴴ) = (rR : ℂ) := fun W _ => by
      refine ⟨D * (k + m) - k * k, hrR_lt, ?_⟩
      have h1 := hR_tr (chartPerm σ W)
      rw [Nat.cast_sub hkk_le]
      exact h1
    have hexact := chern_obstruction_exact isOpen_univ (hqσ_cd σ) (hUσ_cd σ)
      hq_proj hq_herm hQ_rank hUU hR_rank hmk Z (Set.mem_univ Z)
    have hQeq : (fun y : E_chart k m => 1 - qσ σ y) = QPerm σ := by
      funext y; ext i j; rfl
    rw [hQeq] at hexact
    have hd_cast := extDeriv_castForm (Ω := Set.univ) hdeg (ω := η_raw σ) Z (Set.mem_univ Z)
    have heval : (ChernWeil.extDeriv (η σ) Z)
          (stdBasis_basis k m ∘ Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos two_pos hm) hk))) =
        (castAlt (by ring : k * (2 * m) = 2 * m * k)
          (wedgePow (chernForm (QPerm σ) m) k Z)) (stdBasis k m) := by
      have h1 : castAlt (by omega : (2 * m * k - 1) + 1 = 2 * m * k) (ChernWeil.extDeriv (η σ) Z) =
          castAlt (by ring : k * (2 * m) = 2 * m * k)
            (wedgePow (chernForm (QPerm σ) m) k Z) := by
        rw [hd_cast, castAlt_trans]
        have hex2 := congrArg (castAlt (by rw [mul_assoc] : 2 * (m * k) = 2 * m * k)) hexact
        rw [castAlt_trans, castAlt_trans] at hex2
        exact hex2.symm
      have h2 := congrArg (fun ω => ω (stdBasis k m)) h1
      rw [← h2, castAlt_apply]
      congr 1; funext i
      exact stdBasis_basis_apply k m _
    rw [heval]
    exact chern_top_chartPerm_pos k m hk hm σ Z
  -- 9. Contradiction via Stokes' theorem on Gr(k, k + m).
  exact stokes_contradiction_of_exact_pos hk hm (stdBasis_basis k m) η hη_smooth hη_compat hpos

/-! ### Proposition 3.4 for `blockDim r k = (r k + 1) * k` -/

/-- **Proposition 3.4**: `GrassmannianObstruction r` holds unconditionally for every `r : ℕ+ → ℕ+`. -/
theorem grassmannianObstruction_holds (r : ℕ+ → ℕ+) : GrassmannianObstruction r := by
  intro k D ⟨x, hx⟩
  set m : ℕ := (r k : ℕ) * (k : ℕ)
  have hk : 0 < (k : ℕ) := k.pos
  have hm : 0 < m := Nat.mul_pos (r k).pos k.pos
  have hn : (k : ℕ) + m = blockDim r k := by unfold blockDim m; ring
  have hx_pdiag : ∀ V : Gr (k : ℕ) (blockDim r k),
      ‖(x V).conjTranspose * x V - P_diag (k : ℕ) (blockDim r k) V‖ < 1 / 4 := by
    intro V
    have hPeq : P_diag (k : ℕ) (blockDim r k) V =
        CStarMatrix.ofMatrix (fun i j : Fin ((k : ℕ) * blockDim r k) =>
          if i.val / blockDim r k = j.val / blockDim r k then
            V.1 ⟨i.val % blockDim r k, Nat.mod_lt _ (by unfold blockDim; positivity)⟩
                ⟨j.val % blockDim r k, Nat.mod_lt _ (by unfold blockDim; positivity)⟩
          else 0) := by
      ext i j
      change (if i.divNat = j.divNat then V.1 i.modNat j.modNat else 0) =
        if i.val / blockDim r k = j.val / blockDim r k then
          V.1 ⟨i.val % blockDim r k, Nat.mod_lt _ (by unfold blockDim; positivity)⟩
              ⟨j.val % blockDim r k, Nat.mod_lt _ (by unfold blockDim; positivity)⟩
        else 0
      have hiff : i.divNat = j.divNat ↔ i.val / blockDim r k = j.val / blockDim r k :=
        ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
      by_cases h : i.val / blockDim r k = j.val / blockDim r k
      · simp [h, hiff]; rfl
      · simp [h, hiff]
    rw [hPeq]
    exact hx V
  clear hx
  generalize hbd : blockDim r k = n at hn x hx_pdiag
  subst hn
  exact grassmannianObstruction_km hk hm (fun V => x V) x.continuous hx_pdiag

end BlackadarHandelman
