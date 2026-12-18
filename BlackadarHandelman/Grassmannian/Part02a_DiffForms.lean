import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Differential Forms on Real Normed Spaces

Scalar differential forms on real normed spaces, wedge products (bilinearity,
graded commutativity, associativity, smoothness), pullbacks, exterior derivative
(wrapping Mathlib's `extDeriv`), and the graded Leibniz rule `extDeriv_wedge`.
-/

open scoped Topology BigOperators
open Filter Set ContinuousAlternatingMap

namespace BlackadarHandelman.ChernWeil

section BasicDefs

variable {E E' E'' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Scalar (complex-valued) differential `p`-form on a real normed space `E`. -/
abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) :=
  E → ContinuousAlternatingMap ℝ E ℂ (Fin p)

/-- Smoothness (`C^∞`) of a differential form on a set `Ω ⊆ E`. -/
def IsSmoothFormOn (Ω : Set E) {p : ℕ} (ω : Form E p) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) ω Ω

/-- Reindex a `ContinuousAlternatingMap` along an equality `p = q`. -/
noncomputable def castAlt {p q : ℕ} (h : p = q)
    (α : ContinuousAlternatingMap ℝ E F (Fin p)) :
    ContinuousAlternatingMap ℝ E F (Fin q) :=
  { toContinuousMultilinearMap := α.toContinuousMultilinearMap.domDomCongr (finCongr h)
    map_eq_zero_of_eq' := fun v i j hv hij => by
      change α (v ∘ finCongr h) = 0
      exact α.map_eq_zero_of_eq (v ∘ finCongr h)
        (i := (finCongr h).symm i) (j := (finCongr h).symm j)
        (by simpa [Function.comp] using hv)
        (by intro heq; exact hij ((finCongr h).symm.injective heq)) }

@[simp]
lemma castAlt_apply {p q : ℕ} (h : p = q)
    (α : ContinuousAlternatingMap ℝ E F (Fin p)) (v : Fin q → E) :
    castAlt h α v = α (v ∘ finCongr h) := rfl

@[simp]
lemma castAlt_rfl {p : ℕ} (α : ContinuousAlternatingMap ℝ E F (Fin p)) :
    castAlt rfl α = α := by
  ext v; rfl

lemma castAlt_trans {p q r : ℕ} (h1 : p = q) (h2 : q = r)
    (α : ContinuousAlternatingMap ℝ E F (Fin p)) :
    castAlt h2 (castAlt h1 α) = castAlt (h1.trans h2) α := by
  ext v; rfl

@[simp]
lemma castAlt_zero {p q : ℕ} (h : p = q) :
    castAlt h (0 : ContinuousAlternatingMap ℝ E F (Fin p)) = 0 := by
  ext v; rfl

@[simp]
lemma castAlt_add {p q : ℕ} (h : p = q)
    (α β : ContinuousAlternatingMap ℝ E F (Fin p)) :
    castAlt h (α + β) = castAlt h α + castAlt h β := by
  ext v; rfl

@[simp]
lemma castAlt_sub {p q : ℕ} (h : p = q)
    (α β : ContinuousAlternatingMap ℝ E F (Fin p)) :
    castAlt h (α - β) = castAlt h α - castAlt h β := by
  ext v; rfl

@[simp]
lemma castAlt_neg {p q : ℕ} (h : p = q)
    (α : ContinuousAlternatingMap ℝ E F (Fin p)) :
    castAlt h (-α) = -castAlt h α := by
  ext v; rfl

@[simp]
lemma castAlt_smul {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] {p q : ℕ} (h : p = q) (c : R)
    (α : ContinuousAlternatingMap ℝ E F (Fin p)) :
    castAlt h (c • α) = c • castAlt h α := by
  ext v; rfl

lemma castAlt_sum {ι : Type*} {p q : ℕ} (h : p = q) (s : Finset ι)
    (f : ι → ContinuousAlternatingMap ℝ E F (Fin p)) :
    castAlt h (∑ i ∈ s, f i) = ∑ i ∈ s, castAlt h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma castAlt_compContinuousLinearMap {p q : ℕ} (h : p = q)
    (α : ContinuousAlternatingMap ℝ E F (Fin p)) (L : E' →L[ℝ] E) :
    (castAlt h α).compContinuousLinearMap L = castAlt h (α.compContinuousLinearMap L) := by
  ext v; rfl

/-- `castAlt` as a continuous linear map. -/
noncomputable def castAltCLM {p q : ℕ} (h : p = q) :
    ContinuousAlternatingMap ℝ E F (Fin p) →L[ℝ] ContinuousAlternatingMap ℝ E F (Fin q) :=
  LinearMap.mkContinuous
    { toFun := castAlt h
      map_add' := castAlt_add h
      map_smul' := fun c α => castAlt_smul h c α }
    1 (fun α => by
      rw [one_mul]
      refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg α) (fun v => ?_)
      change ‖castAlt h α v‖ ≤ ‖α‖ * ∏ i : Fin q, ‖v i‖
      rw [castAlt_apply]
      calc ‖α (v ∘ finCongr h)‖
          ≤ ‖α‖ * ∏ i : Fin p, ‖v (finCongr h i)‖ := α.le_opNorm _
        _ = ‖α‖ * ∏ i : Fin q, ‖v i‖ := by
            congr 1
            exact Fintype.prod_equiv (finCongr h) _ _ (fun _ => rfl))

@[simp]
lemma castAltCLM_apply {p q : ℕ} (h : p = q) (α : ContinuousAlternatingMap ℝ E F (Fin p)) :
    castAltCLM h α = castAlt h α := rfl

/-- Reindex a differential form along an equality `p = q`. -/
noncomputable def castForm {p q : ℕ} (h : p = q) (ω : Form E p) : Form E q :=
  fun x => castAlt h (ω x)

lemma castForm_isSmoothOn {Ω : Set E} {p q : ℕ} (h : p = q) {ω : Form E p}
    (hω : IsSmoothFormOn Ω ω) : IsSmoothFormOn Ω (castForm h ω) :=
  (castAltCLM (E := E) (F := ℂ) h).contDiff.comp_contDiffOn hω

lemma alt_map_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ContinuousAlternatingMap ℝ E F ι) (v : ι → E) (σ : Equiv.Perm ι) :
    α (v ∘ σ) = Equiv.Perm.sign σ • α v :=
  α.toAlternatingMap.map_perm v σ

lemma sign_sq_complex {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end BasicDefs

section WedgeAlgebra

variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Auxiliary continuous multilinear product of a `p`-form and a `q`-form at a point. -/
noncomputable def wedgeProdCMM {p q : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (p + q) => E) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v =>
        α (fun i => v (Fin.castAdd q i)) * β (fun j => v (Fin.natAdd p j))
      map_update_add' := fun v k x y => by
        by_cases hk : (k : ℕ) < p
        · let k₀ : Fin p := ⟨k, hk⟩
          have h1 : ∀ z, (fun i : Fin p => Function.update v k z (Fin.castAdd q i)) =
              Function.update (fun i : Fin p => v (Fin.castAdd q i)) k₀ z := by
            intro z; ext i; by_cases hi : i = k₀
            · subst hi; have : Fin.castAdd q k₀ = k := by ext; rfl
              simp [this]
            · have : Fin.castAdd q i ≠ k := fun h => hi (Fin.ext (by simpa [k₀] using congrArg Fin.val h))
              simp [Function.update, hi, this]
          have hR : ∀ z, (fun j : Fin q => Function.update v k z (Fin.natAdd p j)) =
              (fun j : Fin q => v (Fin.natAdd p j)) := by
            intro z; ext j
            have : Fin.natAdd p j ≠ k := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            simp [Function.update, this]
          rw [h1, h1, h1, hR, hR, hR, α.map_update_add, add_mul]
        · have hk' : (k : ℕ) - p < q := by omega
          let k₁ : Fin q := ⟨(k : ℕ) - p, hk'⟩
          have hk_eq : Fin.natAdd p k₁ = k := by ext; simp [k₁]; omega
          have hL : ∀ z, (fun i : Fin p => Function.update v k z (Fin.castAdd q i)) =
              (fun i : Fin p => v (Fin.castAdd q i)) := by
            intro z; ext i
            have : Fin.castAdd q i ≠ k := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            simp [Function.update, this]
          have h1 : ∀ z, (fun j : Fin q => Function.update v k z (Fin.natAdd p j)) =
              Function.update (fun j : Fin q => v (Fin.natAdd p j)) k₁ z := by
            intro z; ext j; by_cases hj : j = k₁
            · subst hj; simp [hk_eq]
            · have : Fin.natAdd p j ≠ k := fun h => hj (by
                ext; have := congrArg Fin.val h; simp [k₁] at this ⊢; omega)
              simp [Function.update, hj, this]
          rw [hL, hL, hL, h1, h1, h1, β.map_update_add, mul_add]
      map_update_smul' := fun v k c x => by
        by_cases hk : (k : ℕ) < p
        · let k₀ : Fin p := ⟨k, hk⟩
          have h1 : ∀ z, (fun i : Fin p => Function.update v k z (Fin.castAdd q i)) =
              Function.update (fun i : Fin p => v (Fin.castAdd q i)) k₀ z := by
            intro z; ext i; by_cases hi : i = k₀
            · subst hi; have : Fin.castAdd q k₀ = k := by ext; rfl
              simp [this]
            · have : Fin.castAdd q i ≠ k := fun h => hi (Fin.ext (by simpa [k₀] using congrArg Fin.val h))
              simp [Function.update, hi, this]
          have hR : ∀ z, (fun j : Fin q => Function.update v k z (Fin.natAdd p j)) =
              (fun j : Fin q => v (Fin.natAdd p j)) := by
            intro z; ext j
            have : Fin.natAdd p j ≠ k := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            simp [Function.update, this]
          rw [h1, h1, hR, hR, α.map_update_smul, smul_mul_assoc]
        · have hk' : (k : ℕ) - p < q := by omega
          let k₁ : Fin q := ⟨(k : ℕ) - p, hk'⟩
          have hk_eq : Fin.natAdd p k₁ = k := by ext; simp [k₁]; omega
          have hL : ∀ z, (fun i : Fin p => Function.update v k z (Fin.castAdd q i)) =
              (fun i : Fin p => v (Fin.castAdd q i)) := by
            intro z; ext i
            have : Fin.castAdd q i ≠ k := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            simp [Function.update, this]
          have h1 : ∀ z, (fun j : Fin q => Function.update v k z (Fin.natAdd p j)) =
              Function.update (fun j : Fin q => v (Fin.natAdd p j)) k₁ z := by
            intro z; ext j; by_cases hj : j = k₁
            · subst hj; simp [hk_eq]
            · have : Fin.natAdd p j ≠ k := fun h => hj (by
                ext; have := congrArg Fin.val h; simp [k₁] at this ⊢; omega)
              simp [Function.update, hj, this]
          rw [hL, hL, h1, h1, β.map_update_smul, mul_smul_comm] }
    (‖α‖ * ‖β‖) (fun v => by
      simp only [MultilinearMap.coe_mk, norm_mul]
      calc ‖α (fun i => v (Fin.castAdd q i))‖ * ‖β (fun j => v (Fin.natAdd p j))‖
          ≤ (‖α‖ * ∏ i : Fin p, ‖v (Fin.castAdd q i)‖) *
            (‖β‖ * ∏ j : Fin q, ‖v (Fin.natAdd p j)‖) :=
            mul_le_mul (α.le_opNorm _) (β.le_opNorm _) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        _ = ‖α‖ * ‖β‖ * ((∏ i : Fin p, ‖v (Fin.castAdd q i)‖) *
            (∏ j : Fin q, ‖v (Fin.natAdd p j)‖)) := by ring
        _ = ‖α‖ * ‖β‖ * ∏ k : Fin (p + q), ‖v k‖ := by
            congr 1; rw [Fin.prod_univ_add])

/-- Algebraic wedge product of continuous alternating maps `α` (degree `p`) and `β` (degree `q`). -/
noncomputable def wedgeAlt {p q : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    ContinuousAlternatingMap ℝ E ℂ (Fin (p + q)) :=
  (((p.factorial * q.factorial : ℝ)⁻¹) : ℝ) •
    ContinuousMultilinearMap.alternatization (wedgeProdCMM α β)

lemma wedgeAlt_apply {p q : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q))
    (v : Fin (p + q) → E) :
    wedgeAlt α β v =
      (((p.factorial * q.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin (p + q)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (α (fun i => v (σ (Fin.castAdd q i))) *
             β (fun j => v (σ (Fin.natAdd p j)))) := by
  simp only [wedgeAlt, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply, wedgeProdCMM,
    MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk, Function.comp_apply,
    Complex.real_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]

lemma wedgeAlt_add_left {p q : ℕ}
    (α₁ α₂ : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt (α₁ + α₂) β = wedgeAlt α₁ β + wedgeAlt α₂ β := by
  ext v
  simp only [wedgeAlt_apply, ContinuousAlternatingMap.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]

lemma wedgeAlt_add_right {p q : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β₁ β₂ : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt α (β₁ + β₂) = wedgeAlt α β₁ + wedgeAlt α β₂ := by
  ext v
  simp only [wedgeAlt_apply, ContinuousAlternatingMap.add_apply, mul_add,
    Finset.sum_add_distrib]

lemma wedgeAlt_smul_left {p q : ℕ} (c : ℂ)
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt (c • α) β = c • wedgeAlt α β := by
  ext v
  simp only [wedgeAlt_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm c, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _; ring

lemma wedgeAlt_smul_right {p q : ℕ} (c : ℂ)
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt α (c • β) = c • wedgeAlt α β := by
  ext v
  simp only [wedgeAlt_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm c, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _; ring

lemma wedgeAlt_rsmul_left {p q : ℕ} (c : ℝ)
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt (c • α) β = c • wedgeAlt α β := by
  have h : c • α = (c : ℂ) • α := by ext v; simp [Complex.real_smul]
  have h2 : c • wedgeAlt α β = (c : ℂ) • wedgeAlt α β := by ext v; simp [Complex.real_smul]
  rw [h, h2, wedgeAlt_smul_left]

lemma wedgeAlt_rsmul_right {p q : ℕ} (c : ℝ)
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt α (c • β) = c • wedgeAlt α β := by
  have h : c • β = (c : ℂ) • β := by ext v; simp [Complex.real_smul]
  have h2 : c • wedgeAlt α β = (c : ℂ) • wedgeAlt α β := by ext v; simp [Complex.real_smul]
  rw [h, h2, wedgeAlt_smul_right]

@[simp]
lemma wedgeAlt_zero_left {p q : ℕ} (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt (0 : ContinuousAlternatingMap ℝ E ℂ (Fin p)) β = 0 := by
  ext v; simp [wedgeAlt_apply]

@[simp]
lemma wedgeAlt_zero_right {p q : ℕ} (α : ContinuousAlternatingMap ℝ E ℂ (Fin p)) :
    wedgeAlt α (0 : ContinuousAlternatingMap ℝ E ℂ (Fin q)) = 0 := by
  ext v; simp [wedgeAlt_apply]

lemma wedgeAlt_neg_left {p q : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt (-α) β = -wedgeAlt α β := by
  ext v
  simp only [wedgeAlt_apply, ContinuousAlternatingMap.neg_apply, neg_mul, mul_neg,
    Finset.sum_neg_distrib]

lemma wedgeAlt_neg_right {p q : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt α (-β) = -wedgeAlt α β := by
  ext v
  simp only [wedgeAlt_apply, ContinuousAlternatingMap.neg_apply, mul_neg,
    Finset.sum_neg_distrib]

lemma wedgeAlt_sum_left {ι : Type*} {p q : ℕ} (s : Finset ι)
    (α : ι → ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt (∑ i ∈ s, α i) β = ∑ i ∈ s, wedgeAlt (α i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, wedgeAlt_add_left, ih]

lemma wedgeAlt_sum_right {ι : Type*} {p q : ℕ} (s : Finset ι)
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ι → ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt α (∑ i ∈ s, β i) = ∑ i ∈ s, wedgeAlt α (β i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, wedgeAlt_add_right, ih]

lemma norm_wedgeAlt_le {p q : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    ‖wedgeAlt α β‖ ≤ ((p + q).factorial : ℝ) / (p.factorial * q.factorial : ℝ) * ‖α‖ * ‖β‖ := by
  have hpos : (0 : ℝ) ≤ ((p + q).factorial : ℝ) / (p.factorial * q.factorial : ℝ) * ‖α‖ * ‖β‖ := by
    positivity
  refine ContinuousAlternatingMap.opNorm_le_bound _ hpos (fun v => ?_)
  rw [wedgeAlt_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ σ : Equiv.Perm (Fin (p + q)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (α (fun i => v (σ (Fin.castAdd q i))) * β (fun j => v (σ (Fin.natAdd p j))))‖ ≤
      ((p + q).factorial : ℝ) * (‖α‖ * ‖β‖ * ∏ k : Fin (p + q), ‖v k‖) := by
    calc ‖∑ σ : Equiv.Perm (Fin (p + q)), _‖
        ≤ ∑ σ : Equiv.Perm (Fin (p + q)),
            ‖((Equiv.Perm.sign σ : ℤ) : ℂ) *
              (α (fun i => v (σ (Fin.castAdd q i))) * β (fun j => v (σ (Fin.natAdd p j))))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin (p + q)), (‖α‖ * ‖β‖ * ∏ k : Fin (p + q), ‖v k‖) := by
          apply Finset.sum_le_sum
          intro σ _
          rw [norm_mul, norm_mul]
          have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, one_mul]
          calc ‖α (fun i => v (σ (Fin.castAdd q i)))‖ * ‖β (fun j => v (σ (Fin.natAdd p j)))‖
              ≤ (‖α‖ * ∏ i : Fin p, ‖v (σ (Fin.castAdd q i))‖) *
                (‖β‖ * ∏ j : Fin q, ‖v (σ (Fin.natAdd p j))‖) :=
                mul_le_mul (α.le_opNorm _) (β.le_opNorm _) (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
            _ = ‖α‖ * ‖β‖ * ((∏ i : Fin p, ‖v (σ (Fin.castAdd q i))‖) *
                (∏ j : Fin q, ‖v (σ (Fin.natAdd p j))‖)) := by ring
            _ = ‖α‖ * ‖β‖ * ∏ k : Fin (p + q), ‖v (σ k)‖ := by
                congr 1; rw [Fin.prod_univ_add]
            _ = ‖α‖ * ‖β‖ * ∏ k : Fin (p + q), ‖v k‖ := by
                congr 1; exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
      _ = ((p + q).factorial : ℝ) * (‖α‖ * ‖β‖ * ∏ k : Fin (p + q), ‖v k‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  calc (p.factorial * q.factorial : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin (p + q)), _‖
      ≤ (p.factorial * q.factorial : ℝ)⁻¹ *
          (((p + q).factorial : ℝ) * (‖α‖ * ‖β‖ * ∏ k : Fin (p + q), ‖v k‖)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((p + q).factorial : ℝ) / (p.factorial * q.factorial : ℝ) * ‖α‖ * ‖β‖ *
          ∏ k : Fin (p + q), ‖v k‖ := by ring

/-- `wedgeAlt` as a continuous bilinear map. -/
noncomputable def wedgeAltCLM (p q : ℕ) :
    ContinuousAlternatingMap ℝ E ℂ (Fin p) →L[ℝ]
      ContinuousAlternatingMap ℝ E ℂ (Fin q) →L[ℝ]
        ContinuousAlternatingMap ℝ E ℂ (Fin (p + q)) :=
  LinearMap.mkContinuous₂
    { toFun := fun α =>
        { toFun := fun β => wedgeAlt α β
          map_add' := wedgeAlt_add_right α
          map_smul' := fun c β => wedgeAlt_rsmul_right c α β }
      map_add' := fun α₁ α₂ => by ext β v; exact congrArg (· v) (wedgeAlt_add_left α₁ α₂ β)
      map_smul' := fun c α => by ext β v; exact congrArg (· v) (wedgeAlt_rsmul_left c α β) }
    (((p + q).factorial : ℝ) / (p.factorial * q.factorial : ℝ))
    (fun α β => by
      simpa [mul_assoc] using norm_wedgeAlt_le α β)

@[simp]
lemma wedgeAltCLM_apply {p q : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAltCLM p q α β = wedgeAlt α β := rfl

lemma wedgeAlt_compContinuousLinearMap {p q : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q))
    (L : E' →L[ℝ] E) :
    (wedgeAlt α β).compContinuousLinearMap L =
      wedgeAlt (α.compContinuousLinearMap L) (β.compContinuousLinearMap L) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeAlt_apply]
  rfl

/-- Unit law on the left: wedging with a `0`-form is scalar multiplication. -/
lemma wedgeAlt_constOfIsEmpty_left {q : ℕ} (c : ℂ)
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c) β =
      c • castAlt (Nat.zero_add q).symm β := by
  ext v
  rw [wedgeAlt_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin (0 + q)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c (fun i => v (σ (Fin.castAdd q i))) *
         β (fun j => v (σ (Fin.natAdd 0 j)))) =
      c * β (v ∘ finCongr (Nat.zero_add q).symm) := by
    intro σ
    simp only [ContinuousAlternatingMap.constOfIsEmpty_apply]
    let e : Fin (0 + q) ≃ Fin q := finCongr (Nat.zero_add q)
    let τ : Equiv.Perm (Fin q) := e.permCongr σ
    have hfun : (fun j : Fin q => v (σ (Fin.natAdd 0 j))) =
        (v ∘ finCongr (Nat.zero_add q).symm) ∘ τ := by
      ext j
      simp only [Function.comp_apply, τ, e, Equiv.permCongr_apply]
      congr 1
      have harg : (finCongr (Nat.zero_add q)).symm j = Fin.natAdd 0 j := by
        ext; simp
      rw [harg]
      ext; simp
    rw [hfun, alt_map_perm β, Units.smul_def, zsmul_eq_mul]
    have hsign : Equiv.Perm.sign τ = Equiv.Perm.sign σ := Equiv.Perm.sign_permCongr e σ
    rw [hsign]
    have hsq := sign_sq_complex σ
    calc ((Equiv.Perm.sign σ : ℤ) : ℂ) * (c * (((Equiv.Perm.sign σ : ℤ) : ℂ) * β (v ∘ finCongr (Nat.zero_add q).symm)))
        = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) * (c * β (v ∘ finCongr (Nat.zero_add q).symm)) := by ring
      _ = c * β (v ∘ finCongr (Nat.zero_add q).symm) := by rw [hsq, one_mul]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hne : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos q).ne'
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.zero_add,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, castAlt_apply]
  push_cast
  field_simp [hne]

/-- Unit law on the right: wedging with a `0`-form is scalar multiplication. -/
lemma wedgeAlt_constOfIsEmpty_right {p : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p)) (c : ℂ) :
    wedgeAlt α (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c) =
      c • α := by
  ext v
  rw [wedgeAlt_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin (p + 0)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (α (fun i => v (σ (Fin.castAdd 0 i))) *
         ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c (fun j => v (σ (Fin.natAdd p j)))) =
      c * α v := by
    intro σ
    simp only [ContinuousAlternatingMap.constOfIsEmpty_apply]
    have hfun : (fun i : Fin p => v (σ (Fin.castAdd 0 i))) = v ∘ σ := by
      ext i; rfl
    rw [hfun, alt_map_perm α, Units.smul_def, zsmul_eq_mul]
    have hsq := sign_sq_complex σ
    calc ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((((Equiv.Perm.sign σ : ℤ) : ℂ) * α v) * c)
        = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) * (c * α v) := by ring
      _ = c * α v := by rw [hsq, one_mul]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hne : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, Nat.add_zero,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  push_cast
  field_simp [hne]

lemma finRotate_pow_val {n : ℕ} (k : ℕ) (i : Fin n) :
    ((finRotate n ^ k) i : ℕ) = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hval : ∀ x : Fin n, (finRotate n x : ℕ) = (x.val + 1) % n := by
      intro x
      cases n with
      | zero => exact x.elim0
      | succ m =>
        by_cases hm : x = Fin.last m
        · subst hm; simp
        · rw [coe_finRotate_of_ne_last hm]
          have hlt : x.val + 1 < m + 1 := by
            have := x.isLt
            have hne : x.val ≠ m := fun h => hm (Fin.ext h)
            omega
          exact (Nat.mod_eq_of_lt hlt).symm
    rw [hval, ih]
    rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Block-swap permutation on `Fin (p + q)` equal to `(finRotate (p + q)) ^ q`. -/
def blockSwapPerm (p q : ℕ) : Equiv.Perm (Fin (p + q)) :=
  (finRotate (p + q)) ^ q

lemma blockSwapPerm_castAdd (p q : ℕ) (i : Fin p) :
    blockSwapPerm p q (Fin.castAdd q i) =
      finCongr (Nat.add_comm q p) (Fin.natAdd q i) := by
  ext
  simp only [blockSwapPerm, finRotate_pow_val, Fin.val_castAdd, finCongr_apply,
    Fin.val_cast, Fin.val_natAdd]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

lemma blockSwapPerm_natAdd (p q : ℕ) (j : Fin q) :
    blockSwapPerm p q (Fin.natAdd p j) =
      finCongr (Nat.add_comm q p) (Fin.castAdd p j) := by
  ext
  simp only [blockSwapPerm, finRotate_pow_val, Fin.val_natAdd, finCongr_apply,
    Fin.val_cast, Fin.val_castAdd]
  have h1 : p + j.val + q = (p + q) + j.val := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

lemma sign_blockSwapPerm (p q : ℕ) :
    ((Equiv.Perm.sign (blockSwapPerm p q) : ℤ) : ℂ) = (-1 : ℂ) ^ (p * q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [blockSwapPerm]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [zero_mul, pow_zero, blockSwapPerm]
    have hpow : (finRotate (0 + q)) ^ q = 1 := by
      ext i
      simp only [finRotate_pow_val, Equiv.Perm.coe_one, id_eq]
      have : i.val + q = (0 + q) + i.val := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    rw [hpow]; simp
  · have hpos : 0 < p + q := by omega
    rw [blockSwapPerm, map_pow]
    have hrot : ((Equiv.Perm.sign (finRotate (p + q)) : ℤ) : ℂ) = (-1 : ℂ) ^ (p + q - 1) := by
      rw [sign_finRotate]
      push_cast
      rfl
    push_cast
    rw [hrot, ← pow_mul]
    have hpar : (p + q - 1) * q = p * q + 2 * (q * (q - 1) / 2) := by
      have heven : 2 ∣ q * (q - 1) := by
        rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (2 * k - 1), by rw [← two_mul]; ring⟩
        · refine ⟨(2 * k + 1) * k, ?_⟩
          have : 2 * k + 1 - 1 = 2 * k := by omega
          rw [this]; ring
      have hdiv := Nat.mul_div_cancel' heven
      have h1 : (p + q - 1) * q = p * q + q * (q - 1) := by
        have hq1 : p + q - 1 = p + (q - 1) := by omega
        rw [hq1, add_mul, mul_comm (q - 1) q]
      omega
    rw [hpar, pow_add, pow_mul]
    norm_num

/-- Graded commutativity of `wedgeAlt`: `α ∧ β = (-1)^(p * q) • (β ∧ α)`. -/
lemma wedgeAlt_comm {p q : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q)) :
    wedgeAlt α β = (-1 : ℂ) ^ (p * q) • castAlt (Nat.add_comm q p) (wedgeAlt β α) := by
  ext v
  rw [wedgeAlt_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, castAlt_apply,
    wedgeAlt_apply]
  let e : Fin (p + q) ≃ Fin (q + p) := finCongr (Nat.add_comm p q)
  let φ : Equiv.Perm (Fin (p + q)) ≃ Equiv.Perm (Fin (q + p)) :=
    (Equiv.mulRight (blockSwapPerm p q)⁻¹).trans e.permCongr
  have hsum : ∑ τ : Equiv.Perm (Fin (q + p)),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (β (fun i => (v ∘ finCongr (Nat.add_comm q p)) (τ (Fin.castAdd p i))) *
         α (fun j => (v ∘ finCongr (Nat.add_comm q p)) (τ (Fin.natAdd q j)))) =
      ∑ σ : Equiv.Perm (Fin (p + q)),
        ((Equiv.Perm.sign (φ σ) : ℤ) : ℂ) *
          (β (fun i => v (finCongr (Nat.add_comm q p) ((φ σ) (Fin.castAdd p i)))) *
           α (fun j => v (finCongr (Nat.add_comm q p) ((φ σ) (Fin.natAdd q j))))) :=
    (Fintype.sum_equiv φ _ _ (fun _ => rfl)).symm
  rw [hsum, ← mul_assoc, mul_comm ((-1 : ℂ) ^ (p * q)), mul_assoc]
  have hfac : (((p.factorial * q.factorial : ℝ)⁻¹ : ℝ) : ℂ) =
      (((q.factorial * p.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by congr 2; ring
  rw [hfac]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hφ : φ σ = e.permCongr (σ * (blockSwapPerm p q)⁻¹) := rfl
  have hsign : ((Equiv.Perm.sign (φ σ) : ℤ) : ℂ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (-1 : ℂ) ^ (p * q) := by
    rw [hφ, Equiv.Perm.sign_permCongr, map_mul, Units.val_mul, Int.cast_mul]
    have hinv : ((Equiv.Perm.sign (blockSwapPerm p q)⁻¹ : ℤ) : ℂ) = (-1 : ℂ) ^ (p * q) := by
      rw [map_inv, Int.units_inv_eq_self]
      exact sign_blockSwapPerm p q
    rw [hinv]
  have h1 : (fun i : Fin q => v (finCongr (Nat.add_comm q p) ((φ σ) (Fin.castAdd p i)))) =
      (fun j : Fin q => v (σ (Fin.natAdd p j))) := by
    ext j
    rw [hφ, Equiv.permCongr_apply, Equiv.Perm.mul_apply]
    congr 1
    have harg : e.symm (Fin.castAdd p j) = blockSwapPerm p q (Fin.natAdd p j) := by
      rw [blockSwapPerm_natAdd]; rfl
    have : finCongr (Nat.add_comm q p) (e (σ ((blockSwapPerm p q)⁻¹ (e.symm (Fin.castAdd p j))))) =
        σ ((blockSwapPerm p q)⁻¹ (e.symm (Fin.castAdd p j))) := by
      ext; simp [e]
    rw [this, harg]
    exact congrArg σ ((blockSwapPerm p q).symm_apply_apply _)
  have h2 : (fun i : Fin p => v (finCongr (Nat.add_comm q p) ((φ σ) (Fin.natAdd q i)))) =
      (fun i : Fin p => v (σ (Fin.castAdd q i))) := by
    ext i
    rw [hφ, Equiv.permCongr_apply, Equiv.Perm.mul_apply]
    congr 1
    have harg : e.symm (Fin.natAdd q i) = blockSwapPerm p q (Fin.castAdd q i) := by
      rw [blockSwapPerm_castAdd]; rfl
    have : finCongr (Nat.add_comm q p) (e (σ ((blockSwapPerm p q)⁻¹ (e.symm (Fin.natAdd q i))))) =
        σ ((blockSwapPerm p q)⁻¹ (e.symm (Fin.natAdd q i))) := by
      ext; simp [e]
    rw [this, harg]
    exact congrArg σ ((blockSwapPerm p q).symm_apply_apply _)
  rw [hsign, h1, h2]
  have hsq : (-1 : ℂ) ^ (p * q) * (-1 : ℂ) ^ (p * q) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc ((Equiv.Perm.sign σ : ℤ) : ℂ) * (α _ * β _)
      = ((-1 : ℂ) ^ (p * q) * (-1 : ℂ) ^ (p * q)) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * (α _ * β _)) := by
        rw [hsq, one_mul]
    _ = (-1 : ℂ) ^ (p * q) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * (-1 : ℂ) ^ (p * q) * (β _ * α _)) := by
        ring

/-- Embed a permutation of `Fin m` into the first `m` coordinates of `Fin (m + n)`. -/
def embedPermLeft {m n : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + n)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr τ (Equiv.refl (Fin n)))).trans finSumFinEquiv

lemma embedPermLeft_castAdd {m n : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    embedPermLeft (n := n) τ (Fin.castAdd n i) = Fin.castAdd n (τ i) := by
  simp [embedPermLeft, finSumFinEquiv_symm_apply_castAdd]

lemma embedPermLeft_natAdd {m n : ℕ} (τ : Equiv.Perm (Fin m)) (j : Fin n) :
    embedPermLeft (n := n) τ (Fin.natAdd m j) = Fin.natAdd m j := by
  simp [embedPermLeft, finSumFinEquiv_symm_apply_natAdd]

lemma sign_embedPermLeft {m n : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (embedPermLeft (n := n) τ) = Equiv.Perm.sign τ := by
  change Equiv.Perm.sign (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ 1)) = Equiv.Perm.sign τ
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, mul_one]

/-- Embed a permutation of `Fin n` into the last `n` coordinates of `Fin (m + n)`. -/
def embedPermRight {m n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m + n)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin m)) τ)).trans finSumFinEquiv

lemma embedPermRight_castAdd {m n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin m) :
    embedPermRight (m := m) τ (Fin.castAdd n i) = Fin.castAdd n i := by
  simp [embedPermRight, finSumFinEquiv_symm_apply_castAdd]

lemma embedPermRight_natAdd {m n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    embedPermRight (m := m) τ (Fin.natAdd m j) = Fin.natAdd m (τ j) := by
  simp [embedPermRight, finSumFinEquiv_symm_apply_natAdd]

lemma sign_embedPermRight {m n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (embedPermRight (m := m) τ) = Equiv.Perm.sign τ := by
  change Equiv.Perm.sign (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr 1 τ)) = Equiv.Perm.sign τ
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, one_mul]

/-- Triple wedge formula for `(α ∧ β) ∧ γ`. -/
lemma wedgeAlt_assoc_left_formula {p q r : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q))
    (γ : ContinuousAlternatingMap ℝ E ℂ (Fin r))
    (v : Fin ((p + q) + r) → E) :
    wedgeAlt (wedgeAlt α β) γ v =
      (((p.factorial * q.factorial * r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin ((p + q) + r)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (α (fun i => v (σ (Fin.castAdd r (Fin.castAdd q i)))) *
             β (fun j => v (σ (Fin.castAdd r (Fin.natAdd p j)))) *
             γ (fun k => v (σ (Fin.natAdd (p + q) k)))) := by
  rw [wedgeAlt_apply]
  simp_rw [wedgeAlt_apply]
  have h1 : ∑ σ : Equiv.Perm (Fin ((p + q) + r)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((p.factorial * q.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
          (∑ τ : Equiv.Perm (Fin (p + q)),
            ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              (α (fun i => v (σ (Fin.castAdd r (τ (Fin.castAdd q i))))) *
               β (fun j => v (σ (Fin.castAdd r (τ (Fin.natAdd p j))))))) *
          γ (fun k => v (σ (Fin.natAdd (p + q) k)))) =
      (((p.factorial * q.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ τ : Equiv.Perm (Fin (p + q)),
          ∑ σ : Equiv.Perm (Fin ((p + q) + r)),
            ((Equiv.Perm.sign (σ * embedPermLeft (n := r) τ) : ℤ) : ℂ) *
              (α (fun i => v ((σ * embedPermLeft (n := r) τ) (Fin.castAdd r (Fin.castAdd q i)))) *
               β (fun j => v ((σ * embedPermLeft (n := r) τ) (Fin.castAdd r (Fin.natAdd p j)))) *
               γ (fun k => v ((σ * embedPermLeft (n := r) τ) (Fin.natAdd (p + q) k)))) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [Equiv.Perm.mul_apply, embedPermLeft_castAdd, embedPermLeft_natAdd,
      map_mul, sign_embedPermLeft, Units.val_mul, Int.cast_mul]
    ring
  rw [h1]
  let S : ℂ := ∑ σ : Equiv.Perm (Fin ((p + q) + r)),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (α (fun i => v (σ (Fin.castAdd r (Fin.castAdd q i)))) *
       β (fun j => v (σ (Fin.castAdd r (Fin.natAdd p j)))) *
       γ (fun k => v (σ (Fin.natAdd (p + q) k))))
  have h2 : ∀ τ : Equiv.Perm (Fin (p + q)),
      ∑ σ : Equiv.Perm (Fin ((p + q) + r)),
        ((Equiv.Perm.sign (σ * embedPermLeft (n := r) τ) : ℤ) : ℂ) *
          (α (fun i => v ((σ * embedPermLeft (n := r) τ) (Fin.castAdd r (Fin.castAdd q i)))) *
           β (fun j => v ((σ * embedPermLeft (n := r) τ) (Fin.castAdd r (Fin.natAdd p j)))) *
           γ (fun k => v ((σ * embedPermLeft (n := r) τ) (Fin.natAdd (p + q) k)))) = S := by
    intro τ
    exact Fintype.sum_equiv (Equiv.mulRight (embedPermLeft (n := r) τ)) _ _ (fun _ => rfl)
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  change (((((p + q).factorial * r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
    ((((p.factorial * q.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (((p + q).factorial : ℂ) * S))) =
    (((p.factorial * q.factorial * r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * S
  have hpq : ((p + q).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (p + q)).ne'
  have hp : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
  have hq : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos q).ne'
  have hr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  push_cast
  field_simp [hpq, hp, hq, hr]

/-- Associativity of `wedgeAlt`. -/
lemma wedgeAlt_assoc {p q r : ℕ}
    (α : ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q))
    (γ : ContinuousAlternatingMap ℝ E ℂ (Fin r)) :
    wedgeAlt (wedgeAlt α β) γ =
      castAlt (Nat.add_assoc p q r).symm (wedgeAlt α (wedgeAlt β γ)) := by
  ext v
  rw [wedgeAlt_assoc_left_formula, castAlt_apply, wedgeAlt_apply]
  simp_rw [wedgeAlt_apply]
  let w : Fin (p + (q + r)) → E := v ∘ finCongr (Nat.add_assoc p q r).symm
  let S : ℂ := ∑ σ : Equiv.Perm (Fin (p + (q + r))),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (α (fun i => w (σ (Fin.castAdd (q + r) i))) *
       β (fun j => w (σ (Fin.natAdd p (Fin.castAdd r j)))) *
       γ (fun k => w (σ (Fin.natAdd p (Fin.natAdd q k)))))
  have h1 : ∑ σ : Equiv.Perm (Fin (p + (q + r))),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (α (fun i => w (σ (Fin.castAdd (q + r) i))) *
         ((((q.factorial * r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ τ : Equiv.Perm (Fin (q + r)),
            ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              (β (fun j => w (σ (Fin.natAdd p (τ (Fin.castAdd r j))))) *
               γ (fun k => w (σ (Fin.natAdd p (τ (Fin.natAdd q k)))))))) =
      (((q.factorial * r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ τ : Equiv.Perm (Fin (q + r)),
          ∑ σ : Equiv.Perm (Fin (p + (q + r))),
            ((Equiv.Perm.sign (σ * embedPermRight (m := p) τ) : ℤ) : ℂ) *
              (α (fun i => w ((σ * embedPermRight (m := p) τ) (Fin.castAdd (q + r) i))) *
               β (fun j => w ((σ * embedPermRight (m := p) τ) (Fin.natAdd p (Fin.castAdd r j)))) *
               γ (fun k => w ((σ * embedPermRight (m := p) τ) (Fin.natAdd p (Fin.natAdd q k))))) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [Equiv.Perm.mul_apply, embedPermRight_castAdd, embedPermRight_natAdd,
      map_mul, sign_embedPermRight, Units.val_mul, Int.cast_mul]
    ring
  have h2 : ∀ τ : Equiv.Perm (Fin (q + r)),
      ∑ σ : Equiv.Perm (Fin (p + (q + r))),
        ((Equiv.Perm.sign (σ * embedPermRight (m := p) τ) : ℤ) : ℂ) *
          (α (fun i => w ((σ * embedPermRight (m := p) τ) (Fin.castAdd (q + r) i))) *
           β (fun j => w ((σ * embedPermRight (m := p) τ) (Fin.natAdd p (Fin.castAdd r j)))) *
           γ (fun k => w ((σ * embedPermRight (m := p) τ) (Fin.natAdd p (Fin.natAdd q k))))) = S := by
    intro τ
    exact Fintype.sum_equiv (Equiv.mulRight (embedPermRight (m := p) τ)) _ _ (fun _ => rfl)
  let e : Fin ((p + q) + r) ≃ Fin (p + (q + r)) := finCongr (Nat.add_assoc p q r)
  have hsum : ∑ σ : Equiv.Perm (Fin ((p + q) + r)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (α (fun i => v (σ (Fin.castAdd r (Fin.castAdd q i)))) *
         β (fun j => v (σ (Fin.castAdd r (Fin.natAdd p j)))) *
         γ (fun k => v (σ (Fin.natAdd (p + q) k)))) = S := by
    refine Fintype.sum_equiv e.permCongr _ _ (fun σ => ?_)
    rw [Equiv.Perm.sign_permCongr]
    congr 1
    have hA : (fun i : Fin p => w ((e.permCongr σ) (Fin.castAdd (q + r) i))) =
        (fun i : Fin p => v (σ (Fin.castAdd r (Fin.castAdd q i)))) := by
      ext i; simp only [w, Function.comp_apply, Equiv.permCongr_apply]; congr 1
    have hB : (fun j : Fin q => w ((e.permCongr σ) (Fin.natAdd p (Fin.castAdd r j)))) =
        (fun j : Fin q => v (σ (Fin.castAdd r (Fin.natAdd p j)))) := by
      ext j; simp only [w, Function.comp_apply, Equiv.permCongr_apply]; congr 1
    have hC : (fun k : Fin r => w ((e.permCongr σ) (Fin.natAdd p (Fin.natAdd q k)))) =
        (fun k : Fin r => v (σ (Fin.natAdd (p + q) k))) := by
      ext k; simp only [w, Function.comp_apply, Equiv.permCongr_apply]; congr 1
      have h1 : finCongr (Nat.add_assoc p q r).symm (e (σ (e.symm (Fin.natAdd p (Fin.natAdd q k))))) =
          σ (e.symm (Fin.natAdd p (Fin.natAdd q k))) := by ext; simp [e]
      have h2 : e.symm (Fin.natAdd p (Fin.natAdd q k)) = Fin.natAdd (p + q) k := by ext; simp [e]; omega
      rw [h1, h2]
    rw [hA, hB, hC]
  have hR : ∑ σ : Equiv.Perm (Fin (p + (q + r))),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (α (fun i => w (σ (Fin.castAdd (q + r) i))) *
         ((((q.factorial * r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ τ : Equiv.Perm (Fin (q + r)),
            ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              (β (fun j => w (σ (Fin.natAdd p (τ (Fin.castAdd r j))))) *
               γ (fun k => w (σ (Fin.natAdd p (τ (Fin.natAdd q k)))))))) =
      (((q.factorial * r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (((q + r).factorial : ℂ) * S) := by
    rw [h1]
    simp_rw [h2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hqr : ((q + r).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (q + r)).ne'
  have hp : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
  have hq : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos q).ne'
  have hr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  have hGoal : (((p.factorial * q.factorial * r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * S =
      (((p.factorial * (q + r).factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ((((q.factorial * r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (((q + r).factorial : ℂ) * S)) := by
    push_cast; field_simp [hqr, hp, hq, hr]
  rw [hGoal]
  exact congrArg _ hR.symm

end WedgeAlgebra

section FormOperations

variable {E E' E'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']

/-- Wedge product of differential forms. -/
noncomputable def wedge {p q : ℕ} (ω : Form E p) (η : Form E q) : Form E (p + q) :=
  fun x => wedgeAlt (ω x) (η x)

lemma isBoundedBilinearMap_wedgeAlt (p q : ℕ) :
    IsBoundedBilinearMap ℝ (fun ab : (E [⋀^Fin p]→L[ℝ] ℂ) × (E [⋀^Fin q]→L[ℝ] ℂ) =>
      wedgeAlt ab.1 ab.2) where
  add_left := wedgeAlt_add_left
  smul_left := wedgeAlt_rsmul_left
  add_right := wedgeAlt_add_right
  smul_right := wedgeAlt_rsmul_right
  bound := ⟨((p + q).factorial : ℝ) / (p.factorial * q.factorial : ℝ) + 1, by positivity,
    fun α β => by
      have h := norm_wedgeAlt_le α β
      have hnn : 0 ≤ ‖α‖ * ‖β‖ := mul_nonneg (norm_nonneg α) (norm_nonneg β)
      nlinarith⟩

lemma wedge_isSmoothOn {Ω : Set E} {p q : ℕ} {ω : Form E p} {η : Form E q}
    (hω : IsSmoothFormOn Ω ω) (hη : IsSmoothFormOn Ω η) :
    IsSmoothFormOn Ω (wedge ω η) := by
  change ContDiffOn ℝ (⊤ : ℕ∞)
    ((fun ab : (E [⋀^Fin p]→L[ℝ] ℂ) × (E [⋀^Fin q]→L[ℝ] ℂ) => wedgeAlt ab.1 ab.2) ∘
      fun x => (ω x, η x)) Ω
  exact (isBoundedBilinearMap_wedgeAlt (E := E) p q).contDiff.comp_contDiffOn (hω.prodMk hη)

lemma wedge_comm {p q : ℕ} (ω : Form E p) (η : Form E q) (x : E) :
    wedge ω η x = (-1 : ℂ) ^ (p * q) • castAlt (Nat.add_comm q p) (wedge η ω x) :=
  wedgeAlt_comm (ω x) (η x)

lemma wedge_assoc {p q r : ℕ} (ω : Form E p) (η : Form E q) (ζ : Form E r) (x : E) :
    wedge (wedge ω η) ζ x = castAlt (Nat.add_assoc p q r).symm (wedge ω (wedge η ζ) x) :=
  wedgeAlt_assoc (ω x) (η x) (ζ x)

/-- Pullback of a differential form along a map `f : E' → E`. -/
noncomputable def pullbackForm {p : ℕ} (f : E' → E) (ω : Form E p) : Form E' p :=
  fun x => (ω (f x)).compContinuousLinearMap (fderiv ℝ f x)

lemma pullback_wedge {p q : ℕ} (f : E' → E) (ω : Form E p) (η : Form E q) :
    pullbackForm f (wedge ω η) = wedge (pullbackForm f ω) (pullbackForm f η) := by
  ext x v
  exact congrArg (· v) (wedgeAlt_compContinuousLinearMap (ω (f x)) (η (f x)) (fderiv ℝ f x))

lemma pullback_comp {p : ℕ} {x : E''}
    {f : E'' → E'} {g : E' → E} (ω : Form E p)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pullbackForm (g ∘ f) ω x = pullbackForm f (pullbackForm g ω) x := by
  ext v
  simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_apply, fderiv_comp x hg hf]
  rfl

/-- `ContinuousMultilinearMap.alternatization` as a continuous linear map. -/
noncomputable def alternatizationCLM (p : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => E) ℂ →L[ℝ]
      ContinuousAlternatingMap ℝ E ℂ (Fin p) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMultilinearMap.alternatization
      map_add' := fun f g => by ext v; simp [ContinuousMultilinearMap.alternatization_apply_apply]
      map_smul' := fun c f => by
        ext v
        simp only [ContinuousMultilinearMap.alternatization_apply_apply,
          _root_.smul_apply, ContinuousAlternatingMap.smul_apply,
          RingHom.id_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro σ _; rw [smul_comm] }
    (p.factorial : ℝ) (fun f => by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
      change ‖ContinuousMultilinearMap.alternatization f v‖ ≤ (p.factorial : ℝ) * ‖f‖ * ∏ i, ‖v i‖
      rw [ContinuousMultilinearMap.alternatization_apply_apply]
      calc ‖∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • f (v ∘ σ)‖
          ≤ ∑ σ : Equiv.Perm (Fin p), ‖Equiv.Perm.sign σ • f (v ∘ σ)‖ := norm_sum_le _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin p), (‖f‖ * ∏ i : Fin p, ‖v i‖) := by
            apply Finset.sum_le_sum
            intro σ _
            rw [Units.smul_def, zsmul_eq_mul, norm_mul]
            have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [hsign, one_mul]
            calc ‖f (v ∘ σ)‖ ≤ ‖f‖ * ∏ i : Fin p, ‖v (σ i)‖ := f.le_opNorm _
              _ = ‖f‖ * ∏ i : Fin p, ‖v i‖ := by
                  congr 1; exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
        _ = (p.factorial : ℝ) * ‖f‖ * ∏ i : Fin p, ‖v i‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_assoc])

/-- `compContinuousLinearMap` is `C^∞` jointly in `(α, L)`. -/
lemma contDiff_compContinuousLinearMap_alt (p : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : (E [⋀^Fin p]→L[ℝ] ℂ) × (E' →L[ℝ] E) => q.1.compContinuousLinearMap q.2) := by
  let X := (E [⋀^Fin p]→L[ℝ] ℂ) × (E' →L[ℝ] E)
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) => X)
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => E') ℂ) :=
    MultilinearMap.mkContinuous
      { toFun := fun g =>
          (g 0).1.toContinuousMultilinearMap.compContinuousLinearMap (fun i => (g i.succ).2)
        map_update_add' := fun g k x y => by
          ext v
          cases k using Fin.cases with
          | zero =>
            simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
              _root_.add_apply, Function.update_self]
            have hsucc : ∀ (z : X) (i : Fin p), Function.update g 0 z i.succ = g i.succ :=
              fun z i => Function.update_of_ne (Fin.succ_ne_zero i) z g
            simp_rw [hsucc]; rfl
          | succ j =>
            simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
              _root_.add_apply, Function.update_of_ne (Fin.succ_ne_zero j).symm]
            have hupd : ∀ z : X, (fun i : Fin p => (Function.update g j.succ z i.succ).2 (v i)) =
                Function.update (fun i : Fin p => (g i.succ).2 (v i)) j (z.2 (v j)) := by
              intro z; ext i
              by_cases hi : i = j
              · subst hi; simp
              · have : i.succ ≠ j.succ := fun h => hi (Fin.succ_injective _ h)
                simp [Function.update, hi, this]
            simp_rw [hupd]
            change (g 0).1 (Function.update _ j (x.2 (v j) + y.2 (v j))) =
              (g 0).1 (Function.update _ j (x.2 (v j))) + (g 0).1 (Function.update _ j (y.2 (v j)))
            exact (g 0).1.map_update_add _ j _ _
        map_update_smul' := fun g k c x => by
          ext v
          cases k using Fin.cases with
          | zero =>
            simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
              _root_.smul_apply, Function.update_self]
            have hsucc : ∀ (z : X) (i : Fin p), Function.update g 0 z i.succ = g i.succ :=
              fun z i => Function.update_of_ne (Fin.succ_ne_zero i) z g
            simp_rw [hsucc]; rfl
          | succ j =>
            simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
              _root_.smul_apply, Function.update_of_ne (Fin.succ_ne_zero j).symm]
            have hupd : ∀ z : X, (fun i : Fin p => (Function.update g j.succ z i.succ).2 (v i)) =
                Function.update (fun i : Fin p => (g i.succ).2 (v i)) j (z.2 (v j)) := by
              intro z; ext i
              by_cases hi : i = j
              · subst hi; simp
              · have : i.succ ≠ j.succ := fun h => hi (Fin.succ_injective _ h)
                simp [Function.update, hi, this]
            simp_rw [hupd]
            change (g 0).1 (Function.update _ j (c • x.2 (v j))) =
              c • (g 0).1 (Function.update _ j (x.2 (v j)))
            exact (g 0).1.map_update_smul _ j c _ }
      1 (fun g => by
        rw [one_mul]
        refine ContinuousMultilinearMap.opNorm_le_bound (Finset.prod_nonneg fun _ _ => norm_nonneg _) (fun v => ?_)
        simp only [MultilinearMap.coe_mk, ContinuousMultilinearMap.compContinuousLinearMap_apply]
        have hp1 : ∏ i : Fin p, ‖(g i.succ).2 (v i)‖ ≤ ∏ i : Fin p, (‖(g i.succ).2‖ * ‖v i‖) := by
          gcongr with i _; exact (g i.succ).2.le_opNorm _
        have hp2 : ∏ i : Fin p, (‖(g i.succ).2‖ * ‖v i‖) ≤ ∏ i : Fin p, (‖g i.succ‖ * ‖v i‖) := by
          gcongr with i _; exact le_max_right _ _
        calc ‖(g 0).1 (fun i => (g i.succ).2 (v i))‖
            ≤ ‖(g 0).1‖ * ∏ i : Fin p, ‖(g i.succ).2 (v i)‖ := (g 0).1.le_opNorm _
          _ ≤ ‖g 0‖ * ∏ i : Fin p, (‖(g i.succ).2‖ * ‖v i‖) :=
              mul_le_mul (le_max_left _ _) hp1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
          _ ≤ ‖g 0‖ * ∏ i : Fin p, (‖g i.succ‖ * ‖v i‖) :=
              mul_le_mul_of_nonneg_left hp2 (norm_nonneg _)
          _ = (‖g 0‖ * ∏ i : Fin p, ‖g i.succ‖) * ∏ i : Fin p, ‖v i‖ := by
              rw [Finset.prod_mul_distrib, mul_assoc]
          _ = (∏ i : Fin (p + 1), ‖g i‖) * ∏ i : Fin p, ‖v i‖ := by
              rw [Fin.prod_univ_succ])
  have hM : ContDiff ℝ (⊤ : ℕ∞) (fun q : X => M (fun _ => q)) :=
    M.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)
  have hEq : (fun q : X => q.1.compContinuousLinearMap q.2) =
      fun q : X => (((p.factorial : ℝ)⁻¹ : ℝ) • alternatizationCLM (E := E') p) (M (fun _ => q)) := by
    ext q v
    change (q.1.compContinuousLinearMap q.2) v =
      ((p.factorial : ℝ)⁻¹ : ℝ) •
        (ContinuousMultilinearMap.alternatization (q.1.compContinuousLinearMap q.2).toContinuousMultilinearMap) v
    rw [ContinuousAlternatingMap.alternatization_toContinuousMultilinearMap,
      Fintype.card_fin, ContinuousAlternatingMap.smul_apply]
    have hne : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
    simp only [Complex.real_smul, nsmul_eq_mul]
    push_cast
    field_simp [hne]
  rw [hEq]
  exact (((p.factorial : ℝ)⁻¹ : ℝ) • alternatizationCLM (E := E') p).contDiff.comp hM

lemma pullback_isSmoothOn {p : ℕ} {Ω' : Set E'} {Ω : Set E} {f : E' → E} {ω : Form E p}
    (hΩ' : IsOpen Ω') (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω') (hmaps : MapsTo f Ω' Ω)
    (hω : IsSmoothFormOn Ω ω) :
    IsSmoothFormOn Ω' (pullbackForm f ω) := by
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) Ω' := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ f Ω') Ω' :=
      hf.fderivWithin hΩ'.uniqueDiffOn (by simp)
    refine h1.congr (fun x hx => ?_)
    exact (fderivWithin_of_isOpen hΩ' hx).symm
  have hωf : ContDiffOn ℝ (⊤ : ℕ∞) (ω ∘ f) Ω' := hω.comp hf hmaps
  exact (contDiff_compContinuousLinearMap_alt (E := E) (E' := E') p).comp_contDiffOn (hωf.prodMk hdf)

/-- Exterior derivative of a scalar differential form (reusing Mathlib's `extDeriv`). -/
noncomputable def extDeriv {p : ℕ} (ω : Form E p) : Form E (p + 1) :=
  _root_.extDeriv ω

lemma extDeriv_isSmoothOn {Ω : Set E} {p : ℕ} {ω : Form E p}
    (hΩ : IsOpen Ω) (hω : IsSmoothFormOn Ω ω) :
    IsSmoothFormOn Ω (extDeriv ω) := by
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ ω) Ω := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ ω Ω) Ω :=
      hω.fderivWithin hΩ.uniqueDiffOn (by simp)
    refine h1.congr (fun x hx => ?_)
    exact (fderivWithin_of_isOpen hΩ hx).symm
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ (n := p)).contDiff.comp_contDiffOn hdf

lemma extDeriv_extDeriv {Ω : Set E} {p : ℕ} {ω : Form E p}
    (hΩ : IsOpen Ω) (hω : IsSmoothFormOn Ω ω) :
    ∀ x ∈ Ω, extDeriv (extDeriv ω) x = 0 := by
  intro x hx
  exact _root_.extDeriv_extDeriv_apply (hω.contDiffAt (hΩ.mem_nhds hx)) (by simp)

lemma extDeriv_pullback {Ω' : Set E'} {Ω : Set E} {p : ℕ} {f : E' → E} {ω : Form E p}
    (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω') (hmaps : MapsTo f Ω' Ω)
    (hω : IsSmoothFormOn Ω ω) :
    ∀ x ∈ Ω', extDeriv (pullbackForm f ω) x = pullbackForm f (extDeriv ω) x := by
  intro x hx
  have hωd : DifferentiableAt ℝ ω (f x) :=
    (hω.contDiffAt (hΩ.mem_nhds (hmaps hx))).differentiableAt (by simp)
  have hfc : ContDiffAt ℝ (⊤ : ℕ∞) f x := hf.contDiffAt (hΩ'.mem_nhds hx)
  exact _root_.extDeriv_pullback hωd hfc (by simp)

lemma extDeriv_castForm {Ω : Set E} {p q : ℕ} (h : p = q) {ω : Form E p} :
    ∀ x ∈ Ω, extDeriv (castForm h ω) x =
      castAlt (congrArg (· + 1) h) (extDeriv ω x) := by
  subst h
  intro x _
  have : castForm rfl ω = ω := by ext y v; rfl
  rw [this, castAlt_rfl]

/-- Helper identity for the first term of the graded Leibniz rule:
`∑ i, (-1)^i * wedgeAlt (L (v i)) β (i.removeNth v) = castAlt _ (wedgeAlt (alternatizeUncurryFin L) β) v`. -/
lemma sum_removeNth_wedgeAlt_left {p q : ℕ}
    (L : E →L[ℝ] ContinuousAlternatingMap ℝ E ℂ (Fin p))
    (β : ContinuousAlternatingMap ℝ E ℂ (Fin q))
    (v : Fin (p + q + 1) → E) :
    ∑ i : Fin (p + q + 1), ((-1 : ℂ) ^ i.val) * wedgeAlt (L (v i)) β (i.removeNth v) =
      castAlt (by omega : p + 1 + q = p + q + 1)
        (wedgeAlt (ContinuousAlternatingMap.alternatizeUncurryFin L) β) v := by
  rcases Nat.eq_zero_or_pos (p + q) with hpq | hpq
  · have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, castAlt_rfl, wedgeAlt_apply,
      Nat.zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, inv_one,
      Complex.ofReal_one, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    have h1 : ∀ f : Equiv.Perm (Fin 0) → ℂ, (∑ σ : Equiv.Perm (Fin 0), f σ) = f 1 := fun f => by
      rw [Finset.univ_unique, Finset.sum_singleton]; rfl
    have h2 : ∀ f : Equiv.Perm (Fin 1) → ℂ, (∑ σ : Equiv.Perm (Fin 1), f σ) = f 1 := fun f => by
      rw [Finset.univ_unique, Finset.sum_singleton]; rfl
    rw [h1, h2, Fin.sum_univ_one]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Fin.val_zero,
      pow_zero, one_zsmul, Equiv.Perm.coe_one, id_eq]
    congr 1
    exact congrArg β (Subsingleton.elim _ _)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpq.ne'
    let hcast : p + 1 + q = p + q + 1 := by omega
    rw [castAlt_apply, wedgeAlt_apply]
    simp_rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Function.comp_apply]
    let S₀ : ℂ := ∑ σ : Equiv.Perm (Fin (p + 1 + q)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((L (v (finCongr hcast (σ (Fin.castAdd q 0))))
          ((0 : Fin (p + 1)).removeNth (fun k => v (finCongr hcast (σ (Fin.castAdd q k)))))) *
         β (fun l => v (finCongr hcast (σ (Fin.natAdd (p + 1) l)))))
    have hinner : ∀ j : Fin (p + 1),
        ∑ σ : Equiv.Perm (Fin (p + 1 + q)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (((-1 : ℂ) ^ j.val *
              (L (v (finCongr hcast (σ (Fin.castAdd q j))))
                (j.removeNth (fun k => v (finCongr hcast (σ (Fin.castAdd q k))))))) *
             β (fun l => v (finCongr hcast (σ (Fin.natAdd (p + 1) l))))) = S₀ := by
      intro j
      rcases p with _ | p'
      · fin_cases j; simp [S₀]
      · let τj : Equiv.Perm (Fin (p' + 2)) := Equiv.Perm.decomposeFin'Symm j 1
        have hτj_sign : ((Equiv.Perm.sign (embedPermLeft (n := q) τj) : ℤ) : ℂ) = (-1 : ℂ) ^ j.val := by
          rw [sign_embedPermLeft]
          have hs := Equiv.Perm.sign_decomposeFin'Symm j (1 : Equiv.Perm (Fin (p' + 1)))
          simp only [map_one, mul_one] at hs
          rw [hs]; push_cast; rfl
        refine Fintype.sum_equiv (Equiv.mulRight (embedPermLeft (n := q) τj)) _ _ (fun σ => ?_)
        have hmul : (Equiv.mulRight (embedPermLeft (n := q) τj)) σ = σ * embedPermLeft (n := q) τj := rfl
        rw [hmul, map_mul, Units.val_mul, Int.cast_mul, hτj_sign]
        have h0 : (σ * embedPermLeft (n := q) τj) (Fin.castAdd q 0) = σ (Fin.castAdd q j) := by
          simp [Equiv.Perm.mul_apply, embedPermLeft_castAdd, τj]
        have hrem : (0 : Fin (p' + 2)).removeNth
            (fun k => v (finCongr hcast ((σ * embedPermLeft (n := q) τj) (Fin.castAdd q k)))) =
            j.removeNth (fun k => v (finCongr hcast (σ (Fin.castAdd q k)))) := by
          ext k
          simp [Fin.removeNth, Equiv.Perm.mul_apply, embedPermLeft_castAdd, τj]
        have hnat : (fun l : Fin q => v (finCongr hcast ((σ * embedPermLeft (n := q) τj) (Fin.natAdd (p' + 2) l)))) =
            (fun l : Fin q => v (finCongr hcast (σ (Fin.natAdd (p' + 2) l)))) := by
          ext l
          simp [Equiv.Perm.mul_apply, embedPermLeft_natAdd]
        rw [h0, hrem, hnat]; ring
    have hrhs : ∑ σ : Equiv.Perm (Fin (p + 1 + q)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∑ j : Fin (p + 1), (-1 : ℤ) ^ j.val •
            L (v (finCongr hcast (σ (Fin.castAdd q j))))
              (j.removeNth (fun k => v (finCongr hcast (σ (Fin.castAdd q k)))))) *
           β (fun l => v (finCongr hcast (σ (Fin.natAdd (p + 1) l))))) =
        ((p + 1 : ℕ) : ℂ) * S₀ := by
      have hswap : ∑ σ : Equiv.Perm (Fin (p + 1 + q)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((∑ j : Fin (p + 1), (-1 : ℤ) ^ j.val •
              L (v (finCongr hcast (σ (Fin.castAdd q j))))
                (j.removeNth (fun k => v (finCongr hcast (σ (Fin.castAdd q k)))))) *
             β (fun l => v (finCongr hcast (σ (Fin.natAdd (p + 1) l))))) =
          ∑ j : Fin (p + 1),
            ∑ σ : Equiv.Perm (Fin (p + 1 + q)),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                (((-1 : ℂ) ^ j.val *
                  (L (v (finCongr hcast (σ (Fin.castAdd q j))))
                    (j.removeNth (fun k => v (finCongr hcast (σ (Fin.castAdd q k))))))) *
                 β (fun l => v (finCongr hcast (σ (Fin.natAdd (p + 1) l))))) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro σ _
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [hswap]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrhs]
    have hlhs : ∑ i : Fin (p + q + 1), ((-1 : ℂ) ^ i.val) * wedgeAlt (L (v i)) β (i.removeNth v) =
        (((p.factorial * q.factorial : ℝ)⁻¹ : ℝ) : ℂ) * S₀ := by
      simp_rw [wedgeAlt_apply, ← mul_assoc, mul_comm ((-1 : ℂ) ^ _), mul_assoc, ← Finset.mul_sum]
      congr 1
      let e1 : Fin (m + 2) ≃ Fin (p + q + 1) := finCongr (by omega)
      let e2 : Fin (m + 1) ≃ Fin (p + q) := finCongr (by omega)
      let e3 : Fin (p + 1 + q) ≃ Fin (m + 2) := finCongr (by omega)
      let Ψ : Fin (p + q + 1) × Equiv.Perm (Fin (p + q)) ≃ Equiv.Perm (Fin (p + 1 + q)) :=
        ((Equiv.prodCongr e1.symm e2.symm.permCongr).trans Equiv.Perm.decomposeFin'.symm).trans e3.symm.permCongr
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv Ψ _ _ (fun ⟨i, τ⟩ => ?_)
      have hΨ : Ψ (i, τ) = e3.symm.permCongr (Equiv.Perm.decomposeFin'Symm (e1.symm i) (e2.symm.permCongr τ)) := rfl
      have hsign : ((Equiv.Perm.sign (Ψ (i, τ)) : ℤ) : ℂ) =
          (-1 : ℂ) ^ i.val * ((Equiv.Perm.sign τ : ℤ) : ℂ) := by
        rw [hΨ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_decomposeFin'Symm,
          Equiv.Perm.sign_permCongr, Units.val_mul, Int.cast_mul]
        simp [e1]
      have h0 : finCongr hcast ((Ψ (i, τ)) (Fin.castAdd q 0)) = i := by
        rw [hΨ, Equiv.permCongr_apply, Equiv.symm_symm]
        have harg : e3 (Fin.castAdd q 0) = 0 := by ext; simp [e3]
        rw [harg, Equiv.Perm.decomposeFin'Symm_zero]
        ext; simp [e1, e3]
      have hcast_succ : ∀ k : Fin p,
          finCongr hcast ((Ψ (i, τ)) (Fin.castAdd q k.succ)) =
            i.succAbove (τ (Fin.castAdd q k)) := by
        intro k
        rw [hΨ, Equiv.permCongr_apply, Equiv.symm_symm]
        have harg : e3 (Fin.castAdd q k.succ) = (e2.symm (Fin.castAdd q k)).succ := by
          ext; simp [e3, e2]
        rw [harg, Equiv.Perm.decomposeFin'Symm_succ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        ext
        simp only [finCongr_apply, Fin.val_cast, Fin.succAbove, e3, e1, e2]
        by_cases hlt : (τ (Fin.castAdd q k) : ℕ) < i.val
        · have h1 : (Fin.cast (by omega : p + q = m + 1) (τ (Fin.castAdd q k))).castSucc <
              Fin.cast (by omega : p + q + 1 = m + 2) i := by simp [Fin.lt_def, hlt]
          have h2 : (τ (Fin.castAdd q k)).castSucc < i := by simp [Fin.lt_def, hlt]
          simp [h1, h2]
        · have h1 : ¬ ((Fin.cast (by omega : p + q = m + 1) (τ (Fin.castAdd q k))).castSucc <
              Fin.cast (by omega : p + q + 1 = m + 2) i) := by simp [Fin.lt_def, hlt]
          have h2 : ¬ ((τ (Fin.castAdd q k)).castSucc < i) := by simp [Fin.lt_def, hlt]
          simp [h1, h2]
      have hnat_eq : ∀ l : Fin q,
          finCongr hcast ((Ψ (i, τ)) (Fin.natAdd (p + 1) l)) =
            i.succAbove (τ (Fin.natAdd p l)) := by
        intro l
        rw [hΨ, Equiv.permCongr_apply, Equiv.symm_symm]
        have harg : e3 (Fin.natAdd (p + 1) l) = (e2.symm (Fin.natAdd p l)).succ := by
          ext; simp [e3, e2]; omega
        rw [harg, Equiv.Perm.decomposeFin'Symm_succ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        ext
        simp only [finCongr_apply, Fin.val_cast, Fin.succAbove, e3, e1, e2]
        by_cases hlt : (τ (Fin.natAdd p l) : ℕ) < i.val
        · have h1 : (Fin.cast (by omega : p + q = m + 1) (τ (Fin.natAdd p l))).castSucc <
              Fin.cast (by omega : p + q + 1 = m + 2) i := by simp [Fin.lt_def, hlt]
          have h2 : (τ (Fin.natAdd p l)).castSucc < i := by simp [Fin.lt_def, hlt]
          simp [h1, h2]
        · have h1 : ¬ ((Fin.cast (by omega : p + q = m + 1) (τ (Fin.natAdd p l))).castSucc <
              Fin.cast (by omega : p + q + 1 = m + 2) i) := by simp [Fin.lt_def, hlt]
          have h2 : ¬ ((τ (Fin.natAdd p l)).castSucc < i) := by simp [Fin.lt_def, hlt]
          simp [h1, h2]
      have hL : (0 : Fin (p + 1)).removeNth (fun k => v (finCongr hcast ((Ψ (i, τ)) (Fin.castAdd q k)))) =
          (fun k => i.removeNth v (τ (Fin.castAdd q k))) := by
        ext k
        simp only [Fin.removeNth, Fin.succAbove_zero]
        rw [hcast_succ k]
      have hB : (fun l : Fin q => v (finCongr hcast ((Ψ (i, τ)) (Fin.natAdd (p + 1) l)))) =
          (fun l : Fin q => i.removeNth v (τ (Fin.natAdd p l))) := by
        ext l
        simp only [Fin.removeNth]
        rw [hnat_eq l]
      rw [hsign, h0, hL, hB]
      ring
    rw [hlhs]
    have hp1 : ((p + 1).factorial : ℂ) = ((p : ℂ) + 1) * (p.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hp : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
    have hq : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos q).ne'
    have hp1ne : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero p)
    push_cast
    rw [hp1]
    field_simp [hp, hq, hp1ne]

/-- Graded Leibniz rule for the exterior derivative of a wedge product:
`d(ω ∧ η) = dω ∧ η + (-1)^p • (ω ∧ dη)` at any point where `ω` and `η` are differentiable. -/
theorem extDeriv_wedge {p q : ℕ} {ω : Form E p} {η : Form E q} {x : E}
    (hω : DifferentiableAt ℝ ω x) (hη : DifferentiableAt ℝ η x) :
    extDeriv (wedge ω η) x =
      castAlt (by omega : p + 1 + q = p + q + 1) (wedge (extDeriv ω) η x) +
        (-1 : ℂ) ^ p • wedge ω (extDeriv η) x := by
  have hfd : HasFDerivAt (wedge ω η)
      (((isBoundedBilinearMap_wedgeAlt (E := E) p q).deriv (ω x, η x)).comp
        ((fderiv ℝ ω x).prod (fderiv ℝ η x))) x := by
    have hcomp := ((isBoundedBilinearMap_wedgeAlt (E := E) p q).hasFDerivAt (ω x, η x)).comp x
      (hω.hasFDerivAt.prodMk hη.hasFDerivAt)
    exact hcomp
  have hdiff : DifferentiableAt ℝ (wedge ω η) x := hfd.differentiableAt
  ext v
  simp only [extDeriv, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  rw [_root_.extDeriv_apply hdiff]
  have hterm' : ∀ i : Fin (p + q + 1),
      (-1 : ℤ) ^ i.val • fderiv ℝ (fun y => wedge ω η y (i.removeNth v)) x (v i) =
      (-1 : ℂ) ^ i.val * wedgeAlt (fderiv ℝ ω x (v i)) (η x) (i.removeNth v) +
      (-1 : ℂ) ^ i.val * wedgeAlt (ω x) (fderiv ℝ η x (v i)) (i.removeNth v) := by
    intro i
    rw [fderiv_continuousAlternatingMap_apply_const_apply hdiff, hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, ContinuousAlternatingMap.add_apply,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring
  simp_rw [hterm', Finset.sum_add_distrib]
  congr 1
  · exact sum_removeNth_wedgeAlt_left (fderiv ℝ ω x) (η x) v
  · have hcomm : ∀ i : Fin (p + q + 1),
        (-1 : ℂ) ^ i.val * wedgeAlt (ω x) (fderiv ℝ η x (v i)) (i.removeNth v) =
        (-1 : ℂ) ^ (p * q) *
          ((-1 : ℂ) ^ i.val * wedgeAlt (fderiv ℝ η x (v i)) (ω x)
            (i.removeNth v ∘ finCongr (Nat.add_comm q p))) := by
      intro i
      rw [wedgeAlt_comm (ω x) (fderiv ℝ η x (v i)), ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, castAlt_apply]
      ring
    let e : Fin (q + p + 1) ≃ Fin (p + q + 1) := finCongr (by omega)
    let w : Fin (q + p + 1) → E := v ∘ e
    have hsum2 : ∑ i : Fin (p + q + 1),
        (-1 : ℂ) ^ i.val * wedgeAlt (ω x) (fderiv ℝ η x (v i)) (i.removeNth v) =
        (-1 : ℂ) ^ (p * q) *
          ∑ i : Fin (q + p + 1),
            (-1 : ℂ) ^ i.val * wedgeAlt (fderiv ℝ η x (w i)) (ω x) (i.removeNth w) := by
      simp_rw [hcomm, ← Finset.mul_sum]
      congr 1
      refine (Fintype.sum_equiv e _ _ (fun i => ?_)).symm
      have hi : (e i).val = i.val := rfl
      have hrem : (e i).removeNth v ∘ finCongr (Nat.add_comm q p) = i.removeNth w := by
        ext k
        simp only [Function.comp_apply, Fin.removeNth, w, e, finCongr_apply, Fin.succAbove]
        congr 1
        by_cases hlt : k.val < i.val
        · have h1 : (Fin.cast (Nat.add_comm q p) k).castSucc < Fin.cast (by omega : q + p + 1 = p + q + 1) i := by
            simp [Fin.lt_def, hlt]
          have h2 : k.castSucc < i := by simp [Fin.lt_def, hlt]
          simp [h1, h2]
        · have h1 : ¬ ((Fin.cast (Nat.add_comm q p) k).castSucc < Fin.cast (by omega : q + p + 1 = p + q + 1) i) := by
            simp [Fin.lt_def, hlt]
          have h2 : ¬ (k.castSucc < i) := by simp [Fin.lt_def, hlt]
          simp [h1, h2]
      rw [hi, hrem]; rfl
    rw [hsum2, sum_removeNth_wedgeAlt_left (fderiv ℝ η x) (ω x) w, castAlt_apply]
    change (-1 : ℂ) ^ (p * q) * (wedgeAlt (_root_.extDeriv η x) (ω x)) (w ∘ finCongr (by omega)) =
      (-1 : ℂ) ^ p * (wedgeAlt (ω x) (_root_.extDeriv η x)) v
    rw [wedgeAlt_comm (ω x) (_root_.extDeriv η x), ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, castAlt_apply]
    have hw_eq : w ∘ finCongr (by omega : q + 1 + p = q + p + 1) =
        v ∘ finCongr (Nat.add_comm (q + 1) p) := by
      ext k; simp [w, e]
    rw [hw_eq]
    have hpow : (-1 : ℂ) ^ (p * q) = (-1 : ℂ) ^ p * (-1 : ℂ) ^ (p * (q + 1)) := by
      rw [← pow_add]
      have : p + p * (q + 1) = p * q + 2 * p := by ring
      rw [this, pow_add, pow_mul]; norm_num
    rw [hpow]
    ring

lemma extDeriv_wedge_on {Ω : Set E} {p q : ℕ} {ω : Form E p} {η : Form E q}
    (hΩ : IsOpen Ω) (hω : IsSmoothFormOn Ω ω) (hη : IsSmoothFormOn Ω η) :
    ∀ x ∈ Ω, extDeriv (wedge ω η) x =
      castAlt (by omega : p + 1 + q = p + q + 1) (wedge (extDeriv ω) η x) +
        (-1 : ℂ) ^ p • wedge ω (extDeriv η) x := by
  intro x hx
  exact extDeriv_wedge
    ((hω.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
    ((hη.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))

end FormOperations

end BlackadarHandelman.ChernWeil
