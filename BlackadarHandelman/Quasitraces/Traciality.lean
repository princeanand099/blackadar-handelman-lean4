import ChallengeDefs
import BlackadarHandelman.Quasitraces.Monotonicity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Spectrum

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra
open BlackadarHandelman
open BlackadarHandelman.Quasitraces

namespace BlackadarHandelman.Quasitraces

/-! ### Part B: Every `τ : QT1 (AlgebraA r)` is a Tracial State (`IsTracialState τ`) -/

section PartB

variable (r : ℕ+ → ℕ+)

/-! #### B.1. Algebraic and Order Properties of `singleI`, `singleA`, and `unitSummand` -/

lemma singleI_apply (k j : ℕ+) (x : B r k) :
    ((singleI r k x).1 : lp (B r) ∞) j = if h : j = k then h ▸ x else 0 := rfl

lemma singleI_apply_self (k : ℕ+) (x : B r k) :
    ((singleI r k x).1 : lp (B r) ∞) k = x := by simp [singleI_apply]

lemma singleI_apply_ne {k j : ℕ+} (h : j ≠ k) (x : B r k) :
    ((singleI r k x).1 : lp (B r) ∞) j = 0 := by simp [singleI_apply, h]

lemma idealI_ext {x y : IdealI r}
    (h : ∀ j : ℕ+, ((x.1 : lp (B r) ∞) j) = ((y.1 : lp (B r) ∞) j)) : x = y :=
  Subtype.ext (lp.ext (funext h))

lemma singleI_zero (k : ℕ+) : singleI r k 0 = 0 := by
  refine idealI_ext r fun j => ?_
  by_cases h : j = k
  · subst h; exact singleI_apply_self r j 0
  · exact singleI_apply_ne r h 0

lemma singleI_add (k : ℕ+) (x y : B r k) :
    singleI r k (x + y) = singleI r k x + singleI r k y := by
  refine idealI_ext r fun j => ?_
  change ((singleI r k (x + y)).1 : lp (B r) ∞) j =
    ((singleI r k x).1 : lp (B r) ∞) j + ((singleI r k y).1 : lp (B r) ∞) j
  by_cases h : j = k
  · subst h; simp [singleI_apply_self]
  · simp [singleI_apply_ne r h]

lemma singleI_sub (k : ℕ+) (x y : B r k) :
    singleI r k (x - y) = singleI r k x - singleI r k y := by
  refine idealI_ext r fun j => ?_
  change ((singleI r k (x - y)).1 : lp (B r) ∞) j =
    ((singleI r k x).1 : lp (B r) ∞) j - ((singleI r k y).1 : lp (B r) ∞) j
  by_cases h : j = k
  · subst h; simp [singleI_apply_self]
  · simp [singleI_apply_ne r h]

lemma singleI_smul (k : ℕ+) (c : ℂ) (x : B r k) :
    singleI r k (c • x) = c • singleI r k x := by
  refine idealI_ext r fun j => ?_
  change ((singleI r k (c • x)).1 : lp (B r) ∞) j = c • ((singleI r k x).1 : lp (B r) ∞) j
  by_cases h : j = k
  · subst h; simp [singleI_apply_self]
  · simp [singleI_apply_ne r h]

lemma singleI_mul (k : ℕ+) (x y : B r k) :
    singleI r k (x * y) = singleI r k x * singleI r k y := by
  refine idealI_ext r fun j => ?_
  change ((singleI r k (x * y)).1 : lp (B r) ∞) j =
    ((singleI r k x).1 : lp (B r) ∞) j * ((singleI r k y).1 : lp (B r) ∞) j
  by_cases h : j = k
  · subst h; simp [singleI_apply_self]
  · rw [singleI_apply_ne r h, singleI_apply_ne r h, singleI_apply_ne r h]; ext V a b; simp

lemma singleI_star (k : ℕ+) (x : B r k) :
    singleI r k (star x) = star (singleI r k x) := by
  refine idealI_ext r fun j => ?_
  change ((singleI r k (star x)).1 : lp (B r) ∞) j = star (((singleI r k x).1 : lp (B r) ∞) j)
  by_cases h : j = k
  · subst h; simp [singleI_apply_self]
  · rw [singleI_apply_ne r h, singleI_apply_ne r h]; ext V a b; simp

lemma singleI_mul_ne {k j : ℕ+} (h : k ≠ j) (x : B r k) (y : B r j) :
    singleI r k x * singleI r j y = 0 := by
  refine idealI_ext r fun m => ?_
  change ((singleI r k x).1 : lp (B r) ∞) m * ((singleI r j y).1 : lp (B r) ∞) m = 0
  by_cases hmk : m = k
  · subst hmk; rw [singleI_apply_ne r h]; ext V a b; simp
  · rw [singleI_apply_ne r hmk]; ext V a b; simp

lemma singleA_zero (k : ℕ+) : singleA r k 0 = 0 := by simp [singleA, singleI_zero]
lemma singleA_add (k : ℕ+) (x y : B r k) : singleA r k (x + y) = singleA r k x + singleA r k y := by
  simp [singleA, singleI_add]
lemma singleA_sub (k : ℕ+) (x y : B r k) : singleA r k (x - y) = singleA r k x - singleA r k y := by
  simp [singleA, singleI_sub]
lemma singleA_smul (k : ℕ+) (c : ℂ) (x : B r k) : singleA r k (c • x) = c • singleA r k x := by
  simp [singleA, singleI_smul]
lemma singleA_mul (k : ℕ+) (x y : B r k) : singleA r k (x * y) = singleA r k x * singleA r k y := by
  simp [singleA, singleI_mul]
lemma singleA_star (k : ℕ+) (x : B r k) : singleA r k (star x) = star (singleA r k x) := by
  simp [singleA, singleI_star]

lemma singleA_mul_ne {k j : ℕ+} (h : k ≠ j) (x : B r k) (y : B r j) :
    singleA r k x * singleA r j y = 0 := by
  simp [singleA, ← Unitization.inr_mul, singleI_mul_ne r h]

lemma singleA_mul_unitSummand (k : ℕ+) (x : B r k) :
    singleA r k x * unitSummand r k = singleA r k x := by
  rw [unitSummand, ← singleA_mul]; congr 1; ext V i j; simp

lemma unitSummand_mul_singleA (k : ℕ+) (x : B r k) :
    unitSummand r k * singleA r k x = singleA r k x := by
  rw [unitSummand, ← singleA_mul]; congr 1; ext V i j; simp

lemma singleA_isSelfAdjoint {k : ℕ+} {x : B r k} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint (singleA r k x) := by
  rw [IsSelfAdjoint, ← singleA_star, hx.star_eq]

lemma singleA_nonneg_of_pointwise {k : ℕ+} {x : B r k} (hx : ∀ V, 0 ≤ x V) :
    0 ≤ singleA r k x := by
  let f : ℂ → ℂ := fun z => (Real.sqrt (max z.re 0) : ℂ)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).comp
      Complex.continuous_re)
  have hcont : Continuous (fun V => posCfc (fun t => Real.sqrt (max t 0)) (x V)) := by
    unfold posCfc
    refine x.continuous.cfc' (s := Metric.closedBall (0 : ℂ) ‖x‖) (isCompact_closedBall _ _) f
      (fun V z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (spectrum_norm_le hz).trans (ContinuousMap.norm_coe_le_norm x V))
      hf_cont.continuousOn (fun V => (hx V).isSelfAdjoint.isStarNormal)
  let s : B r k := ⟨fun V => posCfc (fun t => Real.sqrt (max t 0)) (x V), hcont⟩
  have hsq : star s * s = x := by
    ext V i j
    change (star (posCfc (fun t => Real.sqrt (max t 0)) (x V)) *
      posCfc (fun t => Real.sqrt (max t 0)) (x V)) i j = x V i j
    rw [posCfc_sqrt_mul_self (hx V)]
  rw [← hsq, singleA_mul, singleA_star]
  exact star_mul_self_nonneg _

lemma singleA_le_of_pointwise {k : ℕ+} {x y : B r k} (hxy : ∀ V, x V ≤ y V) :
    singleA r k x ≤ singleA r k y := by
  have h0 : 0 ≤ singleA r k (y - x) := singleA_nonneg_of_pointwise r fun V => sub_nonneg.mpr (hxy V)
  rw [singleA_sub] at h0; exact sub_nonneg.mp h0

lemma unitSummand_isStarProjection (k : ℕ+) : IsStarProjection (unitSummand r k) := by
  refine ⟨?_, singleA_isSelfAdjoint r (by rw [IsSelfAdjoint]; ext V i j; simp)⟩
  change unitSummand r k * unitSummand r k = unitSummand r k
  exact singleA_mul_unitSummand r k 1

lemma csMat_sum_apply {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → CStarMatrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    (∑ i ∈ s, f i) a b = ∑ i ∈ s, f i a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s' hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    change f x a b + (∑ i ∈ s', f i) a b = _
    rw [ih]

lemma contMap_sum_apply {ι X A : Type*} [TopologicalSpace X] [AddCommMonoid A] [TopologicalSpace A]
    [ContinuousAdd A] (s : Finset ι) (f : ι → C(X, A)) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousMap.add_apply, ih]

/-! #### B.2. Trace Formula on Each Homogeneous Block `B_k` -/

/-- The scalar-matrix continuous map `V ↦ h(V) • M` in `B r k`. -/
def scalarMat (k : ℕ+) (h : C(Gr (k : ℕ) (blockDim r k), ℝ))
    (M : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) : B r k :=
  ⟨fun V => (h V : ℂ) • M,
    (Complex.continuous_ofReal.comp h.continuous).smul continuous_const⟩

/-- The central trace map `V ↦ (Tr(a(V))) • 1` in `B r k`. -/
def traceConst (k : ℕ+) (a : B r k) : B r k :=
  ⟨fun V => (Matrix.trace (CStarMatrix.ofMatrix.symm (a V))) • (1 : CStarMatrix _ _ ℂ), by
    have htr : Continuous (fun V => Matrix.trace (CStarMatrix.ofMatrix.symm (a V))) := by
      simp only [Matrix.trace, Matrix.diag]
      exact continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp
          (CStarMatrix.ofMatrixL.symm.continuous.comp a.continuous))
    exact htr.smul continuous_const⟩

/-- Diagonal matrix unit `E_{ii}` in `CStarMatrix (Fin n) (Fin n) ℂ`. -/
def diagUnit {n : ℕ} (i : Fin n) : CStarMatrix (Fin n) (Fin n) ℂ :=
  CStarMatrix.ofMatrix fun a b => if a = i ∧ b = i then (1 : ℂ) else 0

lemma diagUnit_isSelfAdjoint {n : ℕ} (i : Fin n) : IsSelfAdjoint (diagUnit i) := by
  rw [IsSelfAdjoint]; ext a b
  change star (if b = i ∧ a = i then (1 : ℂ) else 0) = if a = i ∧ b = i then (1 : ℂ) else 0
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]

lemma diagUnit_mul_comm {n : ℕ} (i j : Fin n) : diagUnit i * diagUnit j = diagUnit j * diagUnit i := by
  ext a b
  change ∑ m : Fin n, (if a = i ∧ m = i then (1 : ℂ) else 0) * (if m = j ∧ b = j then (1 : ℂ) else 0) =
    ∑ m : Fin n, (if a = j ∧ m = j then (1 : ℂ) else 0) * (if m = i ∧ b = i then (1 : ℂ) else 0)
  by_cases hij : i = j
  · subst hij; rfl
  · have h1 : ∀ m : Fin n, (if a = i ∧ m = i then (1 : ℂ) else 0) *
        (if m = j ∧ b = j then (1 : ℂ) else 0) = 0 := fun m => by
      by_cases hm : m = i
      · subst hm; simp [hij]
      · simp [hm]
    have h2 : ∀ m : Fin n, (if a = j ∧ m = j then (1 : ℂ) else 0) *
        (if m = i ∧ b = i then (1 : ℂ) else 0) = 0 := fun m => by
      by_cases hm : m = j
      · subst hm; simp [Ne.symm hij]
      · simp [hm]
    simp [h1, h2]

lemma sum_diagUnit {n : ℕ} : (∑ i : Fin n, diagUnit i) = (1 : CStarMatrix (Fin n) (Fin n) ℂ) := by
  ext a b
  rw [csMat_sum_apply]
  change (∑ i : Fin n, (if a = i ∧ b = i then (1 : ℂ) else 0)) = if a = b then 1 else 0
  by_cases hab : a = b
  · subst hab; simp
  · have : ∀ i : Fin n, (if a = i ∧ b = i then (1 : ℂ) else 0) = 0 := fun i => by
      by_cases hi : a = i
      · subst hi; simp [Ne.symm hab]
      · simp [hi]
    simp [hab, this]

lemma ofMatrix_diagonal_eq_sum {n : ℕ} (d : Fin n → ℂ) :
    CStarMatrix.ofMatrix (Matrix.diagonal d) = ∑ i : Fin n, d i • diagUnit i := by
  ext a b
  rw [csMat_sum_apply]
  change Matrix.diagonal d a b = ∑ i : Fin n, d i * (if a = i ∧ b = i then (1 : ℂ) else 0)
  by_cases hab : a = b
  · subst hab; simp [Matrix.diagonal]
  · have : ∀ i : Fin n, d i * (if a = i ∧ b = i then (1 : ℂ) else 0) = 0 := fun i => by
      by_cases hi : a = i
      · subst hi; simp [Ne.symm hab]
      · simp [hi]
    simp [Matrix.diagonal, hab, this]

/-- Embed a unitary matrix `U ∈ M_{n_k}(ℂ)` as a unitary element of `AlgebraA r`. -/
noncomputable def embedUnitary (k : ℕ+)
    (U : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) : AlgebraA r :=
  (1 - unitSummand r k) + singleA r k (ContinuousMap.const _ U)

lemma embedUnitary_mul_star (k : ℕ+)
    {U : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ} (hU : U * star U = 1) :
    embedUnitary r k U * star (embedUnitary r k U) = 1 := by
  dsimp only [embedUnitary]
  have he := unitSummand_isStarProjection r k
  have h1e : star (1 - unitSummand r k) = 1 - unitSummand r k := by
    rw [star_sub, star_one, he.isSelfAdjoint.star_eq]
  rw [star_add, h1e, ← singleA_star]
  have hcross1 : (1 - unitSummand r k) * singleA r k (star (ContinuousMap.const _ U)) = 0 := by
    rw [sub_mul, one_mul, unitSummand_mul_singleA, sub_self]
  have hcross2 : singleA r k (ContinuousMap.const _ U) * (1 - unitSummand r k) = 0 := by
    rw [mul_sub, mul_one, singleA_mul_unitSummand, sub_self]
  have h1sq : (1 - unitSummand r k) * (1 - unitSummand r k) = 1 - unitSummand r k := by
    rw [sub_mul, one_mul, mul_sub, mul_one, he.isIdempotentElem.eq]; abel
  have hUsq : singleA r k (ContinuousMap.const _ U) *
      singleA r k (star (ContinuousMap.const _ U)) = unitSummand r k := by
    rw [← singleA_mul, unitSummand]
    congr 1; ext V i j; exact congrArg (fun M : CStarMatrix _ _ ℂ => M i j) hU
  rw [add_mul, mul_add, mul_add, h1sq, hcross1, hcross2, hUsq]; abel

lemma embedUnitary_conj_singleA (k : ℕ+)
    (U : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) (x : B r k) :
    star (embedUnitary r k U) * singleA r k x * embedUnitary r k U =
      singleA r k (ContinuousMap.const _ (star U) * x * ContinuousMap.const _ U) := by
  dsimp only [embedUnitary]
  have he := unitSummand_isStarProjection r k
  have h1e : star (1 - unitSummand r k) = 1 - unitSummand r k := by
    rw [star_sub, star_one, he.isSelfAdjoint.star_eq]
  rw [star_add, h1e, ← singleA_star]
  have h1 : (1 - unitSummand r k) * singleA r k x = 0 := by
    rw [sub_mul, one_mul, unitSummand_mul_singleA, sub_self]
  have h2 : singleA r k (star (ContinuousMap.const _ U)) * singleA r k x * (1 - unitSummand r k) = 0 := by
    rw [← singleA_mul, mul_sub, mul_one, singleA_mul_unitSummand, sub_self]
  rw [add_mul, h1, zero_add, mul_add, h2, zero_add, ← singleA_mul, ← singleA_mul]; rfl

lemma blockDim_pos (k : ℕ+) : 0 < blockDim r k := by
  unfold blockDim; exact Nat.mul_pos (Nat.succ_pos _) k.pos

/-- On `h • const M` with `M` self-adjoint, any 1-quasitrace evaluates via the normalized matrix trace. -/
lemma isQuasitrace_singleA_scalarMat {τ : AlgebraA r → ℂ} (hτ : IsQuasitrace τ) (k : ℕ+)
    (h : C(Gr (k : ℕ) (blockDim r k), ℝ))
    {M : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ} (hM : IsSelfAdjoint M) :
    τ (singleA r k (scalarMat r k h M)) =
      (Matrix.trace (CStarMatrix.ofMatrix.symm M) / (blockDim r k : ℂ)) *
        τ (singleA r k (scalarMat r k h 1)) := by
  let n := blockDim r k
  have hn_pos : 0 < n := blockDim_pos r k
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hdiag_eq : ∀ i j : Fin n,
      τ (singleA r k (scalarMat r k h (diagUnit i))) =
      τ (singleA r k (scalarMat r k h (diagUnit j))) := by
    intro i j
    let σ : Equiv.Perm (Fin n) := Equiv.swap i j
    let P : CStarMatrix (Fin n) (Fin n) ℂ :=
      CStarMatrix.ofMatrix fun a b => if b = σ a then (1 : ℂ) else 0
    have hP_star : star P = P := by
      ext a b
      change star (if a = σ b then (1 : ℂ) else 0) = if b = σ a then (1 : ℂ) else 0
      have hiff : a = σ b ↔ b = σ a := ⟨fun h => by subst h; simp [σ], fun h => by subst h; simp [σ]⟩
      by_cases h1 : a = σ b
      · have h2 : b = σ a := hiff.mp h1
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd h2 h), star_one]
      · have h2 : b ≠ σ a := fun h => h1 (hiff.mpr h)
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2), star_zero]
    have hP_unit : P * star P = 1 := by
      rw [hP_star]; ext a b
      change ∑ m : Fin n, (if m = σ a then (1 : ℂ) else 0) * (if b = σ m then (1 : ℂ) else 0) =
        if a = b then 1 else 0
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hss : σ (σ a) = a := Equiv.swap_apply_self i j a
      rw [hss]; by_cases hab : a = b <;> simp [hab, eq_comm]
    have hP_conj : star P * diagUnit j * P = diagUnit i := by
      rw [hP_star]; ext a b
      change ∑ m : Fin n, (∑ l : Fin n, (if l = σ a then (1 : ℂ) else 0) *
        (if l = j ∧ m = j then (1 : ℂ) else 0)) * (if b = σ m then (1 : ℂ) else 0) =
        if a = i ∧ b = i then 1 else 0
      have hinner : ∀ m : Fin n, (∑ l : Fin n, (if l = σ a then (1 : ℂ) else 0) *
          (if l = j ∧ m = j then (1 : ℂ) else 0)) = if σ a = j ∧ m = j then 1 else 0 := fun m => by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hinner]
      have hsum : (∑ m : Fin n, (if σ a = j ∧ m = j then (1 : ℂ) else 0) *
          (if b = σ m then (1 : ℂ) else 0)) =
          if σ a = j ∧ b = σ j then 1 else 0 := by
        rw [Finset.sum_eq_single j]
        · by_cases ha : σ a = j <;> by_cases hb : b = σ j <;> simp [ha, hb]
        · intro m _ hmj; simp [hmj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum]
      have h1 : σ a = j ↔ a = i :=
        ⟨fun h => by have := congrArg σ h; simpa [σ] using this, fun h => by subst h; simp [σ]⟩
      have h2 : σ j = i := Equiv.swap_apply_right i j
      have h3 : σ i = j := Equiv.swap_apply_left i j
      by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb, h1, h2, h3]
    have hconj_map : star (embedUnitary r k P) * singleA r k (scalarMat r k h (diagUnit j)) *
        embedUnitary r k P = singleA r k (scalarMat r k h (diagUnit i)) := by
      rw [embedUnitary_conj_singleA]; congr 1; ext V a b
      change (star P * ((h V : ℂ) • diagUnit j) * P) a b = ((h V : ℂ) • diagUnit i) a b
      rw [mul_smul_comm, smul_mul_assoc, hP_conj]
    have hsa_j : IsSelfAdjoint (singleA r k (scalarMat r k h (diagUnit j))) := by
      refine singleA_isSelfAdjoint r ?_
      rw [IsSelfAdjoint]; ext V a b
      have : star ((h V : ℂ) • diagUnit j) = (h V : ℂ) • diagUnit j := by
        rw [star_smul, (diagUnit_isSelfAdjoint j).star_eq]; simp
      exact congrArg (fun X : CStarMatrix _ _ ℂ => X a b) this
    rw [← hconj_map, isQuasitrace_unitary_conj hτ (embedUnitary_mul_star r k hP_unit) hsa_j]
  have hsum_units : singleA r k (scalarMat r k h 1) =
      ∑ i : Fin n, singleA r k (scalarMat r k h (diagUnit i)) := by
    have h1 : scalarMat r k h 1 = ∑ i : Fin n, scalarMat r k h (diagUnit i) := by
      ext V a b
      rw [contMap_sum_apply, csMat_sum_apply]
      change ((h V : ℂ) • (1 : CStarMatrix _ _ ℂ)) a b =
        ∑ i : Fin n, ((h V : ℂ) • diagUnit i) a b
      rw [← csMat_sum_apply, ← Finset.smul_sum, sum_diagUnit]
    rw [h1]; clear h1
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [singleA_zero]
    | @insert i s hi ih => rw [Finset.sum_insert hi, singleA_add, ih, Finset.sum_insert hi]
  have hdiag_val : ∀ i : Fin n,
      τ (singleA r k (scalarMat r k h (diagUnit i))) =
      τ (singleA r k (scalarMat r k h 1)) / (n : ℂ) := by
    intro i
    have hsum_τ : τ (singleA r k (scalarMat r k h 1)) =
        (n : ℂ) * τ (singleA r k (scalarMat r k h (diagUnit i))) := by
      rw [hsum_units, isQuasitrace_sum_of_commute hτ]
      · trans ∑ _j : Fin n, τ (singleA r k (scalarMat r k h (diagUnit i)))
        · exact Finset.sum_congr rfl fun j _ => hdiag_eq j i
        · simp [n]
      · intro j _; refine singleA_isSelfAdjoint r ?_
        rw [IsSelfAdjoint]; ext V a b
        have : star ((h V : ℂ) • diagUnit j) = (h V : ℂ) • diagUnit j := by
          rw [star_smul, (diagUnit_isSelfAdjoint j).star_eq]; simp
        exact congrArg (fun X : CStarMatrix _ _ ℂ => X a b) this
      · intro j₁ _ j₂ _
        rw [← singleA_mul, ← singleA_mul]; congr 1; ext V a b
        change (((h V : ℂ) • diagUnit j₁) * ((h V : ℂ) • diagUnit j₂)) a b =
          (((h V : ℂ) • diagUnit j₂) * ((h V : ℂ) • diagUnit j₁)) a b
        rw [smul_mul_smul_comm, smul_mul_smul_comm, diagUnit_mul_comm]
    rw [hsum_τ, mul_div_cancel_left₀ _ hn_ne]
  let Mmat : Matrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix.symm M
  have hM_herm : Mmat.IsHermitian := by
    rw [Matrix.IsHermitian]; ext a b
    have := congrArg (fun X : CStarMatrix (Fin n) (Fin n) ℂ => X a b) hM.star_eq
    exact this
  let Umat : Matrix (Fin n) (Fin n) ℂ := (hM_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let Dmat : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM_herm.eigenvalues)
  have hspec : Mmat = Umat * Dmat * star Umat := by
    simpa [Umat, Dmat, Unitary.conjStarAlgAut_apply] using hM_herm.spectral_theorem
  have hU_unit1 : star Umat * Umat = 1 := Matrix.mem_unitaryGroup_iff'.mp hM_herm.eigenvectorUnitary.2
  let U : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix (star Umat)
  let D : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix Dmat
  have hU_cs : U * star U = 1 := by
    ext a b
    have h1 : (U * star U) a b = (star Umat * Umat) a b := by
      change (star Umat * star (star Umat)) a b = _; rw [star_star]
    rw [h1, hU_unit1]; rfl
  have hM_eq : star U * D * U = M := by
    ext a b
    have h1 : (star U * D * U) a b = (Umat * Dmat * star Umat) a b := by
      change (star (star Umat) * Dmat * star Umat) a b = _; rw [star_star]
    rw [h1, ← hspec]; rfl
  have hconj_M : star (embedUnitary r k U) * singleA r k (scalarMat r k h D) * embedUnitary r k U =
      singleA r k (scalarMat r k h M) := by
    rw [embedUnitary_conj_singleA]; congr 1; ext V a b
    change (star U * ((h V : ℂ) • D) * U) a b = ((h V : ℂ) • M) a b
    rw [mul_smul_comm, smul_mul_assoc, hM_eq]
  have hD_sa : IsSelfAdjoint D := by
    rw [IsSelfAdjoint]; ext a b; change star (Dmat b a) = Dmat a b
    by_cases hab : a = b
    · subst hab; simp [Dmat]
    · simp [Dmat, hab, Ne.symm hab]
  have hsa_D : IsSelfAdjoint (singleA r k (scalarMat r k h D)) := by
    refine singleA_isSelfAdjoint r ?_
    rw [IsSelfAdjoint]; ext V a b
    have : star ((h V : ℂ) • D) = (h V : ℂ) • D := by rw [star_smul, hD_sa.star_eq]; simp
    exact congrArg (fun X : CStarMatrix _ _ ℂ => X a b) this
  have hτM_eq_D : τ (singleA r k (scalarMat r k h M)) = τ (singleA r k (scalarMat r k h D)) := by
    rw [← hconj_M, isQuasitrace_unitary_conj hτ (embedUnitary_mul_star r k hU_cs) hsa_D]
  have hD_sum : singleA r k (scalarMat r k h D) =
      ∑ i : Fin n, ((hM_herm.eigenvalues i : ℂ) • singleA r k (scalarMat r k h (diagUnit i))) := by
    have h1 : scalarMat r k h D =
        ∑ i : Fin n, (hM_herm.eigenvalues i : ℂ) • scalarMat r k h (diagUnit i) := by
      ext V a b
      rw [contMap_sum_apply, csMat_sum_apply]
      change ((h V : ℂ) • D) a b = ∑ i : Fin n, ((hM_herm.eigenvalues i : ℂ) • ((h V : ℂ) • diagUnit i)) a b
      have hD' : D = ∑ i : Fin n, (hM_herm.eigenvalues i : ℂ) • diagUnit i := by
        simpa [D, Dmat] using ofMatrix_diagonal_eq_sum (Complex.ofReal ∘ hM_herm.eigenvalues)
      rw [← csMat_sum_apply, hD', Finset.smul_sum]
      exact congrArg (fun X : CStarMatrix _ _ ℂ => X a b) (Finset.sum_congr rfl fun i _ => smul_comm _ _ _)
    rw [h1]; clear h1
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [singleA_zero]
    | @insert i s hi ih => rw [Finset.sum_insert hi, singleA_add, singleA_smul, ih, Finset.sum_insert hi]
  have htr_eq : Matrix.trace Mmat = ∑ i : Fin n, (hM_herm.eigenvalues i : ℂ) := by
    calc Matrix.trace Mmat = Matrix.trace ((Umat * Dmat) * star Umat) := by rw [hspec]
      _ = Matrix.trace (star Umat * (Umat * Dmat)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((star Umat * Umat) * Dmat) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace Dmat := by rw [hU_unit1, Matrix.one_mul]
      _ = ∑ i : Fin n, (hM_herm.eigenvalues i : ℂ) := by simp [Dmat, Matrix.trace, Matrix.diag]
  rw [hτM_eq_D, hD_sum, isQuasitrace_sum_of_commute hτ]
  · have hterm : ∀ i : Fin n,
        τ ((hM_herm.eigenvalues i : ℂ) • singleA r k (scalarMat r k h (diagUnit i))) =
        (hM_herm.eigenvalues i : ℂ) * (τ (singleA r k (scalarMat r k h 1)) / (n : ℂ)) := fun i => by
      have hsa_i : IsSelfAdjoint (singleA r k (scalarMat r k h (diagUnit i))) := by
        refine singleA_isSelfAdjoint r ?_
        rw [IsSelfAdjoint]; ext V a b
        have : star ((h V : ℂ) • diagUnit i) = (h V : ℂ) • diagUnit i := by
          rw [star_smul, (diagUnit_isSelfAdjoint i).star_eq]; simp
        exact congrArg (fun X : CStarMatrix _ _ ℂ => X a b) this
      rw [isQuasitrace_smul_sa hτ _ hsa_i, hdiag_val i]
    simp_rw [hterm, ← Finset.sum_mul, ← htr_eq]; ring
  · intro i _
    rw [IsSelfAdjoint, star_smul]
    have hsa_i : IsSelfAdjoint (singleA r k (scalarMat r k h (diagUnit i))) := by
      refine singleA_isSelfAdjoint r ?_
      rw [IsSelfAdjoint]; ext V a b
      have : star ((h V : ℂ) • diagUnit i) = (h V : ℂ) • diagUnit i := by
        rw [star_smul, (diagUnit_isSelfAdjoint i).star_eq]; simp
      exact congrArg (fun X : CStarMatrix _ _ ℂ => X a b) this
    rw [hsa_i.star_eq]; simp
  · intro i _ j _
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (hM_herm.eigenvalues i : ℂ),
      ← singleA_mul, ← singleA_mul]
    congr 2; ext V a b
    change (((h V : ℂ) • diagUnit i) * ((h V : ℂ) • diagUnit j)) a b =
      (((h V : ℂ) • diagUnit j) * ((h V : ℂ) • diagUnit i)) a b
    rw [smul_mul_smul_comm, smul_mul_smul_comm, diagUnit_mul_comm]

/-- Finite continuous partition of unity on a compact metric space subordinate to a `δ`-ball cover. -/
lemma exists_metric_partition_of_unity {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (pts : Fin m → X) (h : Fin m → C(X, ℝ)),
      (∀ j x, 0 ≤ h j x) ∧
      (∀ x, ∑ j : Fin m, h j x = 1) ∧
      (∀ j x, h j x ≠ 0 → dist x (pts j) < δ) := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (δ / 2) := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hδ)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X => Metric.ball x (δ / 2))
    (fun _ => Metric.isOpen_ball) hcov
  let m := s.card
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let pts : Fin m → X := fun j => (e j).1
  let φ : Fin m → C(X, ℝ) := fun j =>
    ⟨fun x => max 0 (δ - dist x (pts j)),
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
  have hS_pos : ∀ x : X, 0 < ∑ j : Fin m, φ j x := fun x => by
    have hx : x ∈ ⋃ p ∈ s, Metric.ball p (δ / 2) := hs (Set.mem_univ x)
    rw [Set.mem_iUnion₂] at hx; obtain ⟨p, hp, hdist⟩ := hx
    let j0 : Fin m := e.symm ⟨p, hp⟩
    have hj0_pts : pts j0 = p := by simp [pts, j0]
    have hj0_pos : 0 < φ j0 x := by
      dsimp [φ]; rw [hj0_pts]
      exact lt_max_of_lt_right (by linarith [Metric.mem_ball.mp hdist])
    exact Finset.sum_pos' (fun j _ => le_max_left _ _) ⟨j0, Finset.mem_univ j0, hj0_pos⟩
  have hS_cont : Continuous (fun x : X => ∑ j : Fin m, φ j x) :=
    continuous_finsetSum _ fun j _ => (φ j).continuous
  let h : Fin m → C(X, ℝ) := fun j =>
    ⟨fun x => φ j x / ∑ i : Fin m, φ i x,
      (φ j).continuous.div hS_cont fun x => (hS_pos x).ne'⟩
  refine ⟨m, pts, h, fun j x => div_nonneg (le_max_left _ _) (hS_pos x).le, ?_, ?_⟩
  · intro x; change ∑ j : Fin m, φ j x / ∑ i : Fin m, φ i x = 1
    rw [← Finset.sum_div, div_self (hS_pos x).ne']
  · intro j x hne
    have hφ_ne : φ j x ≠ 0 := fun h0 => hne (by simp [h, h0])
    have hpos : 0 < δ - dist x (pts j) := by
      by_contra hle; push Not at hle; exact hφ_ne (max_eq_left hle)
    linarith

/-- Helper: `traceConst r k a` is self-adjoint when `a` is self-adjoint. -/
lemma traceConst_isSelfAdjoint {k : ℕ+} {a : B r k} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (traceConst r k a) := by
  rw [IsSelfAdjoint]; ext V i j
  have haV : (CStarMatrix.ofMatrix.symm (a V)).IsHermitian := by
    rw [Matrix.IsHermitian]; ext p q
    exact congrArg (fun f : B r k => f V p q) ha.star_eq
  have him : (Matrix.trace (CStarMatrix.ofMatrix.symm (a V))).im = 0 := by
    simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
    exact Finset.sum_eq_zero fun p _ => Complex.conj_eq_iff_im.mp (congrArg (fun M => M p p) haV.eq)
  change star ((Matrix.trace (CStarMatrix.ofMatrix.symm (a V))) * (if j = i then (1 : ℂ) else 0)) =
    (Matrix.trace (CStarMatrix.ofMatrix.symm (a V))) * (if i = j then (1 : ℂ) else 0)
  rw [star_mul, Complex.star_def, Complex.conj_eq_iff_im.mpr him]
  by_cases hij : i = j <;> simp [hij, eq_comm]

lemma csMat_scale_sub_le {n : ℕ} {A B : CStarMatrix (Fin n) (Fin n) ℂ}
    (hA : star A = A) (hB : star B = B) {t ε : ℝ} (ht : 0 ≤ t) (hnorm : ‖A - B‖ ≤ ε) :
    (t : ℂ) • A ≤ (t : ℂ) • B + (ε : ℂ) • ((t : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) := by
  have hsa : IsSelfAdjoint (A - B) := by rw [IsSelfAdjoint, star_sub, hA, hB]
  have h1 : A - B ≤ (ε : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) ℂ) :=
    le_trans (isSelfAdjoint_le_norm_smul_one hsa) (smul_one_le_smul_one hnorm)
  have h2 := smul_le_smul_of_nonneg ht h1
  rw [smul_sub, smul_comm (t : ℂ) (ε : ℂ)] at h2
  have h3 : (t : ℂ) • B + ((t : ℂ) • A - (t : ℂ) • B) ≤
      (t : ℂ) • B + (ε : ℂ) • ((t : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) := by gcongr
  simpa [add_sub_cancel] using h3

/-- On every homogeneous block `B_k`, any 1-quasitrace factors through `traceConst` on self-adjoint elements. -/
lemma isQuasitrace_singleA_traceConst_sa {τ : AlgebraA r → ℂ} (hτ : IsQuasitrace τ) (k : ℕ+)
    {a : B r k} (ha : IsSelfAdjoint a) :
    τ (singleA r k a) = (1 / (blockDim r k : ℂ)) * τ (singleA r k (traceConst r k a)) := by
  let n := blockDim r k
  have hn_pos : 0 < n := blockDim_pos r k
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have htr_sa : IsSelfAdjoint (traceConst r k a) := traceConst_isSelfAdjoint r ha
  have htr_im_zero : (τ (singleA r k (traceConst r k a))).im = 0 :=
    isQuasitrace_real_of_isSelfAdjoint hτ (singleA_isSelfAdjoint r htr_sa)
  have h1n_re : ((1 / (n : ℂ)) * τ (singleA r k (traceConst r k a))).re =
      (1 / (n : ℝ)) * (τ (singleA r k (traceConst r k a))).re := by
    have hdiv : (1 / (n : ℂ)) = ((1 / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply Complex.ext
  · rw [h1n_re]
    by_cases hne : Nonempty (Gr (k : ℕ) n)
    · have he_nn : 0 ≤ (τ (unitSummand r k)).re :=
        isQuasitrace_re_nonneg_of_nonneg hτ (unitSummand_isStarProjection r k).nonneg
      suffices hε_bound : ∀ ε : ℝ, 0 < ε →
          |(τ (singleA r k a)).re - (1 / (n : ℝ)) * (τ (singleA r k (traceConst r k a))).re| ≤
            2 * ε * (τ (unitSummand r k)).re by
        by_contra hneq
        set d := |(τ (singleA r k a)).re - (1 / (n : ℝ)) * (τ (singleA r k (traceConst r k a))).re|
        have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hneq)
        have hden : 0 < (τ (unitSummand r k)).re + 1 := by linarith
        have h1 := hε_bound (d / (4 * ((τ (unitSummand r k)).re + 1))) (by positivity)
        have h2 : 2 * (d / (4 * ((τ (unitSummand r k)).re + 1))) * (τ (unitSummand r k)).re < d := by
          have hfrac : (τ (unitSummand r k)).re / ((τ (unitSummand r k)).re + 1) < 1 :=
            (div_lt_one hden).mpr (by linarith)
          have heq : 2 * (d / (4 * ((τ (unitSummand r k)).re + 1))) * (τ (unitSummand r k)).re =
              (d / 2) * ((τ (unitSummand r k)).re / ((τ (unitSummand r k)).re + 1)) := by
            field_simp [hden.ne']; ring
          rw [heq]; nlinarith
        linarith
      intro ε hε
      have hunif := isCompact_univ.uniformContinuousOn_of_continuous a.continuous.continuousOn
      rw [Metric.uniformContinuousOn_iff] at hunif
      obtain ⟨δ, hδ, hδ_spec⟩ := hunif ε hε
      obtain ⟨m, pts, h, hh_nn, hh_sum, hh_supp⟩ := exists_metric_partition_of_unity (X := Gr (k : ℕ) n) hδ
      let ha_j : Fin m → B r k := fun j =>
        ⟨fun V => (h j V : ℂ) • a V, (Complex.continuous_ofReal.comp (h j).continuous).smul a.continuous⟩
      let hc_j : Fin m → B r k := fun j => scalarMat r k (h j) (a (pts j))
      let h1_j : Fin m → B r k := fun j => scalarMat r k (h j) 1
      let htr_j : Fin m → B r k := fun j =>
        ⟨fun V => (h j V : ℂ) • (traceConst r k a V),
          (Complex.continuous_ofReal.comp (h j).continuous).smul (traceConst r k a).continuous⟩
      have haV_star : ∀ V, star (a V) = a V := fun V => by
        ext p q; exact congrArg (fun f : B r k => f V p q) ha.star_eq
      have hha_sa : ∀ j, IsSelfAdjoint (singleA r k (ha_j j)) := fun j =>
        singleA_isSelfAdjoint r (by
          rw [IsSelfAdjoint]; ext V p q
          have : star ((h j V : ℂ) • a V) = (h j V : ℂ) • a V := by rw [star_smul, haV_star V]; simp
          exact congrArg (fun X : CStarMatrix _ _ ℂ => X p q) this)
      have hhc_sa : ∀ j, IsSelfAdjoint (singleA r k (hc_j j)) := fun j =>
        singleA_isSelfAdjoint r (by
          rw [IsSelfAdjoint]; ext V p q
          have : star ((h j V : ℂ) • a (pts j)) = (h j V : ℂ) • a (pts j) := by
            rw [star_smul, haV_star (pts j)]; simp
          exact congrArg (fun X : CStarMatrix _ _ ℂ => X p q) this)
      have hh1_sa : ∀ j, IsSelfAdjoint (singleA r k (h1_j j)) := fun j =>
        singleA_isSelfAdjoint r (by
          rw [IsSelfAdjoint]; ext V p q
          have : star ((h j V : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) =
              (h j V : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) ℂ) := by
            rw [star_smul, star_one]; simp
          exact congrArg (fun X : CStarMatrix (Fin n) (Fin n) ℂ => X p q) this)
      have hbound_j : ∀ j : Fin m,
          |(τ (singleA r k (ha_j j))).re - (τ (singleA r k (hc_j j))).re| ≤
            ε * (τ (singleA r k (h1_j j))).re := fun j => by
        have hle_pos : singleA r k (ha_j j) ≤ singleA r k (hc_j j) + (ε : ℂ) • singleA r k (h1_j j) := by
          rw [← singleA_smul, ← singleA_add]
          refine singleA_le_of_pointwise r fun V => ?_
          change (h j V : ℂ) • a V ≤ (h j V : ℂ) • a (pts j) + (ε : ℂ) • ((h j V : ℂ) • 1)
          by_cases h0 : h j V = 0
          · simp [h0]
          · exact csMat_scale_sub_le (haV_star V) (haV_star (pts j)) (hh_nn j V)
              (by rw [← dist_eq_norm]; exact (hδ_spec V (Set.mem_univ _) (pts j) (Set.mem_univ _) (hh_supp j V h0)).le)
        have hle_neg : singleA r k (hc_j j) ≤ singleA r k (ha_j j) + (ε : ℂ) • singleA r k (h1_j j) := by
          rw [← singleA_smul, ← singleA_add]
          refine singleA_le_of_pointwise r fun V => ?_
          change (h j V : ℂ) • a (pts j) ≤ (h j V : ℂ) • a V + (ε : ℂ) • ((h j V : ℂ) • 1)
          by_cases h0 : h j V = 0
          · simp [h0]
          · exact csMat_scale_sub_le (haV_star (pts j)) (haV_star V) (hh_nn j V)
              (by rw [norm_sub_rev, ← dist_eq_norm]; exact (hδ_spec V (Set.mem_univ _) (pts j) (Set.mem_univ _) (hh_supp j V h0)).le)
        have hcomm_c1 : singleA r k (hc_j j) * ((ε : ℂ) • singleA r k (h1_j j)) =
            ((ε : ℂ) • singleA r k (h1_j j)) * singleA r k (hc_j j) := by
          rw [mul_smul_comm, smul_mul_assoc, ← singleA_mul, ← singleA_mul]
          congr 2; ext V p q; simp [hc_j, h1_j, scalarMat]
        have hcomm_a1 : singleA r k (ha_j j) * ((ε : ℂ) • singleA r k (h1_j j)) =
            ((ε : ℂ) • singleA r k (h1_j j)) * singleA r k (ha_j j) := by
          rw [mul_smul_comm, smul_mul_assoc, ← singleA_mul, ← singleA_mul]
          congr 2; ext V p q; simp [ha_j, h1_j, scalarMat]
        have hε1_sa : IsSelfAdjoint ((ε : ℂ) • singleA r k (h1_j j)) := by
          rw [IsSelfAdjoint, star_smul, (hh1_sa j).star_eq]; simp
        refine abs_le.mpr ⟨?_, ?_⟩
        · have hm := isQuasitrace_mono_sa hτ (hhc_sa j) ((hha_sa j).add hε1_sa) hle_neg
          rw [isQuasitrace_add_of_commute hτ (hha_sa j) hε1_sa hcomm_a1,
            isQuasitrace_smul_sa hτ (ε : ℂ) (hh1_sa j), Complex.add_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hm; linarith
        · have hm := isQuasitrace_mono_sa hτ (hha_sa j) ((hhc_sa j).add hε1_sa) hle_pos
          rw [isQuasitrace_add_of_commute hτ (hhc_sa j) hε1_sa hcomm_c1,
            isQuasitrace_smul_sa hτ (ε : ℂ) (hh1_sa j), Complex.add_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hm; linarith
      have htr_bound_j : ∀ j : Fin m,
          |((1 / (n : ℝ)) * (τ (singleA r k (htr_j j))).re) - (τ (singleA r k (hc_j j))).re| ≤
            ε * (τ (singleA r k (h1_j j))).re := fun j => by
        have hcj_eq := isQuasitrace_singleA_scalarMat r hτ k (h j) (haV_star (pts j))
        have htr_re_bound : ∀ V, h j V ≠ 0 →
            |(Matrix.trace (CStarMatrix.ofMatrix.symm (a V)) -
              Matrix.trace (CStarMatrix.ofMatrix.symm (a (pts j)))).re| ≤ (n : ℝ) * ε := fun V h0 => by
          have hnorm : ‖a V - a (pts j)‖ ≤ ε := by
            rw [← dist_eq_norm]; exact (hδ_spec V (Set.mem_univ _) (pts j) (Set.mem_univ _) (hh_supp j V h0)).le
          have hsub : Matrix.trace (CStarMatrix.ofMatrix.symm (a V)) -
              Matrix.trace (CStarMatrix.ofMatrix.symm (a (pts j))) =
              ∑ i : Fin n, (a V - a (pts j)) i i := by
            simp only [Matrix.trace, Matrix.diag, ← Finset.sum_sub_distrib]; rfl
          rw [hsub, Complex.re_sum]
          calc |∑ i : Fin n, ((a V - a (pts j)) i i).re|
              ≤ ∑ i : Fin n, |((a V - a (pts j)) i i).re| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum fun i _ =>
                (Complex.abs_re_le_norm _).trans (CStarMatrix.norm_entry_le_norm.trans hnorm)
            _ = (n : ℝ) * ε := by simp [n]
        let c_j : ℝ := (Matrix.trace (CStarMatrix.ofMatrix.symm (a (pts j)))).re / (n : ℝ)
        have htr_im : ∀ V, (Matrix.trace (CStarMatrix.ofMatrix.symm (a V))).im = 0 := fun V => by
          have := congrArg (fun f : B r k => f V ⟨0, hn_pos⟩ ⟨0, hn_pos⟩) htr_sa.star_eq
          change star (Matrix.trace (CStarMatrix.ofMatrix.symm (a V)) * 1) =
            Matrix.trace (CStarMatrix.ofMatrix.symm (a V)) * 1 at this
          rw [mul_one, Complex.star_def] at this; exact Complex.conj_eq_iff_im.mp this
        have hcj_re : (τ (singleA r k (hc_j j))).re = c_j * (τ (singleA r k (h1_j j))).re := by
          rw [hcj_eq]
          have hdiv : Matrix.trace (CStarMatrix.ofMatrix.symm (a (pts j))) / (n : ℂ) = (c_j : ℂ) := by
            apply Complex.ext
            · simp [c_j, div_eq_mul_inv]
            · simp [htr_im (pts j), div_eq_mul_inv]
          rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hle1 : ((1 / (n : ℝ)) : ℂ) • singleA r k (htr_j j) ≤
            (c_j : ℂ) • singleA r k (h1_j j) + (ε : ℂ) • singleA r k (h1_j j) := by
          rw [← singleA_smul, ← singleA_smul, ← singleA_smul, ← singleA_add]
          refine singleA_le_of_pointwise r fun V => ?_
          by_cases h0 : h j V = 0
          · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, htr_j, h1_j, scalarMat, ContinuousMap.coe_mk, h0, Complex.ofReal_zero, zero_smul, smul_zero, add_zero, le_rfl]
          · have htr_V_eq : Matrix.trace (CStarMatrix.ofMatrix.symm (a V)) =
                ((Matrix.trace (CStarMatrix.ofMatrix.symm (a V))).re : ℂ) := Complex.ext rfl (htr_im V)
            have htr_le : (Matrix.trace (CStarMatrix.ofMatrix.symm (a V))).re / (n : ℝ) ≤ c_j + ε := by
              have hb := (abs_le.mp (htr_re_bound V h0)).2; rw [Complex.sub_re] at hb
              dsimp [c_j]; rw [div_add' _ _ _ hn_ne, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn_pos)]; linarith
            have hle_one := smul_one_le_smul_one (A := CStarMatrix (Fin n) (Fin n) ℂ)
              (mul_le_mul_of_nonneg_left htr_le (hh_nn j V))
            convert hle_one using 1
            · change ((1 / (n : ℝ)) : ℂ) • ((h j V : ℂ) • (Matrix.trace (CStarMatrix.ofMatrix.symm (a V)) • (1 : CStarMatrix _ _ ℂ))) = _
              rw [htr_V_eq, smul_smul, smul_smul]; congr 1; simp only [Complex.ofReal_re]; push_cast; ring
            · change (c_j : ℂ) • ((h j V : ℂ) • (1 : CStarMatrix _ _ ℂ)) + (ε : ℂ) • ((h j V : ℂ) • 1) = _
              rw [smul_smul, smul_smul, ← add_smul]; congr 1; push_cast; ring
        have hle2 : (c_j : ℂ) • singleA r k (h1_j j) ≤
            ((1 / (n : ℝ)) : ℂ) • singleA r k (htr_j j) + (ε : ℂ) • singleA r k (h1_j j) := by
          rw [← singleA_smul, ← singleA_smul, ← singleA_smul, ← singleA_add]
          refine singleA_le_of_pointwise r fun V => ?_
          by_cases h0 : h j V = 0
          · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, htr_j, h1_j, scalarMat, ContinuousMap.coe_mk, h0, Complex.ofReal_zero, zero_smul, smul_zero, add_zero, le_rfl]
          · have htr_V_eq : Matrix.trace (CStarMatrix.ofMatrix.symm (a V)) =
                ((Matrix.trace (CStarMatrix.ofMatrix.symm (a V))).re : ℂ) := Complex.ext rfl (htr_im V)
            have htr_le : c_j ≤ (Matrix.trace (CStarMatrix.ofMatrix.symm (a V))).re / (n : ℝ) + ε := by
              have hb := (abs_le.mp (htr_re_bound V h0)).1; rw [Complex.sub_re] at hb
              dsimp [c_j]; rw [div_add' _ _ _ hn_ne, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn_pos)]; linarith
            have hle_one := smul_one_le_smul_one (A := CStarMatrix (Fin n) (Fin n) ℂ)
              (mul_le_mul_of_nonneg_left htr_le (hh_nn j V))
            convert hle_one using 1
            · change (c_j : ℂ) • ((h j V : ℂ) • (1 : CStarMatrix _ _ ℂ)) = _
              rw [smul_smul]; congr 1; push_cast; ring
            · change ((1 / (n : ℝ)) : ℂ) • ((h j V : ℂ) • (Matrix.trace (CStarMatrix.ofMatrix.symm (a V)) • (1 : CStarMatrix _ _ ℂ))) +
                (ε : ℂ) • ((h j V : ℂ) • 1) = _
              rw [htr_V_eq, smul_smul, smul_smul, smul_smul, ← add_smul]; congr 1; simp only [Complex.ofReal_re]; push_cast; ring
        have hhtr_sa : IsSelfAdjoint (singleA r k (htr_j j)) := by
          refine singleA_isSelfAdjoint r ?_; rw [IsSelfAdjoint]; ext V p q
          have hV : star (traceConst r k a V) = traceConst r k a V := by
            ext p' q'; exact congrArg (fun f : B r k => f V p' q') htr_sa.star_eq
          have : star ((h j V : ℂ) • traceConst r k a V) = (h j V : ℂ) • traceConst r k a V := by
            rw [star_smul, hV]; simp
          exact congrArg (fun X : CStarMatrix _ _ ℂ => X p q) this
        have h1n_sa : IsSelfAdjoint (((1 / (n : ℝ)) : ℂ) • singleA r k (htr_j j)) := by
          rw [IsSelfAdjoint, star_smul, hhtr_sa.star_eq]; simp
        have hcj_sa' : IsSelfAdjoint ((c_j : ℂ) • singleA r k (h1_j j)) := by
          rw [IsSelfAdjoint, star_smul, (hh1_sa j).star_eq]; simp
        have hε_sa' : IsSelfAdjoint ((ε : ℂ) • singleA r k (h1_j j)) := by
          rw [IsSelfAdjoint, star_smul, (hh1_sa j).star_eq]; simp
        have hcomm_tr1 : (((1 / (n : ℝ)) : ℂ) • singleA r k (htr_j j)) * ((ε : ℂ) • singleA r k (h1_j j)) =
            ((ε : ℂ) • singleA r k (h1_j j)) * (((1 / (n : ℝ)) : ℂ) • singleA r k (htr_j j)) := by
          rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((1 / (n : ℝ)) : ℂ),
            ← singleA_mul, ← singleA_mul]
          congr 2; ext V p q; simp [htr_j, h1_j, scalarMat]
        have hcomm_c1' : ((c_j : ℂ) • singleA r k (h1_j j)) * ((ε : ℂ) • singleA r k (h1_j j)) =
            ((ε : ℂ) • singleA r k (h1_j j)) * ((c_j : ℂ) • singleA r k (h1_j j)) := by
          rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (c_j : ℂ)]
        rw [hcj_re]; refine abs_le.mpr ⟨?_, ?_⟩
        · have hm := isQuasitrace_mono_sa hτ hcj_sa' (h1n_sa.add hε_sa') hle2
          rw [isQuasitrace_add_of_commute hτ h1n_sa hε_sa' hcomm_tr1,
            isQuasitrace_smul_sa hτ _ hhtr_sa, isQuasitrace_smul_sa hτ _ (hh1_sa j),
            isQuasitrace_smul_sa hτ _ (hh1_sa j)] at hm
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, one_div, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal,
            neg_zero, zero_div] at hm
          have hdiv_s : (n : ℝ) / ((n : ℝ) * (n : ℝ)) = (n : ℝ)⁻¹ := by field_simp [hn_ne]
          rw [hdiv_s] at hm; rw [one_div]; linarith
        · have hm := isQuasitrace_mono_sa hτ h1n_sa (hcj_sa'.add hε_sa') hle1
          rw [isQuasitrace_add_of_commute hτ hcj_sa' hε_sa' hcomm_c1',
            isQuasitrace_smul_sa hτ _ hhtr_sa, isQuasitrace_smul_sa hτ _ (hh1_sa j),
            isQuasitrace_smul_sa hτ _ (hh1_sa j)] at hm
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, one_div, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal,
            neg_zero, zero_div] at hm
          have hdiv_s : (n : ℝ) / ((n : ℝ) * (n : ℝ)) = (n : ℝ)⁻¹ := by field_simp [hn_ne]
          rw [hdiv_s] at hm; rw [one_div]; linarith
      have hsum_part : ∀ (f : B r k) (hf : IsSelfAdjoint f),
          τ (singleA r k f) = ∑ j : Fin m, τ (singleA r k
            ⟨fun V => (h j V : ℂ) • f V,
              (Complex.continuous_ofReal.comp (h j).continuous).smul f.continuous⟩) := fun f hf => by
        let fj : Fin m → B r k := fun j =>
          ⟨fun V => (h j V : ℂ) • f V,
            (Complex.continuous_ofReal.comp (h j).continuous).smul f.continuous⟩
        have hf_eq : singleA r k f = ∑ j : Fin m, singleA r k (fj j) := by
          have h1 : f = ∑ j : Fin m, fj j := by
            ext V p q
            rw [contMap_sum_apply, csMat_sum_apply]
            have : (∑ j : Fin m, (h j V : ℂ) • f V) = (∑ j : Fin m, (h j V : ℂ)) • f V :=
              Finset.sum_smul.symm
            have hsum1 : (∑ j : Fin m, (h j V : ℂ)) = 1 := by
              rw [← Complex.ofReal_sum, hh_sum V, Complex.ofReal_one]
            rw [hsum1, one_smul] at this
            rw [← csMat_sum_apply]
            exact congrArg (fun X : CStarMatrix _ _ ℂ => X p q) this.symm
          rw [h1]; clear h1
          induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
          | empty => simp [singleA_zero]
          | @insert j s hj ih => rw [Finset.sum_insert hj, singleA_add, ih, Finset.sum_insert hj]
        rw [hf_eq]
        refine isQuasitrace_sum_of_commute hτ _ _ (fun j _ => ?_) (fun j₁ _ j₂ _ => ?_)
        · refine singleA_isSelfAdjoint r ?_; rw [IsSelfAdjoint]; ext V p q
          have hfV : star (f V) = f V := by ext p' q'; exact congrArg (fun g : B r k => g V p' q') hf.star_eq
          have : star ((h j V : ℂ) • f V) = (h j V : ℂ) • f V := by rw [star_smul, hfV]; simp
          exact congrArg (fun X : CStarMatrix _ _ ℂ => X p q) this
        · rw [← singleA_mul, ← singleA_mul]; congr 1; ext V p q
          change (((h j₁ V : ℂ) • f V) * ((h j₂ V : ℂ) • f V)) p q =
            (((h j₂ V : ℂ) • f V) * ((h j₁ V : ℂ) • f V)) p q
          rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (h j₁ V : ℂ)]
      have h1_sa : IsSelfAdjoint (1 : B r k) := by rw [IsSelfAdjoint]; ext V p q; simp
      rw [hsum_part a ha, hsum_part (traceConst r k a) htr_sa,
        show τ (unitSummand r k) = ∑ j : Fin m, τ (singleA r k (h1_j j)) from hsum_part 1 h1_sa,
        Complex.re_sum, Complex.re_sum, Complex.re_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      calc |∑ j : Fin m, ((τ (singleA r k (ha_j j))).re -
              (1 / (n : ℝ)) * (τ (singleA r k (htr_j j))).re)|
          ≤ ∑ j : Fin m, |(τ (singleA r k (ha_j j))).re -
              (1 / (n : ℝ)) * (τ (singleA r k (htr_j j))).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, 2 * ε * (τ (singleA r k (h1_j j))).re := Finset.sum_le_sum fun j _ => by
              have h1 := hbound_j j; have h2 := htr_bound_j j
              have htri := abs_sub_le ((τ (singleA r k (ha_j j))).re) ((τ (singleA r k (hc_j j))).re)
                ((1 / (n : ℝ)) * (τ (singleA r k (htr_j j))).re)
              rw [abs_sub_comm ((τ (singleA r k (hc_j j))).re)] at htri; linarith
    · have ha0 : a = 0 := by ext V; exact (hne ⟨V⟩).elim
      have htr0 : traceConst r k a = 0 := by ext V; exact (hne ⟨V⟩).elim
      rw [htr0, ha0, singleA_zero, isQuasitrace_zero hτ]; simp
  · have h1 := isQuasitrace_real_of_isSelfAdjoint hτ (singleA_isSelfAdjoint r ha)
    have hdiv : (1 / (n : ℂ)) = ((1 / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, htr_im_zero, h1]; ring

lemma isQuasitrace_singleA_add_sa {τ : AlgebraA r → ℂ} (hτ : IsQuasitrace τ) (k : ℕ+)
    {a b : B r k} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    τ (singleA r k (a + b)) = τ (singleA r k a) + τ (singleA r k b) := by
  have hab : IsSelfAdjoint (a + b) := by
    rw [IsSelfAdjoint]; ext V i j
    change star (a V j i + b V j i) = a V i j + b V i j
    rw [star_add]
    exact congrArg₂ (· + ·) (congrArg (fun f : B r k => f V i j) ha.star_eq)
      (congrArg (fun f : B r k => f V i j) hb.star_eq)
  rw [isQuasitrace_singleA_traceConst_sa r hτ k hab,
    isQuasitrace_singleA_traceConst_sa r hτ k ha,
    isQuasitrace_singleA_traceConst_sa r hτ k hb, ← mul_add]
  congr 1
  have htr_add : traceConst r k (a + b) = traceConst r k a + traceConst r k b := by
    ext V i j
    change (Matrix.trace (CStarMatrix.ofMatrix.symm (a V) + CStarMatrix.ofMatrix.symm (b V))) *
        (if i = j then (1 : ℂ) else 0) =
      (Matrix.trace (CStarMatrix.ofMatrix.symm (a V))) * (if i = j then (1 : ℂ) else 0) +
      (Matrix.trace (CStarMatrix.ofMatrix.symm (b V))) * (if i = j then (1 : ℂ) else 0)
    rw [Matrix.trace_add, add_mul]
  have hcomm : singleA r k (traceConst r k a) * singleA r k (traceConst r k b) =
      singleA r k (traceConst r k b) * singleA r k (traceConst r k a) := by
    rw [← singleA_mul, ← singleA_mul]; congr 1; ext V i j
    change ((Matrix.trace (CStarMatrix.ofMatrix.symm (a V)) • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ)) *
      (Matrix.trace (CStarMatrix.ofMatrix.symm (b V)) • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ))) i j =
      ((Matrix.trace (CStarMatrix.ofMatrix.symm (b V)) • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ)) *
      (Matrix.trace (CStarMatrix.ofMatrix.symm (a V)) • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ))) i j
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (Matrix.trace _)]
  rw [htr_add, singleA_add, isQuasitrace_add_of_commute hτ
    (singleA_isSelfAdjoint r (traceConst_isSelfAdjoint r ha))
    (singleA_isSelfAdjoint r (traceConst_isSelfAdjoint r hb)) hcomm]

/-! #### B.3. Global Linearity and Traciality on `AlgebraA r` -/

/-- The finite set `{1, 2, ..., M} ⊂ ℕ+`. -/
def finPNat (M : ℕ) : Finset ℕ+ :=
  (Finset.range M).image Nat.succPNat

lemma mem_finPNat {M : ℕ} {k : ℕ+} : k ∈ finPNat M ↔ (k : ℕ) ≤ M := by
  rw [finPNat, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact Finset.mem_range.mp hi
  · intro hk
    refine ⟨(k : ℕ) - 1, Finset.mem_range.mpr (by have := k.pos; omega), ?_⟩
    apply PNat.eq; simp; have := k.pos; omega

/-- Finite-block truncation `x_M = c • (1 - ∑_{k ≤ M} e_k) + ∑_{k ≤ M} singleA r k (c • 1 + f k)`. -/
noncomputable def truncA (M : ℕ) (x : AlgebraA r) : AlgebraA r :=
  x.fst • (1 - ∑ k ∈ finPNat M, unitSummand r k) +
    ∑ k ∈ finPNat M, singleA r k (x.fst • (1 : B r k) + ((x.snd.1 : lp (B r) ∞) k))

lemma truncA_eq_add_sum (M : ℕ) (x : AlgebraA r) :
    truncA r M x = x.fst • (1 : AlgebraA r) +
      ∑ k ∈ finPNat M, singleA r k ((x.snd.1 : lp (B r) ∞) k) := by
  dsimp only [truncA]
  have h1 : (∑ k ∈ finPNat M, singleA r k (x.fst • (1 : B r k) + ((x.snd.1 : lp (B r) ∞) k))) =
      x.fst • (∑ k ∈ finPNat M, unitSummand r k) +
      ∑ k ∈ finPNat M, singleA r k ((x.snd.1 : lp (B r) ∞) k) := by
    simp_rw [singleA_add, singleA_smul, Finset.sum_add_distrib, ← Finset.smul_sum, unitSummand]
  rw [h1, smul_sub]; abel

lemma algebraA_eq_fst_add_inr (x : AlgebraA r) :
    x = x.fst • (1 : AlgebraA r) + Unitization.inr x.snd := by
  induction x using Unitization.ind with
  | inl_add_inr c a =>
    simp [show Unitization.inl c = c • (1 : AlgebraA r) by rw [← Algebra.algebraMap_eq_smul_one]; rfl]

lemma unitization_inr_sum {ι : Type*} (s : Finset ι) (f : ι → IdealI r) :
    (∑ i ∈ s, (Unitization.inr (f i) : AlgebraA r)) = Unitization.inr (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Unitization.inr_add]

lemma tendsto_truncA (x : AlgebraA r) :
    Filter.Tendsto (fun M => truncA r M x) Filter.atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hc0 : Filter.Tendsto (fun k : ℕ+ => ‖((x.snd.1 : lp (B r) ∞) k)‖) Filter.atTop (𝓝 0) := x.snd.2
  rw [Metric.tendsto_atTop] at hc0
  obtain ⟨K, hK⟩ := hc0 (ε / 2) (half_pos hε)
  refine ⟨(K : ℕ), fun M hM => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hdiff : truncA r M x - x = Unitization.inr
      ((∑ k ∈ finPNat M, singleI r k ((x.snd.1 : lp (B r) ∞) k)) - x.snd) := by
    rw [truncA_eq_add_sum]
    have hx_eq := algebraA_eq_fst_add_inr r x
    have hsum : (∑ k ∈ finPNat M, singleA r k ((x.snd.1 : lp (B r) ∞) k)) =
        Unitization.inr (∑ k ∈ finPNat M, singleI r k ((x.snd.1 : lp (B r) ∞) k)) :=
      unitization_inr_sum r (finPNat M) fun k => singleI r k ((x.snd.1 : lp (B r) ∞) k)
    rw [hsum, Unitization.inr_sub]; nth_rw 3 [hx_eq]; abel
  rw [hdiff, Unitization.norm_inr]
  have hle : ‖(∑ k ∈ finPNat M, singleI r k ((x.snd.1 : lp (B r) ∞) k)) - x.snd‖ ≤ ε / 2 := by
    change ‖(((∑ k ∈ finPNat M, singleI r k ((x.snd.1 : lp (B r) ∞) k)) - x.snd).1 : lp (B r) ∞)‖ ≤ ε / 2
    refine lp.norm_le_of_forall_le (by positivity) fun j => ?_
    have hsum_j : (((∑ k ∈ finPNat M, singleI r k ((x.snd.1 : lp (B r) ∞) k)).1 : lp (B r) ∞) j) =
        if j ∈ finPNat M then ((x.snd.1 : lp (B r) ∞) j) else 0 := by
      classical
      have hfin : ∀ s : Finset ℕ+,
          (((∑ k ∈ s, singleI r k ((x.snd.1 : lp (B r) ∞) k)).1 : lp (B r) ∞) j) =
          if j ∈ s then ((x.snd.1 : lp (B r) ∞) j) else 0 := fun s => by
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha]
          change ((singleI r a ((x.snd.1 : lp (B r) ∞) a)).1 : lp (B r) ∞) j +
            (((∑ k ∈ s', singleI r k ((x.snd.1 : lp (B r) ∞) k)).1 : lp (B r) ∞) j) = _
          rw [ih]
          by_cases hja : j = a
          · subst hja; simp [singleI_apply_self, ha]
          · rw [singleI_apply_ne r hja, zero_add]
            by_cases hjs : j ∈ s' <;> simp [hja, hjs]
      exact hfin (finPNat M)
    change ‖(((∑ k ∈ finPNat M, singleI r k ((x.snd.1 : lp (B r) ∞) k)).1 : lp (B r) ∞) j) -
        ((x.snd.1 : lp (B r) ∞) j)‖ ≤ ε / 2
    rw [hsum_j]
    split_ifs with hj
    · rw [sub_self]
      exact (ContinuousMap.norm_le _ (by positivity)).mpr fun V => by simp; positivity
    · rw [zero_sub]
      have hjgt : M < (j : ℕ) := by rw [mem_finPNat] at hj; omega
      have hKj : K ≤ j := by change (K : ℕ) ≤ (j : ℕ); omega
      have hlt := hK j hKj
      rw [Real.dist_eq, sub_zero] at hlt
      have hlt' : ‖((x.snd.1 : lp (B r) ∞) j)‖ < ε / 2 := (le_abs_self _).trans_lt hlt
      exact (ContinuousMap.norm_le _ (by positivity)).mpr fun V => by
        change ‖-(((x.snd.1 : lp (B r) ∞) j) V)‖ ≤ ε / 2
        rw [norm_neg]
        exact (ContinuousMap.norm_coe_le_norm ((x.snd.1 : lp (B r) ∞) j) V).trans hlt'.le
  linarith

lemma isSelfAdjoint_fst_add_snd {k : ℕ+} {c : ℂ} (hc : star c = c) {y : B r k}
    (hy : IsSelfAdjoint y) : IsSelfAdjoint (c • (1 : B r k) + y) := by
  rw [IsSelfAdjoint]; ext V i j
  change star ((c • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ)) j i + y V j i) =
    (c • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ)) i j + y V i j
  rw [star_add]
  have h1 : star (c • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ)) =
      c • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) := by
    rw [star_smul, star_one, hc]
  have h1' : star ((c • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ)) j i) =
      (c • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ)) i j :=
    congrArg (fun X : CStarMatrix _ _ ℂ => X i j) h1
  have h2' : star (y V j i) = y V i j := congrArg (fun f : B r k => f V i j) hy.star_eq
  rw [h1', h2']

lemma isQuasitrace_truncA_sa {τ : AlgebraA r → ℂ} (hτ : IsQuasitrace τ) (M : ℕ)
    {x : AlgebraA r} (hx : IsSelfAdjoint x) :
    τ (truncA r M x) =
      x.fst * τ (1 - ∑ k ∈ finPNat M, unitSummand r k) +
      ∑ k ∈ finPNat M, τ (singleA r k (x.fst • (1 : B r k) + ((x.snd.1 : lp (B r) ∞) k))) := by
  have hfst_conj : star x.fst = x.fst := by
    have := congrArg (fun y : AlgebraA r => y.fst) hx.star_eq
    simpa [Unitization.fst_star] using this
  have hsnd_sa : ∀ k : ℕ+, IsSelfAdjoint ((x.snd.1 : lp (B r) ∞) k) := fun k =>
    congrArg (fun y : AlgebraA r => ((y.snd.1 : lp (B r) ∞) k)) hx.star_eq
  have hterm_sa : ∀ k : ℕ+, IsSelfAdjoint (singleA r k (x.fst • (1 : B r k) + ((x.snd.1 : lp (B r) ∞) k))) :=
    fun k => singleA_isSelfAdjoint r (isSelfAdjoint_fst_add_snd r hfst_conj (hsnd_sa k))
  have h1e_sa : IsSelfAdjoint (1 - ∑ k ∈ finPNat M, unitSummand r k) :=
    (IsSelfAdjoint.one _).sub (isSelfAdjoint_sum _ _ fun k _ => (unitSummand_isStarProjection r k).isSelfAdjoint)
  have hhead_sa : IsSelfAdjoint (x.fst • (1 - ∑ k ∈ finPNat M, unitSummand r k)) := by
    rw [IsSelfAdjoint, star_smul, hfst_conj, h1e_sa.star_eq]
  have hsum_sa : IsSelfAdjoint (∑ k ∈ finPNat M,
      singleA r k (x.fst • (1 : B r k) + ((x.snd.1 : lp (B r) ∞) k))) :=
    isSelfAdjoint_sum _ _ fun k _ => hterm_sa k
  have hhead_orth : ∀ k ∈ finPNat M,
      (1 - ∑ j ∈ finPNat M, unitSummand r j) *
        singleA r k (x.fst • (1 : B r k) + ((x.snd.1 : lp (B r) ∞) k)) = 0 := fun k hk => by
    rw [sub_mul, one_mul, Finset.sum_mul]
    rw [Finset.sum_eq_single k]
    · rw [unitSummand_mul_singleA, sub_self]
    · intro j _ hjk; exact singleA_mul_ne r hjk 1 _
    · intro hkn; exact absurd hk hkn
  have hhead_orth_r : ∀ k ∈ finPNat M,
      singleA r k (x.fst • (1 : B r k) + ((x.snd.1 : lp (B r) ∞) k)) *
        (1 - ∑ j ∈ finPNat M, unitSummand r j) = 0 := fun k hk => by
    rw [mul_sub, mul_one, Finset.mul_sum]
    rw [Finset.sum_eq_single k]
    · rw [singleA_mul_unitSummand, sub_self]
    · intro j _ hjk; exact singleA_mul_ne r (Ne.symm hjk) _ 1
    · intro hkn; exact absurd hk hkn
  have hcomm_main : (x.fst • (1 - ∑ k ∈ finPNat M, unitSummand r k)) *
      (∑ k ∈ finPNat M, singleA r k (x.fst • (1 : B r k) + ((x.snd.1 : lp (B r) ∞) k))) =
      (∑ k ∈ finPNat M, singleA r k (x.fst • (1 : B r k) + ((x.snd.1 : lp (B r) ∞) k))) *
      (x.fst • (1 - ∑ k ∈ finPNat M, unitSummand r k)) := by
    rw [smul_mul_assoc, mul_smul_comm, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_zero hhead_orth, Finset.sum_eq_zero hhead_orth_r]
  dsimp only [truncA]
  rw [isQuasitrace_add_of_commute hτ hhead_sa hsum_sa hcomm_main,
    isQuasitrace_smul_sa hτ x.fst h1e_sa,
    isQuasitrace_sum_of_commute hτ _ _ (fun k _ => hterm_sa k) (fun i _ j _ => by
      by_cases hij : i = j
      · subst hij; rfl
      · rw [singleA_mul_ne r hij, singleA_mul_ne r (Ne.symm hij)])]

lemma isQuasitrace_add_sa {τ : AlgebraA r → ℂ} (hτ : IsQuasitrace τ) {x y : AlgebraA r}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    τ (x + y) = τ x + τ y := by
  have hcont := isQuasitrace_continuous hτ
  have hlim_xy : Filter.Tendsto (fun M => τ (truncA r M (x + y))) Filter.atTop (𝓝 (τ (x + y))) :=
    (hcont.tendsto _).comp (tendsto_truncA r (x + y))
  have hlim_x : Filter.Tendsto (fun M => τ (truncA r M x)) Filter.atTop (𝓝 (τ x)) :=
    (hcont.tendsto _).comp (tendsto_truncA r x)
  have hlim_y : Filter.Tendsto (fun M => τ (truncA r M y)) Filter.atTop (𝓝 (τ y)) :=
    (hcont.tendsto _).comp (tendsto_truncA r y)
  have hEq : ∀ M : ℕ, τ (truncA r M (x + y)) = τ (truncA r M x) + τ (truncA r M y) := fun M => by
    rw [isQuasitrace_truncA_sa r hτ M (hx.add hy), isQuasitrace_truncA_sa r hτ M hx,
      isQuasitrace_truncA_sa r hτ M hy]
    have hfst : (x + y).fst = x.fst + y.fst := Unitization.fst_add x y
    have hfst_x : star x.fst = x.fst := by
      simpa [Unitization.fst_star] using congrArg (fun z : AlgebraA r => z.fst) hx.star_eq
    have hfst_y : star y.fst = y.fst := by
      simpa [Unitization.fst_star] using congrArg (fun z : AlgebraA r => z.fst) hy.star_eq
    have hsnd_x : ∀ k, IsSelfAdjoint ((x.snd.1 : lp (B r) ∞) k) := fun k =>
      congrArg (fun z : AlgebraA r => ((z.snd.1 : lp (B r) ∞) k)) hx.star_eq
    have hsnd_y : ∀ k, IsSelfAdjoint ((y.snd.1 : lp (B r) ∞) k) := fun k =>
      congrArg (fun z : AlgebraA r => ((z.snd.1 : lp (B r) ∞) k)) hy.star_eq
    have hsum_eq : ∑ k ∈ finPNat M, τ (singleA r k ((x + y).fst • (1 : B r k) + (((x + y).snd.1 : lp (B r) ∞) k))) =
        (∑ k ∈ finPNat M, τ (singleA r k (x.fst • (1 : B r k) + ((x.snd.1 : lp (B r) ∞) k)))) +
        (∑ k ∈ finPNat M, τ (singleA r k (y.fst • (1 : B r k) + ((y.snd.1 : lp (B r) ∞) k)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have harg : (x + y).fst • (1 : B r k) + (((x + y).snd.1 : lp (B r) ∞) k) =
          (x.fst • (1 : B r k) + ((x.snd.1 : lp (B r) ∞) k)) +
          (y.fst • (1 : B r k) + ((y.snd.1 : lp (B r) ∞) k)) := by
        change (x.fst + y.fst) • (1 : B r k) + (((x.snd.1 : lp (B r) ∞) k) + ((y.snd.1 : lp (B r) ∞) k)) = _
        rw [add_smul]; abel
      rw [harg]
      exact isQuasitrace_singleA_add_sa r hτ k
        (isSelfAdjoint_fst_add_snd r hfst_x (hsnd_x k))
        (isSelfAdjoint_fst_add_snd r hfst_y (hsnd_y k))
    rw [hsum_eq, hfst, add_mul]; ring
  simp_rw [hEq] at hlim_xy
  exact tendsto_nhds_unique hlim_xy (hlim_x.add hlim_y)

/-- **Every 1-quasitrace on `AlgebraA r` is `ℂ`-linear and tracial**. -/
theorem isQuasitrace_linear_tracial {τ : AlgebraA r → ℂ} (hτ : IsQuasitrace τ) :
    (∀ x y : AlgebraA r, τ (x + y) = τ x + τ y) ∧
    (∀ (c : ℂ) (x : AlgebraA r), τ (c • x) = c * τ x) ∧
    (∀ x y : AlgebraA r, τ (x * y) = τ (y * x)) := by
  let rePart : AlgebraA r → AlgebraA r := fun z => ((1 / 2 : ℂ)) • (z + star z)
  let imPart : AlgebraA r → AlgebraA r := fun z => (-(Complex.I / 2)) • (z - star z)
  have hre_sa : ∀ z, IsSelfAdjoint (rePart z) := fun z => by
    dsimp [rePart]; rw [IsSelfAdjoint, star_smul, star_add, star_star]; simp [add_comm]
  have him_sa : ∀ z, IsSelfAdjoint (imPart z) := fun z => by
    dsimp [imPart]; rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    simp only [star_neg, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat, neg_div, neg_neg]
    rw [neg_smul, ← smul_neg, neg_sub]
  have hsplit : ∀ z, z = rePart z + Complex.I • imPart z := fun z => by
    dsimp [rePart, imPart]; rw [smul_smul]
    have h1 : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by ring_nf; rw [Complex.I_sq]; ring
    rw [h1, ← smul_add]
    have h2 : z + star z + (z - star z) = (2 : ℂ) • z := by rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  have hadd : ∀ x y : AlgebraA r, τ (x + y) = τ x + τ y := fun x y => by
    have hxy : x + y = (rePart x + rePart y) + Complex.I • (imPart x + imPart y) := by
      nth_rw 1 [hsplit x, hsplit y]; rw [smul_add]; abel
    rw [hxy, hτ.2.2.1 _ _ ((hre_sa x).add (hre_sa y)) ((him_sa x).add (him_sa y)),
      isQuasitrace_add_sa r hτ (hre_sa x) (hre_sa y),
      isQuasitrace_add_sa r hτ (him_sa x) (him_sa y)]
    have hx := hτ.2.2.1 _ _ (hre_sa x) (him_sa x); rw [← hsplit x] at hx
    have hy := hτ.2.2.1 _ _ (hre_sa y) (him_sa y); rw [← hsplit y] at hy
    rw [hx, hy]; ring
  have hsmul : ∀ (c : ℂ) (x : AlgebraA r), τ (c • x) = c * τ x := fun c x => by
    have hcx : c • x = (c.re : ℂ) • x + Complex.I • ((c.im : ℂ) • x) := by
      rw [smul_smul, ← add_smul]
      congr 1; nth_rw 1 [← Complex.re_add_im c]; ring
    have hreal : ∀ (t : ℝ) (z : AlgebraA r), τ ((t : ℂ) • z) = (t : ℂ) * τ z := fun t z => by
      have htz : (t : ℂ) • z = (t : ℂ) • rePart z + Complex.I • ((t : ℂ) • imPart z) := by
        nth_rw 1 [hsplit z]; rw [smul_add, smul_comm (t : ℂ) Complex.I]
      have htr : IsSelfAdjoint ((t : ℂ) • rePart z) := by
        rw [IsSelfAdjoint, star_smul, (hre_sa z).star_eq]; simp
      have hti : IsSelfAdjoint ((t : ℂ) • imPart z) := by
        rw [IsSelfAdjoint, star_smul, (him_sa z).star_eq]; simp
      rw [htz, hτ.2.2.1 _ _ htr hti, isQuasitrace_smul_sa hτ _ (hre_sa z),
        isQuasitrace_smul_sa hτ _ (him_sa z)]
      have hz := hτ.2.2.1 _ _ (hre_sa z) (him_sa z); rw [← hsplit z] at hz
      rw [hz]; ring
    have hI : ∀ z : AlgebraA r, τ (Complex.I • z) = Complex.I * τ z := fun z => by
      have hIz : Complex.I • z = (-(imPart z)) + Complex.I • (rePart z) := by
        calc Complex.I • z = Complex.I • (rePart z + Complex.I • imPart z) := by rw [← hsplit z]
          _ = Complex.I • rePart z + (Complex.I * Complex.I) • imPart z := by rw [smul_add, smul_smul, smul_smul]
          _ = (-(imPart z)) + Complex.I • rePart z := by rw [Complex.I_mul_I, neg_one_smul, add_comm]
      have hneg : IsSelfAdjoint (-imPart z) := by rw [IsSelfAdjoint, star_neg, (him_sa z).star_eq]
      rw [hIz, hτ.2.2.1 _ _ hneg (hre_sa z)]
      have hneg_τ : τ (-imPart z) = -τ (imPart z) := by
        rw [← neg_one_smul ℂ, isQuasitrace_smul_sa hτ (-1) (him_sa z)]; ring
      have hz := hτ.2.2.1 _ _ (hre_sa z) (him_sa z); rw [← hsplit z] at hz
      rw [hneg_τ, hz]; ring_nf; rw [Complex.I_sq]; ring
    rw [hcx, hadd, hreal, hI, hreal]
    nth_rw 3 [← Complex.re_add_im c]; ring
  have htracial : ∀ x y : AlgebraA r, τ (x * y) = τ (y * x) := fun x y => by
    have hpol : ∀ u v : AlgebraA r, τ (star u * v + star v * u) = τ (u * star v + v * star u) := fun u v => by
      have h1 := hτ.1 (u + v)
      have hL : star (u + v) * (u + v) = star u * u + (star u * v + star v * u) + star v * v := by
        rw [star_add]; noncomm_ring
      have hR : (u + v) * star (u + v) = u * star u + (u * star v + v * star u) + v * star v := by
        rw [star_add]; noncomm_ring
      have h1L : τ (star (u + v) * (u + v)) = τ (star u * u) + τ (star u * v + star v * u) + τ (star v * v) := by
        rw [hL, hadd, hadd]
      have h1R : τ ((u + v) * star (u + v)) = τ (u * star u) + τ (u * star v + v * star u) + τ (v * star v) := by
        rw [hR, hadd, hadd]
      rw [h1L, h1R, hτ.1 u, hτ.1 v] at h1
      exact add_left_cancel (add_right_cancel h1)
    have h1 := hpol (star x) y
    rw [star_star, hadd, hadd] at h1
    have h2 := hpol (star x) (Complex.I • y)
    rw [star_star, mul_smul_comm, star_smul, smul_mul_assoc, Complex.star_def, Complex.conj_I,
      neg_smul, smul_mul_assoc, mul_smul_comm, neg_smul] at h2
    have h2' : Complex.I * τ (x * y) - Complex.I * τ (star y * star x) =
        -Complex.I * τ (star x * star y) + Complex.I * τ (y * x) := by
      have hsub1 : Complex.I • (x * y) + -(Complex.I • (star y * star x)) =
          Complex.I • (x * y) + (-Complex.I) • (star y * star x) := by rw [neg_smul]
      have hsub2 : -(Complex.I • (star x * star y)) + Complex.I • (y * x) =
          (-Complex.I) • (star x * star y) + Complex.I • (y * x) := by rw [neg_smul]
      rw [hsub1, hsub2, hadd, hadd, hsmul, hsmul, hsmul, hsmul] at h2
      linear_combination h2
    have h3 : τ (x * y) - τ (star y * star x) = -(τ (star x * star y)) + τ (y * x) :=
      mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h2')
    linear_combination (h1 + h3) / 2
  exact ⟨hadd, hsmul, htracial⟩

/-- **First part of Theorem 1.1(ii)**: every `τ : QT1 (AlgebraA r)` is a tracial state. -/
theorem qt1_isTracialState (τ : QT1 (AlgebraA r)) : IsTracialState τ := by
  obtain ⟨hadd, hsmul, htracial⟩ := isQuasitrace_linear_tracial r τ.isQuasitrace'
  exact ⟨hadd, hsmul, fun x hx => isQuasitrace_nonneg_of_nonneg τ.isQuasitrace' hx,
    τ.map_one', htracial⟩

end PartB

end BlackadarHandelman.Quasitraces
