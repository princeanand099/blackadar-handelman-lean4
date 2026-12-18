import ChallengeDefs
import BlackadarHandelman.Structure.GrassmannianCW
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra

namespace BlackadarHandelman

/-! ### 0. Shared Algebraic and Norm Helpers for `IdealI` and `AlgebraA` -/

/-- Helper constructor `(n + 1 : ℕ+)` avoiding subtype/PNat coercion friction. -/
def succPNat (n : ℕ) : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩

@[simp] lemma succPNat_val (n : ℕ) : ((succPNat n : ℕ+) : ℕ) = n + 1 := rfl

lemma blockDim_pos (r : ℕ+ → ℕ+) (k : ℕ+) : 0 < blockDim r k := by
  unfold blockDim
  exact Nat.mul_pos (Nat.succ_pos _) k.pos

/-- Coordinate projection `IdealI r → B r k` avoiding `PreLp` coercion mismatches. -/
def idealCoord {r : ℕ+ → ℕ+} (x : IdealI r) (k : ℕ+) : B r k := x.1 k

lemma idealI_ext {r : ℕ+ → ℕ+} {x y : IdealI r}
    (h : ∀ j : ℕ+, idealCoord x j = idealCoord y j) : x = y :=
  Subtype.ext (lp.ext (funext h))

@[simp] lemma idealCoord_zero (r : ℕ+ → ℕ+) (k : ℕ+) : idealCoord (0 : IdealI r) k = 0 := rfl
@[simp] lemma idealCoord_add {r : ℕ+ → ℕ+} (x y : IdealI r) (k : ℕ+) :
    idealCoord (x + y) k = idealCoord x k + idealCoord y k := rfl
@[simp] lemma idealCoord_sub {r : ℕ+ → ℕ+} (x y : IdealI r) (k : ℕ+) :
    idealCoord (x - y) k = idealCoord x k - idealCoord y k := rfl
@[simp] lemma idealCoord_smul {r : ℕ+ → ℕ+} (c : ℂ) (x : IdealI r) (k : ℕ+) :
    idealCoord (c • x) k = c • idealCoord x k := rfl
@[simp] lemma idealCoord_mul {r : ℕ+ → ℕ+} (x y : IdealI r) (k : ℕ+) :
    idealCoord (x * y) k = idealCoord x k * idealCoord y k := rfl
@[simp] lemma idealCoord_star {r : ℕ+ → ℕ+} (x : IdealI r) (k : ℕ+) :
    idealCoord (star x) k = star (idealCoord x k) := rfl

lemma idealCoord_sum {ι : Type*} {r : ℕ+ → ℕ+} (s : Finset ι) (f : ι → IdealI r) (j : ℕ+) :
    idealCoord (∑ i ∈ s, f i) j = ∑ i ∈ s, idealCoord (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, idealCoord_add, ih]

lemma idealCoord_singleI (r : ℕ+ → ℕ+) (k j : ℕ+) (x : B r k) :
    idealCoord (singleI r k x) j = if h : j = k then h ▸ x else 0 := by
  simp [idealCoord, singleI]

@[simp] lemma idealCoord_singleI_self (r : ℕ+ → ℕ+) (k : ℕ+) (x : B r k) :
    idealCoord (singleI r k x) k = x := by
  simp [idealCoord_singleI]

lemma idealCoord_singleI_ne (r : ℕ+ → ℕ+) {k j : ℕ+} (h : j ≠ k) (x : B r k) :
    idealCoord (singleI r k x) j = 0 := by
  simp [idealCoord_singleI, h]

lemma b_mul_zero {r : ℕ+ → ℕ+} {k : ℕ+} (x : B r k) : x * 0 = 0 := by
  ext V i j; simp

lemma b_zero_mul {r : ℕ+ → ℕ+} {k : ℕ+} (x : B r k) : 0 * x = 0 := by
  ext V i j; simp

lemma b_one_mul {r : ℕ+ → ℕ+} {k : ℕ+} (x : B r k) : 1 * x = x := by
  ext V i j; simp

lemma b_mul_one {r : ℕ+ → ℕ+} {k : ℕ+} (x : B r k) : x * 1 = x := by
  ext V i j; simp

lemma b_star_zero {r : ℕ+ → ℕ+} {k : ℕ+} : star (0 : B r k) = 0 := by
  ext V i j; simp

lemma b_dist_eq_norm {r : ℕ+ → ℕ+} {k : ℕ+} (x y : B r k) : dist x y = ‖x - y‖ :=
  @dist_eq_norm (B r k) ContinuousMap.instSeminormedAddCommGroup x y

/-- `singleI r k` as a non-unital `*-algebra` homomorphism `B r k →⋆ₙₐ[ℂ] IdealI r`. -/
noncomputable def singleIHom (r : ℕ+ → ℕ+) (k : ℕ+) : B r k →⋆ₙₐ[ℂ] IdealI r where
  toFun := singleI r k
  map_zero' := by
    apply idealI_ext; intro j
    rw [idealCoord_singleI, idealCoord_zero]; split_ifs with h <;> [subst h; skip] <;> rfl
  map_add' x y := by
    apply idealI_ext; intro j
    rw [idealCoord_add, idealCoord_singleI, idealCoord_singleI, idealCoord_singleI]
    split_ifs with h
    · subst h; rfl
    · exact (add_zero (0 : B r j)).symm
  map_smul' c x := by
    apply idealI_ext; intro j
    rw [idealCoord_smul, idealCoord_singleI, idealCoord_singleI]
    split_ifs with h
    · subst h; rfl
    · exact (smul_zero c).symm
  map_mul' x y := by
    apply idealI_ext; intro j
    rw [idealCoord_mul, idealCoord_singleI, idealCoord_singleI, idealCoord_singleI]
    split_ifs with h
    · subst h; rfl
    · exact (b_mul_zero (0 : B r j)).symm
  map_star' x := by
    apply idealI_ext; intro j
    rw [idealCoord_star, idealCoord_singleI, idealCoord_singleI]
    split_ifs with h
    · subst h; rfl
    · exact (b_star_zero (r := r) (k := j)).symm

/-- `singleA r k` as a non-unital `*-algebra` homomorphism `B r k →⋆ₙₐ[ℂ] AlgebraA r`. -/
noncomputable def singleAHom (r : ℕ+ → ℕ+) (k : ℕ+) : B r k →⋆ₙₐ[ℂ] AlgebraA r :=
  (Unitization.inrNonUnitalStarAlgHom ℂ (IdealI r)).comp (singleIHom r k)

@[simp] lemma singleAHom_apply (r : ℕ+ → ℕ+) (k : ℕ+) (x : B r k) :
    singleAHom r k x = singleA r k x := rfl

lemma singleI_mul_singleI_ne (r : ℕ+ → ℕ+) {k j : ℕ+} (h : k ≠ j) (x : B r k) (y : B r j) :
    singleI r k x * singleI r j y = 0 := by
  apply idealI_ext; intro l
  rw [idealCoord_mul, idealCoord_zero]
  by_cases hlk : l = k
  · subst hlk; rw [idealCoord_singleI_ne r h]; exact b_mul_zero _
  · rw [idealCoord_singleI_ne r hlk]; exact b_zero_mul _

lemma singleA_mul_singleA_ne (r : ℕ+ → ℕ+) {k j : ℕ+} (h : k ≠ j) (x : B r k) (y : B r j) :
    singleA r k x * singleA r j y = 0 := by
  simp only [singleA, ← Unitization.inr_mul, singleI_mul_singleI_ne r h, Unitization.inr_zero]

lemma unitSummand_mul_singleA_self (r : ℕ+ → ℕ+) (k : ℕ+) (x : B r k) :
    unitSummand r k * singleA r k x = singleA r k x := by
  rw [unitSummand, ← singleAHom_apply, ← singleAHom_apply, ← map_mul]
  exact congrArg (singleAHom r k) (b_one_mul x)

lemma unitSummand_mul_singleA_ne (r : ℕ+ → ℕ+) {k j : ℕ+} (h : k ≠ j) (x : B r j) :
    unitSummand r k * singleA r j x = 0 :=
  singleA_mul_singleA_ne r h 1 x

lemma unitSummand_mul_self (r : ℕ+ → ℕ+) (k : ℕ+) :
    unitSummand r k * unitSummand r k = unitSummand r k :=
  unitSummand_mul_singleA_self r k 1

lemma unitSummand_mul_ne (r : ℕ+ → ℕ+) {k j : ℕ+} (h : k ≠ j) :
    unitSummand r k * unitSummand r j = 0 :=
  singleA_mul_singleA_ne r h 1 1

lemma unitSummand_star (r : ℕ+ → ℕ+) (k : ℕ+) :
    star (unitSummand r k) = unitSummand r k := by
  rw [unitSummand, ← singleAHom_apply, ← map_star]
  exact congrArg (singleAHom r k) (star_one (B r k))

lemma singleI_mul_idealI (r : ℕ+ → ℕ+) (k : ℕ+) (x : B r k) (y : IdealI r) :
    singleI r k x * y = singleI r k (x * idealCoord y k) := by
  apply idealI_ext; intro j
  rw [idealCoord_mul]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [idealCoord_singleI_ne r hjk, idealCoord_singleI_ne r hjk]; exact b_zero_mul _

lemma idealI_mul_singleI (r : ℕ+ → ℕ+) (k : ℕ+) (y : IdealI r) (x : B r k) :
    y * singleI r k x = singleI r k (idealCoord y k * x) := by
  apply idealI_ext; intro j
  rw [idealCoord_mul]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [idealCoord_singleI_ne r hjk, idealCoord_singleI_ne r hjk]; exact b_mul_zero _

lemma unitSummand_mul_algebraA (r : ℕ+ → ℕ+) (k : ℕ+) (a : AlgebraA r) :
    unitSummand r k * a = singleA r k (a.fst • 1 + idealCoord a.snd k) := by
  have ha := Unitization.inl_fst_add_inr_snd_eq a
  conv_lhs => rw [← ha]
  rw [mul_add, unitSummand, singleA]
  have h1 : (Unitization.inr (singleI r k 1) : AlgebraA r) * (Unitization.inl a.fst : AlgebraA r) =
      Unitization.inr (singleI r k (a.fst • 1)) := by
    rw [Unitization.inr_mul_inl]
    exact congrArg Unitization.inr (map_smul (singleIHom r k) a.fst (1 : B r k)).symm
  have h2 : (Unitization.inr (singleI r k 1) : AlgebraA r) * Unitization.inr a.snd =
      Unitization.inr (singleI r k (idealCoord a.snd k)) := by
    rw [← Unitization.inr_mul, singleI_mul_idealI, b_one_mul]
  rw [h1, h2, ← Unitization.inr_add]
  exact congrArg Unitization.inr (map_add (singleIHom r k) (a.fst • 1) (idealCoord a.snd k)).symm

lemma algebraA_mul_unitSummand (r : ℕ+ → ℕ+) (k : ℕ+) (a : AlgebraA r) :
    a * unitSummand r k = singleA r k (a.fst • 1 + idealCoord a.snd k) := by
  have ha := Unitization.inl_fst_add_inr_snd_eq a
  conv_lhs => rw [← ha]
  rw [add_mul, unitSummand, singleA]
  have h1 : (Unitization.inl a.fst : AlgebraA r) * (Unitization.inr (singleI r k 1) : AlgebraA r) =
      Unitization.inr (singleI r k (a.fst • 1)) := by
    rw [Unitization.inl_mul_inr]
    exact congrArg Unitization.inr (map_smul (singleIHom r k) a.fst (1 : B r k)).symm
  have h2 : (Unitization.inr a.snd : AlgebraA r) * Unitization.inr (singleI r k 1) =
      Unitization.inr (singleI r k (idealCoord a.snd k)) := by
    rw [← Unitization.inr_mul, idealI_mul_singleI, b_mul_one]
  rw [h1, h2, ← Unitization.inr_add]
  exact congrArg Unitization.inr (map_add (singleIHom r k) (a.fst • 1) (idealCoord a.snd k)).symm

lemma unitSummand_comm (r : ℕ+ → ℕ+) (k : ℕ+) (a : AlgebraA r) :
    unitSummand r k * a = a * unitSummand r k := by
  rw [unitSummand_mul_algebraA, algebraA_mul_unitSummand]

/-- Truncation of `x ∈ IdealI r` to the first `M` summands `k = 1, …, M`. -/
noncomputable def truncI (r : ℕ+ → ℕ+) (M : ℕ) (x : IdealI r) : IdealI r :=
  ∑ i : Fin M, singleI r (succPNat i.1) (idealCoord x (succPNat i.1))

lemma idealCoord_truncI (r : ℕ+ → ℕ+) (M : ℕ) (x : IdealI r) (j : ℕ+) :
    idealCoord (truncI r M x) j = if (j : ℕ) ≤ M then idealCoord x j else 0 := by
  unfold truncI
  rw [idealCoord_sum]
  split_ifs with hj
  · have hj0 : 0 < (j : ℕ) := j.pos
    let i₀ : Fin M := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have heq : succPNat i₀.1 = j := by
        apply Subtype.ext; change (j : ℕ) - 1 + 1 = (j : ℕ); omega
      rw [heq, idealCoord_singleI_self]
    · intro i _ hi
      apply idealCoord_singleI_ne
      intro heq
      apply hi
      apply Fin.ext
      have := congrArg (fun p : ℕ+ => (p : ℕ)) heq
      dsimp [i₀, succPNat] at this ⊢
      omega
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · apply Finset.sum_eq_zero
    intro i _
    apply idealCoord_singleI_ne
    intro heq
    have := congrArg (fun p : ℕ+ => (p : ℕ)) heq
    dsimp [succPNat] at this
    omega

lemma norm_sub_truncI_le (r : ℕ+ → ℕ+) (M : ℕ) (x : IdealI r) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j : ℕ+, M < (j : ℕ) → ‖idealCoord x j‖ ≤ C) :
    ‖x - truncI r M x‖ ≤ C := by
  change ‖(x.1 : lp (B r) ∞) - (truncI r M x).1‖ ≤ C
  refine lp.norm_le_of_forall_le hC fun j => ?_
  change ‖idealCoord x j - idealCoord (truncI r M x) j‖ ≤ C
  rw [idealCoord_truncI]
  split_ifs with hj
  · rw [sub_self]
    exact (ContinuousMap.norm_le _ hC).mpr fun _ => by simp [hC]
  · rw [sub_zero]
    exact hbound j (not_le.mp hj)

lemma tendsto_truncI (r : ℕ+ → ℕ+) (x : IdealI r) :
    Filter.Tendsto (fun M : ℕ => truncI r M x) Filter.atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hx : Filter.Tendsto (fun k : ℕ+ => ‖idealCoord x k‖) Filter.atTop (𝓝 0) := x.2
  rw [Metric.tendsto_atTop] at hx
  obtain ⟨K, hK⟩ := hx (ε / 2) (half_pos hε)
  refine ⟨(K : ℕ), fun M hM => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hle : ‖x - truncI r M x‖ ≤ ε / 2 := by
    refine norm_sub_truncI_le r M x (le_of_lt (half_pos hε)) fun j hj => ?_
    have hjK : K ≤ j := by change (K : ℕ) ≤ (j : ℕ); omega
    have hlt := hK j hjK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (idealCoord x j))] at hlt
    exact le_of_lt hlt
  linarith

/-- Point-evaluation unital `*-homomorphism` `AlgebraA r →⋆ₐ[ℂ] M_{n_k}(ℂ)`. -/
noncomputable def evalHom (r : ℕ+ → ℕ+) (k : ℕ+) (V : Gr (k : ℕ) (blockDim r k)) :
    AlgebraA r →⋆ₐ[ℂ] CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ where
  toFun a := a.fst • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) +
    (idealCoord a.snd k) V
  map_one' := by
    change (1 : ℂ) • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) +
      (idealCoord (0 : IdealI r) k) V = 1
    rw [one_smul, idealCoord_zero]; exact add_zero 1
  map_zero' := by
    change (0 : ℂ) • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) +
      (idealCoord (0 : IdealI r) k) V = 0
    rw [zero_smul, idealCoord_zero]; exact add_zero 0
  map_add' a b := by
    simp only [Unitization.fst_add, Unitization.snd_add, add_smul, idealCoord_add,
      ContinuousMap.add_apply]
    abel
  map_mul' a b := by
    simp only [Unitization.fst_mul, Unitization.snd_mul, idealCoord_add, idealCoord_smul,
      idealCoord_mul, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply]
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, one_mul, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one]
    abel
  commutes' c := by
    change c • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) +
      (idealCoord (0 : IdealI r) k) V =
      algebraMap ℂ (CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) c
    rw [idealCoord_zero, ContinuousMap.zero_apply, add_zero, Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    simp only [Unitization.fst_star, Unitization.snd_star, star_add, star_smul, star_one,
      idealCoord_star, ContinuousMap.star_apply]

@[simp] lemma evalHom_apply (r : ℕ+ → ℕ+) (k : ℕ+) (V : Gr (k : ℕ) (blockDim r k)) (a : AlgebraA r) :
    evalHom r k V a = a.fst • 1 + (idealCoord a.snd k) V := rfl

lemma norm_one_le_algebraA (r : ℕ+ → ℕ+) : ‖(1 : AlgebraA r)‖ ≤ 1 := by
  have hsq : ‖(1 : AlgebraA r)‖ * ‖(1 : AlgebraA r)‖ = ‖(1 : AlgebraA r)‖ := by
    rw [← CStarRing.norm_star_mul_self, star_one, one_mul]
  nlinarith [norm_nonneg (1 : AlgebraA r)]

lemma norm_snd_sub_le (r : ℕ+ → ℕ+) (a b : AlgebraA r) :
    ‖b.snd - a.snd‖ ≤ 2 * ‖b - a‖ := by
  have hfst : ‖b.fst - a.fst‖ ≤ ‖b - a‖ := by
    have h := NonUnitalStarAlgHom.norm_apply_le (charInfty r) (b - a)
    have heq : charInfty r (b - a) = b.fst - a.fst := by rw [map_sub]; rfl
    rwa [heq] at h
  have hsub : (Unitization.inr (b.snd - a.snd) : AlgebraA r) =
      (b - a) - Unitization.inl (b.fst - a.fst) := by
    apply Unitization.ext
    · change (0 : ℂ) = (b.fst - a.fst) - (b.fst - a.fst); exact (sub_self _).symm
    · change b.snd - a.snd = (b.snd - a.snd) - 0; exact (sub_zero _).symm
  rw [← Unitization.norm_inr (𝕜 := ℂ), hsub]
  have hinl : ‖(Unitization.inl (b.fst - a.fst) : AlgebraA r)‖ ≤ ‖b.fst - a.fst‖ := by
    have h1 : (Unitization.inl (b.fst - a.fst) : AlgebraA r) = (b.fst - a.fst) • (1 : AlgebraA r) := by
      apply Unitization.ext
      · change b.fst - a.fst = (b.fst - a.fst) * 1; exact (mul_one _).symm
      · change (0 : IdealI r) = (b.fst - a.fst) • 0; exact (smul_zero _).symm
    rw [h1, norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_one_le_algebraA r) (norm_nonneg _)).trans_eq (mul_one _)
  have htri : ‖(b - a) - Unitization.inl (b.fst - a.fst)‖ ≤
      ‖b - a‖ + ‖(Unitization.inl (b.fst - a.fst) : AlgebraA r)‖ := norm_sub_le _ _
  linarith

lemma continuous_snd_apply (r : ℕ+ → ℕ+) (k : ℕ+) :
    Continuous (fun a : AlgebraA r => idealCoord a.snd k) := by
  have hlip : LipschitzWith 2 (fun a : AlgebraA r => idealCoord a.snd k) := by
    refine LipschitzWith.of_dist_le_mul fun b a => ?_
    change dist (idealCoord b.snd k) (idealCoord a.snd k) ≤ 2 * dist b a
    rw [b_dist_eq_norm, dist_eq_norm (b : AlgebraA r) a]
    have hk : ‖idealCoord b.snd k - idealCoord a.snd k‖ ≤ ‖b.snd - a.snd‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero (b.snd.1 - a.snd.1) k
    exact hk.trans (norm_snd_sub_le r a b)
  exact hlip.continuous

/-! ### 1. Separability of `AlgebraA r` -/

lemma separableSpace_B (r : ℕ+ → ℕ+) (k : ℕ+) :
    TopologicalSpace.SeparableSpace (B r k) := by
  have : FiniteDimensional ℂ (CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) :=
    CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
  have : SecondCountableTopology (CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) :=
    inferInstance
  have : SecondCountableTopology (Gr (k : ℕ) (blockDim r k)) := inferInstance
  have : LocallyCompactSpace (Gr (k : ℕ) (blockDim r k)) := inferInstance
  exact ContinuousMap.instSeparableSpace

lemma separableSpace_idealI (r : ℕ+ → ℕ+) :
    TopologicalSpace.SeparableSpace (IdealI r) := by
  have hD : ∀ k : ℕ+, ∃ D : Set (B r k), D.Countable ∧ Dense D := fun k =>
    have := separableSpace_B r k
    TopologicalSpace.exists_countable_dense (B r k)
  choose D hD_cnt hD_dense using hD
  have : ∀ k : ℕ+, Countable (D k) := fun k => (hD_cnt k).to_subtype
  have : ∀ m : ℕ, Countable ((i : Fin m) → D (succPNat i.1)) := fun m => inferInstance
  have : Countable (Σ m : ℕ, ((i : Fin m) → D (succPNat i.1))) := inferInstance
  let f : (Σ m : ℕ, ((i : Fin m) → D (succPNat i.1))) → IdealI r := fun ⟨m, g⟩ =>
    ∑ i : Fin m, singleI r (succPNat i.1) (g i).1
  refine ⟨⟨Set.range f, Set.countable_range f, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp (tendsto_truncI r x)) (ε / 2) (half_pos hε)
  have hm' : ‖truncI r m x - x‖ < ε / 2 := by
    have h := hm m le_rfl
    rwa [dist_eq_norm] at h
  by_cases hm0 : m = 0
  · subst hm0
    let p₀ : Σ m : ℕ, ((i : Fin m) → D (succPNat i.1)) := ⟨0, fun i => i.elim0⟩
    refine ⟨f p₀, ?_, ⟨p₀, rfl⟩⟩
    have hf0 : f p₀ = truncI r 0 x := by simp [f, p₀, truncI]
    rw [Metric.mem_ball, dist_eq_norm, hf0]
    linarith
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hδ : 0 < ε / (2 * m) := by positivity
    have hpick : ∀ i : Fin m, ∃ y : D (succPNat i.1),
        ‖y.1 - idealCoord x (succPNat i.1)‖ < ε / (2 * m) := by
      intro i
      obtain ⟨y, hy_ball, hy_mem⟩ :=
        Metric.dense_iff.mp (hD_dense (succPNat i.1))
          (idealCoord x (succPNat i.1)) (ε / (2 * m)) hδ
      rw [Metric.mem_ball, b_dist_eq_norm] at hy_ball
      exact ⟨⟨y, hy_mem⟩, hy_ball⟩
    choose g hg using hpick
    let p : Σ m : ℕ, ((i : Fin m) → D (succPNat i.1)) := ⟨m, g⟩
    refine ⟨f p, ?_, ⟨p, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : f p - truncI r m x =
        ∑ i : Fin m, singleI r (succPNat i.1)
          ((g i).1 - idealCoord x (succPNat i.1)) := by
      simp only [f, p, truncI, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (map_sub (singleIHom r (succPNat i.1)) _ _).symm
    have hnorm1 : ‖f p - truncI r m x‖ < ε / 2 := by
      rw [hdiff]
      calc ‖∑ i : Fin m, singleI r (succPNat i.1) ((g i).1 - idealCoord x (succPNat i.1))‖
          ≤ ∑ i : Fin m, ‖singleI r (succPNat i.1) ((g i).1 - idealCoord x (succPNat i.1))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i : Fin m, ‖(g i).1 - idealCoord x (succPNat i.1)‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact NonUnitalStarAlgHom.norm_apply_le (singleIHom r (succPNat i.1)) _
        _ < ∑ _i : Fin m, (ε / (2 * m)) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
              (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm0))) fun i _ => hg i
        _ = ε / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hm_pos]
    calc ‖f p - x‖ = ‖(f p - truncI r m x) + (truncI r m x - x)‖ := by abel_nf
      _ ≤ ‖f p - truncI r m x‖ + ‖truncI r m x - x‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hnorm1 hm'
      _ = ε := add_halves ε

/-- Property 1 of Theorem 1.1(i): `AlgebraA r` is separable. -/
theorem separableSpace_algebraA (r : ℕ+ → ℕ+) :
    TopologicalSpace.SeparableSpace (AlgebraA r) := by
  have : TopologicalSpace.SeparableSpace (IdealI r) := separableSpace_idealI r
  have : TopologicalSpace.SeparableSpace (ℂ × IdealI r) := inferInstance
  let Φ : ℂ × IdealI r → AlgebraA r := fun p => p.1 • (1 : AlgebraA r) + Unitization.inr p.2
  have hcont : Continuous Φ :=
    (continuous_fst.smul continuous_const).add
      ((Unitization.isometry_inr (𝕜 := ℂ)).continuous.comp continuous_snd)
  have hsurj : Function.Surjective Φ := fun a =>
    ⟨(a.fst, a.snd), by
      dsimp [Φ]
      have h1 : a.fst • (1 : AlgebraA r) = Unitization.inl a.fst := by
        rw [← Algebra.algebraMap_eq_smul_one]; rfl
      rw [h1, Unitization.inl_fst_add_inr_snd_eq]⟩
  exact hsurj.denseRange.separableSpace hcont

/-! ### 4. Residual Finite-Dimensionality (RFD) of `AlgebraA r` -/

/-- Property 4 of Theorem 1.1(i): `AlgebraA r` is residually finite-dimensional. -/
theorem isResiduallyFiniteDimensional_algebraA (r : ℕ+ → ℕ+) :
    IsResiduallyFiniteDimensional (AlgebraA r) := by
  intro a ha
  by_cases hfst : a.fst ≠ 0
  · refine ⟨1, (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).toStarAlgHom.comp (charInfty r), ?_⟩
    intro h0
    apply hfst
    have h00 := congrArg (fun M : CStarMatrix (Fin 1) (Fin 1) ℂ => M 0 0) h0
    exact h00
  · push Not at hfst
    have hsnd : a.snd ≠ 0 := by
      intro h0
      apply ha
      apply Unitization.ext
      · simp [hfst]
      · simp [h0]
    have hex : ∃ k : ℕ+, idealCoord a.snd k ≠ 0 := by
      by_contra h
      push Not at h
      apply hsnd
      exact idealI_ext h
    obtain ⟨k, hk⟩ := hex
    have hexV : ∃ V : Gr (k : ℕ) (blockDim r k), (idealCoord a.snd k) V ≠ 0 := by
      by_contra h
      push Not at h
      apply hk
      ext V i j
      exact congrArg (fun M : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ => M i j) (h V)
    obtain ⟨V, hV⟩ := hexV
    refine ⟨blockDim r k, evalHom r k V, ?_⟩
    simpa [evalHom_apply, hfst] using hV

/-! ### 5. Stable Finiteness of `AlgebraA r` -/

lemma cstarMatrix_sum_apply {ι n m A : Type*} [AddCommMonoid A]
    (s : Finset ι) (f : ι → CStarMatrix n m A) (i : n) (j : m) :
    (∑ c ∈ s, f c) i j = ∑ c ∈ s, f c i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CStarMatrix.add_apply, ih]

/-- Property 5 of Theorem 1.1(i): `AlgebraA r` is stably finite. -/
theorem isStablyFinite_algebraA (r : ℕ+ → ℕ+) :
    IsStablyFinite (AlgebraA r) := by
  intro p v hv
  by_contra hne
  have hex : ∃ i j : Fin p, (v * star v - 1) i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    apply sub_eq_zero.mp
    exact CStarMatrix.ext h
  obtain ⟨i₀, j₀, hne₀⟩ := hex
  obtain ⟨d, π, hπ⟩ := isResiduallyFiniteDimensional_algebraA r ((v * star v - 1) i₀ j₀) hne₀
  let M : Matrix (Fin p × Fin d) (Fin p × Fin d) ℂ :=
    fun a b => π (v a.1 b.1) a.2 b.2
  have hM : M.conjTranspose * M = 1 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hcell : ∀ c₁ : Fin p,
        ∑ c₂ : Fin d, M.conjTranspose (a₁, a₂) (c₁, c₂) * M (c₁, c₂) (b₁, b₂) =
          (star (π (v c₁ a₁)) * π (v c₁ b₁)) a₂ b₂ := by
      intro c₁
      change ∑ c₂ : Fin d, star (π (v c₁ a₁) c₂ a₂) * π (v c₁ b₁) c₂ b₂ = _
      rfl
    simp_rw [hcell]
    have hsum : ∑ c₁ : Fin p, (star (π (v c₁ a₁)) * π (v c₁ b₁)) a₂ b₂ =
        (π ((star v * v) a₁ b₁)) a₂ b₂ := by
      have h1 : (star v * v) a₁ b₁ = ∑ c₁ : Fin p, star (v c₁ a₁) * v c₁ b₁ := rfl
      rw [h1, map_sum]
      simp only [map_mul, map_star]
      exact (cstarMatrix_sum_apply Finset.univ (fun c₁ => star (π (v c₁ a₁)) * π (v c₁ b₁)) a₂ b₂).symm
    rw [hsum, hv]
    by_cases h1 : a₁ = b₁
    · subst h1
      simp only [CStarMatrix.one_apply_eq, map_one, Matrix.one_apply, Prod.mk.injEq, true_and]
      rfl
    · simp only [CStarMatrix.one_apply_ne h1, map_zero, CStarMatrix.zero_apply,
        Matrix.one_apply, Prod.mk.injEq, h1, false_and, ↓reduceIte]
  have hM' : M * M.conjTranspose = 1 := mul_eq_one_comm.mp hM
  apply hπ
  apply CStarMatrix.ext; intro a₂ b₂
  change (π ((v * star v - 1) i₀ j₀)) a₂ b₂ = 0
  rw [CStarMatrix.sub_apply, map_sub, CStarMatrix.sub_apply]
  have hmul : (π ((v * star v) i₀ j₀)) a₂ b₂ = (M * M.conjTranspose) (i₀, a₂) (j₀, b₂) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : (v * star v) i₀ j₀ = ∑ c₁ : Fin p, v i₀ c₁ * star (v j₀ c₁) := rfl
    rw [h1, map_sum]
    simp only [map_mul, map_star]
    rw [cstarMatrix_sum_apply]
    refine Finset.sum_congr rfl fun c₁ _ => rfl
  rw [hmul, hM']
  by_cases hij : i₀ = j₀
  · subst hij
    simp only [CStarMatrix.one_apply_eq, map_one, Matrix.one_apply, Prod.mk.injEq, true_and]
    change (if a₂ = b₂ then (1 : ℂ) else 0) - (if a₂ = b₂ then (1 : ℂ) else 0) = 0
    exact sub_self _
  · simp only [CStarMatrix.one_apply_ne hij, map_zero, CStarMatrix.zero_apply,
      Matrix.one_apply, Prod.mk.injEq, hij, false_and, ↓reduceIte, sub_self]

/-! ### 6. Approximate Homogeneity (AH) of `AlgebraA r` -/

/-- The `m`-th finite-truncation unital C*-subalgebra `A_m ⊆ AlgebraA r` consisting of elements
whose `k`-th component vanishes for all `k > m`. -/
noncomputable def ahSubalg (r : ℕ+ → ℕ+) (m : ℕ) : StarSubalgebra ℂ (AlgebraA r) where
  carrier := { a : AlgebraA r | ∀ k : ℕ+, m < (k : ℕ) → idealCoord a.snd k = 0 }
  mul_mem' {a b} ha hb k hk := by
    simp only [Unitization.snd_mul, idealCoord_add, idealCoord_smul, idealCoord_mul]
    rw [ha k hk, hb k hk, smul_zero, smul_zero, b_mul_zero, add_zero, add_zero]
  one_mem' k _ := by simp
  add_mem' {a b} ha hb k hk := by
    simp only [Unitization.snd_add, idealCoord_add]
    rw [ha k hk, hb k hk, add_zero]
  zero_mem' k _ := by simp
  algebraMap_mem' c k _ := by
    change idealCoord (Unitization.inl c : AlgebraA r).snd k = 0
    simp
  star_mem' {a} ha k hk := by
    simp only [Unitization.snd_star, idealCoord_star]
    rw [ha k hk]; exact b_star_zero

lemma isClosed_ahSubalg (r : ℕ+ → ℕ+) (m : ℕ) :
    IsClosed (ahSubalg r m : Set (AlgebraA r)) := by
  have hset : (ahSubalg r m : Set (AlgebraA r)) =
      ⋂ k : { k : ℕ+ // m < (k : ℕ) }, { a : AlgebraA r | idealCoord a.snd k.1 = 0 } := by
    ext a
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
    rfl
  rw [hset]
  exact isClosed_iInter fun k => isClosed_eq (continuous_snd_apply r k.1) continuous_const

lemma monotone_ahSubalg (r : ℕ+ → ℕ+) : Monotone (ahSubalg r) := by
  intro m₁ m₂ hm a ha k hk
  exact ha k (lt_of_le_of_lt hm hk)

lemma dense_iUnion_ahSubalg (r : ℕ+ → ℕ+) :
    Dense (⋃ m : ℕ, (ahSubalg r m : Set (AlgebraA r))) := by
  rw [Metric.dense_iff]
  intro a ε hε
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp (tendsto_truncI r a.snd)) ε hε
  have hm' : ‖truncI r m a.snd - a.snd‖ < ε := by
    have h := hm m le_rfl
    rwa [dist_eq_norm] at h
  let a_m : AlgebraA r := Unitization.inl a.fst + Unitization.inr (truncI r m a.snd)
  have ha_m_mem : a_m ∈ ahSubalg r m := by
    intro k hk
    have hsnd : a_m.snd = truncI r m a.snd := by simp [a_m]
    rw [hsnd, idealCoord_truncI, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hk))]
  refine ⟨a_m, ?_, Set.mem_iUnion.mpr ⟨m, ha_m_mem⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : a_m - a = Unitization.inr (truncI r m a.snd - a.snd) := by
    apply Unitization.ext
    · simp [a_m]
    · simp [a_m]
  rw [hdiff, Unitization.norm_inr]
  exact hm'

/-- Auxiliary Bool-indexed base space for `ahSubalg r m` (avoids `if`-splitting in types). -/
def ahSpaceAux (r : ℕ+ → ℕ+) (j : ℕ) : Bool → Type
  | true => Gr (j + 1) (blockDim r (succPNat j))
  | false => PUnit.{1}

/-- Auxiliary Bool-indexed matrix size for `ahSubalg r m`. -/
def ahDimAux (r : ℕ+ → ℕ+) (j : ℕ) : Bool → ℕ+
  | true => ⟨blockDim r (succPNat j), blockDim_pos r (succPNat j)⟩
  | false => 1

noncomputable instance instMetricSpaceAhSpaceAux (r : ℕ+ → ℕ+) (j : ℕ) :
    ∀ b : Bool, MetricSpace (ahSpaceAux r j b)
  | true => inferInstanceAs (MetricSpace (Gr (j + 1) (blockDim r (succPNat j))))
  | false => inferInstanceAs (MetricSpace PUnit.{1})

instance instCompactSpaceAhSpaceAux (r : ℕ+ → ℕ+) (j : ℕ) :
    ∀ b : Bool, CompactSpace (ahSpaceAux r j b)
  | true => instCompactSpaceGr (j + 1) (blockDim r (succPNat j))
  | false => inferInstanceAs (CompactSpace PUnit.{1})

noncomputable instance instCWComplexAhSpaceAux (r : ℕ+ → ℕ+) (j : ℕ) :
    ∀ b : Bool, Topology.CWComplex (Set.univ : Set (ahSpaceAux r j b))
  | true => cwComplexGr (j + 1) (blockDim r (succPNat j))
  | false => cwComplexPUnit

instance instFiniteCWComplexAhSpaceAux (r : ℕ+ → ℕ+) (j : ℕ) :
    ∀ b : Bool, Topology.RelCWComplex.Finite (Set.univ : Set (ahSpaceAux r j b))
  | true => finiteCWComplexGr (j + 1) (blockDim r (succPNat j))
  | false => finiteCWComplexPUnit

/-- Compact metrizable base space `X_j` for the `j`-th summand of `ahSubalg r m`. -/
abbrev ahSpace (r : ℕ+ → ℕ+) (m : ℕ) (j : Fin (m + 1)) : Type :=
  ahSpaceAux r j.1 (decide (j.1 < m))

/-- Matrix size `d_j` for the `j`-th summand of `ahSubalg r m`. -/
abbrev ahDim (r : ℕ+ → ℕ+) (m : ℕ) (j : Fin (m + 1)) : ℕ+ :=
  ahDimAux r j.1 (decide (j.1 < m))

/-- Component `*-isomorphism` for `j < m`, obtained by rewriting `decide (j.1 < m) = true`. -/
noncomputable def ahCompTrue (r : ℕ+ → ℕ+) {j : ℕ} {b : Bool} (hb : b = true) :
    B r (succPNat j) ≃⋆ₐ[ℂ]
      C(ahSpaceAux r j b, CStarMatrix (Fin (ahDimAux r j b)) (Fin (ahDimAux r j b)) ℂ) := by
  subst hb; exact StarAlgEquiv.refl ℂ (B r (succPNat j))

/-- Component `*-isomorphism` for `j = m`, obtained by rewriting `decide (j.1 < m) = false`. -/
noncomputable def ahCompFalse (r : ℕ+ → ℕ+) {j : ℕ} {b : Bool} (hb : b = false) :
    C(PUnit.{1}, CStarMatrix (Fin 1) (Fin 1) ℂ) ≃⋆ₐ[ℂ]
      C(ahSpaceAux r j b, CStarMatrix (Fin (ahDimAux r j b)) (Fin (ahDimAux r j b)) ℂ) := by
  subst hb; exact StarAlgEquiv.refl ℂ (C(PUnit.{1}, CStarMatrix (Fin 1) (Fin 1) ℂ))

/-- Forward map of the AH `*-isomorphism` `ahSubalg r m → ∏ j, C(X_j, M_{d_j}(ℂ))`. -/
noncomputable def ahToFun (r : ℕ+ → ℕ+) (m : ℕ) (a : ahSubalg r m) (j : Fin (m + 1)) :
    C(ahSpace r m j, CStarMatrix (Fin (ahDim r m j)) (Fin (ahDim r m j)) ℂ) :=
  if hb : decide (j.1 < m) = true then
    ahCompTrue r hb (a.1.fst • (1 : B r (succPNat j.1)) + idealCoord a.1.snd (succPNat j.1))
  else
    ahCompFalse r (Bool.eq_false_iff.mpr hb)
      (ContinuousMap.const PUnit.{1} (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ a.1.fst))

lemma ahToFun_lt (r : ℕ+ → ℕ+) {m : ℕ} (a : ahSubalg r m) {j : Fin (m + 1)} (hj : j.1 < m) :
    ahToFun r m a j = ahCompTrue r (decide_eq_true hj)
      (a.1.fst • (1 : B r (succPNat j.1)) + idealCoord a.1.snd (succPNat j.1)) := by
  unfold ahToFun
  split_ifs with h
  · rfl
  · exact absurd (decide_eq_true hj) h

lemma ahToFun_last (r : ℕ+ → ℕ+) {m : ℕ} (a : ahSubalg r m) {j : Fin (m + 1)} (hj : ¬ j.1 < m) :
    ahToFun r m a j = ahCompFalse r (decide_eq_false hj)
      (ContinuousMap.const PUnit.{1} (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ a.1.fst)) := by
  unfold ahToFun
  split_ifs with h
  · exact absurd (of_decide_eq_true h) hj
  · rfl

/-- Inverse map of the AH `*-isomorphism`. -/
noncomputable def ahInvFun (r : ℕ+ → ℕ+) (m : ℕ)
    (f : ∀ j : Fin (m + 1),
      C(ahSpace r m j, CStarMatrix (Fin (ahDim r m j)) (Fin (ahDim r m j)) ℂ)) :
    ahSubalg r m :=
  let c : ℂ :=
    (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm
      (((ahCompFalse r (j := m) (b := decide (m < m)) (decide_eq_false (lt_irrefl m))).symm
        (f ⟨m, Nat.lt_succ_self m⟩)) PUnit.unit)
  let x : IdealI r :=
    ∑ i : Fin m, singleI r (succPNat i.1)
      ((ahCompTrue r (j := i.1) (b := decide (i.1 < m)) (decide_eq_true i.2)).symm
        (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) - c • 1)
  ⟨Unitization.inl c + Unitization.inr x, by
    intro k hk
    have hsnd : (Unitization.inl c + Unitization.inr x : AlgebraA r).snd = x := by simp
    rw [hsnd]
    dsimp only [x]
    rw [idealCoord_sum]
    apply Finset.sum_eq_zero
    intro i _
    apply idealCoord_singleI_ne
    intro heq
    have := congrArg (fun p : ℕ+ => (p : ℕ)) heq
    dsimp [succPNat] at this
    omega⟩

/-- Explicit `*-isomorphism` `A_m ≃⋆ₐ[ℂ] ∏_{j=0}^{m} C(X_j, M_{d_j}(ℂ))`. -/
noncomputable def ahEquiv (r : ℕ+ → ℕ+) (m : ℕ) :
    (ahSubalg r m) ≃⋆ₐ[ℂ]
      (∀ j : Fin (m + 1),
        C(ahSpace r m j, CStarMatrix (Fin (ahDim r m j)) (Fin (ahDim r m j)) ℂ)) where
  toFun := ahToFun r m
  invFun := ahInvFun r m
  left_inv a := by
    apply Subtype.ext
    apply Unitization.ext
    · simp only [ahInvFun, Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero]
      rw [ahToFun_last r a (lt_irrefl m), StarAlgEquiv.symm_apply_apply,
        ContinuousMap.const_apply, StarAlgEquiv.symm_apply_apply]
    · simp only [ahInvFun, Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add]
      apply idealI_ext; intro k
      rw [idealCoord_sum]
      have hc : (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm
          (((ahCompFalse r (j := m) (b := decide (m < m)) (decide_eq_false (lt_irrefl m))).symm
            (ahToFun r m a ⟨m, Nat.lt_succ_self m⟩)) PUnit.unit) = a.1.fst := by
        rw [ahToFun_last r a (lt_irrefl m), StarAlgEquiv.symm_apply_apply,
          ContinuousMap.const_apply, StarAlgEquiv.symm_apply_apply]
      by_cases hkm : (k : ℕ) ≤ m
      · let i₀ : Fin m := ⟨(k : ℕ) - 1, by have := k.pos; omega⟩
        rw [Finset.sum_eq_single i₀]
        · have heq : succPNat i₀.1 = k := by
            apply Subtype.ext; change (k : ℕ) - 1 + 1 = (k : ℕ); have := k.pos; omega
          rw [ahToFun_lt r a i₀.2, StarAlgEquiv.symm_apply_apply, hc, add_sub_cancel_left, heq,
            idealCoord_singleI_self]
        · intro i _ hi
          apply idealCoord_singleI_ne
          intro heq
          apply hi
          apply Fin.ext
          have := congrArg (fun p : ℕ+ => (p : ℕ)) heq
          dsimp [i₀, succPNat] at this ⊢
          have := k.pos; omega
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · rw [a.2 k (not_le.mp hkm)]
        apply Finset.sum_eq_zero
        intro i _
        apply idealCoord_singleI_ne
        intro heq
        have := congrArg (fun p : ℕ+ => (p : ℕ)) heq
        dsimp [succPNat] at this; omega
  right_inv f := by
    funext j
    by_cases hj : j.1 < m
    · rw [ahToFun_lt r (ahInvFun r m f) hj]
      simp only [ahInvFun, Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
        Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add]
      rw [idealCoord_sum]
      let i₀ : Fin m := ⟨j.1, hj⟩
      rw [Finset.sum_eq_single i₀]
      · rw [idealCoord_singleI_self, add_sub_cancel, StarAlgEquiv.apply_symm_apply]
      · intro i _ hi
        apply idealCoord_singleI_ne
        intro heq
        apply hi
        apply Fin.ext
        have := congrArg (fun p : ℕ+ => (p : ℕ)) heq
        dsimp [i₀, succPNat] at this ⊢; omega
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · have hj_eq : j.1 = m := by have := j.2; omega
      have hjm : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj_eq
      subst hjm
      rw [ahToFun_last r (ahInvFun r m f) hj]
      simp only [ahInvFun, Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
        StarAlgEquiv.apply_symm_apply]
      have hconst : ContinuousMap.const PUnit.{1}
          (((ahCompFalse r (j := m) (b := decide (m < m)) (decide_eq_false (lt_irrefl m))).symm
            (f ⟨m, Nat.lt_succ_self m⟩)) PUnit.unit) =
          (ahCompFalse r (j := m) (b := decide (m < m)) (decide_eq_false (lt_irrefl m))).symm
            (f ⟨m, Nat.lt_succ_self m⟩) := by
        ext x i₁ i₂
        cases x
        rfl
      rw [hconst, StarAlgEquiv.apply_symm_apply]
  map_mul' a b := by
    funext j
    by_cases hj : j.1 < m
    · rw [Pi.mul_apply, ahToFun_lt r (a * b) hj, ahToFun_lt r a hj, ahToFun_lt r b hj, ← map_mul]
      congr 1
      ext V i₁ i₂
      exact congrArg (fun M : CStarMatrix _ _ ℂ => M i₁ i₂)
        (map_mul (evalHom r (succPNat j.1) V) a.1 b.1)
    · rw [Pi.mul_apply, ahToFun_last r (a * b) hj, ahToFun_last r a hj, ahToFun_last r b hj,
        ← map_mul]
      congr 1
      ext x i₁ i₂
      change (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ (a.1 * b.1).fst) i₁ i₂ =
        (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ a.1.fst * CStarMatrix.toOneByOne (Fin 1) ℂ ℂ b.1.fst) i₁ i₂
      rw [Unitization.fst_mul, map_mul]
  map_add' a b := by
    funext j
    by_cases hj : j.1 < m
    · rw [Pi.add_apply, ahToFun_lt r (a + b) hj, ahToFun_lt r a hj, ahToFun_lt r b hj, ← map_add]
      congr 1
      ext V i₁ i₂
      exact congrArg (fun M : CStarMatrix _ _ ℂ => M i₁ i₂)
        (map_add (evalHom r (succPNat j.1) V) a.1 b.1)
    · rw [Pi.add_apply, ahToFun_last r (a + b) hj, ahToFun_last r a hj, ahToFun_last r b hj,
        ← map_add]
      congr 1
  map_smul' c a := by
    funext j
    by_cases hj : j.1 < m
    · rw [Pi.smul_apply, ahToFun_lt r (c • a) hj, ahToFun_lt r a hj, ← map_smul]
      congr 1
      ext V i₁ i₂
      exact congrArg (fun M : CStarMatrix _ _ ℂ => M i₁ i₂)
        (map_smul (evalHom r (succPNat j.1) V) c a.1)
    · rw [Pi.smul_apply, ahToFun_last r (c • a) hj, ahToFun_last r a hj, ← map_smul]
      congr 1
  map_star' a := by
    funext j
    by_cases hj : j.1 < m
    · rw [Pi.star_apply, ahToFun_lt r (star a) hj, ahToFun_lt r a hj, ← map_star]
      congr 1
      ext V i₁ i₂
      exact congrArg (fun M : CStarMatrix _ _ ℂ => M i₁ i₂)
        (map_star (evalHom r (succPNat j.1) V) a.1)
    · rw [Pi.star_apply, ahToFun_last r (star a) hj, ahToFun_last r a hj, ← map_star]
      congr 1

/-- Property 6 of Theorem 1.1(i): `AlgebraA r` is approximately homogeneous (AH). -/
theorem isAH_algebraA (r : ℕ+ → ℕ+) : IsAH (AlgebraA r) := by
  refine ⟨ahSubalg r, isClosed_ahSubalg r, monotone_ahSubalg r, dense_iUnion_ahSubalg r, ?_⟩
  intro m
  exact ⟨m + 1, ahSpace r m, fun j => inferInstance, fun j => inferInstance,
    fun j => inferInstance, fun j => inferInstance,
    fun j => inferInstance, fun j => inferInstance, ahDim r m, ⟨ahEquiv r m⟩⟩


lemma unitization_inr_sum {ι : Type*} {r : ℕ+ → ℕ+} (s : Finset ι) (f : ι → IdealI r) :
    (∑ i ∈ s, (Unitization.inr (f i) : AlgebraA r)) = Unitization.inr (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Unitization.inr_add]

end BlackadarHandelman
