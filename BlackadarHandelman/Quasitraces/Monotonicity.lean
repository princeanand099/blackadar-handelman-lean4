import ChallengeDefs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra
open BlackadarHandelman

namespace BlackadarHandelman.Quasitraces

/-! ### Part A: Intrinsic Monotonicity and Lipschitz Continuity of 1-Quasitraces -/

section PartA

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! #### A.1. C*-Order and `posCfc` Helpers -/

omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_mul_star_self (z : A) : ‖z * star z‖ = ‖star z * z‖ := by
  have h1 : ‖z * star z‖ = ‖star (star z) * star z‖ := by rw [star_star]
  rw [h1, CStarRing.norm_star_mul_self, norm_star, ← CStarRing.norm_star_mul_self]

omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_one_le_one : ‖(1 : A)‖ ≤ 1 := by
  have hsq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
    calc ‖(1 : A)‖ * ‖(1 : A)‖ = ‖star (1 : A) * 1‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖(1 : A)‖ := by simp
  by_contra h; push Not at h
  have hpos : 0 < ‖(1 : A)‖ := lt_trans zero_lt_one h
  nlinarith

omit [PartialOrder A] [StarOrderedRing A] in
lemma spectrum_norm_le {a : A} {z : ℂ} (hz : z ∈ spectrum ℂ a) : ‖z‖ ≤ ‖a‖ := by
  by_cases h1 : (1 : A) = 0
  · exfalso
    have hsub : Subsingleton A := subsingleton_of_zero_eq_one h1.symm
    exact hz (isUnit_of_subsingleton _)
  · have hnorm1 : ‖(1 : A)‖ = 1 := by
      have hpos : 0 < ‖(1 : A)‖ := norm_pos_iff.mpr h1
      have hsq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
        calc ‖(1 : A)‖ * ‖(1 : A)‖ = ‖star (1 : A) * 1‖ := (CStarRing.norm_star_mul_self).symm
          _ = ‖(1 : A)‖ := by simp
      nlinarith
    let : NormOneClass A := ⟨hnorm1⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using spectrum.subset_closedBall_norm a hz

omit [PartialOrder A] [StarOrderedRing A] in
lemma isSelfAdjoint_sum {ι : Type*} (s : Finset ι) (f : ι → A)
    (h : ∀ i ∈ s, IsSelfAdjoint (f i)) : IsSelfAdjoint (∑ i ∈ s, f i) := by
  rw [IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).star_eq

lemma star_mul_mul_nonneg {a : A} (ha : 0 ≤ a) (z : A) : 0 ≤ star z * a * z := by
  let s := posCfc (fun t => Real.sqrt (max t 0)) a
  have hsq : star s * s = a := posCfc_sqrt_mul_self ha
  have h : star z * a * z = star (s * z) * (s * z) := by
    calc star z * a * z = star z * (star s * s) * z := by rw [hsq]
      _ = (star z * star s) * (s * z) := by noncomm_ring
      _ = star (s * z) * (s * z) := by rw [star_mul]
  rw [h]; exact star_mul_self_nonneg _

lemma conjugate_le_conjugate {a b : A} (hab : a ≤ b) (z : A) :
    star z * a * z ≤ star z * b * z := by
  have h1 : 0 ≤ star z * (b - a) * z := star_mul_mul_nonneg (sub_nonneg.mpr hab) z
  have h2 : star z * (b - a) * z = star z * b * z - star z * a * z := by rw [mul_sub, sub_mul]
  rw [h2] at h1; exact sub_nonneg.mp h1

lemma smul_le_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) {a b : A} (hab : a ≤ b) :
    (r : ℂ) • a ≤ (r : ℂ) • b := by
  have h1 : 0 ≤ star ((Real.sqrt r : ℂ) • (1 : A)) * (b - a) * ((Real.sqrt r : ℂ) • (1 : A)) :=
    star_mul_mul_nonneg (sub_nonneg.mpr hab) _
  have h2 : star ((Real.sqrt r : ℂ) • (1 : A)) * (b - a) * ((Real.sqrt r : ℂ) • (1 : A)) =
      (r : ℂ) • b - (r : ℂ) • a := by
    simp only [star_smul, star_one, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hr,
      smul_sub]
  rw [h2] at h1; exact sub_nonneg.mp h1

lemma smul_one_le_smul_one {r s : ℝ} (hrs : r ≤ s) :
    (r : ℂ) • (1 : A) ≤ (s : ℂ) • (1 : A) := by
  have h := smul_le_smul_of_nonneg (sub_nonneg.mpr hrs) (zero_le_one (α := A))
  rw [smul_zero, Complex.ofReal_sub, sub_smul] at h
  exact sub_nonneg.mp h

omit [PartialOrder A] [StarOrderedRing A] in
lemma posCfc_contOn (f : ℝ → ℝ) (hf : Continuous f) (a : A) :
    ContinuousOn (fun z : ℂ => (f z.re : ℂ)) (spectrum ℂ a) :=
  (Complex.continuous_ofReal.comp (hf.comp Complex.continuous_re)).continuousOn

omit [PartialOrder A] [StarOrderedRing A] in
lemma posCfc_isSelfAdjoint {f : ℝ → ℝ} {a : A} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (posCfc f a) := by
  unfold posCfc
  have hnorm : IsStarNormal a := ha.isStarNormal
  rw [IsSelfAdjoint, ← cfc_star (R := ℂ)]
  refine cfc_congr fun z _ => by simp

omit [PartialOrder A] [StarOrderedRing A] in
lemma posCfc_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : A}
    (ha : IsSelfAdjoint a) :
    posCfc (fun t => f t + g t) a = posCfc f a + posCfc g a := by
  unfold posCfc
  have hnorm : IsStarNormal a := ha.isStarNormal
  rw [← cfc_add (R := ℂ) a _ _ (posCfc_contOn f hf a) (posCfc_contOn g hg a)]
  exact cfc_congr fun z _ => by simp

omit [PartialOrder A] [StarOrderedRing A] in
lemma posCfc_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : A}
    (ha : IsSelfAdjoint a) :
    posCfc (fun t => f t - g t) a = posCfc f a - posCfc g a := by
  unfold posCfc
  have hnorm : IsStarNormal a := ha.isStarNormal
  rw [← cfc_sub (R := ℂ) _ _ a (posCfc_contOn f hf a) (posCfc_contOn g hg a)]
  exact cfc_congr fun z _ => by simp

omit [PartialOrder A] [StarOrderedRing A] in
lemma posCfc_mul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : A}
    (ha : IsSelfAdjoint a) :
    posCfc (fun t => f t * g t) a = posCfc f a * posCfc g a := by
  unfold posCfc
  have hnorm : IsStarNormal a := ha.isStarNormal
  rw [← cfc_mul (R := ℂ) _ _ a (posCfc_contOn f hf a) (posCfc_contOn g hg a)]
  exact cfc_congr fun z _ => by simp

omit [PartialOrder A] [StarOrderedRing A] in
lemma posCfc_smul (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {a : A} (ha : IsSelfAdjoint a) :
    posCfc (fun t => c * f t) a = (c : ℂ) • posCfc f a := by
  unfold posCfc
  have hnorm : IsStarNormal a := ha.isStarNormal
  rw [← cfc_const_mul (R := ℂ) (c : ℂ) _ a (posCfc_contOn f hf a)]
  exact cfc_congr fun z _ => by simp

omit [PartialOrder A] [StarOrderedRing A] in
lemma posCfc_const (c : ℝ) {a : A} (ha : IsSelfAdjoint a) :
    posCfc (fun _ => c) a = (c : ℂ) • (1 : A) := by
  unfold posCfc
  have hnorm : IsStarNormal a := ha.isStarNormal
  rw [cfc_const (R := ℂ) (c : ℂ) a, Algebra.algebraMap_eq_smul_one]

omit [PartialOrder A] [StarOrderedRing A] in
lemma posCfc_id {a : A} (ha : IsSelfAdjoint a) : posCfc id a = a := by
  unfold posCfc
  have hnorm : IsStarNormal a := ha.isStarNormal
  calc cfc (fun z : ℂ => (z.re : ℂ)) a = cfc (id : ℂ → ℂ) a :=
        cfc_congr fun z hz => (ha.mem_spectrum_eq_re hz).symm
    _ = a := cfc_id' ℂ a

lemma posCfc_max_zero {a : A} (ha : 0 ≤ a) : posCfc (fun t => max t 0) a = a := by
  calc posCfc (fun t => max t 0) a = posCfc id a := by
        unfold posCfc
        have hnorm : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
        refine cfc_congr fun z hz => ?_
        have hz' := (Complex.nonneg_iff.mp (spectrum_nonneg_of_nonneg ha hz)).1
        simp [max_eq_left hz']
    _ = a := posCfc_id ha.isSelfAdjoint

lemma posCfc_le_posCfc {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : A}
    (ha : IsSelfAdjoint a) (hfg : ∀ z ∈ spectrum ℂ a, f z.re ≤ g z.re) :
    posCfc f a ≤ posCfc g a := by
  unfold posCfc
  have hnorm : IsStarNormal a := ha.isStarNormal
  exact cfc_mono (R := ℂ) (fun z hz => Complex.real_le_real.mpr (hfg z hz))
    (posCfc_contOn f hf a) (posCfc_contOn g hg a)

lemma posCfc_le_posCfc_of_nonneg {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : A}
    (ha : 0 ≤ a) (hfg : ∀ t : ℝ, 0 ≤ t → f t ≤ g t) :
    posCfc f a ≤ posCfc g a :=
  posCfc_le_posCfc hf hg ha.isSelfAdjoint fun z hz =>
    hfg z.re (Complex.nonneg_iff.mp (spectrum_nonneg_of_nonneg ha hz)).1

omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_posCfc_le {f : ℝ → ℝ} {a : A} {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ z ∈ spectrum ℂ a, |f z.re| ≤ c) :
    ‖posCfc f a‖ ≤ c := by
  unfold posCfc
  exact norm_cfc_le (𝕜 := ℂ) hc fun z hz => by simpa [Complex.norm_real] using hbound z hz

lemma isSelfAdjoint_le_norm_smul_one {a : A} (ha : IsSelfAdjoint a) :
    a ≤ (‖a‖ : ℂ) • (1 : A) := by
  calc a = posCfc id a := (posCfc_id ha).symm
    _ ≤ posCfc (fun _ => ‖a‖) a :=
        posCfc_le_posCfc continuous_id continuous_const ha fun z hz =>
          (le_abs_self _).trans ((Complex.abs_re_le_norm z).trans (spectrum_norm_le hz))
    _ = (‖a‖ : ℂ) • (1 : A) := posCfc_const ‖a‖ ha

lemma neg_norm_smul_one_le_isSelfAdjoint {a : A} (ha : IsSelfAdjoint a) :
    ((-‖a‖ : ℝ) : ℂ) • (1 : A) ≤ a := by
  calc ((-‖a‖ : ℝ) : ℂ) • (1 : A) = posCfc (fun _ => -‖a‖) a := (posCfc_const (-‖a‖) ha).symm
    _ ≤ posCfc id a :=
        posCfc_le_posCfc continuous_const continuous_id ha fun z hz => by
          have h2 : |z.re| ≤ ‖a‖ := (Complex.abs_re_le_norm z).trans (spectrum_norm_le hz)
          simpa using (abs_le.mp h2).1
    _ = a := posCfc_id ha

omit [PartialOrder A] [StarOrderedRing A] in
lemma posCfc_commute {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : A}
    (ha : IsSelfAdjoint a) :
    posCfc f a * posCfc g a = posCfc g a * posCfc f a := by
  rw [← posCfc_mul hf hg ha, ← posCfc_mul hg hf ha]; congr 1; ext t; ring

omit [PartialOrder A] [StarOrderedRing A] in
lemma posCfc_commute_self {f : ℝ → ℝ} (hf : Continuous f) {a : A} (ha : IsSelfAdjoint a) :
    posCfc f a * a = a * posCfc f a := by
  calc posCfc f a * a = posCfc f a * posCfc id a := by rw [posCfc_id ha]
    _ = posCfc id a * posCfc f a := posCfc_commute hf continuous_id ha
    _ = a * posCfc f a := by rw [posCfc_id ha]

/-! #### A.2. Commutative Closed *-Subalgebras and Basic 1-Quasitrace Properties -/

def commStarSubalgebra (S : Set A) : StarSubalgebra ℂ A :=
  (StarAlgebra.adjoin ℂ S).topologicalClosure

omit [PartialOrder A] [StarOrderedRing A] in
lemma isClosed_commStarSubalgebra (S : Set A) :
    IsClosed (commStarSubalgebra S : Set A) :=
  StarSubalgebra.isClosed_topologicalClosure _

omit [PartialOrder A] [StarOrderedRing A] in
lemma commStarSubalgebra_comm {S : Set A} (hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hstar : ∀ x ∈ S, star x ∈ S) :
    ∀ x y : commStarSubalgebra S, x * y = y * x := by
  have hsub1 : StarAlgebra.adjoin ℂ S ≤ StarSubalgebra.centralizer ℂ S := by
    rw [StarAlgebra.adjoin_le_iff]
    intro x hx y hy
    rcases hy with hy | hy
    · exact hcomm y hy x hx
    · have hyS : y ∈ S := by rw [← star_star y]; exact hstar (star y) hy
      exact hcomm y hyS x hx
  have hsub2 : StarAlgebra.adjoin ℂ S ≤
      StarSubalgebra.centralizer ℂ (StarAlgebra.adjoin ℂ S : Set A) := by
    rw [StarAlgebra.adjoin_le_iff]
    intro x hx y hy
    rcases hy with hy | hy
    · exact (hsub1 hy x (Or.inl hx)).symm
    · have hyA : y ∈ StarAlgebra.adjoin ℂ S := by
        rw [← star_star y]; exact star_mem hy
      exact (hsub1 hyA x (Or.inl hx)).symm
  have hadj_comm : ∀ x ∈ (StarAlgebra.adjoin ℂ S : Set A),
      ∀ y ∈ (StarAlgebra.adjoin ℂ S : Set A), x * y = y * x :=
    fun x hx y hy => hsub2 hy x (Or.inl hx)
  intro ⟨x, hx⟩ ⟨y, hy⟩
  apply Subtype.ext
  change x * y = y * x
  have hcl1 : ∀ a ∈ (StarAlgebra.adjoin ℂ S : Set A), ∀ b ∈ (commStarSubalgebra S : Set A),
      a * b = b * a := fun a ha b hb =>
    closure_minimal (fun z hz => hadj_comm a ha z hz)
      (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) hb
  exact closure_minimal (fun z hz => hcl1 z hz y hy)
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hx

omit [PartialOrder A] [StarOrderedRing A] in
lemma mem_commStarSubalgebra {S : Set A} {x : A} (hx : x ∈ S) :
    x ∈ commStarSubalgebra S :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ S hx)

omit [PartialOrder A] [StarOrderedRing A] in
lemma isQuasitrace_add_of_commute {τ : A → ℂ} (hτ : IsQuasitrace τ) {a b : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hcomm : a * b = b * a) :
    τ (a + b) = τ a + τ b := by
  let S : Set A := {a, b}
  have hS_comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact hcomm
    · exact hcomm.symm
    · rfl
  have hS_star : ∀ x ∈ S, star x ∈ S := by
    intro x hx
    rcases hx with rfl | rfl
    · exact Or.inl ha.star_eq
    · exact Or.inr hb.star_eq
  have hlin := hτ.2.2.2 (commStarSubalgebra S) (isClosed_commStarSubalgebra S)
    (commStarSubalgebra_comm hS_comm hS_star)
  exact hlin.1 ⟨a, mem_commStarSubalgebra (Or.inl rfl)⟩ ⟨b, mem_commStarSubalgebra (Or.inr rfl)⟩

omit [PartialOrder A] [StarOrderedRing A] in
lemma isQuasitrace_smul_sa {τ : A → ℂ} (hτ : IsQuasitrace τ) (c : ℂ) {a : A}
    (ha : IsSelfAdjoint a) :
    τ (c • a) = c * τ a := by
  let S : Set A := {a}
  have hS_comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := fun x hx y hy => by
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  have hS_star : ∀ x ∈ S, star x ∈ S := fun x hx => by
    rw [Set.mem_singleton_iff.mp hx, ha.star_eq]; exact Set.mem_singleton a
  have hlin := hτ.2.2.2 (commStarSubalgebra S) (isClosed_commStarSubalgebra S)
    (commStarSubalgebra_comm hS_comm hS_star)
  exact hlin.2 c ⟨a, mem_commStarSubalgebra rfl⟩

omit [PartialOrder A] [StarOrderedRing A] in
lemma isQuasitrace_zero {τ : A → ℂ} (hτ : IsQuasitrace τ) : τ 0 = 0 := by
  simpa using isQuasitrace_smul_sa hτ 0 (IsSelfAdjoint.zero A)

omit [PartialOrder A] [StarOrderedRing A] in
lemma isQuasitrace_sub_of_commute {τ : A → ℂ} (hτ : IsQuasitrace τ) {a b : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hcomm : a * b = b * a) :
    τ (a - b) = τ a - τ b := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ b]
  have hnb : IsSelfAdjoint ((-1 : ℂ) • b) := by rw [IsSelfAdjoint, star_smul, hb.star_eq]; simp
  have hcomm' : a * ((-1 : ℂ) • b) = ((-1 : ℂ) • b) * a := by rw [mul_smul_comm, smul_mul_assoc, hcomm]
  rw [isQuasitrace_add_of_commute hτ ha hnb hcomm', isQuasitrace_smul_sa hτ (-1) hb]; ring

omit [PartialOrder A] [StarOrderedRing A] in
lemma isQuasitrace_sum_of_commute {τ : A → ℂ} (hτ : IsQuasitrace τ) {ι : Type*}
    (s : Finset ι) (f : ι → A)
    (hsa : ∀ i ∈ s, IsSelfAdjoint (f i))
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, f i * f j = f j * f i) :
    τ (∑ i ∈ s, f i) = ∑ i ∈ s, τ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isQuasitrace_zero hτ]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsa_a := hsa a (Finset.mem_insert_self a s')
    have hsa_s := isSelfAdjoint_sum s' f fun i hi => hsa i (Finset.mem_insert_of_mem hi)
    have hcomm_as : f a * (∑ i ∈ s', f i) = (∑ i ∈ s', f i) * f a := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi =>
        hcomm a (Finset.mem_insert_self a s') i (Finset.mem_insert_of_mem hi)
    rw [isQuasitrace_add_of_commute hτ hsa_a hsa_s hcomm_as,
      ih (fun i hi => hsa i (Finset.mem_insert_of_mem hi))
         (fun i hi j hj => hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

lemma isQuasitrace_nonneg_of_nonneg {τ : A → ℂ} (hτ : IsQuasitrace τ) {a : A} (ha : 0 ≤ a) :
    0 ≤ τ a := by
  rw [← posCfc_sqrt_mul_self ha]; exact hτ.2.1 _

lemma isQuasitrace_re_nonneg_of_nonneg {τ : A → ℂ} (hτ : IsQuasitrace τ) {a : A} (ha : 0 ≤ a) :
    0 ≤ (τ a).re :=
  (Complex.nonneg_iff.mp (isQuasitrace_nonneg_of_nonneg hτ ha)).1

lemma isQuasitrace_im_eq_zero_of_nonneg {τ : A → ℂ} (hτ : IsQuasitrace τ) {a : A} (ha : 0 ≤ a) :
    (τ a).im = 0 :=
  (Complex.nonneg_iff.mp (isQuasitrace_nonneg_of_nonneg hτ ha)).2.symm

lemma isSelfAdjoint_split_pos_neg {a : A} (ha : IsSelfAdjoint a) :
    0 ≤ posCfc (fun t => max t 0) a ∧
    0 ≤ posCfc (fun t => max (-t) 0) a ∧
    a = posCfc (fun t => max t 0) a - posCfc (fun t => max (-t) 0) a := by
  have hnorm : IsStarNormal a := ha.isStarNormal
  refine ⟨?_, ?_, ?_⟩
  · unfold posCfc; exact cfc_nonneg (R := ℂ) fun z _ => Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
  · unfold posCfc; exact cfc_nonneg (R := ℂ) fun z _ => Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
  · calc a = posCfc id a := (posCfc_id ha).symm
      _ = posCfc (fun t => max t 0 - max (-t) 0) a := by
            congr 1; ext t
            rcases le_total 0 t with h | h
            · rw [max_eq_left h, max_eq_right (by linarith)]; simp
            · rw [max_eq_right h, max_eq_left (by linarith)]; simp
      _ = posCfc (fun t => max t 0) a - posCfc (fun t => max (-t) 0) a :=
            posCfc_sub (continuous_id.max continuous_const) (continuous_neg.max continuous_const) ha

lemma isQuasitrace_real_of_isSelfAdjoint {τ : A → ℂ} (hτ : IsQuasitrace τ) {a : A}
    (ha : IsSelfAdjoint a) : (τ a).im = 0 := by
  obtain ⟨hap, ham, hsplit⟩ := isSelfAdjoint_split_pos_neg ha
  have hcomm : posCfc (fun t => max t 0) a * posCfc (fun t => max (-t) 0) a =
      posCfc (fun t => max (-t) 0) a * posCfc (fun t => max t 0) a :=
    posCfc_commute (continuous_id.max continuous_const) (continuous_neg.max continuous_const) ha
  rw [hsplit, isQuasitrace_sub_of_commute hτ hap.isSelfAdjoint ham.isSelfAdjoint hcomm]
  simp [isQuasitrace_im_eq_zero_of_nonneg hτ hap, isQuasitrace_im_eq_zero_of_nonneg hτ ham]

lemma isQuasitrace_le_of_commute {τ : A → ℂ} (hτ : IsQuasitrace τ) {a b : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hcomm : a * b = b * a) (hle : a ≤ b) :
    (τ a).re ≤ (τ b).re := by
  have h0 : 0 ≤ (τ (b - a)).re := isQuasitrace_re_nonneg_of_nonneg hτ (sub_nonneg.mpr hle)
  rw [isQuasitrace_sub_of_commute hτ hb ha hcomm.symm, Complex.sub_re] at h0
  linarith

lemma isQuasitrace_unitary_conj_of_nonneg {τ : A → ℂ} (hτ : IsQuasitrace τ) {u : A}
    (hu2 : u * star u = 1) {p : A} (hp : 0 ≤ p) :
    τ (star u * p * u) = τ p := by
  let s := posCfc (fun t => Real.sqrt (max t 0)) p
  have hs : star s * s = p := posCfc_sqrt_mul_self hp
  have h1 : star u * p * u = star (s * u) * (s * u) := by
    calc star u * p * u = star u * (star s * s) * u := by rw [hs]
      _ = (star u * star s) * (s * u) := by noncomm_ring
      _ = star (s * u) * (s * u) := by rw [star_mul]
  calc τ (star u * p * u) = τ (star (s * u) * (s * u)) := by rw [h1]
    _ = τ ((s * u) * star (s * u)) := hτ.1 (s * u)
    _ = τ (s * (u * star u) * star s) := by rw [star_mul]; noncomm_ring
    _ = τ (s * star s) := by rw [hu2, mul_one]
    _ = τ (star s * s) := (hτ.1 s).symm
    _ = τ p := by rw [hs]

lemma isQuasitrace_unitary_conj {τ : A → ℂ} (hτ : IsQuasitrace τ) {u : A}
    (hu2 : u * star u = 1) {a : A} (ha : IsSelfAdjoint a) :
    τ (star u * a * u) = τ a := by
  obtain ⟨hap, ham, hsplit⟩ := isSelfAdjoint_split_pos_neg ha
  set ap := posCfc (fun t => max t 0) a
  set am := posCfc (fun t => max (-t) 0) a
  have hcomm : ap * am = am * ap :=
    posCfc_commute (continuous_id.max continuous_const) (continuous_neg.max continuous_const) ha
  have hconj_split : star u * a * u = star u * ap * u - star u * am * u := by
    calc star u * a * u = star u * (ap - am) * u := by rw [hsplit]
      _ = star u * ap * u - star u * am * u := by rw [mul_sub, sub_mul]
  have hconj_comm : (star u * ap * u) * (star u * am * u) =
      (star u * am * u) * (star u * ap * u) := by
    calc (star u * ap * u) * (star u * am * u)
        = star u * ap * (u * star u) * am * u := by noncomm_ring
      _ = star u * (ap * am) * u := by rw [hu2]; noncomm_ring
      _ = star u * (am * ap) * u := by rw [hcomm]
      _ = star u * am * (u * star u) * ap * u := by rw [hu2]; noncomm_ring
      _ = (star u * am * u) * (star u * ap * u) := by noncomm_ring
  have hsa_p : IsSelfAdjoint (star u * ap * u) := by
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, hap.isSelfAdjoint.star_eq, mul_assoc]
  have hsa_m : IsSelfAdjoint (star u * am * u) := by
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, ham.isSelfAdjoint.star_eq, mul_assoc]
  rw [hconj_split, isQuasitrace_sub_of_commute hτ hsa_p hsa_m hconj_comm,
    isQuasitrace_unitary_conj_of_nonneg hτ hu2 hap,
    isQuasitrace_unitary_conj_of_nonneg hτ hu2 ham,
    ← isQuasitrace_sub_of_commute hτ hap.isSelfAdjoint ham.isSelfAdjoint hcomm, ← hsplit]

/-! #### A.3. Core Lemma (Parametrized BH82 Lemma II.2.1 — Pure C*-Algebra CFC) -/

/-- Continuous piecewise-linear ramp: `0` on `(-∞, u]`, linear on `[u, v]`, `1` on `[v, ∞)`. -/
noncomputable def ramp (u v s : ℝ) : ℝ := min 1 (max 0 ((s - u) / (v - u)))

lemma continuous_ramp (u v : ℝ) : Continuous (ramp u v) :=
  continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))

lemma ramp_nonneg (u v s : ℝ) : 0 ≤ ramp u v s := le_min zero_le_one (le_max_left _ _)

lemma ramp_le_one (u v s : ℝ) : ramp u v s ≤ 1 := min_le_left _ _

lemma ramp_eq_zero {u v s : ℝ} (huv : u < v) (hs : s ≤ u) : ramp u v s = 0 := by
  unfold ramp
  have h1 : (s - u) / (v - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_left h1, min_eq_right zero_le_one]

lemma ramp_eq_one {u v s : ℝ} (huv : u < v) (hs : v ≤ s) : ramp u v s = 1 := by
  unfold ramp
  have h1 : 1 ≤ (s - u) / (v - u) := (one_le_div (by linarith)).mpr (by linarith)
  rw [max_eq_right (le_trans zero_le_one h1), min_eq_left h1]

lemma ramp_mul_ramp_eq {u₁ v₁ u₂ v₂ s : ℝ} (h1 : u₁ < v₁) (h2 : v₁ ≤ u₂) (h3 : u₂ < v₂) :
    ramp u₁ v₁ s * ramp u₂ v₂ s = ramp u₂ v₂ s := by
  rcases le_total s u₂ with h | h
  · rw [ramp_eq_zero h3 h, mul_zero]
  · rw [ramp_eq_one h1 (le_trans h2 h), one_mul]

/-- Key C*-norm bound from `w^2 ≤ δ⁻¹ q`: `‖w * φ(q) * w‖ ≤ δ⁻¹ * C` when `0 ≤ u * φ(u) ≤ C`. -/
lemma norm_conj_posCfc_le {w q : A} {δ : ℝ} (hδ : 0 < δ) (hw : IsSelfAdjoint w)
    (hq : 0 ≤ q) (hww : w * w ≤ ((δ⁻¹ : ℝ) : ℂ) • q)
    {φ : ℝ → ℝ} (hcφ : Continuous φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ u, 0 ≤ u → u * φ u ≤ C) :
    ‖w * posCfc φ q * w‖ ≤ δ⁻¹ * C := by
  let φs : ℝ → ℝ := fun u => Real.sqrt (φ u)
  have hcφs : Continuous φs := Real.continuous_sqrt.comp hcφ
  have hφs_sa : IsSelfAdjoint (posCfc φs q) := posCfc_isSelfAdjoint hq.isSelfAdjoint
  have hφs_sq : posCfc φs q * posCfc φs q = posCfc φ q := by
    rw [← posCfc_mul hcφs hcφs hq.isSelfAdjoint]
    congr 1; ext u; exact Real.mul_self_sqrt (hφ_nn u)
  have h1 : ‖w * posCfc φ q * w‖ = ‖posCfc φs q * (w * w) * posCfc φs q‖ := by
    have ha1 : w * posCfc φ q * w = (w * posCfc φs q) * star (w * posCfc φs q) := by
      rw [star_mul, hw.star_eq, hφs_sa.star_eq]
      calc w * posCfc φ q * w = w * (posCfc φs q * posCfc φs q) * w := by rw [hφs_sq]
        _ = (w * posCfc φs q) * (posCfc φs q * w) := by noncomm_ring
    have ha2 : star (w * posCfc φs q) * (w * posCfc φs q) =
        posCfc φs q * (w * w) * posCfc φs q := by
      rw [star_mul, hw.star_eq, hφs_sa.star_eq]; noncomm_ring
    rw [ha1, norm_mul_star_self, ha2]
  have h2 : posCfc φs q * (w * w) * posCfc φs q ≤
      ((δ⁻¹ : ℝ) : ℂ) • (posCfc φs q * q * posCfc φs q) := by
    have h := conjugate_le_conjugate hww (posCfc φs q)
    rwa [hφs_sa.star_eq, mul_smul_comm, smul_mul_assoc] at h
  have h3 : 0 ≤ posCfc φs q * (w * w) * posCfc φs q := by
    have hww_nn : 0 ≤ w * w := by nth_rw 1 [← hw.star_eq]; exact star_mul_self_nonneg w
    have := star_mul_mul_nonneg hww_nn (posCfc φs q)
    rwa [hφs_sa.star_eq] at this
  have hle := CStarAlgebra.norm_le_norm_of_le_of_nonneg h2 h3
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)] at hle
  have hmid : posCfc φs q * q * posCfc φs q = posCfc (fun u => max u 0 * φ u) q := by
    rw [posCfc_commute_self hcφs hq.isSelfAdjoint, mul_assoc, hφs_sq]
    calc q * posCfc φ q = posCfc (fun u => max u 0) q * posCfc φ q := by rw [posCfc_max_zero hq]
      _ = posCfc (fun u => max u 0 * φ u) q :=
          (posCfc_mul (continuous_id.max continuous_const) hcφ hq.isSelfAdjoint).symm
  rw [h1]
  refine le_trans hle ?_
  rw [hmid]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
  refine norm_posCfc_le hC fun z hz => ?_
  have hz' : 0 ≤ z.re := (Complex.nonneg_iff.mp (spectrum_nonneg_of_nonneg hq hz)).1
  rw [max_eq_left hz', abs_of_nonneg (mul_nonneg hz' (hφ_nn z.re))]
  exact hbound z.re hz'

/-- Elementary scalar bound used to prove Cauchy convergence of the approximate polar factor. -/
lemma scalar_cauchy_bound {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b) :
    u * (u * ((Real.sqrt (u + a))⁻¹ - (Real.sqrt (u + b))⁻¹) ^ 2) ≤ max a b := by
  have hsa : 0 < Real.sqrt (u + a) := Real.sqrt_pos.mpr (by linarith)
  have hsb : 0 < Real.sqrt (u + b) := Real.sqrt_pos.mpr (by linarith)
  have hdiff : |(Real.sqrt (u + a))⁻¹ - (Real.sqrt (u + b))⁻¹| =
      |b - a| / (Real.sqrt (u + a) * Real.sqrt (u + b) * (Real.sqrt (u + a) + Real.sqrt (u + b))) := by
    have h1 : (Real.sqrt (u + a))⁻¹ - (Real.sqrt (u + b))⁻¹ =
        (b - a) / (Real.sqrt (u + a) * Real.sqrt (u + b) * (Real.sqrt (u + a) + Real.sqrt (u + b))) := by
      have hsq : (Real.sqrt (u + b) - Real.sqrt (u + a)) * (Real.sqrt (u + a) + Real.sqrt (u + b)) = b - a := by
        nlinarith [Real.mul_self_sqrt (show 0 ≤ u + a by linarith),
                   Real.mul_self_sqrt (show 0 ≤ u + b by linarith)]
      field_simp [hsa.ne', hsb.ne', (add_pos hsa hsb).ne']
      linarith
    rw [h1, abs_div, abs_of_pos (mul_pos (mul_pos hsa hsb) (add_pos hsa hsb))]
  have hu_le : u ≤ Real.sqrt (u + a) * Real.sqrt (u + b) := by
    have hsq : u ^ 2 ≤ (Real.sqrt (u + a) * Real.sqrt (u + b)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [mul_nonneg hsa.le hsb.le]
  have hab_le : |b - a| ≤ max a b := by
    rw [abs_le]; constructor <;> [linarith [le_max_left a b]; linarith [le_max_right a b]]
  have hdenom : Real.sqrt (max a b) ≤ Real.sqrt (u + a) + Real.sqrt (u + b) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.sqrt_le_sqrt (show b ≤ u + b by linarith)]
    · rw [max_eq_left h]; linarith [Real.sqrt_le_sqrt (show a ≤ u + a by linarith)]
  have hstep : u * |(Real.sqrt (u + a))⁻¹ - (Real.sqrt (u + b))⁻¹| ≤ Real.sqrt (max a b) := by
    rw [hdiff]
    have hpos1 : 0 < Real.sqrt (u + a) * Real.sqrt (u + b) := mul_pos hsa hsb
    have hposm : 0 < Real.sqrt (max a b) := Real.sqrt_pos.mpr (lt_of_lt_of_le ha (le_max_left a b))
    calc u * (|b - a| / (Real.sqrt (u + a) * Real.sqrt (u + b) * (Real.sqrt (u + a) + Real.sqrt (u + b))))
        = (u / (Real.sqrt (u + a) * Real.sqrt (u + b))) * (|b - a| / (Real.sqrt (u + a) + Real.sqrt (u + b))) := by
            field_simp [hsa.ne', hsb.ne', (add_pos hsa hsb).ne']
      _ ≤ 1 * (max a b / Real.sqrt (max a b)) := by
            apply mul_le_mul ((div_le_one hpos1).mpr hu_le)
              (div_le_div₀ (le_trans ha.le (le_max_left a b)) hab_le hposm hdenom)
              (by positivity) zero_le_one
      _ = Real.sqrt (max a b) := by
            rw [one_mul, div_eq_iff hposm.ne', Real.mul_self_sqrt (le_trans ha.le (le_max_left a b))]
  have hsq2 : (u * |(Real.sqrt (u + a))⁻¹ - (Real.sqrt (u + b))⁻¹|) ^ 2 ≤ max a b := by
    calc (u * |(Real.sqrt (u + a))⁻¹ - (Real.sqrt (u + b))⁻¹|) ^ 2
        ≤ (Real.sqrt (max a b)) ^ 2 := by
            have hnn : 0 ≤ u * |(Real.sqrt (u + a))⁻¹ - (Real.sqrt (u + b))⁻¹| :=
              mul_nonneg hu (abs_nonneg _)
            nlinarith
      _ = max a b := Real.sq_sqrt (le_trans ha.le (le_max_left a b))
  have heq : u * (u * ((Real.sqrt (u + a))⁻¹ - (Real.sqrt (u + b))⁻¹) ^ 2) =
      (u * |(Real.sqrt (u + a))⁻¹ - (Real.sqrt (u + b))⁻¹|) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  linarith

/-- Parametrized BH82 Lemma II.2.1 via pure C*-algebra continuous functional calculus. -/
lemma exists_factor_ramp_le {a b : A} (ha : 0 ≤ a) (hab : a ≤ b) {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ x : A,
      star x * x = posCfc (ramp (t + ε / 2) (t + ε)) a ∧
      posCfc (ramp (t + ε / 16) (t + ε / 8)) b * x = x := by
  have hb : 0 ≤ b := le_trans ha hab
  let r : A := posCfc (ramp (t + ε / 2) (t + ε)) a
  let w : A := posCfc (fun s => Real.sqrt (ramp (t + ε / 2) (t + ε) s)) a
  let r₀ : A := posCfc (ramp (t + 3 * ε / 8) (t + ε / 2)) a
  let e : A := posCfc (ramp (t + ε / 8) (t + ε / 4)) b
  let e' : A := posCfc (ramp (t + ε / 16) (t + ε / 8)) b
  let h : A := posCfc (fun s => 1 - (ramp (t + ε / 8) (t + ε / 4) s) ^ 2) b
  let h_sqrt : A := posCfc (fun s => Real.sqrt (1 - (ramp (t + ε / 8) (t + ε / 4) s) ^ 2)) b
  have hcw : Continuous (fun s => Real.sqrt (ramp (t + ε / 2) (t + ε) s)) :=
    Real.continuous_sqrt.comp (continuous_ramp _ _)
  have hch : Continuous (fun s => 1 - (ramp (t + ε / 8) (t + ε / 4) s) ^ 2) :=
    continuous_const.sub ((continuous_ramp _ _).pow 2)
  have hchs : Continuous (fun s => Real.sqrt (1 - (ramp (t + ε / 8) (t + ε / 4) s) ^ 2)) :=
    Real.continuous_sqrt.comp hch
  have hw_sa : IsSelfAdjoint w := posCfc_isSelfAdjoint ha.isSelfAdjoint
  have hr₀_sa : IsSelfAdjoint r₀ := posCfc_isSelfAdjoint ha.isSelfAdjoint
  have he_sa : IsSelfAdjoint e := posCfc_isSelfAdjoint hb.isSelfAdjoint
  have hhs_sa : IsSelfAdjoint h_sqrt := posCfc_isSelfAdjoint hb.isSelfAdjoint
  have hww : w * w = r := by
    dsimp only [w, r]; rw [← posCfc_mul hcw hcw ha.isSelfAdjoint]
    congr 1; ext s; exact Real.mul_self_sqrt (ramp_nonneg _ _ s)
  have hr₀w : r₀ * w = w := by
    dsimp only [r₀, w]; rw [← posCfc_mul (continuous_ramp _ _) hcw ha.isSelfAdjoint]
    congr 1; ext s
    rcases le_total s (t + ε / 2) with hs | hs
    · rw [ramp_eq_zero (by linarith) hs, Real.sqrt_zero, mul_zero]
    · rw [ramp_eq_one (by linarith) hs, one_mul]
  have hwr₀ : w * r₀ = w := by
    have := congrArg star hr₀w; rwa [star_mul, hw_sa.star_eq, hr₀_sa.star_eq] at this
  have he'e : e' * e = e := by
    dsimp only [e', e]; rw [← posCfc_mul (continuous_ramp _ _) (continuous_ramp _ _) hb.isSelfAdjoint]
    congr 1; ext s; exact ramp_mul_ramp_eq (by linarith) (by linarith) (by linarith)
  have hh_eq : h = 1 - e * e := by
    have h1 : (1 : A) = posCfc (fun _ => 1) b := by rw [posCfc_const 1 hb.isSelfAdjoint]; simp
    have hee : e * e = posCfc (fun s => (ramp (t + ε / 8) (t + ε / 4) s) ^ 2) b := by
      dsimp only [e]; rw [← posCfc_mul (continuous_ramp _ _) (continuous_ramp _ _) hb.isSelfAdjoint]
      congr 1; ext s; ring
    rw [h1, hee]
    exact posCfc_sub continuous_const ((continuous_ramp _ _).pow 2) hb.isSelfAdjoint
  have hhs_sq : h_sqrt * h_sqrt = h := by
    dsimp only [h_sqrt, h]; rw [← posCfc_mul hchs hchs hb.isSelfAdjoint]
    congr 1; ext s
    have h0 := ramp_nonneg (t + ε / 8) (t + ε / 4) s
    have h1 := ramp_le_one (t + ε / 8) (t + ε / 4) s
    exact Real.mul_self_sqrt (by nlinarith)
  have hr₀_le_b : ((t + 3 * ε / 8 : ℝ) : ℂ) • (r₀ * r₀) ≤ b := by
    refine le_trans ?_ hab
    have hr₀sq : ((t + 3 * ε / 8 : ℝ) : ℂ) • (r₀ * r₀) =
        posCfc (fun s => (t + 3 * ε / 8) * (ramp (t + 3 * ε / 8) (t + ε / 2) s) ^ 2) a := by
      have h1 : r₀ * r₀ = posCfc (fun s => (ramp (t + 3 * ε / 8) (t + ε / 2) s) ^ 2) a := by
        dsimp only [r₀]; rw [← posCfc_mul (continuous_ramp _ _) (continuous_ramp _ _) ha.isSelfAdjoint]
        congr 1; ext s; ring
      rw [h1]
      exact (posCfc_smul (t + 3 * ε / 8) ((continuous_ramp _ _).pow 2) ha.isSelfAdjoint).symm
    calc ((t + 3 * ε / 8 : ℝ) : ℂ) • (r₀ * r₀)
        = posCfc (fun s => (t + 3 * ε / 8) * (ramp (t + 3 * ε / 8) (t + ε / 2) s) ^ 2) a := hr₀sq
      _ ≤ posCfc id a :=
          posCfc_le_posCfc_of_nonneg
            (continuous_const.mul ((continuous_ramp _ _).pow 2) :
              Continuous fun s => (t + 3 * ε / 8) * (ramp (t + 3 * ε / 8) (t + ε / 2) s) ^ 2)
            continuous_id ha fun s hs => by
              dsimp only [Pi.mul_apply, id_eq]
              rcases le_total s (t + 3 * ε / 8) with hle | hge
              · rw [ramp_eq_zero (by linarith) hle]; simpa using hs
              · have h0 := ramp_nonneg (t + 3 * ε / 8) (t + ε / 2) s
                have h1 := ramp_le_one (t + 3 * ε / 8) (t + ε / 2) s
                have h2 : ramp (t + 3 * ε / 8) (t + ε / 2) s ^ 2 ≤ 1 := by nlinarith
                nlinarith
      _ = a := posCfc_id ha.isSelfAdjoint
  have hhb_le : h_sqrt * b * h_sqrt ≤ ((t + ε / 4 : ℝ) : ℂ) • (1 : A) := by
    have hmul : h_sqrt * b * h_sqrt =
        posCfc (fun s => s * (1 - (ramp (t + ε / 8) (t + ε / 4) s) ^ 2)) b := by
      rw [posCfc_commute_self hchs hb.isSelfAdjoint, mul_assoc, hhs_sq]
      calc b * h = posCfc id b * posCfc (fun s => 1 - (ramp (t + ε / 8) (t + ε / 4) s) ^ 2) b := by
            rw [posCfc_id hb.isSelfAdjoint]
        _ = posCfc (fun s => s * (1 - (ramp (t + ε / 8) (t + ε / 4) s) ^ 2)) b :=
            (posCfc_mul continuous_id hch hb.isSelfAdjoint).symm
    rw [hmul, ← posCfc_const (t + ε / 4) hb.isSelfAdjoint]
    refine posCfc_le_posCfc_of_nonneg (by fun_prop) continuous_const hb fun s hs => ?_
    have h0 := ramp_nonneg (t + ε / 8) (t + ε / 4) s
    have h1 := ramp_le_one (t + ε / 8) (t + ε / 4) s
    rcases le_total s (t + ε / 4) with hle | hge
    · nlinarith
    · rw [ramp_eq_one (by linarith) hge]; linarith
  let γ : ℝ := (t + ε / 4) / (t + 3 * ε / 8)
  have hdenom_pos : 0 < t + 3 * ε / 8 := by linarith
  have hγ_pos : 0 < γ := div_pos (by linarith) hdenom_pos
  have hγ_lt_one : γ < 1 := (div_lt_one hdenom_pos).mpr (by linarith)
  have hconj2 : h_sqrt * (r₀ * r₀) * h_sqrt ≤ (γ : ℂ) • (1 : A) := by
    have h1 := conjugate_le_conjugate hr₀_le_b h_sqrt
    rw [hhs_sa.star_eq, mul_smul_comm, smul_mul_assoc] at h1
    have h2 := smul_le_smul_of_nonneg (inv_nonneg.mpr hdenom_pos.le) (le_trans h1 hhb_le)
    rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hdenom_pos.ne', Complex.ofReal_one, one_smul, inv_mul_eq_div] at h2
    exact h2
  have hnorm_rh : ‖r₀ * h * r₀‖ ≤ γ := by
    have h1 : r₀ * h * r₀ = (r₀ * h_sqrt) * star (r₀ * h_sqrt) := by
      rw [star_mul, hr₀_sa.star_eq, hhs_sa.star_eq]
      calc r₀ * h * r₀ = r₀ * (h_sqrt * h_sqrt) * r₀ := by rw [hhs_sq]
        _ = (r₀ * h_sqrt) * (h_sqrt * r₀) := by noncomm_ring
    have h3 : star (r₀ * h_sqrt) * (r₀ * h_sqrt) = h_sqrt * (r₀ * r₀) * h_sqrt := by
      rw [star_mul, hr₀_sa.star_eq, hhs_sa.star_eq]; noncomm_ring
    rw [h1, norm_mul_star_self, h3]
    have hnn : 0 ≤ h_sqrt * (r₀ * r₀) * h_sqrt := by rw [← h3]; exact star_mul_self_nonneg _
    have hle := CStarAlgebra.norm_le_norm_of_le_of_nonneg hconj2 hnn
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le] at hle
    exact le_trans hle (mul_le_of_le_one_right hγ_pos.le norm_one_le_one)
  have hrhr_le : r₀ * h * r₀ ≤ (γ : ℂ) • (1 : A) := by
    have hsa_rh : IsSelfAdjoint (r₀ * h * r₀) := by
      have hh_sa : IsSelfAdjoint h := posCfc_isSelfAdjoint hb.isSelfAdjoint
      rw [IsSelfAdjoint, star_mul, star_mul, hr₀_sa.star_eq, hh_sa.star_eq, mul_assoc]
    exact le_trans (isSelfAdjoint_le_norm_smul_one hsa_rh) (smul_one_le_smul_one hnorm_rh)
  have hwhw_le : w * h * w ≤ (γ : ℂ) • (w * w) := by
    have h1 := conjugate_le_conjugate hrhr_le w
    rw [hw_sa.star_eq, mul_smul_comm, smul_mul_assoc, mul_one] at h1
    have h2 : w * (r₀ * h * r₀) * w = w * h * w := by
      calc w * (r₀ * h * r₀) * w = (w * r₀) * h * (r₀ * w) := by noncomm_ring
        _ = w * h * w := by rw [hwr₀, hr₀w]
    rwa [h2] at h1
  let c : A := e * w
  let q : A := star c * c
  have hq_nn : 0 ≤ q := star_mul_self_nonneg c
  let δ : ℝ := 1 - γ
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hq_eq : q = w * w - w * h * w := by
    dsimp only [q, c]; rw [star_mul, he_sa.star_eq, hw_sa.star_eq]
    have hee : e * e = 1 - h := by rw [hh_eq]; abel
    calc w * e * (e * w) = w * (e * e) * w := by noncomm_ring
      _ = w * (1 - h) * w := by rw [hee]
      _ = w * w - w * h * w := by noncomm_ring
  have hδww_le_q : (δ : ℂ) • (w * w) ≤ q := by
    rw [hq_eq]
    have : (δ : ℂ) • (w * w) = w * w - (γ : ℂ) • (w * w) := by
      change ((1 - γ : ℝ) : ℂ) • (w * w) = _
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [this]; exact sub_le_sub_left hwhw_le _
  have hww_le_q : w * w ≤ ((δ⁻¹ : ℝ) : ℂ) • q := by
    have h1 := smul_le_smul_of_nonneg (inv_nonneg.mpr hδ_pos.le) hδww_le_q
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hδ_pos.ne',
      Complex.ofReal_one, one_smul] at h1
    exact h1
  let fn : ℕ → ℝ → ℝ := fun n u => (Real.sqrt (max u 0 + 1 / ((n : ℝ) + 1)))⁻¹
  have hfn_cont : ∀ n, Continuous (fn n) := fun n =>
    (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).inv₀
      fun u => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (le_max_right u 0)
        (one_div_pos.mpr (by positivity)))).ne'
  let xn : ℕ → A := fun n => c * posCfc (fn n) q * w
  have hxn_cauchy : CauchySeq xn := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (δ⁻¹ / η ^ 2)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    let g : ℝ → ℝ := fun u => fn n u - fn m u
    have hcg : Continuous g := (hfn_cont n).sub (hfn_cont m)
    let ψ : ℝ → ℝ := fun u => max u 0 * (g u) ^ 2
    have hcψ : Continuous ψ := (continuous_id.max continuous_const).mul (hcg.pow 2)
    have hdiff_eq : xn n - xn m = c * posCfc g q * w := by
      dsimp only [xn, g]; rw [posCfc_sub (hfn_cont n) (hfn_cont m) hq_nn.isSelfAdjoint]; noncomm_ring
    have hstar_diff : star (xn n - xn m) * (xn n - xn m) = w * posCfc ψ q * w := by
      rw [hdiff_eq, star_mul, star_mul, hw_sa.star_eq, (posCfc_isSelfAdjoint hq_nn.isSelfAdjoint).star_eq]
      have hmid : posCfc g q * (star c * c) * posCfc g q = posCfc ψ q := by
        calc posCfc g q * q * posCfc g q
            = posCfc g q * posCfc (fun u => max u 0) q * posCfc g q := by rw [posCfc_max_zero hq_nn]
          _ = posCfc (fun u => g u * max u 0) q * posCfc g q := by
                exact congrArg (· * posCfc g q) (posCfc_mul hcg (continuous_id.max continuous_const) hq_nn.isSelfAdjoint).symm
          _ = posCfc (fun u => g u * max u 0 * g u) q := by
                rw [← posCfc_mul (by fun_prop) hcg hq_nn.isSelfAdjoint]
          _ = posCfc ψ q := by congr 1; ext u; dsimp [ψ]; ring
      calc w * (posCfc g q * star c) * (c * posCfc g q * w)
          = w * (posCfc g q * (star c * c) * posCfc g q) * w := by noncomm_ring
        _ = w * posCfc ψ q * w := by rw [hmid]
    have hnorm_sq : ‖xn n - xn m‖ ^ 2 ≤ δ⁻¹ * max (1 / ((n : ℝ) + 1)) (1 / ((m : ℝ) + 1)) := by
      rw [sq, ← CStarRing.norm_star_mul_self, hstar_diff]
      refine norm_conj_posCfc_le hδ_pos hw_sa hq_nn hww_le_q hcψ
        (fun u => mul_nonneg (le_max_right _ _) (sq_nonneg _)) (by positivity) fun u hu => ?_
      simpa [ψ, g, fn, max_eq_left hu] using scalar_cauchy_bound hu
        (show 0 < 1 / ((n : ℝ) + 1) by positivity) (show 0 < 1 / ((m : ℝ) + 1) by positivity)
    have hmax_lt : δ⁻¹ * max (1 / ((n : ℝ) + 1)) (1 / ((m : ℝ) + 1)) < η ^ 2 := by
      have hn1 : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
      have hm1 : (N : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hm
      have h1 : 1 / ((n : ℝ) + 1) < η ^ 2 / δ⁻¹ := by
        rw [div_lt_div_iff₀ (by positivity) (inv_pos.mpr hδ_pos), one_mul]
        have : δ⁻¹ / η ^ 2 * η ^ 2 < ((n : ℝ) + 1) * η ^ 2 := by gcongr; exact lt_trans hN hn1
        rw [div_mul_cancel₀ _ (sq_pos_of_pos hη).ne'] at this; linarith
      have h2 : 1 / ((m : ℝ) + 1) < η ^ 2 / δ⁻¹ := by
        rw [div_lt_div_iff₀ (by positivity) (inv_pos.mpr hδ_pos), one_mul]
        have : δ⁻¹ / η ^ 2 * η ^ 2 < ((m : ℝ) + 1) * η ^ 2 := by gcongr; exact lt_trans hN hm1
        rw [div_mul_cancel₀ _ (sq_pos_of_pos hη).ne'] at this; linarith
      calc δ⁻¹ * max (1 / ((n : ℝ) + 1)) (1 / ((m : ℝ) + 1))
          < δ⁻¹ * (η ^ 2 / δ⁻¹) := by gcongr; exact max_lt h1 h2
        _ = η ^ 2 := mul_div_cancel₀ _ (inv_pos.mpr hδ_pos).ne'
    have hlt_sq : ‖xn n - xn m‖ ^ 2 < η ^ 2 := lt_of_le_of_lt hnorm_sq hmax_lt
    nlinarith [norm_nonneg (xn n - xn m)]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hxn_cauchy
  refine ⟨x, ?_, ?_⟩
  · have h_star_lim : Filter.Tendsto (fun n => star (xn n) * xn n) Filter.atTop (𝓝 (star x * x)) :=
      (continuous_star.tendsto x |>.comp hx).mul hx
    have h_diff_zero : Filter.Tendsto (fun n => ‖r - star (xn n) * xn n‖) Filter.atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ⁻¹)
      let ηf : ℝ → ℝ := fun u => (1 / ((n : ℝ) + 1)) / (max u 0 + 1 / ((n : ℝ) + 1))
      have hden_pos : ∀ u, 0 < max u 0 + 1 / ((n : ℝ) + 1) := fun u =>
        add_pos_of_nonneg_of_pos (le_max_right u 0) (one_div_pos.mpr (by positivity))
      have hcη : Continuous ηf :=
        continuous_const.div ((continuous_id.max continuous_const).add continuous_const)
          fun u => (hden_pos u).ne'
      have hsub_eq : r - star (xn n) * xn n = w * posCfc ηf q * w := by
        rw [← hww]
        have hst : star (xn n) * xn n =
            w * posCfc (fun u => max u 0 / (max u 0 + 1 / ((n : ℝ) + 1))) q * w := by
          dsimp only [xn]
          rw [star_mul, star_mul, hw_sa.star_eq, (posCfc_isSelfAdjoint hq_nn.isSelfAdjoint).star_eq]
          have hmid : posCfc (fn n) q * (star c * c) * posCfc (fn n) q =
              posCfc (fun u => max u 0 / (max u 0 + 1 / ((n : ℝ) + 1))) q := by
            calc posCfc (fn n) q * q * posCfc (fn n) q
                = posCfc (fn n) q * posCfc (fun u => max u 0) q * posCfc (fn n) q := by
                    rw [posCfc_max_zero hq_nn]
              _ = posCfc (fun u => fn n u * max u 0) q * posCfc (fn n) q := by
                    exact congrArg (· * posCfc (fn n) q) (posCfc_mul (hfn_cont n) (continuous_id.max continuous_const) hq_nn.isSelfAdjoint).symm
              _ = posCfc (fun u => fn n u * max u 0 * fn n u) q := by
                    rw [← posCfc_mul (by fun_prop) (hfn_cont n) hq_nn.isSelfAdjoint]
              _ = posCfc (fun u => max u 0 / (max u 0 + 1 / ((n : ℝ) + 1))) q := by
                    congr 1; ext u; dsimp [fn]
                    have hsq : (Real.sqrt (max u 0 + 1 / ((n : ℝ) + 1)))⁻¹ *
                        (Real.sqrt (max u 0 + 1 / ((n : ℝ) + 1)))⁻¹ = (max u 0 + 1 / ((n : ℝ) + 1))⁻¹ := by
                      rw [← mul_inv, Real.mul_self_sqrt (hden_pos u).le]
                    calc (Real.sqrt (max u 0 + 1 / ((n : ℝ) + 1)))⁻¹ * max u 0 *
                            (Real.sqrt (max u 0 + 1 / ((n : ℝ) + 1)))⁻¹
                        = max u 0 * ((Real.sqrt (max u 0 + 1 / ((n : ℝ) + 1)))⁻¹ *
                            (Real.sqrt (max u 0 + 1 / ((n : ℝ) + 1)))⁻¹) := by ring
                      _ = max u 0 / (max u 0 + 1 / ((n : ℝ) + 1)) := by rw [hsq, ← div_eq_mul_inv]
          calc w * (posCfc (fn n) q * star c) * (c * posCfc (fn n) q * w)
              = w * (posCfc (fn n) q * (star c * c) * posCfc (fn n) q) * w := by noncomm_ring
            _ = _ := by rw [hmid]
        rw [hst]
        have h1 : (1 : A) = posCfc (fun _ => 1) q := by rw [posCfc_const 1 hq_nn.isSelfAdjoint]; simp
        have hfrac_cont : Continuous (fun u : ℝ => max u 0 / (max u 0 + 1 / ((n : ℝ) + 1))) :=
          (continuous_id.max continuous_const).div
            ((continuous_id.max continuous_const).add continuous_const) fun u => (hden_pos u).ne'
        have hsub : (1 : A) - posCfc (fun u => max u 0 / (max u 0 + 1 / ((n : ℝ) + 1))) q =
            posCfc ηf q := by
          rw [h1, ← posCfc_sub continuous_const hfrac_cont hq_nn.isSelfAdjoint]
          congr 1; ext u; dsimp [ηf]
          field_simp [(hden_pos u).ne']; ring
        calc w * w - w * posCfc (fun u => max u 0 / (max u 0 + 1 / ((n : ℝ) + 1))) q * w
            = w * ((1 : A) - posCfc (fun u => max u 0 / (max u 0 + 1 / ((n : ℝ) + 1))) q) * w := by
                noncomm_ring
          _ = w * posCfc ηf q * w := by rw [hsub]
      rw [hsub_eq]
      refine norm_conj_posCfc_le hδ_pos hw_sa hq_nn hww_le_q hcη
        (fun u => div_nonneg (by positivity) (hden_pos u).le) (by positivity) fun u hu => ?_
      dsimp [ηf]; rw [max_eq_left hu]
      calc u * (1 / ((n : ℝ) + 1) / (u + 1 / ((n : ℝ) + 1)))
          = (u / (u + 1 / ((n : ℝ) + 1))) * (1 / ((n : ℝ) + 1)) := by ring
        _ ≤ 1 * (1 / ((n : ℝ) + 1)) := by
            gcongr; exact (div_le_one (by positivity)).mpr (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
        _ = ((n : ℝ) + 1)⁻¹ := by rw [one_mul, one_div]
    have h_eq_lim : Filter.Tendsto (fun n => star (xn n) * xn n) Filter.atTop (𝓝 r) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]; simpa [norm_sub_rev] using h_diff_zero
    exact tendsto_nhds_unique h_star_lim h_eq_lim
  · have h1 : Filter.Tendsto (fun n => e' * xn n) Filter.atTop (𝓝 (e' * x)) :=
      tendsto_const_nhds.mul hx
    have h2 : ∀ n, e' * xn n = xn n := fun n => by
      dsimp only [xn, c]
      calc e' * (e * w * posCfc (fn n) q * w) = (e' * e) * w * posCfc (fn n) q * w := by noncomm_ring
        _ = e * w * posCfc (fn n) q * w := by rw [he'e]
    simp_rw [h2] at h1
    exact tendsto_nhds_unique h1 hx

/-! #### A.4. Intrinsic Monotonicity and Lipschitz Continuity of Any 1-Quasitrace -/

lemma isQuasitrace_ramp_le {τ : A → ℂ} (hτ : IsQuasitrace τ) {a b : A}
    (ha : 0 ≤ a) (hab : a ≤ b) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    (τ (posCfc (ramp (t + ε / 2) (t + ε)) a)).re ≤
      (τ (posCfc (ramp (t + ε / 16) (t + ε / 8)) b)).re := by
  obtain ⟨x, hx1, hx2⟩ := exists_factor_ramp_le ha hab ht hε
  have hb : 0 ≤ b := le_trans ha hab
  let e' : A := posCfc (ramp (t + ε / 16) (t + ε / 8)) b
  have he'_nn : 0 ≤ e' := posCfc_nonneg (continuous_ramp _ _) (ramp_nonneg _ _) hb
  have he'_sa : IsSelfAdjoint e' := he'_nn.isSelfAdjoint
  let y : A := x * star x
  have hy_nn : 0 ≤ y := by
    have : y = star (star x) * star x := by simp [y]
    rw [this]; exact star_mul_self_nonneg _
  have hy_sa : IsSelfAdjoint y := hy_nn.isSelfAdjoint
  have he'y : e' * y = y := by dsimp only [y]; rw [← mul_assoc, hx2]
  have hye' : y * e' = y := by
    have := congrArg star he'y; rwa [star_mul, hy_sa.star_eq, he'_sa.star_eq] at this
  have hcomm : Commute e' y := by change e' * y = y * e'; rw [he'y, hye']
  have hy_norm : ‖y‖ ≤ 1 := by
    calc ‖y‖ = ‖x * star x‖ := rfl
      _ = ‖star x * x‖ := norm_mul_star_self x
      _ = ‖posCfc (ramp (t + ε / 2) (t + ε)) a‖ := by rw [hx1]
      _ ≤ 1 := norm_posCfc_le zero_le_one fun z _ => by
          rw [abs_of_nonneg (ramp_nonneg _ _ _)]; exact ramp_le_one _ _ _
  have hy_le_one : y ≤ 1 := by
    have h1 := isSelfAdjoint_le_norm_smul_one hy_sa
    have h2 : (‖y‖ : ℂ) • (1 : A) ≤ (1 : A) := by
      simpa using smul_one_le_smul_one (A := A) hy_norm
    exact le_trans h1 h2
  have hy_le_e' : y ≤ e' := by
    let es := posCfc (fun s => Real.sqrt (max s 0)) e'
    have hes_sa : IsSelfAdjoint es := posCfc_isSelfAdjoint he'_sa
    have hes_sq : es * es = e' := by
      have h := posCfc_sqrt_mul_self he'_nn
      rwa [hes_sa.star_eq] at h
    have hes_comm : Commute es (1 - y) := by
      have hcomm1 : Commute e' (1 - y) := (Commute.one_right e').sub_right hcomm
      have hcomm2 : Commute (star e') (1 - y) := by rwa [he'_sa.star_eq]
      exact hcomm1.cfc (𝕜 := ℂ) hcomm2 _
    have hsub : e' - y = star es * (1 - y) * es := by
      rw [hes_sa.star_eq, hes_comm.eq, mul_assoc, hes_sq, sub_mul, one_mul, hye']
    rw [← sub_nonneg, hsub]
    exact star_mul_mul_nonneg (sub_nonneg.mpr hy_le_one) es
  calc (τ (posCfc (ramp (t + ε / 2) (t + ε)) a)).re
      = (τ (star x * x)).re := by rw [hx1]
    _ = (τ y).re := by rw [hτ.1 x]
    _ ≤ (τ e').re := isQuasitrace_le_of_commute hτ hy_sa he'_sa hcomm.eq.symm hy_le_e'

/-- Scalar Riemann sum of ramp functions: `s - δ ≤ S_{N, δ}(s) ≤ s + M / N` on `[0, M]`. -/
lemma ramp_riemann_bounds {M δ s : ℝ} (hM : 0 < M) (hδ : 0 < δ) {N : ℕ} (hN : 0 < N)
    (hs0 : 0 ≤ s) (hsM : s ≤ M) :
    s - δ ≤ (M / N) * ∑ j ∈ Finset.range N,
        ramp ((j : ℝ) * (M / N) + δ / 2) ((j : ℝ) * (M / N) + δ) s ∧
      (M / N) * ∑ j ∈ Finset.range N,
        ramp ((j : ℝ) * (M / N) + δ / 2) ((j : ℝ) * (M / N) + δ) s ≤ s + M / N := by
  have hMN : 0 < M / N := div_pos hM (Nat.cast_pos.mpr hN)
  constructor
  · by_cases hall : ∀ j ∈ Finset.range N, (j : ℝ) * (M / N) + δ ≤ s
    · have hge : ∑ j ∈ Finset.range N,
          ramp ((j : ℝ) * (M / N) + δ / 2) ((j : ℝ) * (M / N) + δ) s = (N : ℝ) := by
        trans ∑ _j ∈ Finset.range N, (1 : ℝ)
        · exact Finset.sum_congr rfl fun j hj => ramp_eq_one (by linarith) (hall j hj)
        · simp
      rw [hge, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]; linarith
    · push Not at hall
      let P : ℕ → Prop := fun j => s < (j : ℝ) * (M / N) + δ
      have hex : ∃ j, P j := by obtain ⟨j, _, hj⟩ := hall; exact ⟨j, hj⟩
      classical
      let m := Nat.find hex
      have hm_lt : m < N := by
        obtain ⟨j, hjN, hj⟩ := hall
        exact lt_of_le_of_lt (Nat.find_min' hex hj) (Finset.mem_range.mp hjN)
      have hm_spec : s < (m : ℝ) * (M / N) + δ := Nat.find_spec hex
      have hge : (m : ℝ) ≤ ∑ j ∈ Finset.range N,
          ramp ((j : ℝ) * (M / N) + δ / 2) ((j : ℝ) * (M / N) + δ) s := by
        calc (m : ℝ) = ∑ _j ∈ Finset.range m, (1 : ℝ) := by simp
          _ = ∑ j ∈ Finset.range m,
                ramp ((j : ℝ) * (M / N) + δ / 2) ((j : ℝ) * (M / N) + δ) s := by
              refine Finset.sum_congr rfl fun j hj => (ramp_eq_one (by linarith) ?_).symm
              have hnot := Nat.find_min hex (Finset.mem_range.mp hj)
              dsimp [P] at hnot; linarith
          _ ≤ ∑ j ∈ Finset.range N,
                ramp ((j : ℝ) * (M / N) + δ / 2) ((j : ℝ) * (M / N) + δ) s :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_lt.le)
                fun _ _ _ => ramp_nonneg _ _ _
      have hmul : (m : ℝ) * (M / N) ≤ (M / N) * ∑ j ∈ Finset.range N,
          ramp ((j : ℝ) * (M / N) + δ / 2) ((j : ℝ) * (M / N) + δ) s := by
        rw [mul_comm (m : ℝ)]; exact mul_le_mul_of_nonneg_left hge hMN.le
      linarith
  · classical
    let S : Finset ℕ := (Finset.range N).filter (fun j : ℕ => (j : ℝ) * (M / N) < s)
    have hsum_le : ∑ j ∈ Finset.range N,
        ramp ((j : ℝ) * (M / N) + δ / 2) ((j : ℝ) * (M / N) + δ) s ≤ (S.card : ℝ) := by
      calc ∑ j ∈ Finset.range N,
            ramp ((j : ℝ) * (M / N) + δ / 2) ((j : ℝ) * (M / N) + δ) s
          = ∑ j ∈ S, ramp ((j : ℝ) * (M / N) + δ / 2) ((j : ℝ) * (M / N) + δ) s := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j hjN hjS => ?_
            simp only [S, Finset.mem_filter, hjN, true_and, not_lt] at hjS
            exact ramp_eq_zero (by linarith) (by linarith)
        _ ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun _ _ => ramp_le_one _ _ _
        _ = (S.card : ℝ) := by simp
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0, Nat.cast_zero] at hsum_le; nlinarith
    · have hne : S.Nonempty := Finset.card_pos.mp hpos
      let k : ℕ := S.max' hne
      have hk_lt : (k : ℝ) * (M / N) < s := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
      have hcard_le : S.card ≤ k + 1 := by
        have hsub : S ⊆ Finset.range (k + 1) := fun j hj =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S j hj))
        simpa using Finset.card_le_card hsub
      have hcard_le' : (S.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hcard_le
      calc (M / N) * ∑ j ∈ Finset.range N,
            ramp ((j : ℝ) * (M / N) + δ / 2) ((j : ℝ) * (M / N) + δ) s
          ≤ (M / N) * (S.card : ℝ) := mul_le_mul_of_nonneg_left hsum_le hMN.le
        _ ≤ (M / N) * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left hcard_le' hMN.le
        _ = (k : ℝ) * (M / N) + M / N := by ring
        _ ≤ s + M / N := by linarith

omit [PartialOrder A] [StarOrderedRing A] in
lemma posCfc_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) {a : A} (ha : IsSelfAdjoint a) :
    posCfc (fun t => ∑ i ∈ s, f i t) a = ∑ i ∈ s, posCfc (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [posCfc_const 0 ha]; simp
  | @insert j s' hj ih =>
    have h1 : (fun t => ∑ i ∈ insert j s', f i t) = (fun t => f j t + ∑ i ∈ s', f i t) := by
      ext t; exact Finset.sum_insert hj
    rw [h1, posCfc_add (hf j (Finset.mem_insert_self j s'))
      (continuous_finsetSum s' fun i hi => hf i (Finset.mem_insert_of_mem hi)) ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hj]

/-- **Intrinsic Monotonicity of 1-Quasitraces on Positive Elements**. -/
theorem isQuasitrace_mono_of_nonneg {τ : A → ℂ} (hτ : IsQuasitrace τ) {a b : A}
    (ha : 0 ≤ a) (hab : a ≤ b) : (τ a).re ≤ (τ b).re := by
  have hb : 0 ≤ b := le_trans ha hab
  let M : ℝ := max ‖a‖ ‖b‖ + 1
  have hM : 0 < M := by positivity
  have h1nn : 0 ≤ (τ 1).re := isQuasitrace_re_nonneg_of_nonneg hτ zero_le_one
  suffices hmain : ∀ (ε : ℝ) (N : ℕ), 0 < ε → 0 < N →
      (τ a).re ≤ (τ b).re + (ε + M / N) * (τ 1).re by
    by_contra hlt; push Not at hlt
    set gap := (τ a).re - (τ b).re
    have hgap : 0 < gap := sub_pos.mpr hlt
    rcases eq_or_lt_of_le h1nn with h1z | h1pos
    · have := hmain 1 1 zero_lt_one zero_lt_one
      rw [← h1z, mul_zero, add_zero] at this; linarith
    · let ε := gap / (4 * (τ 1).re)
      have hε : 0 < ε := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * M * (τ 1).re / gap)
      have hNpos : 0 < N := by
        by_contra h0; push Not at h0
        rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero] at hN
        linarith [show (0 : ℝ) < 4 * M * (τ 1).re / gap by positivity]
      have hbound := hmain ε N hε hNpos
      have h1 : ε * (τ 1).re = gap / 4 := by dsimp [ε]; field_simp [h1pos.ne']
      have h2 : (M / N) * (τ 1).re < gap / 4 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (Nat.cast_pos.mpr hNpos) (by norm_num)]
        have : 4 * M * (τ 1).re / gap * gap < (N : ℝ) * gap := by gcongr
        rw [div_mul_cancel₀ _ hgap.ne'] at this; linarith
      linarith
  intro ε N hε hN
  let fa : ℝ → ℝ := fun s => (M / N) * ∑ j ∈ Finset.range N,
    ramp ((j : ℝ) * (M / N) + ε / 2) ((j : ℝ) * (M / N) + ε) s
  let fb : ℝ → ℝ := fun s => (M / N) * ∑ j ∈ Finset.range N,
    ramp ((j : ℝ) * (M / N) + ε / 16) ((j : ℝ) * (M / N) + ε / 8) s
  have hcfa : Continuous fa := continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_ramp _ _)
  have hcfb : Continuous fb := continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_ramp _ _)
  have hstep1 : (τ a).re - ε * (τ 1).re ≤ (τ (posCfc fa a)).re := by
    have hle : a - (ε : ℂ) • (1 : A) ≤ posCfc fa a := by
      have hsub_eq : a - (ε : ℂ) • (1 : A) = posCfc (fun s => s - ε) a := by
        calc a - (ε : ℂ) • (1 : A) = posCfc id a - posCfc (fun _ => ε) a := by
              rw [posCfc_id ha.isSelfAdjoint, posCfc_const ε ha.isSelfAdjoint]
          _ = posCfc (fun s => s - ε) a := (posCfc_sub continuous_id continuous_const ha.isSelfAdjoint).symm
      rw [hsub_eq]
      refine posCfc_le_posCfc (by fun_prop) hcfa ha.isSelfAdjoint fun z hz => ?_
      have hz0 : 0 ≤ z.re := (Complex.nonneg_iff.mp (spectrum_nonneg_of_nonneg ha hz)).1
      have hzM : z.re ≤ M := by
        calc z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)
          _ ≤ ‖a‖ := spectrum_norm_le hz
          _ ≤ M := by dsimp [M]; linarith [le_max_left ‖a‖ ‖b‖]
      exact (ramp_riemann_bounds hM hε hN hz0 hzM).1
    have hcomm : (a - (ε : ℂ) • (1 : A)) * posCfc fa a = posCfc fa a * (a - (ε : ℂ) • (1 : A)) := by
      rw [sub_mul, mul_sub, (posCfc_commute_self hcfa ha.isSelfAdjoint).symm,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    have hsa1 : IsSelfAdjoint (a - (ε : ℂ) • (1 : A)) := by
      rw [IsSelfAdjoint, star_sub, ha.isSelfAdjoint.star_eq, star_smul, star_one]; simp
    have hτle := isQuasitrace_le_of_commute hτ hsa1 (posCfc_isSelfAdjoint ha.isSelfAdjoint) hcomm hle
    rw [isQuasitrace_sub_of_commute hτ ha.isSelfAdjoint (by rw [IsSelfAdjoint, star_smul, star_one]; simp)
      (by simp), isQuasitrace_smul_sa hτ (ε : ℂ) (IsSelfAdjoint.one A), Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hτle
    exact hτle
  have hstep2 : (τ (posCfc fa a)).re ≤ (τ (posCfc fb b)).re := by
    have hfa_eq : posCfc fa a = ((M / N : ℝ) : ℂ) • ∑ j ∈ Finset.range N,
        posCfc (ramp ((j : ℝ) * (M / N) + ε / 2) ((j : ℝ) * (M / N) + ε)) a := by
      rw [posCfc_smul (M / N) (continuous_finsetSum _ fun _ _ => continuous_ramp _ _) ha.isSelfAdjoint,
        posCfc_finset_sum _ _ (fun _ _ => continuous_ramp _ _) ha.isSelfAdjoint]
    have hfb_eq : posCfc fb b = ((M / N : ℝ) : ℂ) • ∑ j ∈ Finset.range N,
        posCfc (ramp ((j : ℝ) * (M / N) + ε / 16) ((j : ℝ) * (M / N) + ε / 8)) b := by
      rw [posCfc_smul (M / N) (continuous_finsetSum _ fun _ _ => continuous_ramp _ _) hb.isSelfAdjoint,
        posCfc_finset_sum _ _ (fun _ _ => continuous_ramp _ _) hb.isSelfAdjoint]
    rw [hfa_eq, hfb_eq,
      isQuasitrace_smul_sa hτ _ (isSelfAdjoint_sum _ _ fun _ _ => posCfc_isSelfAdjoint ha.isSelfAdjoint),
      isQuasitrace_smul_sa hτ _ (isSelfAdjoint_sum _ _ fun _ _ => posCfc_isSelfAdjoint hb.isSelfAdjoint),
      isQuasitrace_sum_of_commute hτ _ _ (fun _ _ => posCfc_isSelfAdjoint ha.isSelfAdjoint)
        (fun _ _ _ _ => posCfc_commute (continuous_ramp _ _) (continuous_ramp _ _) ha.isSelfAdjoint),
      isQuasitrace_sum_of_commute hτ _ _ (fun _ _ => posCfc_isSelfAdjoint hb.isSelfAdjoint)
        (fun _ _ _ _ => posCfc_commute (continuous_ramp _ _) (continuous_ramp _ _) hb.isSelfAdjoint)]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
      isQuasitrace_ramp_le hτ ha hab (by positivity) hε) (by positivity)
  have hstep3 : (τ (posCfc fb b)).re ≤ (τ b).re + (M / N) * (τ 1).re := by
    have hle : posCfc fb b ≤ b + ((M / N : ℝ) : ℂ) • (1 : A) := by
      have hadd_eq : b + ((M / N : ℝ) : ℂ) • (1 : A) = posCfc (fun s => s + M / N) b := by
        calc b + ((M / N : ℝ) : ℂ) • (1 : A) = posCfc id b + posCfc (fun _ => M / N) b := by
              rw [posCfc_id hb.isSelfAdjoint, posCfc_const (M / N) hb.isSelfAdjoint]
          _ = posCfc (fun s => s + M / N) b := (posCfc_add continuous_id continuous_const hb.isSelfAdjoint).symm
      rw [hadd_eq]
      refine posCfc_le_posCfc hcfb (by fun_prop) hb.isSelfAdjoint fun z hz => ?_
      have hz0 : 0 ≤ z.re := (Complex.nonneg_iff.mp (spectrum_nonneg_of_nonneg hb hz)).1
      have hzM : z.re ≤ M := by
        calc z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)
          _ ≤ ‖b‖ := spectrum_norm_le hz
          _ ≤ M := by dsimp [M]; linarith [le_max_right ‖a‖ ‖b‖]
      have hfb_eq : fb z.re = (M / N) * ∑ j ∈ Finset.range N,
          ramp ((j : ℝ) * (M / N) + (ε / 8) / 2) ((j : ℝ) * (M / N) + ε / 8) z.re := by
        dsimp [fb]; congr 2; ext j; ring_nf
      rw [hfb_eq]
      exact (ramp_riemann_bounds hM (by linarith : 0 < ε / 8) hN hz0 hzM).2
    have hcomm : posCfc fb b * (b + ((M / N : ℝ) : ℂ) • (1 : A)) =
        (b + ((M / N : ℝ) : ℂ) • (1 : A)) * posCfc fb b := by
      rw [mul_add, add_mul, posCfc_commute_self hcfb hb.isSelfAdjoint,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    have hsa2 : IsSelfAdjoint (b + ((M / N : ℝ) : ℂ) • (1 : A)) := by
      rw [IsSelfAdjoint, star_add, hb.isSelfAdjoint.star_eq, star_smul, star_one]; simp
    have hτle := isQuasitrace_le_of_commute hτ (posCfc_isSelfAdjoint hb.isSelfAdjoint) hsa2 hcomm hle
    rw [isQuasitrace_add_of_commute hτ hb.isSelfAdjoint (by rw [IsSelfAdjoint, star_smul, star_one]; simp)
      (by simp), isQuasitrace_smul_sa hτ ((M / N : ℝ) : ℂ) (IsSelfAdjoint.one A), Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hτle
    exact hτle
  linarith

/-- **Intrinsic Monotonicity of 1-Quasitraces on Self-Adjoint Elements**. -/
theorem isQuasitrace_mono_sa {τ : A → ℂ} (hτ : IsQuasitrace τ) {a b : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hab : a ≤ b) :
    (τ a).re ≤ (τ b).re := by
  let C : ℝ := max ‖a‖ ‖b‖
  have ha0 : 0 ≤ a + (C : ℂ) • (1 : A) := by
    have h1 := neg_norm_smul_one_le_isSelfAdjoint ha
    have h2 : ((-C : ℝ) : ℂ) • (1 : A) ≤ ((-‖a‖ : ℝ) : ℂ) • (1 : A) :=
      smul_one_le_smul_one (by dsimp [C]; linarith [le_max_left ‖a‖ ‖b‖])
    have h4 := sub_nonneg.mpr (le_trans h2 h1)
    simpa [neg_smul, sub_neg_eq_add] using h4
  have hle : a + (C : ℂ) • (1 : A) ≤ b + (C : ℂ) • (1 : A) := by gcongr
  have hmono := isQuasitrace_mono_of_nonneg hτ ha0 hle
  have hCsa : IsSelfAdjoint ((C : ℂ) • (1 : A)) := by rw [IsSelfAdjoint, star_smul, star_one]; simp
  rw [isQuasitrace_add_of_commute hτ ha hCsa (by simp),
    isQuasitrace_add_of_commute hτ hb hCsa (by simp), Complex.add_re, Complex.add_re] at hmono
  linarith

/-- **Lipschitz Continuity of 1-Quasitraces on Self-Adjoint Elements**. -/
lemma isQuasitrace_lipschitz_sa {τ : A → ℂ} (hτ : IsQuasitrace τ) {a b : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    |(τ a).re - (τ b).re| ≤ (τ 1).re * ‖a - b‖ := by
  have h1 : a ≤ b + (‖a - b‖ : ℂ) • (1 : A) := by
    have h := isSelfAdjoint_le_norm_smul_one (ha.sub hb)
    have h' : b + (a - b) ≤ b + (‖a - b‖ : ℂ) • (1 : A) := by gcongr
    simpa [add_sub_cancel] using h'
  have h2 : b ≤ a + (‖a - b‖ : ℂ) • (1 : A) := by
    have h := isSelfAdjoint_le_norm_smul_one (hb.sub ha)
    rw [norm_sub_rev] at h
    have h' : a + (b - a) ≤ a + (‖a - b‖ : ℂ) • (1 : A) := by gcongr
    simpa [add_sub_cancel] using h'
  have hCsa : IsSelfAdjoint ((‖a - b‖ : ℂ) • (1 : A)) := by
    rw [IsSelfAdjoint, star_smul, star_one]; simp
  have hu : (τ a).re - (τ b).re ≤ (τ 1).re * ‖a - b‖ := by
    have hm := isQuasitrace_mono_sa hτ ha (hb.add hCsa) h1
    rw [isQuasitrace_add_of_commute hτ hb hCsa (by simp),
      isQuasitrace_smul_sa hτ (‖a - b‖ : ℂ) (IsSelfAdjoint.one A), Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm] at hm
    linarith
  have hl : -((τ 1).re * ‖a - b‖) ≤ (τ a).re - (τ b).re := by
    have hm := isQuasitrace_mono_sa hτ hb (ha.add hCsa) h2
    rw [isQuasitrace_add_of_commute hτ ha hCsa (by simp),
      isQuasitrace_smul_sa hτ (‖a - b‖ : ℂ) (IsSelfAdjoint.one A), Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm] at hm
    linarith
  exact abs_le.mpr ⟨hl, hu⟩

/-- **Global Lipschitz Continuity of Any 1-Quasitrace**. -/
theorem isQuasitrace_lipschitz {τ : A → ℂ} (hτ : IsQuasitrace τ) (x y : A) :
    ‖τ x - τ y‖ ≤ 2 * (τ 1).re * ‖x - y‖ := by
  let xr : A := ((1 / 2 : ℝ) : ℂ) • (x + star x)
  let xi : A := (-(Complex.I / 2)) • (x - star x)
  let yr : A := ((1 / 2 : ℝ) : ℂ) • (y + star y)
  let yi : A := (-(Complex.I / 2)) • (y - star y)
  have hxr : IsSelfAdjoint xr := by
    dsimp [xr]; rw [IsSelfAdjoint, star_smul, star_add, star_star]; simp [add_comm]
  have hxi : IsSelfAdjoint xi := by
    dsimp [xi]; rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    simp only [star_neg, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat, neg_div, neg_neg]
    rw [neg_smul, ← smul_neg, neg_sub]
  have hyr : IsSelfAdjoint yr := by
    dsimp [yr]; rw [IsSelfAdjoint, star_smul, star_add, star_star]; simp [add_comm]
  have hyi : IsSelfAdjoint yi := by
    dsimp [yi]; rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    simp only [star_neg, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat, neg_div, neg_neg]
    rw [neg_smul, ← smul_neg, neg_sub]
  have hsplit : ∀ z : A, z = ((1 / 2 : ℝ) : ℂ) • (z + star z) +
      Complex.I • ((-(Complex.I / 2)) • (z - star z)) := fun z => by
    rw [smul_smul]
    have h1 : Complex.I * -(Complex.I / 2) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [h1, ← smul_add]
    have h2 : z + star z + (z - star z) = (2 : ℂ) • z := by rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  have hτx : τ x = τ xr + Complex.I * τ xi := by rw [hsplit x]; exact hτ.2.2.1 xr xi hxr hxi
  have hτy : τ y = τ yr + Complex.I * τ yi := by rw [hsplit y]; exact hτ.2.2.1 yr yi hyr hyi
  have hdiff_τ : τ x - τ y = (τ xr - τ yr) + Complex.I * (τ xi - τ yi) := by rw [hτx, hτy]; ring
  have hnr : ‖xr - yr‖ ≤ ‖x - y‖ := by
    have : xr - yr = ((1 / 2 : ℝ) : ℂ) • ((x - y) + star (x - y)) := by
      dsimp [xr, yr]; rw [star_sub, ← smul_sub]; congr 1; abel
    rw [this, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖(x - y) + star (x - y)‖
        ≤ (1 / 2 : ℝ) * (‖x - y‖ + ‖star (x - y)‖) := by gcongr; exact norm_add_le _ _
      _ = ‖x - y‖ := by rw [norm_star]; ring
  have hni : ‖xi - yi‖ ≤ ‖x - y‖ := by
    have : xi - yi = (-(Complex.I / 2)) • ((x - y) - star (x - y)) := by
      dsimp [xi, yi]; rw [star_sub, ← smul_sub]; congr 1; abel
    rw [this, norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
    calc (1 / 2 : ℝ) * ‖(x - y) - star (x - y)‖
        ≤ (1 / 2 : ℝ) * (‖x - y‖ + ‖star (x - y)‖) := by gcongr; exact norm_sub_le _ _
      _ = ‖x - y‖ := by rw [norm_star]; ring
  have h1nn : 0 ≤ (τ 1).re := isQuasitrace_re_nonneg_of_nonneg hτ zero_le_one
  have htr : ‖τ xr - τ yr‖ ≤ (τ 1).re * ‖x - y‖ := by
    have him : (τ xr - τ yr).im = 0 := by
      rw [Complex.sub_im, isQuasitrace_real_of_isSelfAdjoint hτ hxr,
        isQuasitrace_real_of_isSelfAdjoint hτ hyr, sub_self]
    have hnorm_eq : ‖τ xr - τ yr‖ = |(τ xr).re - (τ yr).re| := by
      have : τ xr - τ yr = (((τ xr).re - (τ yr).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    exact le_trans (isQuasitrace_lipschitz_sa hτ hxr hyr) (mul_le_mul_of_nonneg_left hnr h1nn)
  have hti : ‖τ xi - τ yi‖ ≤ (τ 1).re * ‖x - y‖ := by
    have him : (τ xi - τ yi).im = 0 := by
      rw [Complex.sub_im, isQuasitrace_real_of_isSelfAdjoint hτ hxi,
        isQuasitrace_real_of_isSelfAdjoint hτ hyi, sub_self]
    have hnorm_eq : ‖τ xi - τ yi‖ = |(τ xi).re - (τ yi).re| := by
      have : τ xi - τ yi = (((τ xi).re - (τ yi).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    exact le_trans (isQuasitrace_lipschitz_sa hτ hxi hyi) (mul_le_mul_of_nonneg_left hni h1nn)
  calc ‖τ x - τ y‖ = ‖(τ xr - τ yr) + Complex.I * (τ xi - τ yi)‖ := by rw [hdiff_τ]
    _ ≤ ‖τ xr - τ yr‖ + ‖Complex.I * (τ xi - τ yi)‖ := norm_add_le _ _
    _ = ‖τ xr - τ yr‖ + ‖τ xi - τ yi‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ (τ 1).re * ‖x - y‖ + (τ 1).re * ‖x - y‖ := add_le_add htr hti
    _ = 2 * (τ 1).re * ‖x - y‖ := by ring

theorem isQuasitrace_continuous {τ : A → ℂ} (hτ : IsQuasitrace τ) : Continuous τ := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let K : ℝ := 2 * (τ 1).re + 1
  have hK : 0 < K := by linarith [isQuasitrace_re_nonneg_of_nonneg hτ zero_le_one]
  refine ⟨ε / K, div_pos hε hK, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖τ y - τ x‖ ≤ 2 * (τ 1).re * ‖y - x‖ := isQuasitrace_lipschitz hτ y x
    _ ≤ K * ‖y - x‖ := by gcongr; dsimp [K]; linarith
    _ < K * (ε / K) := by gcongr
    _ = ε := mul_div_cancel₀ _ hK.ne'

end PartA

end BlackadarHandelman.Quasitraces
