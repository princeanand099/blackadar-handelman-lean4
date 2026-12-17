import ChallengeDefs
import BlackadarHandelman.CuntzBasics
import BlackadarHandelman.Quasitraces.Monotonicity
import BlackadarHandelman.Quasitraces.Traciality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Quasitrace Induced by a Lower-Semicontinuous Dimension Function (`LDF(A) → IsQuasitrace`)

Given any `d ∈ LDF (AlgebraA r)`, we construct the induced 1-quasitrace
`ldfQuasitrace d : AlgebraA r → ℂ` via the Choquet/layer-cake integral
`τ(a) = ∫_0^‖a‖ d((a - t)_+) dt` on positive elements, prove `IsQuasitrace (ldfQuasitrace d)`,
and deduce the uniform bound `d (aElemPos r N) ≤ 1 / 2` for every `d ∈ LDF (AlgebraA r)`
and `N : ℕ+`.
-/

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra
open MeasureTheory

namespace BlackadarHandelman.LdfQuasitrace

section GeneralPosIntegral

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! ### 1. Layer-Cake Integral on Positive Elements -/

lemma ofElem_cutDown_eq (a : A) (ha : 0 ≤ a) (t : ℝ) :
    ((PosMat.ofElem a ha).cutDown t).2.1 =
      CStarMatrix.toOneByOne (Fin 1) ℂ A (posCfc (fun s : ℝ => max (s - t) 0) a) := by
  let e := CStarMatrix.toOneByOne (Fin 1) ℂ A
  have hf : Continuous (fun s : ℝ => max (s - t) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  exact (posCfc_map_starAlgHom e.toStarAlgHom hf ha).symm

lemma cutDown_eq_zero_of_norm_le {a : A} (ha : 0 ≤ a) {t : ℝ} (ht : ‖a‖ ≤ t) :
    posCfc (fun s : ℝ => max (s - t) 0) a = 0 := by
  refine norm_le_zero_iff.mp (norm_posCfc_le ha le_rfl fun s hs => ?_)
  have hle : s - t ≤ 0 := by linarith [hs.2]
  simp [max_eq_right hle]

lemma dimFunc_cutDown_antitone (d : DimFunc A) (a : PosMat A) :
    Antitone (fun t : ℝ => d (a.cutDown t)) := fun _ _ h =>
  d.mono (CuntzSubequiv.cutDown_antitone a h)

lemma dimFunc_cutDown_intervalIntegrable (d : DimFunc A) (a : PosMat A) (u v : ℝ) :
    IntervalIntegrable (fun t : ℝ => d (a.cutDown t)) volume u v :=
  (dimFunc_cutDown_antitone d a).intervalIntegrable

lemma dimFunc_ofElem_cutDown_eq_zero (d : DimFunc A) {a : A} (ha : 0 ≤ a) {t : ℝ}
    (ht : ‖a‖ ≤ t) : d ((PosMat.ofElem a ha).cutDown t) = 0 := by
  have h0 : ((PosMat.ofElem a ha).cutDown t) = PosMat.zero A := by
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    rw [ofElem_cutDown_eq, cutDown_eq_zero_of_norm_le ha ht, map_zero]; rfl
  rw [h0, d.map_zero]

/-- Positive-cone layer-cake integral `τ_+(a) = ∫_0^‖a‖ d((a - t)_+) dt`. -/
noncomputable def ldfTauPos (d : DimFunc A) (a : A) (ha : 0 ≤ a) : ℝ :=
  ∫ t in (0 : ℝ)..‖a‖, d ((PosMat.ofElem a ha).cutDown t)

lemma ldfTauPos_eq_integral_of_le (d : DimFunc A) {a : A} (ha : 0 ≤ a) {M : ℝ} (hM : ‖a‖ ≤ M) :
    ldfTauPos d a ha = ∫ t in (0 : ℝ)..M, d ((PosMat.ofElem a ha).cutDown t) := by
  unfold ldfTauPos
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (dimFunc_cutDown_intervalIntegrable d (PosMat.ofElem a ha) 0 ‖a‖)
    (dimFunc_cutDown_intervalIntegrable d (PosMat.ofElem a ha) ‖a‖ M)
  rw [← hadd]
  have hzero : ∫ t in ‖a‖..M, d ((PosMat.ofElem a ha).cutDown t) = 0 := by
    rw [intervalIntegral.integral_of_le hM]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    exact dimFunc_ofElem_cutDown_eq_zero d ha ht.1.le
  rw [hzero, add_zero]

lemma ldfTauPos_nonneg (d : DimFunc A) {a : A} (ha : 0 ≤ a) : 0 ≤ ldfTauPos d a ha := by
  unfold ldfTauPos
  exact intervalIntegral.integral_nonneg (norm_nonneg a) fun t _ => d.nonneg _

lemma ldfTauPos_zero (d : DimFunc A) : ldfTauPos d 0 le_rfl = 0 := by
  simp [ldfTauPos]

lemma ldfTauPos_congr_proof (d : DimFunc A) {a b : A} (hab : a = b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ldfTauPos d a ha = ldfTauPos d b hb := by
  subst hab; rfl

lemma ldfTauPos_smul (d : DimFunc A) {c : ℝ} (hc : 0 ≤ c) {a : A} (ha : 0 ≤ a)
    (hca : 0 ≤ (c : ℂ) • a) : ldfTauPos d ((c : ℂ) • a) hca = c * ldfTauPos d a ha := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have h0 : ((0 : ℝ) : ℂ) • a = 0 := by simp
    rw [ldfTauPos_congr_proof d h0 hca le_rfl, ldfTauPos_zero, zero_mul]
  · have hnorm : ‖(c : ℂ) • a‖ = c * ‖a‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
    unfold ldfTauPos
    rw [hnorm]
    have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (f := fun t : ℝ => d ((PosMat.ofElem ((c : ℂ) • a) hca).cutDown t)) (a := 0) (b := ‖a‖) c
    rw [mul_zero, smul_eq_mul] at hcomp
    rw [← hcomp]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hcut : posCfc (fun s : ℝ => max (s - c * t) 0) ((c : ℂ) • a) =
        (c : ℂ) • posCfc (fun s : ℝ => max (s - t) 0) a := by
      have hid : posCfc (fun s : ℝ => s) a = a := posCfc_id ha
      have h1 : (c : ℂ) • a = posCfc (fun s => c * s) a := by
        rw [posCfc_mul (f := fun _ => c) (g := fun s => s) continuous_const continuous_id ha,
          posCfc_const c ha, hid, smul_mul_assoc, one_mul]
      rw [h1, ← posCfc_comp (f := fun s => max (s - c * t) 0) (g := fun s => c * s)
        ((continuous_id.sub continuous_const).max continuous_const)
        (continuous_const.mul continuous_id) ha]
      have h2 : posCfc (fun s : ℝ => max (c * s - c * t) 0) a =
          posCfc (fun s : ℝ => c * max (s - t) 0) a := by
        refine posCfc_congr ha fun s _ => ?_
        rw [← mul_sub, mul_max_of_nonneg _ _ hc, mul_zero]
      rw [show ((fun s => max (s - c * t) 0) ∘ fun s => c * s) = (fun s => max (c * s - c * t) 0) from rfl,
        h2, posCfc_mul (f := fun _ => c) (g := fun s => max (s - t) 0) continuous_const
          ((continuous_id.sub continuous_const).max continuous_const) ha,
        posCfc_const c ha, smul_mul_assoc, one_mul]
    have hmat : ((PosMat.ofElem ((c : ℂ) • a) hca).cutDown (c * t)) =
        ((PosMat.ofElem a ha).cutDown t).smul c hc := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      rw [ofElem_cutDown_eq, hcut]
      change CStarMatrix.toOneByOne (Fin 1) ℂ A ((c : ℂ) • posCfc (fun s => max (s - t) 0) a) =
        (c : ℂ) • ((PosMat.ofElem a ha).cutDown t).2.1
      rw [ofElem_cutDown_eq, map_smul]; rfl
    rw [hmat]
    exact d.congr (CuntzSubequiv.smul_le hc _) (CuntzSubequiv.le_smul hc_pos _)

lemma ldfTauPos_add_smul_one (d : DimFunc A) {a : A} (ha : 0 ≤ a) {c : ℝ} (hc : 0 ≤ c)
    (hac : 0 ≤ a + (c : ℂ) • 1) :
    ldfTauPos d (a + (c : ℂ) • 1) hac = ldfTauPos d a ha + c := by
  have hM : ‖a + (c : ℂ) • 1‖ ≤ ‖a‖ + c := by
    calc ‖a + (c : ℂ) • 1‖ ≤ ‖a‖ + ‖(c : ℂ) • (1 : A)‖ := norm_add_le _ _
      _ = ‖a‖ + c * ‖(1 : A)‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
      _ ≤ ‖a‖ + c * 1 := by gcongr; exact norm_one_le_one
      _ = ‖a‖ + c := by rw [mul_one]
  rw [ldfTauPos_eq_integral_of_le d hac hM]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (dimFunc_cutDown_intervalIntegrable d (PosMat.ofElem (a + (c : ℂ) • 1) hac) 0 c)
    (dimFunc_cutDown_intervalIntegrable d (PosMat.ofElem (a + (c : ℂ) • 1) hac) c (‖a‖ + c))
  rw [← hsplit]
  have hid : posCfc (fun s : ℝ => s) a = a := posCfc_id ha
  have hadd1 : a + (c : ℂ) • 1 = posCfc (fun s => s + c) a := by
    rw [posCfc_add (f := fun s => s) (g := fun _ => c) continuous_id continuous_const ha,
      hid, posCfc_const c ha]
  have h1 : ∫ t in (0 : ℝ)..c, d ((PosMat.ofElem (a + (c : ℂ) • 1) hac).cutDown t) = c := by
    rw [intervalIntegral.integral_of_le hc]
    have hae : ∀ t ∈ Set.Ioo (0 : ℝ) c,
        d ((PosMat.ofElem (a + (c : ℂ) • 1) hac).cutDown t) = 1 := fun t ht => by
      have hct : 0 < c - t := sub_pos.mpr ht.2
      have hpos_val : posCfc (fun s : ℝ => max (s - t) 0) (a + (c : ℂ) • 1) =
          a + ((c - t : ℝ) : ℂ) • 1 := by
        rw [hadd1, ← posCfc_comp (f := fun s => max (s - t) 0) (g := fun s => s + c)
          ((continuous_id.sub continuous_const).max continuous_const)
          (continuous_id.add continuous_const) ha]
        have hcongr : posCfc ((fun s => max (s - t) 0) ∘ fun s => s + c) a =
            posCfc (fun s => s + (c - t)) a := by
          refine posCfc_congr ha fun s hs => ?_
          simp only [Function.comp_apply]
          rw [max_eq_left (by linarith [hs.1])]
          ring
        rw [hcongr, posCfc_add (f := fun s => s) (g := fun _ => c - t) continuous_id continuous_const ha,
          hid, posCfc_const (c - t) ha]
      have hge : ((c - t : ℝ) : ℂ) • (1 : A) ≤ a + ((c - t : ℝ) : ℂ) • 1 := by
        simpa using add_le_add_left ha (((c - t : ℝ) : ℂ) • (1 : A))
      have hle_norm : a + ((c - t : ℝ) : ℂ) • 1 ≤ ((‖a‖ + (c - t) : ℝ) : ℂ) • (1 : A) := by
        have ha_le : a ≤ (‖a‖ : ℂ) • (1 : A) :=
          Quasitraces.isSelfAdjoint_le_norm_smul_one ha.isSelfAdjoint
        calc a + ((c - t : ℝ) : ℂ) • 1 ≤ (‖a‖ : ℂ) • 1 + ((c - t : ℝ) : ℂ) • 1 :=
              add_le_add_left ha_le _
          _ = ((‖a‖ + (c - t) : ℝ) : ℂ) • 1 := by rw [← add_smul, Complex.ofReal_add]
      have hnn_ct : 0 ≤ a + ((c - t : ℝ) : ℂ) • 1 :=
        add_nonneg ha (by simpa using Quasitraces.smul_one_le_smul_one (A := A) hct.le)
      have hcut_eq : ((PosMat.ofElem (a + (c : ℂ) • 1) hac).cutDown t) =
          PosMat.ofElem (a + ((c - t : ℝ) : ℂ) • 1) hnn_ct := by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        rw [ofElem_cutDown_eq, hpos_val]; rfl
      rw [hcut_eq]
      let e := (CStarMatrix.toOneByOne (Fin 1) ℂ A).toStarAlgHom
      have he_mono : ∀ {x y : A}, x ≤ y → e x ≤ e y := fun {x y} hxy => by
        have h0 : 0 ≤ y - x := sub_nonneg.mpr hxy
        have hsub : 0 ≤ e (y - x) := by
          rw [← posCfc_sqrt_mul_self h0, map_mul, map_star]
          exact star_mul_self_nonneg _
        rw [map_sub] at hsub
        exact sub_nonneg.mp hsub
      have h1_le : CuntzSubequiv (PosMat.one A)
          (PosMat.ofElem (a + ((c - t : ℝ) : ℂ) • 1) hnn_ct) := by
        refine CuntzSubequiv.trans (CuntzSubequiv.le_smul hct (PosMat.one A)) ?_
        refine CuntzSubequiv.of_le _ _ ?_
        have hm := he_mono hge
        rw [map_smul, map_one] at hm
        exact hm
      have hle_1 : CuntzSubequiv (PosMat.ofElem (a + ((c - t : ℝ) : ℂ) • 1) hnn_ct)
          (PosMat.one A) := by
        have hpos_top : 0 ≤ ‖a‖ + (c - t) := by linarith [norm_nonneg a]
        refine CuntzSubequiv.trans ?_ (CuntzSubequiv.smul_le hpos_top (PosMat.one A))
        refine CuntzSubequiv.of_le _ _ ?_
        have hm := he_mono hle_norm
        rw [map_smul, map_one] at hm
        exact hm
      exact (d.congr hle_1 h1_le).trans d.map_one
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_fun measurableSet_Ioo hae]
    simp [max_eq_left hc]
  have h2 : ∫ t in c..(‖a‖ + c), d ((PosMat.ofElem (a + (c : ℂ) • 1) hac).cutDown t) =
      ldfTauPos d a ha := by
    have hshift := intervalIntegral.integral_comp_add_right
      (f := fun t : ℝ => d ((PosMat.ofElem (a + (c : ℂ) • 1) hac).cutDown t)) (a := 0) (b := ‖a‖) c
    rw [zero_add] at hshift
    rw [← hshift]
    unfold ldfTauPos
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hcut : posCfc (fun s : ℝ => max (s - (t + c)) 0) (a + (c : ℂ) • 1) =
        posCfc (fun s : ℝ => max (s - t) 0) a := by
      rw [hadd1, ← posCfc_comp (f := fun s => max (s - (t + c)) 0) (g := fun s => s + c)
        ((continuous_id.sub continuous_const).max continuous_const)
        (continuous_id.add continuous_const) ha]
      refine posCfc_congr ha fun s _ => ?_
      simp only [Function.comp_apply]; congr 1; ring
    have hmat : ((PosMat.ofElem (a + (c : ℂ) • 1) hac).cutDown (t + c)) =
        (PosMat.ofElem a ha).cutDown t := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      rw [ofElem_cutDown_eq, ofElem_cutDown_eq, hcut]
    rw [hmat]
  rw [h1, h2, add_comm]

lemma ldfTauPos_isStarProjection (d : DimFunc A) {p : A} (hp : IsStarProjection p) :
    ldfTauPos d p hp.nonneg = d (PosMat.ofElem p hp.nonneg) := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · have hp0 : p = 0 := Subsingleton.elim p 0
    subst hp0
    have hmat : PosMat.ofElem (0 : A) hp.nonneg = PosMat.zero A := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      ext i j; exact Subsingleton.elim _ _
    rw [ldfTauPos_congr_proof d rfl hp.nonneg le_rfl, ldfTauPos_zero, hmat, d.map_zero]
  rw [ldfTauPos_eq_integral_of_le d hp.nonneg (norm_le_one_of_isStarProjection hp)]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hae : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      d ((PosMat.ofElem p hp.nonneg).cutDown t) = d (PosMat.ofElem p hp.nonneg) := fun t ht => by
    have hcut : posCfc (fun s : ℝ => max (s - t) 0) p = ((1 - t : ℝ) : ℂ) • p := by
      have hspec : ∀ z ∈ spectrum ℂ p, z = 0 ∨ z = 1 := fun z hz => by
        have hsq : p * p = p := hp.isIdempotentElem.eq
        have hpoly : z ^ 2 - z = 0 := by
          have hz_eval : (z * z - z) ∈ spectrum ℂ (p * p - p) := by
            have := spectrum.map_polynomial_aeval p (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℂ)
            have hmem : Polynomial.eval z (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℂ) ∈
                spectrum ℂ (Polynomial.aeval p (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℂ)) := by
              rw [this]; exact ⟨z, hz, rfl⟩
            simpa [sq] using hmem
          rw [hsq, sub_self] at hz_eval
          have h0 : z * z - z = 0 := by
            by_contra hne
            have hinv : IsUnit (algebraMap ℂ A (z * z - z) - 0) := by
              rw [sub_zero]; exact (Ne.isUnit hne).map (algebraMap ℂ A)
            exact hz_eval hinv
          simpa [sq] using h0
        have hfac : z * (z - 1) = 0 := by linear_combination hpoly
        rcases mul_eq_zero.mp hfac with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr (sub_eq_zero.mp h1)
      have h1 : posCfc (fun s : ℝ => max (s - t) 0) p = posCfc (fun s => (1 - t) * s) p := by
        unfold posCfc
        refine cfc_congr fun z hz => ?_
        rcases hspec z hz with rfl | rfl
        · simp [ht.1.le]
        · simp [max_eq_left (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)]
      have hid : posCfc (fun s : ℝ => s) p = p := posCfc_id hp.nonneg
      rw [h1, posCfc_mul (f := fun _ => 1 - t) (g := fun s => s) continuous_const continuous_id hp.nonneg,
        posCfc_const (1 - t) hp.nonneg, hid, smul_mul_assoc, one_mul]
    have hmat : ((PosMat.ofElem p hp.nonneg).cutDown t) =
        (PosMat.ofElem p hp.nonneg).smul (1 - t) (by linarith [ht.2]) := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      rw [ofElem_cutDown_eq, hcut]
      change CStarMatrix.toOneByOne (Fin 1) ℂ A (((1 - t : ℝ) : ℂ) • p) = _
      rw [map_smul]; rfl
    rw [hmat]
    exact d.congr (CuntzSubequiv.smul_le (by linarith [ht.2]) _)
      (CuntzSubequiv.le_smul (by linarith [ht.2]) _)
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_fun measurableSet_Ioo hae]
  simp

/-! ### 2. Tracial Property `τ_+(x^* x) = τ_+(x x^*)` -/

omit [PartialOrder A] [StarOrderedRing A] in
private lemma mul_pow_star_mul_self (x : A) :
    ∀ n : ℕ, x * (star x * x) ^ n * star x = (x * star x) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    calc x * (star x * x) ^ (n + 1) * star x
        = x * ((star x * x) ^ n * (star x * x)) * star x := by rw [pow_succ]
      _ = (x * (star x * x) ^ n * star x) * (x * star x) := by simp only [mul_assoc]
      _ = (x * star x) ^ (n + 1) * (x * star x) := by rw [mul_pow_star_mul_self x n]
      _ = (x * star x) ^ (n + 2) := by rw [← pow_succ]

private lemma mul_posCfc_star_mul_self (x : A) {g : ℝ → ℝ} (hg : Continuous g) :
    x * posCfc g (star x * x) * star x = posCfc (fun s => s * g s) (x * star x) := by
  have ha : 0 ≤ star x * x := star_mul_self_nonneg x
  have hb : 0 ≤ x * star x := by
    have : x * star x = star (star x) * star x := by rw [star_star]
    rw [this]; exact star_mul_self_nonneg (star x)
  have hnorm_eq : ‖x * star x‖ = ‖star x * x‖ := Quasitraces.norm_mul_star_self x
  let M : ℝ := ‖star x * x‖
  have hM : 0 ≤ M := norm_nonneg _
  refine eq_of_forall_dist_le fun ε hε => ?_
  let K := Set.Icc (0 : ℝ) M
  let gK : C(K, ℝ) := ⟨fun t => g t.1, hg.comp continuous_subtype_val⟩
  have hC : 0 < ‖x‖ ^ 2 + M + 1 := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 M gK (ε / (2 * (‖x‖ ^ 2 + M + 1)))
    (by positivity)
  have hP_bound : ∀ t ∈ K, |P.eval t - g t| < ε / (2 * (‖x‖ ^ 2 + M + 1)) := fun t ht => by
    have h1 := ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn K - gK) ⟨t, ht⟩
    have h2 : ‖P.toContinuousMapOn K ⟨t, ht⟩ - gK ⟨t, ht⟩‖ < ε / (2 * (‖x‖ ^ 2 + M + 1)) :=
      lt_of_le_of_lt h1 hP
    simpa [gK, Real.norm_eq_abs, Polynomial.toContinuousMapOn] using h2
  have hpoly_eq : ∀ Q : Polynomial ℝ,
      x * posCfc (fun s => Q.eval s) (star x * x) * star x =
        posCfc (fun s => s * Q.eval s) (x * star x) := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have h1 : (fun s => (p + q).eval s) = (fun s => p.eval s + q.eval s) := by ext s; simp
      have h2 : (fun s => s * (p + q).eval s) = (fun s => s * p.eval s + s * q.eval s) := by
        ext s; simp [mul_add]
      rw [h1, h2, posCfc_add p.continuous q.continuous ha,
        posCfc_add (f := fun s => s * p.eval s) (g := fun s => s * q.eval s)
          (continuous_id.mul p.continuous) (continuous_id.mul q.continuous) hb,
        mul_add, add_mul, ihp, ihq]
    | monomial n c =>
      have h1 : posCfc (fun s => (Polynomial.monomial n c).eval s) (star x * x) =
          (c : ℂ) • (star x * x) ^ n := by
        have hm : (fun s => (Polynomial.monomial n c).eval s) = (fun s => c * s ^ n) := by
          ext s; simp [Polynomial.eval_monomial]
        rw [hm, posCfc_mul (f := fun _ => c) (g := fun s => s ^ n) continuous_const (continuous_pow n) ha,
          posCfc_const c ha, smul_mul_assoc, one_mul]
        congr 1
        unfold posCfc
        have : IsStarNormal (star x * x) := ha.isSelfAdjoint.isStarNormal
        calc cfc (fun z : ℂ => ((z.re ^ n : ℝ) : ℂ)) (star x * x)
            = cfc (fun z : ℂ => z ^ n) (star x * x) :=
              cfc_congr fun z hz => by
                rw [Complex.ofReal_pow, spectrum_eq_re_of_nonneg ha hz]
          _ = (star x * x) ^ n := cfc_pow_id (R := ℂ) (star x * x) n
      have h2 : posCfc (fun s => s * (Polynomial.monomial n c).eval s) (x * star x) =
          (c : ℂ) • (x * star x) ^ (n + 1) := by
        have hm : (fun s => s * (Polynomial.monomial n c).eval s) = (fun s => c * s ^ (n + 1)) := by
          ext s; simp [Polynomial.eval_monomial, pow_succ]; ring
        rw [hm, posCfc_mul (f := fun _ => c) (g := fun s => s ^ (n + 1))
          continuous_const (continuous_pow (n + 1)) hb, posCfc_const c hb,
          smul_mul_assoc, one_mul]
        congr 1
        unfold posCfc
        have : IsStarNormal (x * star x) := hb.isSelfAdjoint.isStarNormal
        calc cfc (fun z : ℂ => ((z.re ^ (n + 1) : ℝ) : ℂ)) (x * star x)
            = cfc (fun z : ℂ => z ^ (n + 1)) (x * star x) :=
              cfc_congr fun z hz => by
                rw [Complex.ofReal_pow, spectrum_eq_re_of_nonneg hb hz]
          _ = (x * star x) ^ (n + 1) := cfc_pow_id (R := ℂ) (x * star x) (n + 1)
      rw [h1, h2, mul_smul_comm, smul_mul_assoc, mul_pow_star_mul_self]
  have hdiff1 : ‖x * posCfc g (star x * x) * star x - x * posCfc (fun s => P.eval s) (star x * x) * star x‖ ≤
      ‖x‖ ^ 2 * (ε / (2 * (‖x‖ ^ 2 + M + 1))) := by
    have hsub : x * posCfc g (star x * x) * star x - x * posCfc (fun s => P.eval s) (star x * x) * star x =
        x * posCfc (fun s => g s - P.eval s) (star x * x) * star x := by
      rw [posCfc_sub hg P.continuous ha, mul_sub, sub_mul]
    rw [hsub]
    have hnorm_cfc : ‖posCfc (fun s => g s - P.eval s) (star x * x)‖ ≤ ε / (2 * (‖x‖ ^ 2 + M + 1)) :=
      norm_posCfc_le ha (by positivity) fun t ht => by
        rw [abs_sub_comm]; exact (hP_bound t ht).le
    calc ‖x * posCfc (fun s => g s - P.eval s) (star x * x) * star x‖
        ≤ ‖x * posCfc (fun s => g s - P.eval s) (star x * x)‖ * ‖star x‖ := norm_mul_le _ _
      _ ≤ (‖x‖ * ‖posCfc (fun s => g s - P.eval s) (star x * x)‖) * ‖x‖ := by
          rw [norm_star]; gcongr; exact norm_mul_le _ _
      _ = ‖x‖ ^ 2 * ‖posCfc (fun s => g s - P.eval s) (star x * x)‖ := by ring
      _ ≤ ‖x‖ ^ 2 * (ε / (2 * (‖x‖ ^ 2 + M + 1))) := by gcongr
  have hdiff2 : ‖posCfc (fun s => s * P.eval s) (x * star x) - posCfc (fun s => s * g s) (x * star x)‖ ≤
      M * (ε / (2 * (‖x‖ ^ 2 + M + 1))) := by
    rw [← posCfc_sub (f := fun s => s * P.eval s) (g := fun s => s * g s)
      (continuous_id.mul P.continuous) (continuous_id.mul hg) hb]
    refine norm_posCfc_le hb (by positivity) fun t ht => ?_
    have htK : t ∈ K := by change t ∈ Set.Icc 0 M; dsimp [M]; rw [← hnorm_eq]; exact ht
    have hfact : t * P.eval t - t * g t = t * (P.eval t - g t) := by ring
    rw [hfact, abs_mul, abs_of_nonneg htK.1]
    exact mul_le_mul htK.2 (hP_bound t htK).le (abs_nonneg _) hM
  rw [dist_eq_norm]
  have hratio_pos : 0 < ε / (2 * (‖x‖ ^ 2 + M + 1)) := by positivity
  calc ‖x * posCfc g (star x * x) * star x - posCfc (fun s => s * g s) (x * star x)‖
      = ‖(x * posCfc g (star x * x) * star x - x * posCfc (fun s => P.eval s) (star x * x) * star x) +
          (posCfc (fun s => s * P.eval s) (x * star x) - posCfc (fun s => s * g s) (x * star x))‖ := by
        rw [hpoly_eq P]; abel_nf
    _ ≤ ‖x * posCfc g (star x * x) * star x - x * posCfc (fun s => P.eval s) (star x * x) * star x‖ +
        ‖posCfc (fun s => s * P.eval s) (x * star x) - posCfc (fun s => s * g s) (x * star x)‖ :=
        norm_add_le _ _
    _ ≤ ‖x‖ ^ 2 * (ε / (2 * (‖x‖ ^ 2 + M + 1))) + M * (ε / (2 * (‖x‖ ^ 2 + M + 1))) :=
        add_le_add hdiff1 hdiff2
    _ = (‖x‖ ^ 2 + M) * (ε / (2 * (‖x‖ ^ 2 + M + 1))) := by ring
    _ ≤ (‖x‖ ^ 2 + M + 1) * (ε / (2 * (‖x‖ ^ 2 + M + 1))) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hratio_pos.le
    _ = ε / 2 := by field_simp
    _ ≤ ε := by linarith

lemma cutDown_star_mul_self_cuntz (x : A) {t : ℝ} (ht : 0 < t) :
    CuntzSubequiv ((PosMat.ofElem (star x * x) (star_mul_self_nonneg x)).cutDown t)
      ((PosMat.ofElem (x * star x) (by
        have : x * star x = star (star x) * star x := by rw [star_star]
        rw [this]; exact star_mul_self_nonneg (star x))).cutDown t) := by
  have ha : 0 ≤ star x * x := star_mul_self_nonneg x
  have hb : 0 ≤ x * star x := by
    have : x * star x = star (star x) * star x := by rw [star_star]
    rw [this]; exact star_mul_self_nonneg (star x)
  let g : ℝ → ℝ := fun s => max (s - t) 0 / max s t
  have hg_cont : Continuous g :=
    ((continuous_id.sub continuous_const).max continuous_const).div
      (continuous_id.max continuous_const)
      fun s => ne_of_gt (lt_of_lt_of_le ht (le_max_right s t))
  have hg_nn : ∀ s, 0 ≤ g s := fun s =>
    div_nonneg (le_max_right _ _) (le_trans ht.le (le_max_right s t))
  let f : ℝ → ℝ := fun s => Real.sqrt (g s)
  have hf_cont : Continuous f := Real.continuous_sqrt.comp hg_cont
  let z : A := x * posCfc f (star x * x)
  have hz_star : star z = posCfc f (star x * x) * star x := by
    rw [star_mul, posCfc_star]
  have hzz1 : star z * z = posCfc (fun s => max (s - t) 0) (star x * x) := by
    rw [hz_star]
    have hid : posCfc (fun s : ℝ => s) (star x * x) = star x * x := posCfc_id ha
    have hm1 : posCfc f (star x * x) * (star x * x) = posCfc (fun s => f s * s) (star x * x) := by
      rw [posCfc_mul (f := f) (g := fun s => s) hf_cont continuous_id ha, hid]
    have hm2 : posCfc (fun s => f s * s) (star x * x) * posCfc f (star x * x) =
        posCfc (fun s => f s * s * f s) (star x * x) :=
      (posCfc_mul (f := fun s => f s * s) (g := f) (hf_cont.mul continuous_id) hf_cont ha).symm
    calc posCfc f (star x * x) * star x * (x * posCfc f (star x * x))
        = posCfc f (star x * x) * (star x * x) * posCfc f (star x * x) := by simp only [mul_assoc]
      _ = posCfc (fun s => f s * s * f s) (star x * x) := by rw [hm1, hm2]
      _ = posCfc (fun s => max (s - t) 0) (star x * x) := by
          refine posCfc_congr ha fun s _ => ?_
          have hsq : f s * s * f s = g s * s := by
            calc f s * s * f s = (f s * f s) * s := by ring
              _ = g s * s := by rw [Real.mul_self_sqrt (hg_nn s)]
          rw [hsq]
          dsimp [g]
          by_cases hst : t ≤ s
          · rw [max_eq_left hst, div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le ht hst))]
          · push Not at hst
            rw [max_eq_right (by linarith : s - t ≤ 0), zero_div, zero_mul]
  have hzz2 : z * star z = posCfc (fun s => max (s - t) 0) (x * star x) := by
    rw [hz_star]
    calc x * posCfc f (star x * x) * (posCfc f (star x * x) * star x)
        = x * (posCfc f (star x * x) * posCfc f (star x * x)) * star x := by simp only [mul_assoc]
      _ = x * posCfc g (star x * x) * star x := by
          rw [← posCfc_mul hf_cont hf_cont ha]
          congr 2; refine posCfc_congr ha fun s _ => Real.mul_self_sqrt (hg_nn s)
      _ = posCfc (fun s => s * g s) (x * star x) := mul_posCfc_star_mul_self x hg_cont
      _ = posCfc (fun s => max (s - t) 0) (x * star x) := by
          refine posCfc_congr hb fun s _ => ?_
          dsimp [g]
          by_cases hst : t ≤ s
          · rw [max_eq_left hst, mul_div_cancel₀ _ (ne_of_gt (lt_of_lt_of_le ht hst))]
          · push Not at hst
            rw [max_eq_right (by linarith : s - t ≤ 0), zero_div, mul_zero]
  let e := (CStarMatrix.toOneByOne (Fin 1) ℂ A).toStarAlgHom
  let Z : CStarMatrix (Fin ((1 : ℕ+) : ℕ)) (Fin ((1 : ℕ+) : ℕ)) A := e z
  have hZ1 : Z.conjTranspose * Z = ((PosMat.ofElem (star x * x) ha).cutDown t).2.1 := by
    rw [ofElem_cutDown_eq, ← hzz1, ← CStarMatrix.star_eq_conjTranspose]
    change star (e z) * e z = e (star z * z)
    rw [← map_star, ← map_mul]
  have hZ2 : Z * Z.conjTranspose = ((PosMat.ofElem (x * star x) hb).cutDown t).2.1 := by
    rw [ofElem_cutDown_eq, ← hzz2, ← CStarMatrix.star_eq_conjTranspose]
    change e z * star (e z) = e (z * star z)
    rw [← map_star, ← map_mul]
  have hcomm := CuntzSubequiv.star_mul_self_comm (p := (1 : ℕ+)) (q := (1 : ℕ+)) Z
  have heq1 : (⟨(1 : ℕ+), ⟨Z.conjTranspose * Z, conjTranspose_mul_self_nonneg Z⟩⟩ : PosMat A) =
      (PosMat.ofElem (star x * x) ha).cutDown t :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext hZ1))
  have heq2 : (⟨(1 : ℕ+), ⟨Z * Z.conjTranspose, mul_conjTranspose_self_nonneg Z⟩⟩ : PosMat A) =
      (PosMat.ofElem (x * star x) hb).cutDown t :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext hZ2))
  rwa [heq1, heq2] at hcomm

lemma ldfTauPos_star_mul_self (d : DimFunc A) (x : A) :
    ldfTauPos d (star x * x) (star_mul_self_nonneg x) =
      ldfTauPos d (x * star x) (by
        have : x * star x = star (star x) * star x := by rw [star_star]
        rw [this]; exact star_mul_self_nonneg (star x)) := by
  have hb : 0 ≤ x * star x := by
    have : x * star x = star (star x) * star x := by rw [star_star]
    rw [this]; exact star_mul_self_nonneg (star x)
  have hnorm : ‖x * star x‖ = ‖star x * x‖ := Quasitraces.norm_mul_star_self x
  unfold ldfTauPos
  rw [hnorm, intervalIntegral.integral_of_le (norm_nonneg _),
    intervalIntegral.integral_of_le (norm_nonneg _),
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have h1 := cutDown_star_mul_self_cuntz x ht.1
  have h2 := cutDown_star_mul_self_cuntz (star x) ht.1
  have h2' : CuntzSubequiv ((PosMat.ofElem (x * star x) hb).cutDown t)
      ((PosMat.ofElem (star x * x) (star_mul_self_nonneg x)).cutDown t) := by
    have heq1 : PosMat.ofElem (x * star x) hb =
        PosMat.ofElem (star (star x) * star x) (star_mul_self_nonneg (star x)) := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      change CStarMatrix.toOneByOne (Fin 1) ℂ A (x * star x) =
        CStarMatrix.toOneByOne (Fin 1) ℂ A (star (star x) * star x)
      rw [star_star]
    have heq2 : PosMat.ofElem (star x * x) (star_mul_self_nonneg x) =
        PosMat.ofElem (star x * star (star x)) (by
          have : star x * star (star x) = star (star (star x)) * star (star x) := by rw [star_star]
          rw [this]; exact star_mul_self_nonneg _) := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      change CStarMatrix.toOneByOne (Fin 1) ℂ A (star x * x) =
        CStarMatrix.toOneByOne (Fin 1) ℂ A (star x * star (star x))
      rw [star_star]
    rw [heq1, heq2]
    exact h2
  exact d.congr h1 h2'

end GeneralPosIntegral

/-! ### 3. Modularity & Additivity on `C(X, ℂ)` for `d ∈ LDF C(X, ℂ)` -/

section CommutativeAdditivity

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Lift a continuous real function `f : C(X, ℝ)` to `C(X, ℂ)`. -/
def ofRealC (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

omit [CompactSpace X] [T2Space X] in
@[simp] lemma ofRealC_apply (f : C(X, ℝ)) (x : X) : ofRealC f x = (f x : ℂ) := rfl

omit [CompactSpace X] [T2Space X] in
lemma ofRealC_nonneg {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) : (0 : C(X, ℂ)) ≤ ofRealC f := by
  let s : C(X, ℂ) := ⟨fun x => (Real.sqrt (f x) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp f.continuous)⟩
  have hs : star s * s = ofRealC f := by
    ext x
    change star (Real.sqrt (f x) : ℂ) * (Real.sqrt (f x) : ℂ) = (f x : ℂ)
    simp [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hf x)]
  rw [← hs]; exact star_mul_self_nonneg s

omit [CompactSpace X] [T2Space X] in
lemma ofRealC_le {f g : C(X, ℝ)} (h : ∀ x, f x ≤ g x) : ofRealC f ≤ ofRealC g := by
  have h0 : (0 : C(X, ℂ)) ≤ ofRealC (g - f) := ofRealC_nonneg fun x => sub_nonneg.mpr (h x)
  have heq : ofRealC (g - f) = ofRealC g - ofRealC f := by ext x; simp
  rw [heq] at h0
  exact sub_nonneg.mp h0

omit [T2Space X] in
lemma posCfc_ofRealC (φ : ℝ → ℝ) (hφ : Continuous φ) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    posCfc φ (ofRealC f) = ofRealC ⟨fun x => φ (f x), hφ.comp f.continuous⟩ := by
  ext x
  let ev : C(X, ℂ) →⋆ₐ[ℂ] ℂ := ContinuousMap.evalStarAlgHom ℂ ℂ x
  have h1 := posCfc_map_starAlgHom ev hφ (ofRealC_nonneg hf)
  change ev (posCfc φ (ofRealC f)) = (φ (f x) : ℂ)
  rw [h1]
  change posCfc φ (f x : ℂ) = (φ (f x) : ℂ)
  unfold posCfc
  have hnorm : IsStarNormal (f x : ℂ) := (Complex.nonneg_iff.mpr ⟨hf x, rfl⟩).isSelfAdjoint.isStarNormal
  have hval : cfc (fun z : ℂ => (φ z.re : ℂ)) (f x : ℂ) =
      cfc (fun _ : ℂ => (φ (f x) : ℂ)) (f x : ℂ) := by
    refine cfc_congr fun z hz => ?_
    have hz_eq : z = (f x : ℂ) := by
      have := spectrum.mem_iff.mp hz
      rw [isUnit_iff_ne_zero] at this
      push Not at this
      exact sub_eq_zero.mp this
    rw [hz_eq, Complex.ofReal_re]
  rw [hval, cfc_const (R := ℂ) (φ (f x) : ℂ) (f x : ℂ)]
  simp

private lemma cstarMat2_nonneg_of_pointwise (M : CStarMatrix (Fin 2) (Fin 2) C(X, ℂ))
    (hH : ∀ x, (CStarMatrix.ofMatrix.symm (M.map (ContinuousMap.evalStarAlgHom ℂ ℂ x))).IsHermitian)
    (hpos : ∀ x (v : Fin 2 → ℂ),
      0 ≤ (star v ⬝ᵥ (CStarMatrix.ofMatrix.symm (M.map (ContinuousMap.evalStarAlgHom ℂ ℂ x))).mulVec v).re) :
    0 ≤ M := by
  have hstar : star M = M := by
    ext i j x
    have hx := hH x
    have hij := congrArg (fun N => N i j) hx.eq
    exact hij
  have hsa : IsSelfAdjoint M := hstar
  have hspec : ∀ z ∈ spectrum ℂ M, 0 ≤ z := fun z hz => by
    have hre : z.im = 0 := by
      have := IsSelfAdjoint.mem_spectrum_eq_re hsa hz
      have hcz : (z.re : ℂ) = z := by simpa using this.symm
      simpa using congrArg Complex.im hcz.symm
    have hge0 : 0 ≤ z.re := by
      by_contra hlt
      push Not at hlt
      have hinv : IsUnit (algebraMap ℂ (CStarMatrix (Fin 2) (Fin 2) C(X, ℂ)) z - M) := by
        let B_x : X → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
          CStarMatrix.ofMatrix.symm ((algebraMap ℂ (CStarMatrix (Fin 2) (Fin 2) C(X, ℂ)) z - M).map
            (ContinuousMap.evalStarAlgHom ℂ ℂ x))
        have hdet_ne : ∀ x : X, Matrix.det (B_x x) ≠ 0 := fun x hdet => by
          let A_x : Matrix (Fin 2) (Fin 2) ℂ :=
            CStarMatrix.ofMatrix.symm (M.map (ContinuousMap.evalStarAlgHom ℂ ℂ x))
          have hsub : B_x x = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A_x := by
            ext i j
            change ((algebraMap ℂ (CStarMatrix (Fin 2) (Fin 2) C(X, ℂ)) z - M) i j) x =
              z * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j - M i j x
            simp only [CStarMatrix.sub_apply, CStarMatrix.algebraMap_apply, ContinuousMap.sub_apply,
              Matrix.one_apply]
            split_ifs <;> simp
          rw [hsub] at hdet
          obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
          have hAv : A_x.mulVec v = z • v := by
            have h1 : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec v - A_x.mulVec v = 0 := by
              simpa [Matrix.sub_mulVec] using hv0
            have h2 : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec v = z • v := by
              rw [Matrix.smul_mulVec, Matrix.one_mulVec]
            rw [h2] at h1
            exact (sub_eq_zero.mp h1).symm
          have hdot := hpos x v
          rw [hAv, dotProduct_smul, smul_eq_mul] at hdot
          have hvnorm : 0 < (star v ⬝ᵥ v).re := by
            have hsum : (star v ⬝ᵥ v).re = ∑ i : Fin 2, Complex.normSq (v i) := by
              simp [dotProduct, Complex.normSq_apply]
            rw [hsum]
            obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
              by_contra hall; push Not at hall; exact hv_ne (funext hall)
            exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (v j))
              ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
          have hvim : (star v ⬝ᵥ v).im = 0 := by
            simp [dotProduct]; ring
          rw [Complex.mul_re, hre, hvim, mul_zero, sub_zero] at hdot
          nlinarith
        have hB_entry : ∀ i j : Fin 2, Continuous (fun x => B_x x i j) := fun i j =>
          ((algebraMap ℂ (CStarMatrix (Fin 2) (Fin 2) C(X, ℂ)) z - M) i j).continuous
        have hdet_cont : Continuous (fun x => (B_x x).det) := by
          have h_eq : (fun x => (B_x x).det) =
              fun x => B_x x 0 0 * B_x x 1 1 - B_x x 0 1 * B_x x 1 0 := by
            ext x; exact Matrix.det_fin_two (B_x x)
          rw [h_eq]
          exact ((hB_entry 0 0).mul (hB_entry 1 1)).sub ((hB_entry 0 1).mul (hB_entry 1 0))
        have hadj_entry : ∀ i j : Fin 2, Continuous (fun x => (B_x x).adjugate i j) := fun i j => by
          fin_cases i <;> fin_cases j
          · simpa [Matrix.adjugate_fin_two] using hB_entry 1 1
          · change Continuous (fun x => (B_x x).adjugate 0 1); simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact (hB_entry 0 1).neg
          · change Continuous (fun x => (B_x x).adjugate 1 0); simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact (hB_entry 1 0).neg
          · simpa [Matrix.adjugate_fin_two] using hB_entry 0 0
        let Minv : CStarMatrix (Fin 2) (Fin 2) C(X, ℂ) :=
          CStarMatrix.ofMatrix fun i j =>
            ⟨fun x => (B_x x)⁻¹ i j, by
              have h_eq : (fun x => (B_x x)⁻¹ i j) = fun x => (B_x x).det⁻¹ * (B_x x).adjugate i j := by
                ext x; simp [Matrix.inv_def]
              rw [h_eq]
              exact (hdet_cont.inv₀ hdet_ne).mul (hadj_entry i j)⟩
        refine isUnit_iff_exists.mpr ⟨Minv, ?_, ?_⟩
        · ext i j x
          have hx := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N i j)
            (Matrix.mul_nonsing_inv (B_x x) (Ne.isUnit (hdet_ne x)))
          change (∑ k : Fin 2, B_x x i k * (B_x x)⁻¹ k j) =
            (1 : CStarMatrix (Fin 2) (Fin 2) C(X, ℂ)) i j x
          simpa [Matrix.mul_apply, Matrix.one_apply, CStarMatrix.one_apply, apply_ite (fun f : C(X, ℂ) => f x)] using hx
        · ext i j x
          have hx := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N i j)
            (Matrix.nonsing_inv_mul (B_x x) (Ne.isUnit (hdet_ne x)))
          change (∑ k : Fin 2, (B_x x)⁻¹ i k * B_x x k j) =
            (1 : CStarMatrix (Fin 2) (Fin 2) C(X, ℂ)) i j x
          simpa [Matrix.mul_apply, Matrix.one_apply, CStarMatrix.one_apply, apply_ite (fun f : C(X, ℂ) => f x)] using hx
      exact hz hinv
    exact Complex.nonneg_iff.mpr ⟨hge0, hre.symm⟩
  have hnorm : IsStarNormal M := hsa.isStarNormal
  have hsqrt_cont : ContinuousOn (fun z : ℂ => (Real.sqrt (max z.re 0) : ℂ)) (spectrum ℂ M) :=
    (Complex.continuous_ofReal.comp
      ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).comp
        Complex.continuous_re)).continuousOn
  have hsq : star (cfc (fun z : ℂ => (Real.sqrt (max z.re 0) : ℂ)) M) *
      cfc (fun z : ℂ => (Real.sqrt (max z.re 0) : ℂ)) M = M := by
    rw [← cfc_star (R := ℂ), ← cfc_mul (R := ℂ) _ _ M hsqrt_cont.star hsqrt_cont]
    calc cfc (fun z : ℂ => star (Real.sqrt (max z.re 0) : ℂ) * (Real.sqrt (max z.re 0) : ℂ)) M
        = cfc (id : ℂ → ℂ) M := by
          refine cfc_congr fun z hz => ?_
          have hre := Complex.nonneg_iff.mp (hspec z hz)
          simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            max_eq_left hre.1, Real.mul_self_sqrt hre.1, id_eq]
          exact Complex.ext (by simp) (by simp [hre.2.symm])
      _ = M := cfc_id' ℂ M
  rw [← hsq]
  exact star_mul_self_nonneg _

@[simp] private lemma ofMatrix_eval {R : Type*} {m n : Type*} (M : m → n → R) (i : m) (j : n) :
    (CStarMatrix.ofMatrix (m := m) (n := n) M) i j = M i j := rfl

/-- Helper: entry-wise formula for `diag(a, b)` as a `2 × 2` `CStarMatrix`. -/
private def diag2 {R : Type*} [Zero R] (a b : R) : CStarMatrix (Fin 2) (Fin 2) R :=
  CStarMatrix.ofMatrix fun i j =>
    if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then b else 0

private lemma diag2_eq_blockDiag {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (a b : R) :
    diag2 a b = PosMat.blockDiag (p := (1 : ℕ+)) (q := (1 : ℕ+))
      (CStarMatrix.toOneByOne (Fin 1) ℂ R a) (CStarMatrix.toOneByOne (Fin 1) ℂ R b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 400000 in
/-- Key 2×2 matrix Cuntz inequality: `diag(h₁, h₂) ≾ diag(h₁ + h₂, min(h₁, h₂))` in `M_2(C(X, ℂ))_+`. -/
lemma diag_cuntz_add_min (h₁ h₂ : C(X, ℝ)) (hh₁ : ∀ x, 0 ≤ h₁ x) (hh₂ : ∀ x, 0 ≤ h₂ x) :
    CuntzSubequiv
      ((PosMat.ofElem (ofRealC h₁) (ofRealC_nonneg hh₁)).oplus
        (PosMat.ofElem (ofRealC h₂) (ofRealC_nonneg hh₂)))
      ((PosMat.ofElem (ofRealC (h₁ + h₂)) (ofRealC_nonneg fun x => add_nonneg (hh₁ x) (hh₂ x))).oplus
        (PosMat.ofElem (ofRealC (h₁ ⊓ h₂)) (ofRealC_nonneg fun x => le_min (hh₁ x) (hh₂ x)))) := by
  let A : CStarMatrix (Fin 2) (Fin 2) C(X, ℂ) := diag2 (ofRealC h₁) (ofRealC h₂)
  let B : CStarMatrix (Fin 2) (Fin 2) C(X, ℂ) := diag2 (ofRealC (h₁ + h₂)) (ofRealC (h₁ ⊓ h₂))
  have hA_eq : A = ((PosMat.ofElem (ofRealC h₁) (ofRealC_nonneg hh₁)).oplus
      (PosMat.ofElem (ofRealC h₂) (ofRealC_nonneg hh₂))).2.1 := diag2_eq_blockDiag _ _
  have hB_eq : B = ((PosMat.ofElem (ofRealC (h₁ + h₂))
        (ofRealC_nonneg fun x => add_nonneg (hh₁ x) (hh₂ x))).oplus
      (PosMat.ofElem (ofRealC (h₁ ⊓ h₂))
        (ofRealC_nonneg fun x => le_min (hh₁ x) (hh₂ x)))).2.1 := diag2_eq_blockDiag _ _
  have hA_nn : 0 ≤ A := hA_eq ▸ ((PosMat.ofElem (ofRealC h₁) (ofRealC_nonneg hh₁)).oplus
    (PosMat.ofElem (ofRealC h₂) (ofRealC_nonneg hh₂))).2.2
  have hB_nn : 0 ≤ B := hB_eq ▸ ((PosMat.ofElem (ofRealC (h₁ + h₂))
      (ofRealC_nonneg fun x => add_nonneg (hh₁ x) (hh₂ x))).oplus
    (PosMat.ofElem (ofRealC (h₁ ⊓ h₂))
      (ofRealC_nonneg fun x => le_min (hh₁ x) (hh₂ x)))).2.2
  intro ε hε
  let δ : ℝ := ε / 5
  have hδ : 0 < δ := by positivity
  let denom : C(X, ℝ) := ⟨fun x => Real.sqrt (h₁ x + h₂ x + δ),
    Real.continuous_sqrt.comp ((h₁.continuous.add h₂.continuous).add continuous_const)⟩
  have hdenom_pos : ∀ x, 0 < denom x := fun x =>
    Real.sqrt_pos.mpr (by linarith [hh₁ x, hh₂ x])
  let s1 : C(X, ℝ) := ⟨fun x => Real.sqrt (h₁ x) / denom x,
    (Real.continuous_sqrt.comp h₁.continuous).div denom.continuous fun x => (hdenom_pos x).ne'⟩
  let s2 : C(X, ℝ) := ⟨fun x => Real.sqrt (h₂ x) / denom x,
    (Real.continuous_sqrt.comp h₂.continuous).div denom.continuous fun x => (hdenom_pos x).ne'⟩
  let W : CStarMatrix (Fin 2) (Fin 2) C(X, ℂ) :=
    CStarMatrix.ofMatrix fun i j =>
      if i = 0 then (if j = 0 then ofRealC s1 else -ofRealC s2)
      else (if j = 0 then ofRealC s2 else ofRealC s1)
  have hW_conj : W.conjTranspose * A * W ≤ (4 : ℂ) • B := by
    rw [← sub_nonneg]
    refine cstarMat2_nonneg_of_pointwise _ (fun x => ?_) (fun x v => ?_)
    · have hsa : IsSelfAdjoint ((4 : ℂ) • B - W.conjTranspose * A * W) := by
        refine (IsSelfAdjoint.smul (by simp) hB_nn.isSelfAdjoint).sub ?_
        rw [IsSelfAdjoint, ← CStarMatrix.star_eq_conjTranspose, star_mul, star_mul, star_star,
          hA_nn.isSelfAdjoint.star_eq, mul_assoc]
      exact hsa.map (mapMatStarAlgHom (p := (2 : ℕ+)) (ContinuousMap.evalStarAlgHom ℂ ℂ x))
    · let a := h₁ x
      let b := h₂ x
      let d_val := a + b + δ
      have ha0 : 0 ≤ a := hh₁ x
      have hb0 : 0 ≤ b := hh₂ x
      have hd0 : 0 < d_val := by linarith
      have hs1_sq : s1 x * s1 x = a / d_val := by
        change (Real.sqrt a / Real.sqrt d_val) * (Real.sqrt a / Real.sqrt d_val) = a / d_val
        rw [div_mul_div_comm, Real.mul_self_sqrt ha0, Real.mul_self_sqrt hd0.le]
      have hs2_sq : s2 x * s2 x = b / d_val := by
        change (Real.sqrt b / Real.sqrt d_val) * (Real.sqrt b / Real.sqrt d_val) = b / d_val
        rw [div_mul_div_comm, Real.mul_self_sqrt hb0, Real.mul_self_sqrt hd0.le]
      have hquad_sub : (star v ⬝ᵥ (CStarMatrix.ofMatrix.symm
          (((4 : ℂ) • B - W.conjTranspose * A * W).map (ContinuousMap.evalStarAlgHom ℂ ℂ x))).mulVec v).re =
          4 * ((a + b) * Complex.normSq (v 0) + min a b * Complex.normSq (v 1)) -
          (a * Complex.normSq ((s1 x : ℂ) * v 0 - (s2 x : ℂ) * v 1) +
           b * Complex.normSq ((s2 x : ℂ) * v 0 + (s1 x : ℂ) * v 1)) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, CStarMatrix.ofMatrix_symm_apply,
          CStarMatrix.map_apply, CStarMatrix.sub_apply, CStarMatrix.smul_apply, CStarMatrix.mul_apply,
          CStarMatrix.conjTranspose_apply, W, A, B, diag2, ofMatrix_eval,
          ContinuousMap.evalStarAlgHom_apply, ofRealC_apply, Fin.isValue, ite_true, ite_false,
          zero_ne_one, one_ne_zero, and_self, and_false, false_and,
          ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply,
          ContinuousMap.mul_apply, ContinuousMap.neg_apply, ContinuousMap.star_apply,
          ContinuousMap.zero_apply, ContinuousMap.inf_apply, Pi.star_apply,
          Complex.star_def, Complex.conj_ofReal, smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im]
        dsimp [a, b]; ring
      rw [hquad_sub, sub_nonneg]
      have hpar1 : Complex.normSq ((s1 x : ℂ) * v 0 - (s2 x : ℂ) * v 1) ≤
          2 * (s1 x * s1 x * Complex.normSq (v 0) + s2 x * s2 x * Complex.normSq (v 1)) := by
        have h := Complex.normSq_nonneg ((s1 x : ℂ) * v 0 + (s2 x : ℂ) * v 1)
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h ⊢
        nlinarith
      have hpar2 : Complex.normSq ((s2 x : ℂ) * v 0 + (s1 x : ℂ) * v 1) ≤
          2 * (s2 x * s2 x * Complex.normSq (v 0) + s1 x * s1 x * Complex.normSq (v 1)) := by
        have h := Complex.normSq_nonneg ((s2 x : ℂ) * v 0 - (s1 x : ℂ) * v 1)
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h ⊢
        nlinarith
      have hc0 : (a * (a / d_val) + b * (b / d_val)) ≤ a + b := by
        have : a * (a / d_val) + b * (b / d_val) = (a * a + b * b) / d_val := by ring
        rw [this, div_le_iff₀ hd0]; nlinarith
      have hc1 : (a * (b / d_val) + b * (a / d_val)) ≤ 2 * min a b := by
        have : a * (b / d_val) + b * (a / d_val) = (2 * a * b) / d_val := by ring
        rw [this, div_le_iff₀ hd0]
        rcases le_total a b with hab | hba
        · rw [min_eq_left hab]; nlinarith
        · rw [min_eq_right hba]; nlinarith
      have hnv0 := Complex.normSq_nonneg (v 0)
      have hnv1 := Complex.normSq_nonneg (v 1)
      calc a * Complex.normSq ((s1 x : ℂ) * v 0 - (s2 x : ℂ) * v 1) +
            b * Complex.normSq ((s2 x : ℂ) * v 0 + (s1 x : ℂ) * v 1)
          ≤ a * (2 * (s1 x * s1 x * Complex.normSq (v 0) + s2 x * s2 x * Complex.normSq (v 1))) +
            b * (2 * (s2 x * s2 x * Complex.normSq (v 0) + s1 x * s1 x * Complex.normSq (v 1))) := by
              gcongr
        _ = 2 * ((a * (a / d_val) + b * (b / d_val)) * Complex.normSq (v 0) +
              (a * (b / d_val) + b * (a / d_val)) * Complex.normSq (v 1)) := by
              rw [hs1_sq, hs2_sq]; ring
        _ ≤ 2 * ((a + b) * Complex.normSq (v 0) + (2 * min a b) * Complex.normSq (v 1)) := by
              gcongr
        _ ≤ 4 * ((a + b) * Complex.normSq (v 0) + min a b * Complex.normSq (v 1)) := by
              nlinarith
  have hWAW_nn : 0 ≤ W.conjTranspose * A * W := by
    rw [← CStarMatrix.star_eq_conjTranspose]
    exact Quasitraces.star_mul_mul_nonneg hA_nn W
  have h4B_nn : 0 ≤ (4 : ℂ) • B := by
    simpa using Quasitraces.smul_le_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) hB_nn
  have hsub1 : CuntzSubequiv ⟨(2 : ℕ+), ⟨W.conjTranspose * A * W, hWAW_nn⟩⟩ ⟨(2 : ℕ+), ⟨B, hB_nn⟩⟩ :=
    CuntzSubequiv.trans (CuntzSubequiv.of_le hWAW_nn h4B_nn hW_conj)
      (CuntzSubequiv.smul_le (by norm_num : (0 : ℝ) ≤ 4) ⟨(2 : ℕ+), ⟨B, hB_nn⟩⟩)
  let q : C(X, ℝ) := ⟨fun x => (h₁ x + h₂ x) / (h₁ x + h₂ x + δ),
    (h₁.continuous.add h₂.continuous).div ((h₁.continuous.add h₂.continuous).add continuous_const)
      fun x => ne_of_gt (by linarith [hh₁ x, hh₂ x])⟩
  have hWW : W * W.conjTranspose = diag2 (ofRealC q) (ofRealC q) := by
    ext i j x
    have hd : 0 < h₁ x + h₂ x + δ := by linarith [hh₁ x, hh₂ x]
    have hs1 : s1 x * s1 x = h₁ x / (h₁ x + h₂ x + δ) := by
      change (Real.sqrt (h₁ x) / Real.sqrt (h₁ x + h₂ x + δ)) *
        (Real.sqrt (h₁ x) / Real.sqrt (h₁ x + h₂ x + δ)) = _
      rw [div_mul_div_comm, Real.mul_self_sqrt (hh₁ x), Real.mul_self_sqrt hd.le]
    have hs2 : s2 x * s2 x = h₂ x / (h₁ x + h₂ x + δ) := by
      change (Real.sqrt (h₂ x) / Real.sqrt (h₁ x + h₂ x + δ)) *
        (Real.sqrt (h₂ x) / Real.sqrt (h₁ x + h₂ x + δ)) = _
      rw [div_mul_div_comm, Real.mul_self_sqrt (hh₂ x), Real.mul_self_sqrt hd.le]
    (obtain rfl | rfl : i = 0 ∨ i = 1 := by omega) <;>
    (obtain rfl | rfl : j = 0 ∨ j = 1 := by omega) <;>
    · simp only [CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.conjTranspose_apply, W, diag2,
        ofMatrix_eval, Fin.isValue, ite_true, ite_false, zero_ne_one, one_ne_zero,
        and_self, and_false, false_and, ContinuousMap.add_apply, ContinuousMap.mul_apply,
        ContinuousMap.neg_apply, ContinuousMap.star_apply, ContinuousMap.zero_apply,
        ofRealC_apply, Complex.star_def, map_neg, Complex.conj_ofReal, mul_neg, neg_mul, neg_neg]
      first
      | (rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add];
         congr 1; simp only [q, ContinuousMap.coe_mk]; linarith [hs1, hs2, add_div (h₁ x) (h₂ x) (h₁ x + h₂ x + δ)])
      | ring
  have hdiff_mat : W * (W.conjTranspose * A * W) * W.conjTranspose - A =
      PosMat.blockDiag (p := (1 : ℕ+)) (q := (1 : ℕ+))
        (CStarMatrix.toOneByOne (Fin 1) ℂ C(X, ℂ) (ofRealC ((q * q - 1) * h₁)))
        (CStarMatrix.toOneByOne (Fin 1) ℂ C(X, ℂ) (ofRealC ((q * q - 1) * h₂))) := by
    rw [← diag2_eq_blockDiag]
    have hassoc : W * (W.conjTranspose * A * W) * W.conjTranspose =
        (W * W.conjTranspose) * A * (W * W.conjTranspose) := by simp only [mul_assoc]
    rw [hassoc, hWW]
    ext i j x
    (obtain rfl | rfl : i = 0 ∨ i = 1 := by omega) <;>
    (obtain rfl | rfl : j = 0 ∨ j = 1 := by omega) <;>
    · simp only [CStarMatrix.sub_apply, CStarMatrix.mul_apply, Fin.sum_univ_two, A, diag2,
        ofMatrix_eval, Fin.isValue, ite_true, ite_false, zero_ne_one, one_ne_zero,
        and_self, and_false, false_and, ContinuousMap.sub_apply,
        ContinuousMap.mul_apply, ContinuousMap.one_apply, ContinuousMap.zero_apply,
        ofRealC_apply, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
      try ring
  have hbound : ∀ (h : C(X, ℝ)), (∀ x, 0 ≤ h x) → (∀ x, h x ≤ h₁ x + h₂ x + δ) →
      ‖CStarMatrix.toOneByOne (Fin 1) ℂ C(X, ℂ) (ofRealC ((q * q - 1) * h))‖ ≤ 2 * δ := by
    intro h hh hle_sum
    have hnorm_1 : ‖CStarMatrix.toOneByOne (Fin 1) ℂ C(X, ℂ) (ofRealC ((q * q - 1) * h))‖ ≤
        ‖ofRealC ((q * q - 1) * h)‖ :=
      starAlgHom_norm_le (CStarMatrix.toOneByOne (Fin 1) ℂ C(X, ℂ)).toStarAlgHom _
    refine hnorm_1.trans ((ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_)
    change ‖((((q x * q x - 1) * h x : ℝ) : ℂ))‖ ≤ 2 * δ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh x)]
    have hd : 0 < h₁ x + h₂ x + δ := by linarith [hh₁ x, hh₂ x]
    have hq0 : 0 ≤ q x := div_nonneg (by linarith [hh₁ x, hh₂ x]) hd.le
    have hq1 : q x ≤ 1 := div_le_one_of_le₀ (by linarith) hd.le
    have habs : |q x * q x - 1| = (1 - q x) * (1 + q x) := by
      rw [abs_of_nonpos (by nlinarith)]; ring
    rw [habs]
    have h1mq : 1 - q x = δ / (h₁ x + h₂ x + δ) := by
      dsimp [q]; field_simp [hd.ne']; ring
    calc (1 - q x) * (1 + q x) * h x ≤ (1 - q x) * 2 * (h₁ x + h₂ x + δ) := by
          have : (1 - q x) * (1 + q x) ≤ (1 - q x) * 2 := by nlinarith
          nlinarith [hh x, hle_sum x]
      _ = 2 * δ := by rw [h1mq]; field_simp [hd.ne']
  have hnorm_close : ‖W * (W.conjTranspose * A * W) * W.conjTranspose - A‖ ≤ 2 * δ := by
    rw [hdiff_mat]
    refine (norm_blockDiag_le (p := 1) (q := 1) _ _).trans (max_le ?_ ?_)
    · exact hbound h₁ hh₁ (fun x => by linarith [hh₂ x])
    · exact hbound h₂ hh₂ (fun x => by linarith [hh₁ x])
  have hden_pos : 0 < 2 * (‖W‖ ^ 2 + 1) := by positivity
  obtain ⟨y0, hy0⟩ := hsub1 (ε / (2 * (‖W‖ ^ 2 + 1))) (div_pos hε hden_pos)
  let y : CStarMatrix (Fin 2) (Fin 2) C(X, ℂ) := y0
  have hy : ‖y.conjTranspose * B * y - W.conjTranspose * A * W‖ < ε / (2 * (‖W‖ ^ 2 + 1)) := hy0
  refine ⟨y * W.conjTranspose, ?_⟩
  rw [← hA_eq, ← hB_eq]
  change ‖(y * W.conjTranspose).conjTranspose * B * (y * W.conjTranspose) - A‖ < ε
  have hsplit : (y * W.conjTranspose).conjTranspose * B * (y * W.conjTranspose) - A =
      W * (y.conjTranspose * B * y - W.conjTranspose * A * W) * W.conjTranspose +
        (W * (W.conjTranspose * A * W) * W.conjTranspose - A) := by
    have hct : (y * W.conjTranspose).conjTranspose = W * y.conjTranspose := by
      change star (y * star W) = W * star y
      rw [star_mul, star_star]
    rw [hct]; noncomm_ring
  rw [hsplit]
  have hterm1 : ‖W * (y.conjTranspose * B * y - W.conjTranspose * A * W) * W.conjTranspose‖ ≤
      ‖W‖ ^ 2 * ‖y.conjTranspose * B * y - W.conjTranspose * A * W‖ := by
    calc ‖W * (y.conjTranspose * B * y - W.conjTranspose * A * W) * W.conjTranspose‖
        ≤ ‖W * (y.conjTranspose * B * y - W.conjTranspose * A * W)‖ * ‖W.conjTranspose‖ :=
          cstarMatrix_norm_mul_le _ _
      _ ≤ (‖W‖ * ‖y.conjTranspose * B * y - W.conjTranspose * A * W‖) * ‖W‖ := by
          rw [cstarMatrix_norm_conjTranspose]; gcongr; exact cstarMatrix_norm_mul_le _ _
      _ = ‖W‖ ^ 2 * ‖y.conjTranspose * B * y - W.conjTranspose * A * W‖ := by ring
  have hterm1_lt : ‖W‖ ^ 2 * ‖y.conjTranspose * B * y - W.conjTranspose * A * W‖ < ε / 2 := by
    calc ‖W‖ ^ 2 * ‖y.conjTranspose * B * y - W.conjTranspose * A * W‖
        ≤ ‖W‖ ^ 2 * (ε / (2 * (‖W‖ ^ 2 + 1))) := by gcongr
      _ < (‖W‖ ^ 2 + 1) * (ε / (2 * (‖W‖ ^ 2 + 1))) := by
          have : 0 < ε / (2 * (‖W‖ ^ 2 + 1)) := div_pos hε hden_pos
          nlinarith
      _ = ε / 2 := by field_simp
  calc _ ≤ ‖W * (y.conjTranspose * B * y - W.conjTranspose * A * W) * W.conjTranspose‖ +
          ‖W * (W.conjTranspose * A * W) * W.conjTranspose - A‖ := norm_add_le _ _
    _ < ε / 2 + 2 * δ := by linarith
    _ < ε := by dsimp [δ]; linarith

/-- Key 2×2 matrix Cuntz partition inequality: for `0 ≤ φ ≤ 1`,
`diag(g₁, g₂) ≾ diag(φ g₁ + g₂, (1 - φ) g₁ + g₂)` in `M_2(C(X, ℂ))_+`. -/
lemma diag_cuntz_partition (φ g₁ g₂ : C(X, ℝ))
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ x, 0 ≤ g₂ x) :
    CuntzSubequiv
      ((PosMat.ofElem (ofRealC g₁) (ofRealC_nonneg hg₁)).oplus
        (PosMat.ofElem (ofRealC g₂) (ofRealC_nonneg hg₂)))
      ((PosMat.ofElem (ofRealC (φ * g₁ + g₂))
          (ofRealC_nonneg fun x => add_nonneg (mul_nonneg (hφ0 x) (hg₁ x)) (hg₂ x))).oplus
        (PosMat.ofElem (ofRealC ((1 - φ) * g₁ + g₂))
          (ofRealC_nonneg fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr (hφ1 x)) (hg₁ x)) (hg₂ x)))) := by
  let A : CStarMatrix (Fin 2) (Fin 2) C(X, ℂ) := diag2 (ofRealC g₁) (ofRealC g₂)
  let B : CStarMatrix (Fin 2) (Fin 2) C(X, ℂ) :=
    diag2 (ofRealC (φ * g₁ + g₂)) (ofRealC ((1 - φ) * g₁ + g₂))
  have hA_eq : A = ((PosMat.ofElem (ofRealC g₁) (ofRealC_nonneg hg₁)).oplus
      (PosMat.ofElem (ofRealC g₂) (ofRealC_nonneg hg₂))).2.1 := diag2_eq_blockDiag _ _
  have hB_eq : B = ((PosMat.ofElem (ofRealC (φ * g₁ + g₂))
        (ofRealC_nonneg fun x => add_nonneg (mul_nonneg (hφ0 x) (hg₁ x)) (hg₂ x))).oplus
      (PosMat.ofElem (ofRealC ((1 - φ) * g₁ + g₂))
        (ofRealC_nonneg fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr (hφ1 x)) (hg₁ x)) (hg₂ x)))).2.1 :=
    diag2_eq_blockDiag _ _
  have hA_nn : 0 ≤ A := hA_eq ▸ ((PosMat.ofElem (ofRealC g₁) (ofRealC_nonneg hg₁)).oplus
    (PosMat.ofElem (ofRealC g₂) (ofRealC_nonneg hg₂))).2.2
  have hB_nn : 0 ≤ B := hB_eq ▸ ((PosMat.ofElem (ofRealC (φ * g₁ + g₂))
      (ofRealC_nonneg fun x => add_nonneg (mul_nonneg (hφ0 x) (hg₁ x)) (hg₂ x))).oplus
    (PosMat.ofElem (ofRealC ((1 - φ) * g₁ + g₂))
      (ofRealC_nonneg fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr (hφ1 x)) (hg₁ x)) (hg₂ x)))).2.2
  let c1 : C(X, ℝ) := ⟨fun x => Real.sqrt (φ x), Real.continuous_sqrt.comp φ.continuous⟩
  let c2 : C(X, ℝ) := ⟨fun x => Real.sqrt (1 - φ x),
    Real.continuous_sqrt.comp (continuous_const.sub φ.continuous)⟩
  let U : CStarMatrix (Fin 2) (Fin 2) C(X, ℂ) :=
    CStarMatrix.ofMatrix fun i j =>
      if i = 0 then (if j = 0 then ofRealC c1 else -ofRealC c2)
      else (if j = 0 then ofRealC c2 else ofRealC c1)
  have hle : A ≤ (2 : ℂ) • (U.conjTranspose * B * U) := by
    rw [← sub_nonneg]
    refine cstarMat2_nonneg_of_pointwise _ (fun x => ?_) (fun x v => ?_)
    · have hsa : IsSelfAdjoint ((2 : ℂ) • (U.conjTranspose * B * U) - A) := by
        refine (IsSelfAdjoint.smul (by simp) ?_).sub hA_nn.isSelfAdjoint
        rw [IsSelfAdjoint, ← CStarMatrix.star_eq_conjTranspose, star_mul, star_mul, star_star,
          hB_nn.isSelfAdjoint.star_eq, mul_assoc]
      exact hsa.map (mapMatStarAlgHom (p := (2 : ℕ+)) (ContinuousMap.evalStarAlgHom ℂ ℂ x))
    · let α := φ x
      let β := 1 - φ x
      have hα : 0 ≤ α := hφ0 x
      have hβ : 0 ≤ β := sub_nonneg.mpr (hφ1 x)
      have hc1_sq : c1 x * c1 x = α := Real.mul_self_sqrt hα
      have hc2_sq : c2 x * c2 x = β := Real.mul_self_sqrt hβ
      have hquad : (star v ⬝ᵥ (CStarMatrix.ofMatrix.symm
          (((2 : ℂ) • (U.conjTranspose * B * U) - A).map (ContinuousMap.evalStarAlgHom ℂ ℂ x))).mulVec v).re =
          g₁ x * Complex.normSq (((α - β : ℝ) : ℂ) * v 0 - ((2 * c1 x * c2 x : ℝ) : ℂ) * v 1) +
          2 * g₂ x * Complex.normSq (v 0) + g₂ x * Complex.normSq (v 1) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, CStarMatrix.ofMatrix_symm_apply,
          CStarMatrix.map_apply, CStarMatrix.sub_apply, CStarMatrix.smul_apply, CStarMatrix.mul_apply,
          CStarMatrix.conjTranspose_apply, U, A, B, diag2, ofMatrix_eval,
          ContinuousMap.evalStarAlgHom_apply, ofRealC_apply, Fin.isValue, ite_true, ite_false,
          zero_ne_one, one_ne_zero, and_self, and_false, false_and,
          ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply,
          ContinuousMap.mul_apply, ContinuousMap.neg_apply, ContinuousMap.star_apply,
          ContinuousMap.zero_apply, ContinuousMap.one_apply, Pi.star_apply,
          Complex.star_def, Complex.conj_ofReal, smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im]
        have h1 : c1 x * c1 x = α := hc1_sq
        have h2 : c2 x * c2 x = β := hc2_sq
        have h12 : (c1 x * c2 x) ^ 2 = α * β := by
          calc (c1 x * c2 x) ^ 2 = (c1 x * c1 x) * (c2 x * c2 x) := by ring
            _ = α * β := by rw [h1, h2]
        have hαβ : α + β = 1 := by dsimp [α, β]; ring
        have hβ_def : 1 - φ x = β := rfl
        have hα_def : φ x = α := rfl
        rw [hβ_def, hα_def]
        linear_combination
          (2 * g₁ x * ((v 0).re ^ 2 + (v 0).im ^ 2)) * α * h1 +
          (2 * g₁ x * ((v 0).re ^ 2 + (v 0).im ^ 2)) * β * h2 +
          (2 * g₁ x * ((v 1).re ^ 2 + (v 1).im ^ 2)) * α * h2 +
          (2 * g₁ x * ((v 1).re ^ 2 + (v 1).im ^ 2)) * β * h1 +
          (2 * g₂ x * ((v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2)) * (h1 + h2 - hαβ) -
          (4 * g₁ x * ((v 1).re ^ 2 + (v 1).im ^ 2)) * h12 -
          (g₁ x * ((v 0).re ^ 2 + (v 0).im ^ 2)) * (α + β + 1) * hαβ
      rw [hquad]
      have h1 := hg₁ x
      have h2 := hg₂ x
      have h3 := Complex.normSq_nonneg (((α - β : ℝ) : ℂ) * v 0 - ((2 * c1 x * c2 x : ℝ) : ℂ) * v 1)
      have h4 := Complex.normSq_nonneg (v 0)
      have h5 := Complex.normSq_nonneg (v 1)
      nlinarith
  have hUBU_nn : 0 ≤ U.conjTranspose * B * U := by
    rw [← CStarMatrix.star_eq_conjTranspose]
    exact Quasitraces.star_mul_mul_nonneg hB_nn U
  have h2UBU_nn : 0 ≤ (2 : ℂ) • (U.conjTranspose * B * U) := by
    simpa using Quasitraces.smul_le_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hUBU_nn
  have h1 : CuntzSubequiv ⟨(2 : ℕ+), ⟨A, hA_nn⟩⟩ ⟨(2 : ℕ+), ⟨U.conjTranspose * B * U, hUBU_nn⟩⟩ :=
    CuntzSubequiv.trans (CuntzSubequiv.of_le hA_nn h2UBU_nn hle)
      (CuntzSubequiv.smul_le (by norm_num : (0 : ℝ) ≤ 2) ⟨(2 : ℕ+), ⟨U.conjTranspose * B * U, hUBU_nn⟩⟩)
  have h2 : CuntzSubequiv ⟨(2 : ℕ+), ⟨U.conjTranspose * B * U, hUBU_nn⟩⟩ ⟨(2 : ℕ+), ⟨B, hB_nn⟩⟩ := by
    intro ε hε
    refine ⟨U, ?_⟩
    change ‖U.conjTranspose * B * U - U.conjTranspose * B * U‖ < ε
    rw [sub_self, norm_zero]; exact hε
  have hfin := CuntzSubequiv.trans h1 h2
  have heqA : (⟨(2 : ℕ+), ⟨A, hA_nn⟩⟩ : PosMat C(X, ℂ)) =
      (PosMat.ofElem (ofRealC g₁) (ofRealC_nonneg hg₁)).oplus
        (PosMat.ofElem (ofRealC g₂) (ofRealC_nonneg hg₂)) :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext hA_eq))
  have heqB : (⟨(2 : ℕ+), ⟨B, hB_nn⟩⟩ : PosMat C(X, ℂ)) =
      (PosMat.ofElem (ofRealC (φ * g₁ + g₂))
          (ofRealC_nonneg fun x => add_nonneg (mul_nonneg (hφ0 x) (hg₁ x)) (hg₂ x))).oplus
        (PosMat.ofElem (ofRealC ((1 - φ) * g₁ + g₂))
          (ofRealC_nonneg fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr (hφ1 x)) (hg₁ x)) (hg₂ x))) :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext hB_eq))
  rwa [heqA, heqB] at hfin

/-- Open-set valuation `μ(U) = sup { d(h) | 0 ≤ h ≤ 1, tsupport h ⊆ U }` on compact Hausdorff `X`. -/
noncomputable def openVal (d : DimFunc C(X, ℂ)) (U : Set X) : ℝ :=
  sSup { t : ℝ | ∃ (h : C(X, ℝ)) (hh : ∀ x, 0 ≤ h x),
    (∀ x, h x ≤ 1) ∧ tsupport h ⊆ U ∧ t = d (PosMat.ofElem (ofRealC h) (ofRealC_nonneg hh)) }

omit [T2Space X] in
private lemma ofElem_ofRealC_zero (hh : ∀ x : X, 0 ≤ (0 : C(X, ℝ)) x) :
    PosMat.ofElem (ofRealC (0 : C(X, ℝ))) (ofRealC_nonneg hh) = PosMat.zero C(X, ℂ) := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  ext i j x
  change ((0 : C(X, ℝ)) x : ℂ) = 0
  simp

omit [T2Space X] in
lemma openVal_bddAbove (d : DimFunc C(X, ℂ)) (U : Set X) :
    BddAbove { t : ℝ | ∃ (h : C(X, ℝ)) (hh : ∀ x, 0 ≤ h x),
      (∀ x, h x ≤ 1) ∧ tsupport h ⊆ U ∧ t = d (PosMat.ofElem (ofRealC h) (ofRealC_nonneg hh)) } := by
  refine ⟨1, ?_⟩
  rintro t ⟨h, hh, hle1, _, rfl⟩
  have hle : CuntzSubequiv (PosMat.ofElem (ofRealC h) (ofRealC_nonneg hh)) (PosMat.one C(X, ℂ)) := by
    refine CuntzSubequiv.of_le _ _ ?_
    let e := (CStarMatrix.toOneByOne (Fin 1) ℂ C(X, ℂ)).toStarAlgHom
    have h0 : 0 ≤ (1 : C(X, ℂ)) - ofRealC h := by
      have : (1 : C(X, ℂ)) = ofRealC 1 := by ext x; simp
      rw [this]; exact sub_nonneg.mpr (ofRealC_le hle1)
    have hsub : 0 ≤ e ((1 : C(X, ℂ)) - ofRealC h) := by
      rw [← posCfc_sqrt_mul_self h0, map_mul, map_star]
      exact star_mul_self_nonneg _
    rw [map_sub, map_one] at hsub
    exact sub_nonneg.mp hsub
  exact (d.mono hle).trans d.map_one.le

omit [T2Space X] in
lemma openVal_nonempty (d : DimFunc C(X, ℂ)) (U : Set X) :
    { t : ℝ | ∃ (h : C(X, ℝ)) (hh : ∀ x, 0 ≤ h x),
      (∀ x, h x ≤ 1) ∧ tsupport h ⊆ U ∧ t = d (PosMat.ofElem (ofRealC h) (ofRealC_nonneg hh)) }.Nonempty := by
  refine ⟨0, 0, fun _ => le_rfl, fun _ => zero_le_one, by simp, ?_⟩
  rw [ofElem_ofRealC_zero (fun _ => le_rfl), d.map_zero]

omit [T2Space X] in
lemma openVal_nonneg (d : DimFunc C(X, ℂ)) (U : Set X) : 0 ≤ openVal d U :=
  le_csSup (openVal_bddAbove d U) ⟨0, fun _ => le_rfl, fun _ => zero_le_one, by simp, by
    rw [ofElem_ofRealC_zero (fun _ => le_rfl), d.map_zero]⟩

omit [T2Space X] in
lemma openVal_le_one (d : DimFunc C(X, ℂ)) (U : Set X) : openVal d U ≤ 1 :=
  csSup_le (openVal_nonempty d U) fun t ht => by
    rcases ht with ⟨h, hh, hle1, _, rfl⟩
    have hle : CuntzSubequiv (PosMat.ofElem (ofRealC h) (ofRealC_nonneg hh)) (PosMat.one C(X, ℂ)) := by
      refine CuntzSubequiv.of_le _ _ ?_
      let e := (CStarMatrix.toOneByOne (Fin 1) ℂ C(X, ℂ)).toStarAlgHom
      have h0 : 0 ≤ (1 : C(X, ℂ)) - ofRealC h := by
        have : (1 : C(X, ℂ)) = ofRealC 1 := by ext x; simp
        rw [this]; exact sub_nonneg.mpr (ofRealC_le hle1)
      have hsub : 0 ≤ e ((1 : C(X, ℂ)) - ofRealC h) := by
        rw [← posCfc_sqrt_mul_self h0, map_mul, map_star]
        exact star_mul_self_nonneg _
      rw [map_sub, map_one] at hsub
      exact sub_nonneg.mp hsub
    exact (d.mono hle).trans d.map_one.le

omit [T2Space X] in
lemma openVal_empty (d : DimFunc C(X, ℂ)) : openVal d ∅ = 0 := by
  refine le_antisymm ?_ (openVal_nonneg d ∅)
  refine csSup_le (openVal_nonempty d ∅) ?_
  rintro t ⟨h, hh, _, hsupp, rfl⟩
  have h0 : h = 0 := by
    ext x
    by_contra hne
    exact hsupp (subset_tsupport h hne)
  subst h0
  rw [ofElem_ofRealC_zero (fun _ => le_rfl), d.map_zero]

omit [T2Space X] in
lemma openVal_mono (d : DimFunc C(X, ℂ)) {U V : Set X} (hUV : U ⊆ V) :
    openVal d U ≤ openVal d V :=
  csSup_le_csSup (openVal_bddAbove d V) (openVal_nonempty d U) fun _ ⟨h, hh, h1, hsupp, ht⟩ =>
    ⟨h, hh, h1, hsupp.trans hUV, ht⟩

omit [T2Space X] in
lemma dimFunc_le_openVal_of_tsupport (d : DimFunc C(X, ℂ)) {h : C(X, ℝ)} (hh : ∀ x, 0 ≤ h x)
    {U : Set X} (hsupp : tsupport h ⊆ U) :
    d (PosMat.ofElem (ofRealC h) (ofRealC_nonneg hh)) ≤ openVal d U := by
  let M : ℝ := ‖h‖ + 1
  have hM : 0 < M := by positivity
  let h' : C(X, ℝ) := ⟨fun x => h x / M, h.continuous.div_const M⟩
  have hh' : ∀ x, 0 ≤ h' x := fun x => div_nonneg (hh x) hM.le
  have hh'1 : ∀ x, h' x ≤ 1 := fun x => by
    change h x / M ≤ 1
    rw [div_le_one hM]
    have hx : h x ≤ ‖h‖ := le_trans (le_abs_self _)
      (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h x)
    linarith
  have hsupp' : tsupport h' ⊆ U := by
    refine (closure_mono fun x hx => ?_).trans hsupp
    simp only [Function.mem_support, h', ContinuousMap.coe_mk, ne_eq, div_eq_zero_iff,
      hM.ne', or_false] at hx ⊢
    exact hx
  have hsmul : PosMat.ofElem (ofRealC h) (ofRealC_nonneg hh) =
      (PosMat.ofElem (ofRealC h') (ofRealC_nonneg hh')).smul M hM.le := by
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    ext i j x
    change (h x : ℂ) = (M : ℂ) * ((h x / M : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hM.ne']
  rw [hsmul]
  have hle := d.mono (CuntzSubequiv.smul_le hM.le (PosMat.ofElem (ofRealC h') (ofRealC_nonneg hh')))
  exact hle.trans (le_csSup (openVal_bddAbove d U) ⟨h', hh', hh'1, hsupp', rfl⟩)

private lemma csSup_add_le_of_forall {S T : Set ℝ} (hS : S.Nonempty) (hT : T.Nonempty) {c : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ T, x + y ≤ c) : sSup S + sSup T ≤ c := by
  rw [← le_sub_iff_add_le]
  refine csSup_le hS fun x hx => ?_
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine csSup_le hT fun y hy => ?_
  rw [le_sub_iff_add_le, add_comm]
  exact h x hx y hy

/-- For `d ∈ LDF C(X, ℂ)`, `d((f - t)_+) = openVal d {x | t < f x}` for all `f ≥ 0` and `t > 0`. -/
lemma dimFunc_cutDown_eq_openVal {d : DimFunc C(X, ℂ)} (hd : d ∈ LDF C(X, ℂ))
    {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    d ((PosMat.ofElem (ofRealC f) (ofRealC_nonneg hf)).cutDown t) =
      openVal d { x : X | t < f x } := by
  refine le_antisymm ?_ ?_
  · rw [hd ((PosMat.ofElem (ofRealC f) (ofRealC_nonneg hf)).cutDown t)]
    refine csSup_le (d.reg_nonempty _) ?_
    rintro y ⟨ε, hε, rfl⟩
    have hcomp : ((PosMat.ofElem (ofRealC f) (ofRealC_nonneg hf)).cutDown t).cutDown ε =
        PosMat.ofElem (ofRealC ⟨fun x => max (f x - (t + ε)) 0,
          ((f.continuous.sub continuous_const).max continuous_const)⟩)
          (ofRealC_nonneg fun _ => le_max_right _ _) := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      let e := (CStarMatrix.toOneByOne (Fin 1) ℂ C(X, ℂ)).toStarAlgHom
      have h1 : (((PosMat.ofElem (ofRealC f) (ofRealC_nonneg hf)).cutDown t).cutDown ε).2.1 =
          e (posCfc (fun s => max (s - ε) 0) (posCfc (fun s => max (s - t) 0) (ofRealC f))) := by
        change posCfc (fun s => max (s - ε) 0) (((PosMat.ofElem (ofRealC f) (ofRealC_nonneg hf)).cutDown t).2.1) = _
        rw [ofElem_cutDown_eq]
        exact (posCfc_map_starAlgHom e ((continuous_id.sub continuous_const).max continuous_const)
          (posCfc_nonneg ((continuous_id.sub continuous_const).max continuous_const) (fun _ => le_max_right _ _)
            (ofRealC_nonneg hf))).symm
      rw [h1]
      change e _ = e _
      congr 1
      rw [posCfc_ofRealC (fun s => max (s - t) 0) ((continuous_id.sub continuous_const).max continuous_const) hf,
        posCfc_ofRealC (fun s => max (s - ε) 0) ((continuous_id.sub continuous_const).max continuous_const)
          (fun _ => le_max_right _ _)]
      ext x
      change ((max (max (f x - t) 0 - ε) 0 : ℝ) : ℂ) = ((max (f x - (t + ε)) 0 : ℝ) : ℂ)
      congr 1
      by_cases hft : t ≤ f x
      · rw [max_eq_left (sub_nonneg.mpr hft)]; congr 1; ring
      · push Not at hft
        rw [max_eq_right (by linarith : f x - t ≤ 0),
          max_eq_right (by linarith : (0 : ℝ) - ε ≤ 0),
          max_eq_right (by linarith : f x - (t + ε) ≤ 0)]
    rw [hcomp]
    refine dimFunc_le_openVal_of_tsupport d (fun _ => le_max_right _ _) ?_
    have hsub : Function.support (fun x => max (f x - (t + ε)) 0) ⊆ { x : X | t + ε ≤ f x } := by
      intro x hx
      simp only [Function.mem_support, ne_eq] at hx
      by_contra hlt
      have hlt' : f x < t + ε := not_le.mp (Set.notMem_setOf_iff.mp hlt)
      exact hx (max_eq_right (by linarith))
    have hcl : IsClosed { x : X | t + ε ≤ f x } := isClosed_le continuous_const f.continuous
    refine (closure_minimal hsub hcl).trans ?_
    intro x hx; show t < f x; linarith [Set.mem_ofPred_eq.mp hx]
  · refine csSup_le (openVal_nonempty d _) ?_
    rintro y ⟨h, hh, hle1, hsupp, rfl⟩
    by_cases hne : (tsupport h).Nonempty
    · have hcomp : IsCompact (tsupport h) := (isClosed_tsupport h).isCompact
      obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne f.continuous.continuousOn
      have hfx₀ : t < f x₀ := hsupp hx₀
      let δ : ℝ := f x₀ - t
      have hδ : 0 < δ := sub_pos.mpr hfx₀
      have hle_pt : ∀ x, δ * h x ≤ max (f x - t) 0 := fun x => by
        by_cases hx : x ∈ tsupport h
        · have hfx0_le : f x₀ ≤ f x := hmin hx
          have hfx : t + δ ≤ f x := by dsimp [δ]; linarith
          calc δ * h x ≤ δ * 1 := mul_le_mul_of_nonneg_left (hle1 x) hδ.le
            _ = δ := mul_one δ
            _ ≤ f x - t := by linarith
            _ ≤ max (f x - t) 0 := le_max_left _ _
        · have h0 : h x = 0 := image_eq_zero_of_notMem_tsupport hx
          rw [h0, mul_zero]; exact le_max_right _ _
      have hcut_eq : ((PosMat.ofElem (ofRealC f) (ofRealC_nonneg hf)).cutDown t) =
          PosMat.ofElem (ofRealC ⟨fun x => max (f x - t) 0,
            (f.continuous.sub continuous_const).max continuous_const⟩)
            (ofRealC_nonneg fun _ => le_max_right _ _) := by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        rw [ofElem_cutDown_eq,
          posCfc_ofRealC (fun s => max (s - t) 0) ((continuous_id.sub continuous_const).max continuous_const) hf]
        rfl
      rw [hcut_eq]
      refine d.mono (CuntzSubequiv.trans (CuntzSubequiv.le_smul hδ _) (CuntzSubequiv.of_le _ _ ?_))
      let e := (CStarMatrix.toOneByOne (Fin 1) ℂ C(X, ℂ)).toStarAlgHom
      have h0 : 0 ≤ ofRealC ⟨fun x => max (f x - t) 0,
            (f.continuous.sub continuous_const).max continuous_const⟩ -
          (δ : ℂ) • ofRealC h := by
        have heq : (δ : ℂ) • ofRealC h = ofRealC ⟨fun x => δ * h x, continuous_const.mul h.continuous⟩ := by
          ext x; simp [Complex.ofReal_mul]
        rw [heq]; exact sub_nonneg.mpr (ofRealC_le hle_pt)
      have hsub : 0 ≤ e (ofRealC ⟨fun x => max (f x - t) 0,
            (f.continuous.sub continuous_const).max continuous_const⟩ - (δ : ℂ) • ofRealC h) := by
        rw [← posCfc_sqrt_mul_self h0, map_mul, map_star]
        exact star_mul_self_nonneg _
      rw [map_sub, map_smul] at hsub
      exact sub_nonneg.mp hsub
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : h = 0 := by
        ext x; by_contra hx
        have : x ∈ tsupport h := subset_tsupport h hx
        rw [hne] at this; exact this
      subst h0
      rw [ofElem_ofRealC_zero (fun _ => le_rfl), d.map_zero]
      exact d.nonneg _

/-- Modularity of `openVal d` on open sets: `μ(U ∪ V) + μ(U ∩ V) = μ(U) + μ(V)`. -/
lemma openVal_modular (d : DimFunc C(X, ℂ)) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    openVal d (U ∪ V) + openVal d (U ∩ V) = openVal d U + openVal d V := by
  refine le_antisymm ?_ ?_
  · refine csSup_add_le_of_forall (openVal_nonempty d (U ∪ V)) (openVal_nonempty d (U ∩ V)) ?_
    rintro _ ⟨g₁, hg₁, _, hsupp1, rfl⟩ _ ⟨g₂, hg₂, _, hsupp2, rfl⟩
    let K : Set X := tsupport g₁ ∪ tsupport g₂
    have hK_closed : IsClosed K := (isClosed_tsupport g₁).union (isClosed_tsupport g₂)
    have hK_sub : K ⊆ U ∪ V := Set.union_subset hsupp1
      ((hsupp2.trans Set.inter_subset_left).trans Set.subset_union_left)
    have hKV_closed : IsClosed (K \ V) := hK_closed.sdiff hV
    have hKV_sub : K \ V ⊆ U := fun x ⟨hxK, hxV⟩ => (hK_sub hxK).resolve_right hxV
    obtain ⟨U₀, hU₀_open, hKV_U₀, hclU₀_sub⟩ := normal_exists_closure_subset hKV_closed hU hKV_sub
    have hKU₀_closed : IsClosed (K \ U₀) := hK_closed.sdiff hU₀_open
    have hKU₀_sub : K \ U₀ ⊆ V := fun x ⟨hxK, hxU₀⟩ => by
      by_contra hxV; exact hxU₀ (hKV_U₀ ⟨hxK, hxV⟩)
    obtain ⟨V₀, hV₀_open, hKU₀_V₀, hclV₀_sub⟩ := normal_exists_closure_subset hKU₀_closed hV hKU₀_sub
    have hKV₀_closed : IsClosed (K \ V₀) := hK_closed.sdiff hV₀_open
    have hdisj : Disjoint (K \ V₀) U₀ᶜ := Set.disjoint_left.mpr fun x ⟨hxK, hxV₀⟩ hxU₀ =>
      hxV₀ (hKU₀_V₀ ⟨hxK, hxU₀⟩)
    obtain ⟨φ, hφ_eq0, hφ_eq1, hφ_range⟩ := exists_continuous_zero_one_of_isClosed
      hU₀_open.isClosed_compl hKV₀_closed hdisj.symm
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => (hφ_range x).1
    have hφ1 : ∀ x, φ x ≤ 1 := fun x => (hφ_range x).2
    have hsupp_U : tsupport (⇑(φ * g₁ + g₂)) ⊆ U := by
      have h1 : Function.support (⇑(φ * g₁ + g₂)) ⊆ closure U₀ ∪ tsupport g₂ := by
        intro x hx
        by_cases hx2 : x ∈ tsupport g₂
        · exact Or.inr hx2
        · left
          have hg20 : g₂ x = 0 := image_eq_zero_of_notMem_tsupport hx2
          by_contra hxU₀
          have hφ0x : φ x = 0 := hφ_eq0 (fun h => hxU₀ (subset_closure h))
          exact hx (by simp [hφ0x, hg20])
      exact (closure_minimal h1 (isClosed_closure.union (isClosed_tsupport g₂))).trans
        (Set.union_subset hclU₀_sub (hsupp2.trans Set.inter_subset_left))
    have hsupp_V : tsupport (⇑((1 - φ) * g₁ + g₂)) ⊆ V := by
      have h1 : Function.support (⇑((1 - φ) * g₁ + g₂)) ⊆ closure V₀ ∪ tsupport g₂ := by
        intro x hx
        by_cases hx2 : x ∈ tsupport g₂
        · exact Or.inr hx2
        · left
          have hg20 : g₂ x = 0 := image_eq_zero_of_notMem_tsupport hx2
          by_cases hx1 : x ∈ tsupport g₁
          · by_contra hxV₀
            have hφ1x : φ x = 1 := hφ_eq1 ⟨Or.inl hx1, fun h => hxV₀ (subset_closure h)⟩
            exact hx (by simp [hφ1x, hg20])
          · have hg10 : g₁ x = 0 := image_eq_zero_of_notMem_tsupport hx1
            exact absurd (by simp [hg10, hg20]) hx
      exact (closure_minimal h1 (isClosed_closure.union (isClosed_tsupport g₂))).trans
        (Set.union_subset hclV₀_sub (hsupp2.trans Set.inter_subset_right))
    have hle := d.mono (diag_cuntz_partition φ g₁ g₂ hφ0 hφ1 hg₁ hg₂)
    rw [d.map_oplus, d.map_oplus] at hle
    exact hle.trans (add_le_add
      (dimFunc_le_openVal_of_tsupport d (fun x => add_nonneg (mul_nonneg (hφ0 x) (hg₁ x)) (hg₂ x)) hsupp_U)
      (dimFunc_le_openVal_of_tsupport d (fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr (hφ1 x)) (hg₁ x)) (hg₂ x)) hsupp_V))
  · refine csSup_add_le_of_forall (openVal_nonempty d U) (openVal_nonempty d V) ?_
    rintro _ ⟨h₁, hh₁, _, hsupp1, rfl⟩ _ ⟨h₂, hh₂, _, hsupp2, rfl⟩
    have hsupp_union : tsupport (⇑(h₁ + h₂)) ⊆ U ∪ V := by
      have hsub : Function.support (⇑(h₁ + h₂)) ⊆ tsupport h₁ ∪ tsupport h₂ := by
        intro x hx
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have h10 : h₁ x = 0 := image_eq_zero_of_notMem_tsupport hnot.1
        have h20 : h₂ x = 0 := image_eq_zero_of_notMem_tsupport hnot.2
        exact hx (by simp [h10, h20])
      exact (closure_minimal hsub ((isClosed_tsupport h₁).union (isClosed_tsupport h₂))).trans
        (Set.union_subset_union hsupp1 hsupp2)
    have hsupp_inter : tsupport (⇑(h₁ ⊓ h₂)) ⊆ U ∩ V := by
      have hsub : Function.support (⇑(h₁ ⊓ h₂)) ⊆ tsupport h₁ ∩ tsupport h₂ := by
        intro x hx
        refine ⟨?_, ?_⟩
        · by_contra hnot
          have h10 : h₁ x = 0 := image_eq_zero_of_notMem_tsupport hnot
          exact hx (by simp [ContinuousMap.inf_apply, h10, min_eq_left (hh₂ x)])
        · by_contra hnot
          have h20 : h₂ x = 0 := image_eq_zero_of_notMem_tsupport hnot
          exact hx (by simp [ContinuousMap.inf_apply, h20, min_eq_right (hh₁ x)])
      exact (closure_minimal hsub ((isClosed_tsupport h₁).inter (isClosed_tsupport h₂))).trans
        (Set.inter_subset_inter hsupp1 hsupp2)
    have hle := d.mono (diag_cuntz_add_min h₁ h₂ hh₁ hh₂)
    rw [d.map_oplus, d.map_oplus] at hle
    exact hle.trans (add_le_add
      (dimFunc_le_openVal_of_tsupport d (fun x => add_nonneg (hh₁ x) (hh₂ x)) hsupp_union)
      (dimFunc_le_openVal_of_tsupport d (fun x => le_min (hh₁ x) (hh₂ x)) hsupp_inter))

/-- Telescoping chain-sum identity for any modular valuation on decreasing chains of open sets. -/
private lemma chain_sum_modular (d : DimFunc C(X, ℂ)) (N : ℕ)
    (A B : ℕ → Set X)
    (hA_open : ∀ j, IsOpen (A j)) (hB_open : ∀ k, IsOpen (B k))
    (hA_anti : Antitone A) (hB_anti : Antitone B)
    (hA0 : A 0 = Set.univ) (hB0 : B 0 = Set.univ)
    (hAN : ∀ j ≥ N, A j = ∅) (hBN : ∀ k ≥ N, B k = ∅) :
    (∑ m ∈ Finset.Icc 1 (2 * N),
        openVal d (⋃ k ∈ Finset.range (m + 1), (A (m - k) ∩ B k))) =
      (∑ j ∈ Finset.Icc 1 N, openVal d (A j)) + ∑ k ∈ Finset.Icc 1 N, openVal d (B k) := by
  suffices h : ∀ r ≤ N, ∀ (B' : ℕ → Set X),
      (∀ k, IsOpen (B' k)) → Antitone B' → B' 0 = Set.univ → (∀ k > r, B' k = ∅) →
      (∑ m ∈ Finset.Icc 1 (2 * N),
          openVal d (⋃ k ∈ Finset.range (m + 1), (A (m - k) ∩ B' k))) =
        (∑ j ∈ Finset.Icc 1 N, openVal d (A j)) + ∑ k ∈ Finset.Icc 1 r, openVal d (B' k) by
    exact h N le_rfl B hB_open hB_anti hB0 fun k hk => hBN k hk.le
  intro r hr
  induction r with
  | zero =>
    intro B' _ _ hB'0 hB'empty
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
    have hterm : ∀ m ∈ Finset.Icc 1 (2 * N),
        (⋃ k ∈ Finset.range (m + 1), (A (m - k) ∩ B' k)) = A m := fun m _ => by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
      constructor
      · rintro ⟨k, _, hAk, hBk⟩
        rcases eq_or_ne k 0 with rfl | hk0
        · simpa using hAk
        · rw [hB'empty k (Nat.pos_of_ne_zero hk0)] at hBk; exact False.elim hBk
      · intro hAm
        exact ⟨0, Nat.succ_pos m, by simpa using hAm, by simp [hB'0]⟩
    rw [Finset.sum_congr rfl fun m hm => by rw [hterm m hm]]
    have hsplit : Finset.Icc 1 (2 * N) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ m ∈ Finset.Icc (N + 1) (2 * N), openVal d (A m) = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [hAN m (by simp only [Finset.mem_Icc] at hm; omega), openVal_empty]
    rw [hzero, add_zero]
  | succ r ih =>
    intro B' hB'_open hB'_anti hB'0 hB'empty
    let B'' : ℕ → Set X := fun k => if k ≤ r then B' k else ∅
    have hB''_open : ∀ k, IsOpen (B'' k) := fun k => by
      dsimp [B'']; split_ifs; exact hB'_open k; exact isOpen_empty
    have hB''_anti : Antitone B'' := fun a b hab => by
      dsimp [B'']; split_ifs with ha hb
      · exact hB'_anti hab
      · omega
      · exact Set.empty_subset _
      · exact Set.empty_subset _
    have hB''0 : B'' 0 = Set.univ := by simp [B'', hB'0]
    have hB''empty : ∀ k > r, B'' k = ∅ := fun k hk => by simp [B'', show ¬ k ≤ r by omega]
    have hih := ih (Nat.le_of_succ_le hr) B'' hB''_open hB''_anti hB''0 hB''empty
    let C' : ℕ → Set X := fun m => ⋃ k ∈ Finset.range (m + 1), (A (m - k) ∩ B' k)
    let C'' : ℕ → Set X := fun m => ⋃ k ∈ Finset.range (m + 1), (A (m - k) ∩ B'' k)
    have hdiff : ∀ m ∈ Finset.Icc 1 (2 * N),
        openVal d (C' m) - openVal d (C'' m) =
          if r + 1 ≤ m then openVal d (A (m - (r + 1)) ∩ B' (r + 1)) -
            openVal d (A (m - r) ∩ B' (r + 1)) else 0 := fun m _ => by
      split_ifs with hm
      · have hUnion : C' m = C'' m ∪ (A (m - (r + 1)) ∩ B' (r + 1)) := by
          ext x
          simp only [C', C'', Set.mem_union, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
          constructor
          · rintro ⟨k, hkm, hAk, hBk⟩
            by_cases hkr : k ≤ r
            · exact Or.inl ⟨k, hkm, hAk, by simp [B'', hkr, hBk]⟩
            · have hkeq : k = r + 1 := by
                by_contra hne
                have hgt : k > r + 1 := by omega
                rw [hB'empty k hgt] at hBk; exact hBk
              subst hkeq; exact Or.inr ⟨hAk, hBk⟩
          · rintro (⟨k, hkm, hAk, hBk⟩ | ⟨hAr, hBr⟩)
            · dsimp [B''] at hBk; split_ifs at hBk with hkr
              · exact ⟨k, hkm, hAk, hBk⟩
              · exact False.elim hBk
            · exact ⟨r + 1, by omega, hAr, hBr⟩
        have hInter : C'' m ∩ (A (m - (r + 1)) ∩ B' (r + 1)) = A (m - r) ∩ B' (r + 1) := by
          ext x
          simp only [C'', Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range]
          constructor
          · rintro ⟨⟨k, hkm, hAk, hBk⟩, _, hBr⟩
            dsimp [B''] at hBk; split_ifs at hBk with hkr
            · exact ⟨hA_anti (by omega : m - r ≤ m - k) hAk, hBr⟩
            · exact False.elim hBk
          · rintro ⟨hAmr, hBr⟩
            refine ⟨⟨r, by omega, hAmr, ?_⟩, hA_anti (by omega) hAmr, hBr⟩
            simp only [B'', le_refl, ite_true]
            exact hB'_anti (Nat.le_succ r) hBr
        have hC''_open : IsOpen (C'' m) := isOpen_biUnion fun k _ => (hA_open _).inter (hB''_open k)
        have hmod := openVal_modular d hC''_open ((hA_open (m - (r + 1))).inter (hB'_open (r + 1)))
        rw [← hUnion, hInter] at hmod
        linarith
      · have heq : C' m = C'' m := by
          ext x
          simp only [C', C'', Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
          constructor <;> rintro ⟨k, hkm, hAk, hBk⟩
          · exact ⟨k, hkm, hAk, by simp [B'', show k ≤ r by omega, hBk]⟩
          · dsimp [B''] at hBk; split_ifs at hBk with hkr
            · exact ⟨k, hkm, hAk, hBk⟩
            · exact False.elim hBk
        rw [heq, sub_self]
    have hsum_diff : (∑ m ∈ Finset.Icc 1 (2 * N), openVal d (C' m)) -
        (∑ m ∈ Finset.Icc 1 (2 * N), openVal d (C'' m)) = openVal d (B' (r + 1)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff]
      have hfilt : (∑ m ∈ Finset.Icc 1 (2 * N),
          if r + 1 ≤ m then openVal d (A (m - (r + 1)) ∩ B' (r + 1)) -
            openVal d (A (m - r) ∩ B' (r + 1)) else 0) =
          ∑ m ∈ Finset.Icc (r + 1) (2 * N),
            (openVal d (A (m - (r + 1)) ∩ B' (r + 1)) - openVal d (A (m - r) ∩ B' (r + 1))) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
      let M := 2 * N - (r + 1)
      have hreindex : (∑ m ∈ Finset.Icc (r + 1) (2 * N),
          (openVal d (A (m - (r + 1)) ∩ B' (r + 1)) - openVal d (A (m - r) ∩ B' (r + 1)))) =
          ∑ j ∈ Finset.range (M + 1),
            (openVal d (A j ∩ B' (r + 1)) - openVal d (A (j + 1) ∩ B' (r + 1))) := by
        refine Finset.sum_nbij (fun m => m - (r + 1)) (fun m hm => ?_) (fun a ha b hb hab => ?_)
          (fun j hj => ?_) (fun m hm => ?_)
        · simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range, M]; omega
        · simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega
        · simp only [Finset.mem_coe, Finset.mem_range, M] at hj
          exact ⟨j + (r + 1), by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp; omega⟩
        · simp only [Finset.mem_Icc] at hm
          have : m - r = m - (r + 1) + 1 := by omega
          rw [this]
      rw [hreindex, Finset.sum_range_sub' (fun j => openVal d (A j ∩ B' (r + 1))) (M + 1)]
      have htop : A (M + 1) = ∅ := hAN (M + 1) (by dsimp [M]; omega)
      rw [hA0, Set.univ_inter, htop, Set.empty_inter, openVal_empty, sub_zero]
    have hsumB : (∑ k ∈ Finset.Icc 1 (r + 1), openVal d (B' k)) =
        (∑ k ∈ Finset.Icc 1 r, openVal d (B'' k)) + openVal d (B' (r + 1)) := by
      have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      simp [B'', hk.2]
    change (∑ m ∈ Finset.Icc 1 (2 * N), openVal d (C' m)) = _
    change (∑ m ∈ Finset.Icc 1 (2 * N), openVal d (C'' m)) = _ at hih
    linarith

/-- Layer-cake additivity on `C(X, ℝ≥0)` for any `d ∈ LDF C(X, ℂ)`. -/
theorem ldfTauPos_add_continuousMap {d : DimFunc C(X, ℂ)} (hd : d ∈ LDF C(X, ℂ))
    (f g : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    ldfTauPos d (ofRealC (f + g)) (ofRealC_nonneg fun x => add_nonneg (hf x) (hg x)) =
      ldfTauPos d (ofRealC f) (ofRealC_nonneg hf) +
      ldfTauPos d (ofRealC g) (ofRealC_nonneg hg) := by
  let M : ℝ := max ‖ofRealC f‖ ‖ofRealC g‖ + 1
  have hM_pos : 0 < M := by positivity
  have hf_le : ‖ofRealC f‖ ≤ M := le_trans (le_max_left _ _) (by linarith)
  have hg_le : ‖ofRealC g‖ ≤ M := le_trans (le_max_right _ _) (by linarith)
  have hfg_le : ‖ofRealC (f + g)‖ ≤ 2 * M := by
    have : ofRealC (f + g) = ofRealC f + ofRealC g := by ext x; simp
    rw [this]
    calc ‖ofRealC f + ofRealC g‖ ≤ ‖ofRealC f‖ + ‖ofRealC g‖ := norm_add_le _ _
      _ ≤ M + M := add_le_add hf_le hg_le
      _ = 2 * M := by ring
  have hriem : ∀ (φ : ℝ → ℝ) (hanti : Antitone φ) (h0 : ∀ t, 0 ≤ φ t) (hbound : ∀ t, φ t ≤ 1)
      (K : ℕ) (hK : 0 < K) (δ : ℝ) (hδ : 0 < δ),
      δ * (∑ j ∈ Finset.Icc 1 K, φ (j * δ)) ≤ (∫ t in (0 : ℝ)..(K * δ), φ t) ∧
      (∫ t in (0 : ℝ)..(K * δ), φ t) ≤ δ * (∑ j ∈ Finset.Icc 1 K, φ (j * δ)) + δ := by
    intro φ hanti h0 hbound K hK δ hδ
    have hsplit_int : ∀ n : ℕ, (∫ t in (0 : ℝ)..(n * δ), φ t) =
        ∑ j ∈ Finset.range n, ∫ t in (j * δ)..((j + 1) * δ), φ t := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, add_mul, one_mul]
        exact (intervalIntegral.integral_add_adjacent_intervals
          hanti.intervalIntegrable hanti.intervalIntegrable).symm
    rw [hsplit_int K]
    have hstep_le : ∀ j : ℕ, δ * φ ((j + 1) * δ) ≤ ∫ t in (j * δ)..((j + 1) * δ), φ t := fun j => by
      have hle : (j : ℝ) * δ ≤ (j + 1 : ℝ) * δ := by nlinarith
      calc δ * φ ((j + 1) * δ) = ∫ _ in (j * δ)..((j + 1) * δ), φ ((j + 1) * δ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ t in (j * δ)..((j + 1) * δ), φ t :=
            intervalIntegral.integral_mono_on hle intervalIntegrable_const hanti.intervalIntegrable
              fun t ht => hanti ht.2
    have hstep_ge : ∀ j : ℕ, (∫ t in (j * δ)..((j + 1) * δ), φ t) ≤ δ * φ (j * δ) := fun j => by
      have hle : (j : ℝ) * δ ≤ (j + 1 : ℝ) * δ := by nlinarith
      calc (∫ t in (j * δ)..((j + 1) * δ), φ t)
          ≤ ∫ _ in (j * δ)..((j + 1) * δ), φ (j * δ) :=
            intervalIntegral.integral_mono_on hle hanti.intervalIntegrable intervalIntegrable_const
              fun t ht => hanti ht.1
        _ = δ * φ (j * δ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hsum_idx : (∑ j ∈ Finset.range K, φ (((j : ℕ) + 1 : ℝ) * δ)) =
        ∑ j ∈ Finset.Icc 1 K, φ (j * δ) := by
      refine Finset.sum_nbij (fun j => j + 1) (fun j hj => ?_) (fun a _ b _ hab => by dsimp at hab; omega)
        (fun j hj => ?_) (fun j _ => by push_cast; rfl)
      · simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at hj; exact ⟨j - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
    have hlow : δ * (∑ j ∈ Finset.Icc 1 K, φ (j * δ)) ≤
        ∑ j ∈ Finset.range K, ∫ t in (j * δ)..((j + 1) * δ), φ t := by
      rw [← hsum_idx, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hstep_le j
    have hup : (∑ j ∈ Finset.range K, ∫ t in (j * δ)..((j + 1) * δ), φ t) ≤
        δ * (∑ j ∈ Finset.Icc 1 K, φ (j * δ)) + δ := by
      have hsum_le : (∑ j ∈ Finset.range K, ∫ t in (j * δ)..((j + 1) * δ), φ t) ≤
          δ * ∑ j ∈ Finset.range K, φ (j * δ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hstep_ge j
      have h2 : (∑ j ∈ Finset.range K, φ (j * δ)) ≤ φ 0 + ∑ j ∈ Finset.Icc 1 K, φ (j * δ) := by
        have hsplit0 : Finset.range K = insert 0 (Finset.Icc 1 (K - 1)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit0, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        simp only [Nat.cast_zero, zero_mul]
        have hsub : ∑ j ∈ Finset.Icc 1 (K - 1), φ (↑j * δ) ≤ ∑ j ∈ Finset.Icc 1 K, φ (↑j * δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le K 1))
            fun j _ _ => h0 _
        linarith
      have h3 : φ 0 ≤ 1 := hbound 0
      nlinarith
    exact ⟨hlow, hup⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * M / ε)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0
    have : N = 0 := Nat.le_zero.mp h0
    subst this; simp at hN; linarith [div_pos (by positivity : 0 < 6 * M) hε]
  let δ : ℝ := M / (N : ℝ)
  have hδ : 0 < δ := by positivity
  have hNδ : (N : ℝ) * δ = M := by dsimp [δ]; field_simp
  have h2Nδ : ((2 * N : ℕ) : ℝ) * δ = 2 * M := by push_cast; rw [mul_assoc, hNδ]
  have h6δ : 6 * δ < ε := by
    dsimp [δ]
    rw [show 6 * (M / (N : ℝ)) = 6 * M / (N : ℝ) by ring, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN; linarith
  let A : ℕ → Set X := fun j => if j = 0 then Set.univ else { x : X | j * δ < f x }
  let B : ℕ → Set X := fun k => if k = 0 then Set.univ else { x : X | k * δ < g x }
  have hA_open : ∀ j, IsOpen (A j) := fun j => by
    dsimp [A]; split_ifs; exact isOpen_univ; exact isOpen_lt continuous_const f.continuous
  have hB_open : ∀ k, IsOpen (B k) := fun k => by
    dsimp [B]; split_ifs; exact isOpen_univ; exact isOpen_lt continuous_const g.continuous
  have hA_anti : Antitone A := fun a b hab => by
    dsimp [A]; split_ifs with hb ha
    · exact Set.Subset.rfl
    · omega
    · exact Set.subset_univ _
    · intro x hx; show (a : ℝ) * δ < f x; have : (a : ℝ) * δ ≤ (b : ℝ) * δ := by gcongr
      linarith [Set.mem_ofPred_eq.mp hx]
  have hB_anti : Antitone B := fun a b hab => by
    dsimp [B]; split_ifs with hb ha
    · exact Set.Subset.rfl
    · omega
    · exact Set.subset_univ _
    · intro x hx; show (a : ℝ) * δ < g x; have : (a : ℝ) * δ ≤ (b : ℝ) * δ := by gcongr
      linarith [Set.mem_ofPred_eq.mp hx]
  have hAN : ∀ j ≥ N, A j = ∅ := fun j hj => by
    have hj0 : j ≠ 0 := by omega
    simp only [A, hj0, ite_false]
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    have hfx : f x ≤ ‖ofRealC f‖ := by
      have h1 := ContinuousMap.norm_coe_le_norm (ofRealC f) x
      simpa [Complex.norm_real, Real.norm_of_nonneg (hf x)] using h1
    have hMle : M ≤ (j : ℝ) * δ := by rw [← hNδ]; gcongr
    linarith
  have hBN : ∀ k ≥ N, B k = ∅ := fun k hk => by
    have hk0 : k ≠ 0 := by omega
    simp only [B, hk0, ite_false]
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    have hgx : g x ≤ ‖ofRealC g‖ := by
      have h1 := ContinuousMap.norm_coe_le_norm (ofRealC g) x
      simpa [Complex.norm_real, Real.norm_of_nonneg (hg x)] using h1
    have hMle : M ≤ (k : ℝ) * δ := by rw [← hNδ]; gcongr
    linarith
  let C : ℕ → Set X := fun m => ⋃ k ∈ Finset.range (m + 1), (A (m - k) ∩ B k)
  have hchain := chain_sum_modular d N A B hA_open hB_open hA_anti hB_anti (by simp [A]) (by simp [B]) hAN hBN
  have hC_sub : ∀ m ≥ 1, C m ⊆ { x : X | m * δ < (f + g) x } := fun m hm x hx => by
    simp only [C, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff] at hx
    rcases hx with ⟨k, hkm, hAmk, hBk⟩
    show (m : ℝ) * δ < f x + g x
    by_cases hk0 : k = 0
    · subst hk0
      have hm0 : m ≠ 0 := by omega
      simp only [A, Nat.sub_zero, hm0, ite_false, Set.mem_ofPred_eq] at hAmk
      linarith [hg x]
    · by_cases hmk0 : m - k = 0
      · have hkeq : k = m := by omega
        subst hkeq
        simp only [B, hk0, ite_false, Set.mem_ofPred_eq] at hBk
        linarith [hf x]
      · simp only [A, hmk0, ite_false, Set.mem_ofPred_eq] at hAmk
        simp only [B, hk0, ite_false, Set.mem_ofPred_eq] at hBk
        have hcast : ((m - k : ℕ) : ℝ) + (k : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : k ≤ m)
        nlinarith
  have hsub_C : ∀ m ≥ 1, { x : X | ((m + 1 : ℕ) : ℝ) * δ < (f + g) x } ⊆ C m := fun m hm x hx => by
    simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply] at hx
    by_cases hgt : (m : ℝ) * δ < g x
    · refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), by simp [A], ?_⟩
      simp [B, show m ≠ 0 by omega, hgt]
    · push Not at hgt
      by_cases hg0 : g x = 0
      · refine Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), ?_, by simp [B]⟩
        simp only [A, Nat.sub_zero, show m ≠ 0 by omega, ite_false, Set.mem_ofPred_eq]
        push_cast at hx; nlinarith
      · have hg_pos : 0 < g x := lt_of_le_of_ne (hg x) (Ne.symm hg0)
        have hceil_pos : 1 ≤ Nat.ceil (g x / δ) := Nat.one_le_iff_ne_zero.mpr
          (Nat.ceil_pos.mpr (div_pos hg_pos hδ)).ne'
        let k : ℕ := Nat.ceil (g x / δ) - 1
        have hk_succ : k + 1 = Nat.ceil (g x / δ) := Nat.sub_add_cancel hceil_pos
        have hk_lt_m : k < m := by
          have hceil_le : Nat.ceil (g x / δ) ≤ m := Nat.ceil_le.mpr ((div_le_iff₀ hδ).mpr hgt)
          omega
        refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · have hmk_ne : m - k ≠ 0 := by omega
          simp only [A, hmk_ne, ite_false, Set.mem_ofPred_eq]
          have hgx_le : g x ≤ ((k + 1 : ℕ) : ℝ) * δ := by
            rw [hk_succ]; exact (div_le_iff₀ hδ).mp (Nat.le_ceil (g x / δ))
          have hcast : ((m - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m - k + (k + 1) = m + 1)
          nlinarith
        · dsimp [B]
          split_ifs with hk0
          · exact Set.mem_univ x
          · show (k : ℝ) * δ < g x
            have hlt : (k : ℝ) < g x / δ := by
              rw [← Nat.lt_ceil]; omega
            exact (lt_div_iff₀ hδ).mp hlt
  -- Now compare Riemann sums of `φ_f`, `φ_g`, `φ_{f+g}` with `openVal` sums!
  let φf : ℝ → ℝ := fun t => d ((PosMat.ofElem (ofRealC f) (ofRealC_nonneg hf)).cutDown t)
  let φg : ℝ → ℝ := fun t => d ((PosMat.ofElem (ofRealC g) (ofRealC_nonneg hg)).cutDown t)
  let φfg : ℝ → ℝ := fun t => d ((PosMat.ofElem (ofRealC (f + g))
    (ofRealC_nonneg fun x => add_nonneg (hf x) (hg x))).cutDown t)
  have hle1_f : ∀ t, φf t ≤ 1 := fun t => by
    have h1 := d.mono (CuntzSubequiv.cutDown_le (PosMat.ofElem (ofRealC f) (ofRealC_nonneg hf)) (le_rfl))
    -- Actually for ANY `t`, `cutDown t` has `d ≤ 1` since `cutDown t ≤ ‖f‖ • 1`
    have hbdd : CuntzSubequiv ((PosMat.ofElem (ofRealC f) (ofRealC_nonneg hf)).cutDown t) (PosMat.one C(X, ℂ)) := by
      let c := ‖((PosMat.ofElem (ofRealC f) (ofRealC_nonneg hf)).cutDown t).2.1‖
      refine CuntzSubequiv.trans (CuntzSubequiv.of_le ((PosMat.ofElem (ofRealC f) (ofRealC_nonneg hf)).cutDown t).2.2
        (PosMat.smul c (norm_nonneg _) (PosMat.one C(X, ℂ))).2.2 ?_)
        (CuntzSubequiv.smul_le (norm_nonneg _) (PosMat.one C(X, ℂ)))
      exact Quasitraces.isSelfAdjoint_le_norm_smul_one
        ((PosMat.ofElem (ofRealC f) (ofRealC_nonneg hf)).cutDown t).2.2.isSelfAdjoint
    exact (d.mono hbdd).trans d.map_one.le
  have hle1_g : ∀ t, φg t ≤ 1 := fun t => by
    let c := ‖((PosMat.ofElem (ofRealC g) (ofRealC_nonneg hg)).cutDown t).2.1‖
    have hbdd : CuntzSubequiv ((PosMat.ofElem (ofRealC g) (ofRealC_nonneg hg)).cutDown t) (PosMat.one C(X, ℂ)) :=
      CuntzSubequiv.trans (CuntzSubequiv.of_le ((PosMat.ofElem (ofRealC g) (ofRealC_nonneg hg)).cutDown t).2.2
        (PosMat.smul c (norm_nonneg _) (PosMat.one C(X, ℂ))).2.2
        (Quasitraces.isSelfAdjoint_le_norm_smul_one
          ((PosMat.ofElem (ofRealC g) (ofRealC_nonneg hg)).cutDown t).2.2.isSelfAdjoint))
        (CuntzSubequiv.smul_le (norm_nonneg _) (PosMat.one C(X, ℂ)))
    exact (d.mono hbdd).trans d.map_one.le
  have hle1_fg : ∀ t, φfg t ≤ 1 := fun t => by
    let c := ‖((PosMat.ofElem (ofRealC (f + g)) (ofRealC_nonneg fun x => add_nonneg (hf x) (hg x))).cutDown t).2.1‖
    have hbdd : CuntzSubequiv ((PosMat.ofElem (ofRealC (f + g))
        (ofRealC_nonneg fun x => add_nonneg (hf x) (hg x))).cutDown t) (PosMat.one C(X, ℂ)) :=
      CuntzSubequiv.trans (CuntzSubequiv.of_le _
        (PosMat.smul c (norm_nonneg _) (PosMat.one C(X, ℂ))).2.2
        (Quasitraces.isSelfAdjoint_le_norm_smul_one
          ((PosMat.ofElem (ofRealC (f + g))
            (ofRealC_nonneg fun x => add_nonneg (hf x) (hg x))).cutDown t).2.2.isSelfAdjoint))
        (CuntzSubequiv.smul_le (norm_nonneg _) (PosMat.one C(X, ℂ)))
    exact (d.mono hbdd).trans d.map_one.le
  have hRf := hriem φf (dimFunc_cutDown_antitone d _) (fun t => d.nonneg _) hle1_f N hN_pos δ hδ
  have hRg := hriem φg (dimFunc_cutDown_antitone d _) (fun t => d.nonneg _) hle1_g N hN_pos δ hδ
  have hRfg := hriem φfg (dimFunc_cutDown_antitone d _) (fun t => d.nonneg _) hle1_fg (2 * N) (by omega) δ hδ
  rw [hNδ, ← ldfTauPos_eq_integral_of_le d (ofRealC_nonneg hf) hf_le] at hRf
  rw [hNδ, ← ldfTauPos_eq_integral_of_le d (ofRealC_nonneg hg) hg_le] at hRg
  rw [h2Nδ, ← ldfTauPos_eq_integral_of_le d (ofRealC_nonneg fun x => add_nonneg (hf x) (hg x)) hfg_le] at hRfg
  have hSf : (∑ j ∈ Finset.Icc 1 N, φf (j * δ)) = ∑ j ∈ Finset.Icc 1 N, openVal d (A j) :=
    Finset.sum_congr rfl fun j hj => by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj0 : j ≠ 0 := by omega
      simp only [φf, A, hj0, ite_false]
      exact dimFunc_cutDown_eq_openVal hd hf (by positivity)
  have hSg : (∑ k ∈ Finset.Icc 1 N, φg (k * δ)) = ∑ k ∈ Finset.Icc 1 N, openVal d (B k) :=
    Finset.sum_congr rfl fun k hk => by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk0 : k ≠ 0 := by omega
      simp only [φg, B, hk0, ite_false]
      exact dimFunc_cutDown_eq_openVal hd hg (by positivity)
  have hSC_le : (∑ m ∈ Finset.Icc 1 (2 * N), openVal d (C m)) ≤
      ∑ m ∈ Finset.Icc 1 (2 * N), φfg (m * δ) :=
    Finset.sum_le_sum fun m hm => by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [show φfg (m * δ) = openVal d { x : X | m * δ < (f + g) x } from
        dimFunc_cutDown_eq_openVal hd (fun x => add_nonneg (hf x) (hg x)) (by positivity)]
      exact openVal_mono d (hC_sub m hm1)
  have hSfg_le : (∑ m ∈ Finset.Icc 1 (2 * N), φfg (m * δ)) ≤
      1 + ∑ m ∈ Finset.Icc 1 (2 * N), openVal d (C m) := by
    have hsplit1 : Finset.Icc 1 (2 * N) = insert 1 (Finset.Icc 2 (2 * N)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    conv_lhs => rw [hsplit1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have h1le : φfg ((1 : ℕ) * δ) ≤ 1 := hle1_fg _
    have hrest : (∑ m ∈ Finset.Icc 2 (2 * N), φfg (m * δ)) ≤
        ∑ m ∈ Finset.Icc 1 (2 * N), openVal d (C m) := by
      have hshift : (∑ m ∈ Finset.Icc 2 (2 * N), φfg (m * δ)) =
          ∑ m ∈ Finset.Icc 1 (2 * N - 1), φfg (((m + 1 : ℕ) : ℝ) * δ) := by
        refine Finset.sum_nbij (fun m => m - 1) (fun m hm => ?_) (fun a ha b hb hab => ?_)
          (fun m hm => ?_) (fun m hm => ?_)
        · simp only [Finset.mem_Icc] at hm ⊢; omega
        · simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega
        · simp only [Finset.mem_coe, Finset.mem_Icc] at hm; exact ⟨m + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, Nat.add_sub_cancel m 1⟩
        · simp only [Finset.mem_Icc] at hm; congr 1; exact congrArg (· * δ) (by exact_mod_cast (by omega : m = m - 1 + 1))
      rw [hshift]
      calc (∑ m ∈ Finset.Icc 1 (2 * N - 1), φfg (((m + 1 : ℕ) : ℝ) * δ))
          ≤ ∑ m ∈ Finset.Icc 1 (2 * N - 1), openVal d (C m) :=
            Finset.sum_le_sum fun m hm => by
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
              rw [show φfg (((m + 1 : ℕ) : ℝ) * δ) = openVal d { x : X | ((m + 1 : ℕ) : ℝ) * δ < (f + g) x } from
                dimFunc_cutDown_eq_openVal hd (fun x => add_nonneg (hf x) (hg x)) (by positivity)]
              exact openVal_mono d (hsub_C m hm1)
        _ ≤ ∑ m ∈ Finset.Icc 1 (2 * N), openVal d (C m) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
              fun m _ _ => openVal_nonneg d _
    linarith
  rw [hSf] at hRf
  rw [hSg] at hRg
  rw [Real.dist_eq, abs_le]
  have hchain_scaled : δ * (∑ m ∈ Finset.Icc 1 (2 * N), openVal d (C m)) =
      δ * (∑ j ∈ Finset.Icc 1 N, openVal d (A j)) + δ * (∑ k ∈ Finset.Icc 1 N, openVal d (B k)) := by
    rw [← mul_add]; exact congrArg (δ * ·) hchain
  constructor <;> nlinarith

end CommutativeAdditivity

/-! ### 4. Full Quasitrace `ldfQuasitrace d` and Uniform Bound `d (aElemPos r N) ≤ 1 / 2` -/

section FullQuasitrace

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma add_norm_smul_one_nonneg {a : A} (ha : IsSelfAdjoint a) :
    0 ≤ a + (‖a‖ : ℂ) • (1 : A) := by
  have h := Quasitraces.neg_norm_smul_one_le_isSelfAdjoint ha
  have h1 := add_le_add_right h ((‖a‖ : ℂ) • (1 : A))
  rw [add_comm]; simpa using h1

/-- Self-adjoint extension `τ_sa(a) = τ_+(a + ‖a‖ • 1) - ‖a‖`. -/
noncomputable def ldfTauSA (d : DimFunc A) (a : A) (ha : IsSelfAdjoint a) : ℝ :=
  ldfTauPos d (a + (‖a‖ : ℂ) • 1) (add_norm_smul_one_nonneg ha) - ‖a‖

lemma ldfTauSA_eq_pos (d : DimFunc A) {a : A} (ha : 0 ≤ a) :
    ldfTauSA d a ha.isSelfAdjoint = ldfTauPos d a ha := by
  unfold ldfTauSA
  rw [ldfTauPos_add_smul_one d ha (norm_nonneg a)]
  ring

/-- Real and imaginary self-adjoint parts of `x ∈ A`. -/
noncomputable def saRe (x : A) : A := ((1 / 2 : ℂ)) • (x + star x)
noncomputable def saIm (x : A) : A := (-(Complex.I / 2)) • (x - star x)

omit [PartialOrder A] [StarOrderedRing A] in
lemma saRe_isSelfAdjoint (x : A) : IsSelfAdjoint (saRe x) := by
  rw [IsSelfAdjoint, saRe, star_smul, star_add, star_star, add_comm]
  congr 1; simp

omit [PartialOrder A] [StarOrderedRing A] in
lemma saIm_isSelfAdjoint (x : A) : IsSelfAdjoint (saIm x) := by
  rw [IsSelfAdjoint, saIm, star_smul, star_sub, star_star]
  have hc : star (-(Complex.I / 2)) = Complex.I / 2 := by
    simp; ring
  rw [hc, ← neg_sub x (star x), smul_neg, ← neg_smul]

omit [PartialOrder A] [StarOrderedRing A] in
lemma saRe_add_I_smul_saIm (x : A) : saRe x + Complex.I • saIm x = x := by
  dsimp only [saRe, saIm]
  rw [smul_smul]
  have hI : Complex.I * -(Complex.I / 2) = 1 / 2 := by
    rw [mul_neg, mul_div_assoc', Complex.I_mul_I]; ring
  rw [hI, ← smul_add]
  have hsum : x + star x + (x - star x) = (2 : ℂ) • x := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]; norm_num

omit [PartialOrder A] [StarOrderedRing A] in
lemma saRe_of_isSelfAdjoint {a : A} (ha : IsSelfAdjoint a) : saRe a = a := by
  dsimp only [saRe]; rw [ha.star_eq, ← two_smul ℂ a, smul_smul]; norm_num

omit [PartialOrder A] [StarOrderedRing A] in
lemma saIm_of_isSelfAdjoint {a : A} (ha : IsSelfAdjoint a) : saIm a = 0 := by
  dsimp only [saIm]; rw [ha.star_eq, sub_self, smul_zero]

omit [PartialOrder A] [StarOrderedRing A] in
lemma saRe_add_I_smul {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    saRe (a + Complex.I • b) = a := by
  dsimp only [saRe]
  rw [star_add, star_smul, ha.star_eq, hb.star_eq]
  have hI : star Complex.I = -Complex.I := by simp [Complex.star_def]
  rw [hI, neg_smul]
  have hsum : a + Complex.I • b + (a + -(Complex.I • b)) = (2 : ℂ) • a := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]; norm_num

omit [PartialOrder A] [StarOrderedRing A] in
lemma saIm_add_I_smul {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    saIm (a + Complex.I • b) = b := by
  dsimp only [saIm]
  rw [star_add, star_smul, ha.star_eq, hb.star_eq]
  have hI : star Complex.I = -Complex.I := by simp
  rw [hI]
  have hsub : a + Complex.I • b - (a + (-Complex.I) • b) = (2 * Complex.I) • b := by
    rw [neg_smul, mul_smul, two_smul]; abel
  rw [hsub, smul_smul]
  have hc : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
    calc -(Complex.I / 2) * (2 * Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; ring
  rw [hc, one_smul]

/-- The 1-quasitrace `τ_d : A → ℂ` induced by `d ∈ LDF A`. -/
noncomputable def ldfQuasitrace (d : DimFunc A) (x : A) : ℂ :=
  (ldfTauSA d (saRe x) (saRe_isSelfAdjoint (x : A)) : ℂ) +
    Complex.I * (ldfTauSA d (saIm x) (saIm_isSelfAdjoint (x : A)) : ℂ)

lemma ldfQuasitrace_of_nonneg (d : DimFunc A) {a : A} (ha : 0 ≤ a) :
    ldfQuasitrace d a = (ldfTauPos d a ha : ℂ) := by
  unfold ldfQuasitrace
  have hre : saRe a = a := saRe_of_isSelfAdjoint ha.isSelfAdjoint
  have him : saIm a = 0 := saIm_of_isSelfAdjoint ha.isSelfAdjoint
  have h1 : ldfTauSA d (saRe a) (saRe_isSelfAdjoint a) = ldfTauPos d a ha := by
    calc ldfTauSA d (saRe a) (saRe_isSelfAdjoint a)
        = ldfTauSA d a ha.isSelfAdjoint := by congr 1
      _ = ldfTauPos d a ha := ldfTauSA_eq_pos d ha
  have h2 : ldfTauSA d (saIm a) (saIm_isSelfAdjoint a) = 0 := by
    calc ldfTauSA d (saIm a) (saIm_isSelfAdjoint a)
        = ldfTauSA d 0 (IsSelfAdjoint.zero A) := by congr 1
      _ = ldfTauPos d 0 le_rfl := ldfTauSA_eq_pos d le_rfl
      _ = 0 := ldfTauPos_zero d
  rw [h1, h2]; simp

lemma ldfQuasitrace_isStarProjection (d : DimFunc A) {p : A} (hp : IsStarProjection p) :
    ldfQuasitrace d p = (d (PosMat.ofElem p hp.nonneg) : ℂ) := by
  rw [ldfQuasitrace_of_nonneg d hp.nonneg, ldfTauPos_isStarProjection d hp]

/-- Any `d ∈ LDF A` induces a genuine 1-quasitrace (`IsQuasitrace (ldfQuasitrace d)`). -/
theorem isQuasitrace_ldfQuasitrace {d : DimFunc A} (hd : d ∈ LDF A) :
    IsQuasitrace (ldfQuasitrace d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `τ(x^* x) = τ(x x^*)`
    intro x
    have hb : 0 ≤ x * star x := by
      have : x * star x = star (star x) * star x := by rw [star_star]
      rw [this]; exact star_mul_self_nonneg (star x)
    rw [ldfQuasitrace_of_nonneg d (star_mul_self_nonneg x),
      ldfQuasitrace_of_nonneg d hb, ldfTauPos_star_mul_self d x]
  · -- (2) `0 ≤ τ(x^* x)`
    intro x
    rw [ldfQuasitrace_of_nonneg d (star_mul_self_nonneg x)]
    exact Complex.nonneg_iff.mpr ⟨ldfTauPos_nonneg d _, rfl⟩
  · -- (3) `τ(a + i b) = τ(a) + i τ(b)` for self-adjoint `a, b`
    intro a b ha hb
    unfold ldfQuasitrace
    have hre1 : ldfTauSA d (saRe (a + Complex.I • b)) (saRe_isSelfAdjoint _) = ldfTauSA d a ha := by
      congr 1; exact saRe_add_I_smul ha hb
    have him1 : ldfTauSA d (saIm (a + Complex.I • b)) (saIm_isSelfAdjoint _) = ldfTauSA d b hb := by
      congr 1; exact saIm_add_I_smul ha hb
    have hre_a : ldfTauSA d (saRe a) (saRe_isSelfAdjoint a) = ldfTauSA d a ha := by
      congr 1; exact saRe_of_isSelfAdjoint ha
    have him_a : ldfTauSA d (saIm a) (saIm_isSelfAdjoint a) = 0 := by
      calc ldfTauSA d (saIm a) (saIm_isSelfAdjoint a)
          = ldfTauSA d 0 (IsSelfAdjoint.zero A) := by congr 1; exact saIm_of_isSelfAdjoint ha
        _ = ldfTauPos d 0 le_rfl := ldfTauSA_eq_pos d le_rfl
        _ = 0 := ldfTauPos_zero d
    have hre_b : ldfTauSA d (saRe b) (saRe_isSelfAdjoint b) = ldfTauSA d b hb := by
      congr 1; exact saRe_of_isSelfAdjoint hb
    have him_b : ldfTauSA d (saIm b) (saIm_isSelfAdjoint b) = 0 := by
      calc ldfTauSA d (saIm b) (saIm_isSelfAdjoint b)
          = ldfTauSA d 0 (IsSelfAdjoint.zero A) := by congr 1; exact saIm_of_isSelfAdjoint hb
        _ = ldfTauPos d 0 le_rfl := ldfTauSA_eq_pos d le_rfl
        _ = 0 := ldfTauPos_zero d
    rw [hre1, him1, hre_a, him_a, hre_b, him_b]; simp
  · -- (4) Linearity on any closed commutative `StarSubalgebra ℂ A`
    intro S hS_closed hS_comm
    have : CompleteSpace S := hS_closed.completeSpace_coe
    letI : NormedCommRing S := { (inferInstance : NormedRing S) with mul_comm := hS_comm }
    letI : CommCStarAlgebra S := {}
    let gelf : S ≃⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ S, ℂ) := gelfandStarTransform S
    let φ : C(WeakDual.characterSpace ℂ S, ℂ) →⋆ₐ[ℂ] A :=
      S.subtype.comp gelf.symm.toStarAlgHom
    let dC : DimFunc C(WeakDual.characterSpace ℂ S, ℂ) := d.pullback φ
    have hdC : dC ∈ LDF C(WeakDual.characterSpace ℂ S, ℂ) := fun a => by
      change d (a.map φ) = sSup { t : ℝ | ∃ ε : ℝ, 0 < ε ∧ t = d ((a.cutDown ε).map φ) }
      rw [hd (a.map φ)]
      unfold DimFunc.reg
      congr 1; ext t; constructor <;> rintro ⟨ε, hε, rfl⟩ <;> refine ⟨ε, hε, ?_⟩
      · congr 1; refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        exact (posCfc_map_starAlgHom (mapMatStarAlgHom φ)
          ((continuous_id.sub continuous_const).max continuous_const) a.2.2).symm
      · congr 1; refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        exact posCfc_map_starAlgHom (mapMatStarAlgHom φ)
          ((continuous_id.sub continuous_const).max continuous_const) a.2.2
    -- Helper: `ldfTauPos d (φ x) _ = ldfTauPos dC x _` for `0 ≤ x` in `C(X, ℂ)`
    have htau_pull : ∀ (x : C(WeakDual.characterSpace ℂ S, ℂ)) (hx : 0 ≤ x) (hφx : 0 ≤ φ x),
        ldfTauPos d (φ x) hφx = ldfTauPos dC x hx := fun x hx hφx => by
      have hnorm_eq : ‖φ x‖ = ‖x‖ := by
        change ‖(gelf.symm x : A)‖ = ‖x‖
        have hiso : Isometry gelf := gelfandTransform_isometry S
        have h1 : ‖gelf (gelf.symm x)‖ = ‖gelf.symm x‖ := by
          simpa [dist_zero_right] using hiso.dist_eq (gelf.symm x) 0
        simpa using h1.symm
      unfold ldfTauPos
      rw [hnorm_eq]
      refine intervalIntegral.integral_congr fun t _ => ?_
      change d ((PosMat.ofElem (φ x) hφx).cutDown t) = d (((PosMat.ofElem x hx).cutDown t).map φ)
      congr 1; refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      rw [ofElem_cutDown_eq]
      change CStarMatrix.toOneByOne (Fin 1) ℂ A (posCfc (fun s => max (s - t) 0) (φ x)) =
        (((PosMat.ofElem x hx).cutDown t).2.1).map φ
      rw [ofElem_cutDown_eq, ← posCfc_map_starAlgHom φ (f := fun s => max (s - t) 0)
        ((continuous_id.sub continuous_const).max continuous_const) hx]
      ext i j; rfl
    -- Additivity of `ldfTauPos d` on positive elements of `S`
    have hpos_add : ∀ (x y : S) (hx : 0 ≤ (x : A)) (hy : 0 ≤ (y : A)),
        ldfTauPos d ((x : A) + (y : A)) (add_nonneg hx hy) =
          ldfTauPos d (x : A) hx + ldfTauPos d (y : A) hy := fun x y hx hy => by
      let fx : C(WeakDual.characterSpace ℂ S, ℝ) :=
        ⟨fun χ => (gelf x χ).re, Complex.continuous_re.comp (gelf x).continuous⟩
      let fy : C(WeakDual.characterSpace ℂ S, ℝ) :=
        ⟨fun χ => (gelf y χ).re, Complex.continuous_re.comp (gelf y).continuous⟩
      have hgelf_nn : ∀ (z : S), 0 ≤ (z : A) → ∀ χ, 0 ≤ gelf z χ := fun z hz χ => by
        -- `s = √z` belongs to the closed `StarSubalgebra` `S` via Weierstrass approximation!
        let s : A := posCfc (fun t => Real.sqrt (max t 0)) (z : A)
        have hs_mem : s ∈ S := by
          change s ∈ (S : Set A)
          rw [← hS_closed.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          let M := ‖(z : A)‖
          let K := Set.Icc (0 : ℝ) M
          let fK : C(K, ℝ) := ⟨fun t => Real.sqrt (max t.1 0),
            (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).comp continuous_subtype_val⟩
          obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 M fK (ε / 2) (half_pos hε)
          have hP_mem : ∀ Q : Polynomial ℝ, posCfc (fun t => Q.eval t) (z : A) ∈ S := fun Q => by
            induction Q using Polynomial.induction_on' with
            | add p q ihp ihq =>
              have h1 : (fun t => (p + q).eval t) = (fun t => p.eval t + q.eval t) := by ext t; simp
              rw [h1, posCfc_add p.continuous q.continuous hz]
              exact S.add_mem ihp ihq
            | monomial n c =>
              have hm : (fun t => (Polynomial.monomial n c).eval t) = (fun t => c * t ^ n) := by
                ext t; simp [Polynomial.eval_monomial]
              rw [hm, posCfc_mul (f := fun _ => c) (g := fun t => t ^ n) continuous_const (continuous_pow n) hz,
                posCfc_const c hz, smul_mul_assoc, one_mul]
              have hpow : posCfc (fun t => t ^ n) (z : A) = (z : A) ^ n := by
                unfold posCfc
                have : IsStarNormal (z : A) := hz.isSelfAdjoint.isStarNormal
                calc cfc (fun w : ℂ => ((w.re ^ n : ℝ) : ℂ)) (z : A)
                    = cfc (fun w : ℂ => w ^ n) (z : A) :=
                      cfc_congr fun w hw => by rw [Complex.ofReal_pow, spectrum_eq_re_of_nonneg hz hw]
                  _ = (z : A) ^ n := cfc_pow_id (R := ℂ) (z : A) n
              rw [hpow]
              exact S.smul_mem (S.pow_mem z.2 n) _
          refine ⟨posCfc (fun t => P.eval t) (z : A), hP_mem P, ?_⟩
          rw [dist_eq_norm]; dsimp only [s]
          rw [← posCfc_sub (f := fun t => Real.sqrt (max t 0)) (g := fun t => P.eval t) (Real.continuous_sqrt.comp (continuous_id.max continuous_const)) P.continuous hz]
          refine lt_of_le_of_lt (norm_posCfc_le hz (half_pos hε).le fun t ht => ?_) (half_lt_self hε)
          have h1 := ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn K - fK) ⟨t, ht⟩
          have h2 : ‖P.toContinuousMapOn K ⟨t, ht⟩ - fK ⟨t, ht⟩‖ < ε / 2 := lt_of_le_of_lt h1 hP
          rw [abs_sub_comm]
          simpa [fK, Real.norm_eq_abs, Polynomial.toContinuousMapOn] using h2.le
        have hsq : (⟨s, hs_mem⟩ : S) * star ⟨s, hs_mem⟩ = z := by
          apply Subtype.ext
          change s * star s = (z : A)
          rw [posCfc_star]
          calc s * s = star s * s := by rw [posCfc_star]
            _ = (z : A) := posCfc_sqrt_mul_self hz
        have hval : gelf z χ = gelf ⟨s, hs_mem⟩ χ * star (gelf ⟨s, hs_mem⟩ χ) := by
          rw [← ContinuousMap.star_apply, ← ContinuousMap.mul_apply, ← map_star, ← map_mul, hsq]
        rw [hval, mul_comm]
        exact star_mul_self_nonneg (gelf ⟨s, hs_mem⟩ χ)
      have hfx_eq : gelf x = ofRealC fx := by
        ext χ
        exact Complex.ext rfl (Complex.nonneg_iff.mp (hgelf_nn x hx χ)).2.symm
      have hfx_nn : ∀ χ, 0 ≤ fx χ := fun χ => (Complex.nonneg_iff.mp (hgelf_nn x hx χ)).1
      have hfy_eq : gelf y = ofRealC fy := by
        ext χ
        exact Complex.ext rfl (Complex.nonneg_iff.mp (hgelf_nn y hy χ)).2.symm
      have hfy_nn : ∀ χ, 0 ≤ fy χ := fun χ => (Complex.nonneg_iff.mp (hgelf_nn y hy χ)).1
      have hφx : φ (ofRealC fx) = (x : A) := by
        change (gelf.symm (ofRealC fx) : A) = (x : A); rw [← hfx_eq, gelf.symm_apply_apply]
      have hφy : φ (ofRealC fy) = (y : A) := by
        change (gelf.symm (ofRealC fy) : A) = (y : A); rw [← hfy_eq, gelf.symm_apply_apply]
      have hφxy : φ (ofRealC (fx + fy)) = (x : A) + (y : A) := by
        have : ofRealC (fx + fy) = ofRealC fx + ofRealC fy := by ext χ; simp
        rw [this, map_add, hφx, hφy]
      calc ldfTauPos d ((x : A) + (y : A)) (add_nonneg hx hy)
          = ldfTauPos d (φ (ofRealC (fx + fy))) (hφxy.symm ▸ add_nonneg hx hy) :=
            ldfTauPos_congr_proof d hφxy.symm _ _
        _ = ldfTauPos dC (ofRealC (fx + fy)) (ofRealC_nonneg fun χ => add_nonneg (hfx_nn χ) (hfy_nn χ)) :=
            htau_pull _ _ _
        _ = ldfTauPos dC (ofRealC fx) (ofRealC_nonneg hfx_nn) +
            ldfTauPos dC (ofRealC fy) (ofRealC_nonneg hfy_nn) :=
            ldfTauPos_add_continuousMap hdC fx fy hfx_nn hfy_nn
        _ = ldfTauPos d (φ (ofRealC fx)) (hφx.symm ▸ hx) +
            ldfTauPos d (φ (ofRealC fy)) (hφy.symm ▸ hy) := by
            rw [htau_pull, htau_pull]
        _ = ldfTauPos d (x : A) hx + ldfTauPos d (y : A) hy := by
            rw [ldfTauPos_congr_proof d hφx _ _, ldfTauPos_congr_proof d hφy _ _]
    -- Additivity of `ldfTauSA` on self-adjoint elements of `S`
    have hsa_add : ∀ (x y : S) (hx : IsSelfAdjoint (x : A)) (hy : IsSelfAdjoint (y : A)),
        ldfTauSA d ((x : A) + (y : A)) (hx.add hy) =
          ldfTauSA d (x : A) hx + ldfTauSA d (y : A) hy := fun x y hx hy => by
      let c : ℝ := ‖(x : A)‖ + ‖(y : A)‖ - ‖(x : A) + (y : A)‖
      have hc : 0 ≤ c := sub_nonneg.mpr (norm_add_le (x : A) (y : A))
      let xp : S := x + (‖(x : A)‖ : ℂ) • 1
      let yp : S := y + (‖(y : A)‖ : ℂ) • 1
      have hxp : 0 ≤ (xp : A) := add_norm_smul_one_nonneg hx
      have hyp : 0 ≤ (yp : A) := add_norm_smul_one_nonneg hy
      have hsum_eq : (xp : A) + (yp : A) = ((x : A) + (y : A) + (‖(x : A) + (y : A)‖ : ℂ) • 1) + (c : ℂ) • 1 := by
        change ((x : A) + (‖(x : A)‖ : ℂ) • 1) + ((y : A) + (‖(y : A)‖ : ℂ) • 1) = _
        have h1 : (‖(x : A) + (y : A)‖ : ℂ) • (1 : A) + (c : ℂ) • (1 : A) =
            (‖(x : A)‖ : ℂ) • (1 : A) + (‖(y : A)‖ : ℂ) • (1 : A) := by
          rw [← add_smul, ← add_smul, ← Complex.ofReal_add, ← Complex.ofReal_add]
          congr 2; dsimp [c]; ring
        calc ((x : A) + (‖(x : A)‖ : ℂ) • 1) + ((y : A) + (‖(y : A)‖ : ℂ) • 1)
            = ((x : A) + (y : A)) + ((‖(x : A)‖ : ℂ) • 1 + (‖(y : A)‖ : ℂ) • 1) := by abel
          _ = ((x : A) + (y : A)) + ((‖(x : A) + (y : A)‖ : ℂ) • 1 + (c : ℂ) • 1) := by rw [← h1]
          _ = ((x : A) + (y : A) + (‖(x : A) + (y : A)‖ : ℂ) • 1) + (c : ℂ) • 1 := by abel
      have h1 := hpos_add xp yp hxp hyp
      rw [ldfTauPos_congr_proof d hsum_eq (add_nonneg hxp hyp)
          (add_nonneg (add_norm_smul_one_nonneg (hx.add hy))
            (by simpa using Quasitraces.smul_one_le_smul_one (A := A) hc)),
        ldfTauPos_add_smul_one d (add_norm_smul_one_nonneg (hx.add hy)) hc] at h1
      unfold ldfTauSA
      have hxp_eq : (xp : A) = (x : A) + ((‖(x : A)‖ : ℝ) : ℂ) • (1 : A) := rfl
      have hyp_eq : (yp : A) = (y : A) + ((‖(y : A)‖ : ℝ) : ℂ) • (1 : A) := rfl
      rw [ldfTauPos_congr_proof d hxp_eq hxp (add_norm_smul_one_nonneg hx),
        ldfTauPos_congr_proof d hyp_eq hyp (add_norm_smul_one_nonneg hy)] at h1
      have hsub_eq : ldfTauPos d ((x : A) + (y : A) + ((‖(x : A) + (y : A)‖ : ℝ) : ℂ) • (1 : A))
            (add_norm_smul_one_nonneg (hx.add hy)) =
          ldfTauPos d ((x : A) + (y : A) + ((‖(x : A) + (y : A)‖ : ℝ) : ℂ) • (1 : A))
            (add_norm_smul_one_nonneg (hx.add hy)) := rfl
      have h1' : ldfTauPos d ((x : A) + (y : A) + ((‖(x : A) + (y : A)‖ : ℝ) : ℂ) • (1 : A))
            (add_norm_smul_one_nonneg (hx.add hy)) + (‖(x : A)‖ + ‖(y : A)‖ - ‖(x : A) + (y : A)‖) =
          ldfTauPos d ((x : A) + ((‖(x : A)‖ : ℝ) : ℂ) • (1 : A)) (add_norm_smul_one_nonneg hx) +
          ldfTauPos d ((y : A) + ((‖(y : A)‖ : ℝ) : ℂ) • (1 : A)) (add_norm_smul_one_nonneg hy) := h1
      linarith
    -- Real-scaling of `ldfTauSA` on self-adjoint elements of `S`
    have hsa_smul : ∀ (r : ℝ) (x : S) (hx : IsSelfAdjoint (x : A)),
        ldfTauSA d ((r : ℂ) • (x : A)) (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) hx) = r * ldfTauSA d (x : A) hx := fun r x hx => by
      have hneg : ∀ (y : S) (hy : IsSelfAdjoint (y : A)),
          ldfTauSA d (-(y : A)) hy.neg = -ldfTauSA d (y : A) hy := fun y hy => by
        have h := hsa_add y (-y) hy hy.neg
        have h0 : (y : A) + (-(y : A)) = 0 := add_neg_cancel _
        have hzero : ldfTauSA d ((y : A) + (-(y : A))) (hy.add hy.neg) = 0 := by
          calc ldfTauSA d ((y : A) + (-(y : A))) (hy.add hy.neg)
              = ldfTauSA d 0 (IsSelfAdjoint.zero A) := by congr 1
            _ = ldfTauPos d 0 le_rfl := ldfTauSA_eq_pos d le_rfl
            _ = 0 := ldfTauPos_zero d
        change ldfTauSA d ((y : A) + (-(y : A))) (hy.add hy.neg) =
          ldfTauSA d (y : A) hy + ldfTauSA d (-(y : A)) hy.neg at h
        linarith
      have hnonneg_r : ∀ (t : ℝ) (ht : 0 ≤ t) (y : S) (hy : IsSelfAdjoint (y : A)),
          ldfTauSA d ((t : ℂ) • (y : A)) (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) hy) = t * ldfTauSA d (y : A) hy := fun t ht y hy => by
        unfold ldfTauSA
        have hnorm : ‖(t : ℂ) • (y : A)‖ = t * ‖(y : A)‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
        have hsmul_eq : (t : ℂ) • (y : A) + (‖(t : ℂ) • (y : A)‖ : ℂ) • 1 =
            (t : ℂ) • ((y : A) + (‖(y : A)‖ : ℂ) • 1) := by
          rw [hnorm, Complex.ofReal_mul, smul_add, smul_smul]
        have hsc := ldfTauPos_smul d ht (add_norm_smul_one_nonneg hy)
          (hsmul_eq ▸ add_norm_smul_one_nonneg (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) hy))
        rw [ldfTauPos_congr_proof d hsmul_eq (add_norm_smul_one_nonneg (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) hy))
          (hsmul_eq ▸ add_norm_smul_one_nonneg (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) hy)), hsc, hnorm]
        ring
      rcases le_or_gt 0 r with hr | hr
      · exact hnonneg_r r hr x hx
      · have hmr : 0 ≤ -r := by linarith
        have heq : (r : ℂ) • (x : A) = -(((-r : ℝ) : ℂ) • (x : A)) := by
          rw [Complex.ofReal_neg, neg_smul, neg_neg]
        have h1 := hneg (((-r : ℝ) : ℂ) • x) (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) hx)
        change ldfTauSA d (-(((-r : ℝ) : ℂ) • (x : A))) _ = -ldfTauSA d (((-r : ℝ) : ℂ) • (x : A)) _ at h1
        have h2 := hnonneg_r (-r) hmr x hx
        have h3 : ldfTauSA d ((r : ℂ) • (x : A)) (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) hx) =
            ldfTauSA d (-(((-r : ℝ) : ℂ) • (x : A))) (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) hx).neg := by
          congr 1
        rw [h3, h1, h2]; ring
    -- Combine into full ℂ-linearity on `S`!
    constructor
    · intro x y
      have hxs : star (x : A) ∈ S := star_mem x.2
      have hxre_mem : saRe (x : A) ∈ S := by
        dsimp [saRe]; exact S.smul_mem (S.add_mem x.2 hxs) _
      have hxim_mem : saIm (x : A) ∈ S := by
        dsimp [saIm]; exact S.smul_mem (S.sub_mem x.2 hxs) _
      have hys : star (y : A) ∈ S := star_mem y.2
      have hyre_mem : saRe (y : A) ∈ S := by
        dsimp [saRe]; exact S.smul_mem (S.add_mem y.2 hys) _
      have hyim_mem : saIm (y : A) ∈ S := by
        dsimp [saIm]; exact S.smul_mem (S.sub_mem y.2 hys) _
      have hre_add : saRe ((x : A) + (y : A)) = saRe (x : A) + saRe (y : A) := by
        dsimp [saRe]; rw [star_add, ← smul_add]; congr 1; abel
      have him_add : saIm ((x : A) + (y : A)) = saIm (x : A) + saIm (y : A) := by
        dsimp [saIm]; rw [star_add, ← smul_add]; congr 1; abel
      unfold ldfQuasitrace
      have h1 : ldfTauSA d (saRe ((x : A) + (y : A))) (saRe_isSelfAdjoint _) =
          ldfTauSA d (saRe (x : A)) (saRe_isSelfAdjoint _) +
          ldfTauSA d (saRe (y : A)) (saRe_isSelfAdjoint _) := by
        have := hsa_add ⟨saRe (x : A), hxre_mem⟩ ⟨saRe (y : A), hyre_mem⟩
          (saRe_isSelfAdjoint (x : A)) (saRe_isSelfAdjoint (y : A))
        convert this using 1; congr 1
      have h2 : ldfTauSA d (saIm ((x : A) + (y : A))) (saIm_isSelfAdjoint _) =
          ldfTauSA d (saIm (x : A)) (saIm_isSelfAdjoint _) +
          ldfTauSA d (saIm (y : A)) (saIm_isSelfAdjoint _) := by
        have := hsa_add ⟨saIm (x : A), hxim_mem⟩ ⟨saIm (y : A), hyim_mem⟩
          (saIm_isSelfAdjoint (x : A)) (saIm_isSelfAdjoint (y : A))
        convert this using 1; congr 1
      rw [h1, h2]; push_cast; ring
    · intro c x
      have hxs : star (x : A) ∈ S := star_mem x.2
      have hxre_mem : saRe (x : A) ∈ S := by
        dsimp [saRe]; exact S.smul_mem (S.add_mem x.2 hxs) _
      have hxim_mem : saIm (x : A) ∈ S := by
        dsimp [saIm]; exact S.smul_mem (S.sub_mem x.2 hxs) _
      have hcx : c • (x : A) =
          ((c.re : ℂ) • saRe (x : A) + ((-c.im : ℝ) : ℂ) • saIm (x : A)) +
          Complex.I • ((c.im : ℂ) • saRe (x : A) + (c.re : ℂ) • saIm (x : A)) := by
        have hdecomp := saRe_add_I_smul_saIm (x : A)
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        conv_lhs => rw [← hdecomp, hc]
        rw [smul_add, add_smul, add_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 : (c.im : ℂ) * Complex.I * Complex.I = ((-c.im : ℝ) : ℂ) := by
          rw [mul_assoc, Complex.I_mul_I]; push_cast; ring
        have h2 : (c.re : ℂ) * Complex.I = Complex.I * (c.re : ℂ) := mul_comm _ _
        have h3 : (c.im : ℂ) * Complex.I = Complex.I * (c.im : ℂ) := mul_comm _ _
        rw [h1, h2, h3]; abel
      have hA_sa : IsSelfAdjoint ((c.re : ℂ) • saRe (x : A) + ((-c.im : ℝ) : ℂ) • saIm (x : A)) :=
        (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) (saRe_isSelfAdjoint (x : A))).add (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) (saIm_isSelfAdjoint (x : A)))
      have hB_sa : IsSelfAdjoint ((c.im : ℂ) • saRe (x : A) + (c.re : ℂ) • saIm (x : A)) :=
        (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) (saRe_isSelfAdjoint (x : A))).add (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) (saIm_isSelfAdjoint (x : A)))
      unfold ldfQuasitrace
      have h1 : ldfTauSA d (saRe (c • (x : A))) (saRe_isSelfAdjoint _) =
          c.re * ldfTauSA d (saRe (x : A)) (saRe_isSelfAdjoint _) -
          c.im * ldfTauSA d (saIm (x : A)) (saIm_isSelfAdjoint _) := by
        have hre_eq : saRe (c • (x : A)) =
            (c.re : ℂ) • saRe (x : A) + ((-c.im : ℝ) : ℂ) • saIm (x : A) := by
          rw [hcx]; exact saRe_add_I_smul hA_sa hB_sa
        have hstep := hsa_add ⟨(c.re : ℂ) • saRe (x : A), S.smul_mem hxre_mem _⟩
          ⟨((-c.im : ℝ) : ℂ) • saIm (x : A), S.smul_mem hxim_mem _⟩
          (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) (saRe_isSelfAdjoint (x : A))) (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) (saIm_isSelfAdjoint (x : A)))
        have hs1 := hsa_smul c.re ⟨saRe (x : A), hxre_mem⟩ (saRe_isSelfAdjoint (x : A))
        have hs2 := hsa_smul (-c.im) ⟨saIm (x : A), hxim_mem⟩ (saIm_isSelfAdjoint (x : A))
        have heq : ldfTauSA d (saRe (c • (x : A))) (saRe_isSelfAdjoint _) =
            ldfTauSA d ((c.re : ℂ) • saRe (x : A) + ((-c.im : ℝ) : ℂ) • saIm (x : A)) hA_sa := by
          congr 1
        rw [heq, hstep, hs1, hs2]; ring
      have h2 : ldfTauSA d (saIm (c • (x : A))) (saIm_isSelfAdjoint _) =
          c.im * ldfTauSA d (saRe (x : A)) (saRe_isSelfAdjoint _) +
          c.re * ldfTauSA d (saIm (x : A)) (saIm_isSelfAdjoint _) := by
        have him_eq : saIm (c • (x : A)) =
            (c.im : ℂ) • saRe (x : A) + (c.re : ℂ) • saIm (x : A) := by
          rw [hcx]; exact saIm_add_I_smul hA_sa hB_sa
        have hstep := hsa_add ⟨(c.im : ℂ) • saRe (x : A), S.smul_mem hxre_mem _⟩
          ⟨(c.re : ℂ) • saIm (x : A), S.smul_mem hxim_mem _⟩
          (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) (saRe_isSelfAdjoint (x : A))) (IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]) (saIm_isSelfAdjoint (x : A)))
        have hs1 := hsa_smul c.im ⟨saRe (x : A), hxre_mem⟩ (saRe_isSelfAdjoint (x : A))
        have hs2 := hsa_smul c.re ⟨saIm (x : A), hxim_mem⟩ (saIm_isSelfAdjoint (x : A))
        have heq : ldfTauSA d (saIm (c • (x : A))) (saIm_isSelfAdjoint _) =
            ldfTauSA d ((c.im : ℂ) • saRe (x : A) + (c.re : ℂ) • saIm (x : A)) hB_sa := by
          congr 1
        rw [heq, hstep, hs1, hs2]
      rw [h1, h2]
      have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
      conv_rhs => rw [hc]
      push_cast; ring_nf; rw [Complex.I_sq]; ring

end FullQuasitrace

/-! ### 5. Uniform Upper Bound `d (aElemPos r N) ≤ 1 / 2` for Every `d ∈ LDF (AlgebraA r)` -/

section UniformBound

/-- For any `d ∈ LDF (AlgebraA r)` and `k : ℕ+`, `d(q_k) = d(e_k) / (r_k + 1)`. -/
theorem ldf_tautProjA_eq (r : ℕ+ → ℕ+) {d : DimFunc (AlgebraA r)} (hd : d ∈ LDF (AlgebraA r))
    (k : ℕ+) :
    d (PosMat.ofElem (tautProjA r k)
        (Quasitraces.singleA_nonneg_of_pointwise r fun V => V.2.1.nonneg)) =
      d (PosMat.ofElem (unitSummand r k) (Quasitraces.unitSummand_isStarProjection r k).nonneg) /
        ((r k : ℕ) + 1 : ℝ) := by
  have hτ : IsQuasitrace (ldfQuasitrace d) := isQuasitrace_ldfQuasitrace hd
  have hq_proj : IsStarProjection (tautProjA r k) := by
    refine ⟨?_, Quasitraces.singleA_isSelfAdjoint r (tautProj_isStarProjection r k).isSelfAdjoint⟩
    change tautProjA r k * tautProjA r k = tautProjA r k
    rw [tautProjA, ← Quasitraces.singleA_mul, (tautProj_isStarProjection r k).isIdempotentElem.eq]
  have htr : Quasitraces.traceConst r k (tautProj r k) = ((k : ℕ) : ℂ) • (1 : B r k) := by
    ext V i j
    change (Matrix.trace (CStarMatrix.ofMatrix.symm V.1)) * (if i = j then (1 : ℂ) else 0) =
      ((k : ℕ) : ℂ) * (if i = j then (1 : ℂ) else 0)
    rw [V.2.2]
  have heq_c : ldfQuasitrace d (tautProjA r k) =
      ldfQuasitrace d (unitSummand r k) / ((r k : ℕ) + 1 : ℂ) := by
    rw [tautProjA, Quasitraces.isQuasitrace_singleA_traceConst_sa r hτ k
      (tautProj_isStarProjection r k).isSelfAdjoint, htr, Quasitraces.singleA_smul,
      show singleA r k 1 = unitSummand r k from rfl,
      Quasitraces.isQuasitrace_smul_sa hτ _ (Quasitraces.unitSummand_isStarProjection r k).isSelfAdjoint]
    change (1 / ((((r k : ℕ) + 1) * (k : ℕ) : ℕ) : ℂ)) * (((k : ℕ) : ℂ) * ldfQuasitrace d (unitSummand r k)) = _
    have hk_ne : ((k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
    push_cast; field_simp [hk_ne]
  rw [ldfQuasitrace_isStarProjection d hq_proj,
    ldfQuasitrace_isStarProjection d (Quasitraces.unitSummand_isStarProjection r k)] at heq_c
  have hre := congrArg Complex.re heq_c
  have hcast : ((r k : ℕ) + 1 : ℂ) = (((r k : ℕ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.div_ofReal_re, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

/-- **Uniform LDF Bound**: For every `d ∈ LDF (AlgebraA r)` and `N : ℕ+`, `d (aElemPos r N) ≤ 1 / 2`. -/
theorem ldf_aElemPos_le_half (r : ℕ+ → ℕ+) {d : DimFunc (AlgebraA r)} (hd : d ∈ LDF (AlgebraA r))
    (N : ℕ+) : d (aElemPos r N) ≤ 1 / 2 := by
  rw [hd (aElemPos r N)]
  refine csSup_le (d.reg_nonempty _) ?_
  rintro t ⟨ε, hε, rfl⟩
  let M : ℕ := Nat.floor (1 / ε) + 1
  -- Show `(aElem r N - ε)_+ ≤ ∑_{k ∈ finPNat M} (if N ≤ k then tautProjA r k else 0)`
  let S : Finset ℕ+ := (Quasitraces.finPNat M).filter (fun k => N ≤ k)
  have hcut_le_sum : posCfc (fun s => max (s - ε) 0) (aElem r N) ≤ ∑ k ∈ S, tautProjA r k := by
    -- In fact `posCfc (fun s => max (s - ε) 0) (aElem r N) = ∑ k ∈ S, (max (1/k - ε) 0) • tautProjA r k`
    -- and each term is `≤ tautProjA r k`!
    -- Even simpler: `aElem r N` has `k`-th component `≤ ε` for `k > M`, so `(aElem r N - ε)_+`
    -- vanishes for `k > M` (by `inAlgDirectSum_cutDown_aElemPos`) and for `k ≤ M` its `k`-th component
    -- is `max (1/k - ε) 0 • q_k ≤ q_k`!
    have hq_proj : ∀ k, IsStarProjection (tautProjA r k) := fun k => by
      refine ⟨?_, Quasitraces.singleA_isSelfAdjoint r (tautProj_isStarProjection r k).isSelfAdjoint⟩
      change tautProjA r k * tautProjA r k = tautProjA r k
      rw [tautProjA, ← Quasitraces.singleA_mul, (tautProj_isStarProjection r k).isIdempotentElem.eq]
    -- Show `posCfc (fun s => max (s - ε) 0) (aElem r N) ≤ ∑ k ∈ S, tautProjA r k` by comparing with
    -- `P_S := ∑ k ∈ S, tautProjA r k` (a projection!) and checking `posCfc ... = P_S * posCfc ...` and norm ≤ 1!
    have hPS_proj : IsStarProjection (∑ k ∈ S, tautProjA r k) := by
      refine ⟨?_, Quasitraces.isSelfAdjoint_sum S _ fun k _ => (hq_proj k).isSelfAdjoint⟩
      change (∑ k ∈ S, tautProjA r k) * (∑ j ∈ S, tautProjA r j) = ∑ k ∈ S, tautProjA r k
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single k]
      · exact (hq_proj k).isIdempotentElem.eq
      · intro j _ hjk; exact Quasitraces.singleA_mul_ne r (Ne.symm hjk) _ _
      · intro hkn; exact absurd hk hkn
    have hcut_eq_sum : posCfc (fun s => max (s - ε) 0) (aElem r N) =
        ∑ k ∈ S, ((max ((1 : ℝ) / (k : ℕ) - ε) 0 : ℝ) : ℂ) • tautProjA r k := by
      -- Both sides have `fst = 0` and agree at every coordinate `k : ℕ+` and point `V : Gr k n_k`!
      have hf_cont : Continuous (fun s : ℝ => max (s - ε) 0) :=
        (continuous_id.sub continuous_const).max continuous_const
      have hfst_l : (posCfc (fun s => max (s - ε) 0) (aElem r N)).fst = 0 := by
        change charInfty r (posCfc (fun s => max (s - ε) 0) (aElem r N)) = 0
        rw [posCfc_map_starAlgHom (charInfty r) hf_cont (aElem_nonneg r N)]
        change posCfc (fun s => max (s - ε) 0) (0 : ℂ) = 0
        refine norm_le_zero_iff.mp (norm_posCfc_le le_rfl le_rfl fun t ht => ?_)
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        simp [ht0, hε.le]
      have hfst_r : (∑ k ∈ S, ((max ((1 : ℝ) / (k : ℕ) - ε) 0 : ℝ) : ℂ) • tautProjA r k).fst = 0 := by
        change charInfty r _ = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun k _ => by rw [map_smul]; change _ * (0 : ℂ) = 0; ring
      refine Unitization.ext (hfst_l.trans hfst_r.symm) (Quasitraces.idealI_ext r fun k => ?_)
      ext V i j
      have heval_eq : ∀ x : AlgebraA r, x.fst = 0 →
          ((x.snd.1 : lp (B r) ∞) k) V = evalSummandPoint r k V x := fun x hx => by
        change ((x.snd.1 : lp (B r) ∞) k) V = x.fst • 1 + ((x.snd.1 : lp (B r) ∞) k) V
        rw [hx, zero_smul, zero_add]
      suffices hmat : (((posCfc (fun s => max (s - ε) 0) (aElem r N)).snd.1 : lp (B r) ∞) k) V =
          (((∑ k ∈ S, ((max ((1 : ℝ) / (k : ℕ) - ε) 0 : ℝ) : ℂ) • tautProjA r k).snd.1 : lp (B r) ∞) k) V by
        exact congrArg (fun M => M i j) hmat
      rw [heval_eq _ hfst_l, heval_eq _ hfst_r,
        posCfc_map_starAlgHom (evalSummandPoint r k V) hf_cont (aElem_nonneg r N), map_sum]
      have hev_a : evalSummandPoint r k V (aElem r N) =
          if N ≤ k then (((1 : ℝ) / (k : ℕ) : ℝ) : ℂ) • V.1 else 0 := by
        change (0 : ℂ) • 1 + ((aElemI r N).1 k) V = _
        rw [zero_smul, zero_add]
        dsimp [aElemI]; split_ifs with hNk
        · change (((1 : ℂ) / (k : ℂ)) • tautProj r k) V = _
          simp only [ContinuousMap.smul_apply, tautProj, ContinuousMap.coe_mk]
          congr 1
          change (1 : ℂ) / (k : ℂ) = ((1 / (k : ℝ) : ℝ) : ℂ)
          push_cast; rfl
        · rfl
      have hev_rhs : (∑ j ∈ S, evalSummandPoint r k V
          (((max ((1 : ℝ) / (j : ℕ) - ε) 0 : ℝ) : ℂ) • tautProjA r j)) =
          if k ∈ S then ((max ((1 : ℝ) / (k : ℕ) - ε) 0 : ℝ) : ℂ) • V.1 else 0 := by
        by_cases hkS : k ∈ S
        · rw [if_pos hkS, Finset.sum_eq_single k]
          · rw [map_smul]; congr 1
            change (0 : ℂ) • 1 + ((singleI r k (tautProj r k)).1 k) V = V.1
            rw [zero_smul, zero_add, Quasitraces.singleI_apply_self]; rfl
          · intro j _ hjk
            rw [map_smul]
            have h0 : evalSummandPoint r k V (tautProjA r j) = 0 := by
              change (0 : ℂ) • 1 + ((singleI r j (tautProj r j)).1 k) V = 0
              rw [zero_smul, zero_add, Quasitraces.singleI_apply_ne r (Ne.symm hjk)]; rfl
            rw [h0, smul_zero]
          · intro h; exact absurd hkS h
        · rw [if_neg hkS]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjk : j ≠ k := fun h => hkS (h ▸ hj)
          rw [map_smul]
          have h0 : evalSummandPoint r k V (tautProjA r j) = 0 := by
            change (0 : ℂ) • 1 + ((singleI r j (tautProj r j)).1 k) V = 0
            rw [zero_smul, zero_add, Quasitraces.singleI_apply_ne r (Ne.symm hjk)]; rfl
          rw [h0, smul_zero]
      rw [hev_a, hev_rhs]
      by_cases hNk : N ≤ k
      · rw [if_pos hNk]
        have hcfc_smul : posCfc (fun s => max (s - ε) 0) ((((1 : ℝ) / (k : ℕ) : ℝ) : ℂ) • V.1) =
            ((max ((1 : ℝ) / (k : ℕ) - ε) 0 : ℝ) : ℂ) • V.1 := by
          have hc_nn : 0 ≤ (1 : ℝ) / (k : ℕ) := by positivity
          have h1 : ((((1 : ℝ) / (k : ℕ) : ℝ) : ℂ) • V.1) =
              posCfc (fun s => ((1 : ℝ) / (k : ℕ)) * s) V.1 := by
            have hid : posCfc (fun s : ℝ => s) V.1 = V.1 := posCfc_id V.2.1.nonneg
            rw [posCfc_mul (f := fun _ => (1 : ℝ) / (k : ℕ)) (g := fun s => s)
              continuous_const continuous_id V.2.1.nonneg,
              posCfc_const _ V.2.1.nonneg, hid, smul_mul_assoc, one_mul]
          rw [h1, ← posCfc_comp (f := fun s => max (s - ε) 0) (g := fun s => ((1 : ℝ) / (k : ℕ)) * s)
            hf_cont (continuous_const.mul continuous_id) V.2.1.nonneg]
          have hspec : ∀ z ∈ spectrum ℂ V.1, z = 0 ∨ z = 1 := fun z hz => by
            haveI : Nontrivial (CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) := by
              refine ⟨⟨1, 0, fun h => ?_⟩⟩
              have h0 := congrArg (fun M => M ⟨0, Quasitraces.blockDim_pos r k⟩ ⟨0, Quasitraces.blockDim_pos r k⟩) h
              simp at h0
            have hsq : V.1 * V.1 = V.1 := V.2.1.isIdempotentElem.eq
            have hpoly : z ^ 2 - z = 0 := by
              have hz_eval : (z * z - z) ∈ spectrum ℂ (V.1 * V.1 - V.1) := by
                have := spectrum.map_polynomial_aeval V.1 (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℂ)
                have hmem : Polynomial.eval z (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℂ) ∈
                    spectrum ℂ (Polynomial.aeval V.1 (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℂ)) := by
                  rw [this]; exact ⟨z, hz, rfl⟩
                simpa [sq] using hmem
              rw [hsq, sub_self] at hz_eval
              have h0 : z * z - z = 0 := by
                by_contra hne
                have hinv : IsUnit (algebraMap ℂ (CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) (z * z - z) - 0) := by
                  rw [sub_zero]; exact (Ne.isUnit hne).map (algebraMap ℂ _)
                exact hz_eval hinv
              simpa [sq] using h0
            have hfac : z * (z - 1) = 0 := by linear_combination hpoly
            rcases mul_eq_zero.mp hfac with rfl | h1
            · exact Or.inl rfl
            · exact Or.inr (sub_eq_zero.mp h1)
          have h2 : posCfc ((fun s => max (s - ε) 0) ∘ fun s => ((1 : ℝ) / (k : ℕ)) * s) V.1 =
              posCfc (fun s => max ((1 : ℝ) / (k : ℕ) - ε) 0 * s) V.1 := by
            unfold posCfc
            refine cfc_congr fun z hz => ?_
            rcases hspec z hz with rfl | rfl
            · simp [hε.le]
            · simp
          have hid : posCfc (fun s : ℝ => s) V.1 = V.1 := posCfc_id V.2.1.nonneg
          rw [h2, posCfc_mul (f := fun _ => max ((1 : ℝ) / (k : ℕ) - ε) 0) (g := fun s => s)
            continuous_const continuous_id V.2.1.nonneg,
            posCfc_const _ V.2.1.nonneg, hid, smul_mul_assoc, one_mul]
        rw [hcfc_smul]
        by_cases hkM : (k : ℕ) ≤ M
        · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Quasitraces.mem_finPNat.mpr hkM, hNk⟩
          rw [if_pos hkS]
        · have hkS : k ∉ S := fun h => hkM (Quasitraces.mem_finPNat.mp (Finset.mem_filter.mp h).1)
          rw [if_neg hkS]
          push Not at hkM
          have hk_gt : 1 / ε < (k : ℕ) :=
            lt_trans (by exact_mod_cast Nat.lt_floor_add_one (1 / ε)) (by exact_mod_cast hkM)
          have hinv : (1 : ℝ) / (k : ℕ) ≤ ε := by
            rw [div_le_iff₀ (by exact_mod_cast k.pos : (0 : ℝ) < (k : ℕ))]
            rw [div_lt_iff₀ hε] at hk_gt; linarith
          rw [max_eq_right (sub_nonpos.mpr hinv)]; simp
      · rw [if_neg hNk]
        have hkS : k ∉ S := fun h => hNk (Finset.mem_filter.mp h).2
        rw [if_neg hkS]
        refine norm_le_zero_iff.mp (norm_posCfc_le le_rfl le_rfl fun s hs => ?_)
        have hs0 : s = 0 := le_antisymm (by simpa using hs.2) hs.1
        simp [hs0, hε.le]
    rw [hcut_eq_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hcoeff_le : max ((1 : ℝ) / (k : ℕ) - ε) 0 ≤ 1 := by
      have hk1 : (1 : ℝ) / (k : ℕ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast k.pos) (by positivity)
      exact max_le (by linarith) zero_le_one
    have hsub_nn : 0 ≤ (1 - max ((1 : ℝ) / (k : ℕ) - ε) 0 : ℝ) := sub_nonneg.mpr hcoeff_le
    have hdiff : tautProjA r k - ((max ((1 : ℝ) / (k : ℕ) - ε) 0 : ℝ) : ℂ) • tautProjA r k =
        (((1 - max ((1 : ℝ) / (k : ℕ) - ε) 0 : ℝ) : ℂ)) • tautProjA r k := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [← sub_nonneg, hdiff]
    exact Quasitraces.smul_le_smul_of_nonneg hsub_nn (hq_proj k).nonneg |> fun h => by
      simpa using h
  -- Now `d ((aElemPos r N).cutDown ε) ≤ d (∑_{k ∈ S} q_k) ≤ ∑_{k ∈ S} d(q_k) = ∑_{k ∈ S} d(e_k)/(r_k+1) ≤ (1/2) ∑ d(e_k) ≤ 1/2`!
  have hsum_q_nn : 0 ≤ ∑ k ∈ S, tautProjA r k := Finset.sum_nonneg fun k _ =>
    Quasitraces.singleA_nonneg_of_pointwise r fun V => V.2.1.nonneg
  have h1 : d ((aElemPos r N).cutDown ε) ≤ d (PosMat.ofElem (∑ k ∈ S, tautProjA r k) hsum_q_nn) := by
    refine d.mono (CuntzSubequiv.of_le _ _ ?_)
    change ((PosMat.ofElem (aElem r N) (aElem_nonneg r N)).cutDown ε).2.1 ≤ _
    rw [ofElem_cutDown_eq]
    let e := (CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r)).toStarAlgHom
    have h0 : 0 ≤ (∑ k ∈ S, tautProjA r k) - posCfc (fun s => max (s - ε) 0) (aElem r N) :=
      sub_nonneg.mpr hcut_le_sum
    have hsub : 0 ≤ e ((∑ k ∈ S, tautProjA r k) - posCfc (fun s => max (s - ε) 0) (aElem r N)) := by
      rw [← posCfc_sqrt_mul_self h0, map_mul, map_star]
      exact star_mul_self_nonneg _
    rw [map_sub] at hsub; exact sub_nonneg.mp hsub
  -- Subadditivity of `d` on finite sums of positive elements
  have hsubadd : ∀ (T : Finset ℕ+) (f : ℕ+ → AlgebraA r) (hf : ∀ k, 0 ≤ f k),
      d (PosMat.ofElem (∑ k ∈ T, f k) (Finset.sum_nonneg fun k _ => hf k)) ≤
        ∑ k ∈ T, d (PosMat.ofElem (f k) (hf k)) := by
    intro T f hf
    induction T using Finset.induction_on with
    | empty =>
      have h0 : PosMat.ofElem (∑ k ∈ (∅ : Finset ℕ+), f k) (Finset.sum_nonneg fun k _ => hf k) =
          PosMat.zero (AlgebraA r) := by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        change CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (∑ k ∈ (∅ : Finset ℕ+), f k) = 0; simp
      rw [h0, d.map_zero, Finset.sum_empty]
    | @insert a T' ha ih =>
      have h1_nn : 0 ≤ CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (f a) :=
        (PosMat.ofElem (f a) (hf a)).2.2
      have h2_nn : 0 ≤ CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (∑ k ∈ T', f k) :=
        (PosMat.ofElem (∑ k ∈ T', f k) (Finset.sum_nonneg fun k _ => hf k)).2.2
      have hsum_eq : PosMat.ofElem (∑ k ∈ insert a T', f k) (Finset.sum_nonneg fun k _ => hf k) =
          ⟨1, ⟨CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (f a) +
            CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (∑ k ∈ T', f k),
            add_nonneg h1_nn h2_nn⟩⟩ := by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        change CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (∑ k ∈ insert a T', f k) =
          CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (f a) +
          CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (∑ k ∈ T', f k)
        rw [Finset.sum_insert ha, map_add]
      rw [hsum_eq]
      have hle : d ⟨1, ⟨CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (f a) +
            CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r) (∑ k ∈ T', f k), add_nonneg h1_nn h2_nn⟩⟩ ≤
          d (PosMat.ofElem (f a) (hf a)) + d (PosMat.ofElem (∑ k ∈ T', f k) (Finset.sum_nonneg fun k _ => hf k)) := by
        have h := d.mono (CuntzSubequiv.add_le_oplus (p := (1 : ℕ+)) h1_nn h2_nn)
        exact h.trans_eq (d.map_oplus _ _)
      rw [Finset.sum_insert ha]
      exact hle.trans (add_le_add_right ih _)
  have h2 : d (PosMat.ofElem (∑ k ∈ S, tautProjA r k) hsum_q_nn) ≤
      ∑ k ∈ S, d (PosMat.ofElem (tautProjA r k)
        (Quasitraces.singleA_nonneg_of_pointwise r fun V => V.2.1.nonneg)) :=
    hsubadd S (tautProjA r) (fun k => Quasitraces.singleA_nonneg_of_pointwise r fun V => V.2.1.nonneg)
  -- For pairwise orthogonal projections `e_k`, `∑_{k ∈ S} d(e_k) = d(∑_{k ∈ S} e_k) ≤ 1`!
  -- Even better: via `ldfQuasitrace d`! `ldfQuasitrace d` is additive on commuting elements `e_k`!
  have hsum_e_le : (∑ k ∈ S, d (PosMat.ofElem (unitSummand r k)
      (Quasitraces.unitSummand_isStarProjection r k).nonneg)) ≤ 1 := by
    have hτ := isQuasitrace_ldfQuasitrace hd
    have hcomm : ∀ k ∈ S, ∀ j ∈ S, unitSummand r k * unitSummand r j = unitSummand r j * unitSummand r k := by
      intro k _ j _
      by_cases hkj : k = j
      · subst hkj; rfl
      · dsimp only [unitSummand]; rw [Quasitraces.singleA_mul_ne r hkj, Quasitraces.singleA_mul_ne r (Ne.symm hkj)]
    have hsum_proj : IsStarProjection (∑ k ∈ S, unitSummand r k) := by
      refine ⟨?_, Quasitraces.isSelfAdjoint_sum S _ fun k _ => (Quasitraces.unitSummand_isStarProjection r k).isSelfAdjoint⟩
      change (∑ k ∈ S, unitSummand r k) * (∑ j ∈ S, unitSummand r j) = ∑ k ∈ S, unitSummand r k
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single k]
      · exact (Quasitraces.unitSummand_isStarProjection r k).isIdempotentElem.eq
      · intro j _ hjk; exact Quasitraces.singleA_mul_ne r (Ne.symm hjk) 1 1
      · intro hkn; exact absurd hk hkn
    have htau_sum : ldfQuasitrace d (∑ k ∈ S, unitSummand r k) =
        ∑ k ∈ S, ldfQuasitrace d (unitSummand r k) :=
      Quasitraces.isQuasitrace_sum_of_commute hτ S (unitSummand r)
        (fun k _ => (Quasitraces.unitSummand_isStarProjection r k).isSelfAdjoint) hcomm
    have hre := congrArg Complex.re htau_sum
    rw [ldfQuasitrace_isStarProjection d hsum_proj, Complex.ofReal_re, Complex.re_sum] at hre
    have hsum_eq : (∑ k ∈ S, (ldfQuasitrace d (unitSummand r k)).re) =
        ∑ k ∈ S, d (PosMat.ofElem (unitSummand r k) (Quasitraces.unitSummand_isStarProjection r k).nonneg) :=
      Finset.sum_congr rfl fun k _ => by
        rw [ldfQuasitrace_isStarProjection d (Quasitraces.unitSummand_isStarProjection r k), Complex.ofReal_re]
    rw [← hsum_eq, ← hre]
    have hle1 : CuntzSubequiv (PosMat.ofElem (∑ k ∈ S, unitSummand r k) hsum_proj.nonneg)
        (PosMat.one (AlgebraA r)) := by
      refine CuntzSubequiv.of_le _ _ ?_
      let e := (CStarMatrix.toOneByOne (Fin 1) ℂ (AlgebraA r)).toStarAlgHom
      have hcomp_proj : IsStarProjection (1 - ∑ k ∈ S, unitSummand r k) := by
        refine ⟨?_, (IsSelfAdjoint.one _).sub hsum_proj.isSelfAdjoint⟩
        change (1 - ∑ k ∈ S, unitSummand r k) * (1 - ∑ k ∈ S, unitSummand r k) =
          1 - ∑ k ∈ S, unitSummand r k
        rw [sub_mul, one_mul, mul_sub, mul_one, hsum_proj.isIdempotentElem.eq]; abel
      have hsub : 0 ≤ e (1 - ∑ k ∈ S, unitSummand r k) := by
        rw [← posCfc_sqrt_mul_self hcomp_proj.nonneg, map_mul, map_star]
        exact star_mul_self_nonneg _
      rw [map_sub, map_one] at hsub; exact sub_nonneg.mp hsub
    exact (d.mono hle1).trans d.map_one.le
  calc d ((aElemPos r N).cutDown ε)
      ≤ ∑ k ∈ S, d (PosMat.ofElem (tautProjA r k)
          (Quasitraces.singleA_nonneg_of_pointwise r fun V => V.2.1.nonneg)) := le_trans h1 h2
    _ = ∑ k ∈ S, d (PosMat.ofElem (unitSummand r k)
          (Quasitraces.unitSummand_isStarProjection r k).nonneg) / ((r k : ℕ) + 1 : ℝ) :=
        Finset.sum_congr rfl fun k _ => ldf_tautProjA_eq r hd k
    _ ≤ ∑ k ∈ S, d (PosMat.ofElem (unitSummand r k)
          (Quasitraces.unitSummand_isStarProjection r k).nonneg) / 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hnn : 0 ≤ d (PosMat.ofElem (unitSummand r k)
            (Quasitraces.unitSummand_isStarProjection r k).nonneg) := d.nonneg _
        have hr2 : (2 : ℝ) ≤ (r k : ℕ) + 1 := by exact_mod_cast Nat.succ_le_succ (r k).pos
        exact div_le_div_of_nonneg_left hnn (by norm_num) hr2
    _ = (∑ k ∈ S, d (PosMat.ofElem (unitSummand r k)
          (Quasitraces.unitSummand_isStarProjection r k).nonneg)) / 2 := (Finset.sum_div _ _ _).symm
    _ ≤ 1 / 2 := by linarith

end UniformBound

end BlackadarHandelman.LdfQuasitrace
