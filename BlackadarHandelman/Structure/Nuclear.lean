import BlackadarHandelman.Structure.Basic

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra

namespace BlackadarHandelman

/-! ### 2. Nuclearity (Choi--Effros / Kirchberg CPAP) of `AlgebraA r` -/

/-- Norm bound for elements of `ahSubalg r m` via the isometric `*-isomorphism` `ahEquiv r m`. -/
lemma norm_ahSubalg_le (r : ℕ+ → ℕ+) (m : ℕ) (a : ahSubalg r m) {C : ℝ} (hC : 0 ≤ C)
    (hfst : ‖a.1.fst‖ ≤ C)
    (hcomp : ∀ i : Fin m,
      ‖a.1.fst • (1 : B r (succPNat i.1)) + idealCoord a.1.snd (succPNat i.1)‖ ≤ C) :
    ‖a.1‖ ≤ C := by
  have : IsClosed (ahSubalg r m : Set (AlgebraA r)) := isClosed_ahSubalg r m
  have hiso : ‖ahEquiv r m a‖ = ‖a‖ :=
    NonUnitalStarAlgHom.norm_map (ahEquiv r m) (ahEquiv r m).injective a
  change ‖a‖ ≤ C
  rw [← hiso, pi_norm_le_iff_of_nonneg hC]
  intro j
  by_cases hj : j.1 < m
  · change ‖ahToFun r m a j‖ ≤ C
    rw [ahToFun_lt r a hj]
    rw [NonUnitalStarAlgHom.norm_map (ahCompTrue r (j := j.1) (decide_eq_true hj))
      (ahCompTrue r (j := j.1) (decide_eq_true hj)).injective]
    exact hcomp ⟨j.1, hj⟩
  · change ‖ahToFun r m a j‖ ≤ C
    rw [ahToFun_last r a hj]
    rw [NonUnitalStarAlgHom.norm_map (ahCompFalse r (j := j.1) (decide_eq_false hj))
      (ahCompFalse r (j := j.1) (decide_eq_false hj)).injective]
    rw [ContinuousMap.norm_le _ hC]
    intro _
    simp only [ContinuousMap.const_apply]
    have h1 : ‖(CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).toStarAlgHom a.1.fst‖ = ‖a.1.fst‖ :=
      NonUnitalStarAlgHom.norm_map (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).toStarAlgHom
        (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).injective a.1.fst
    exact h1.le.trans hfst

/-- Sum of two completely positive maps. -/
noncomputable def cpAdd {A₁ A₂ : Type*} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    [PartialOrder A₁] [PartialOrder A₂] [StarOrderedRing A₁] [StarOrderedRing A₂]
    (f g : A₁ →CP A₂) : A₁ →CP A₂ where
  toLinearMap := f.toLinearMap + g.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hadd : M.map (⇑(f.toLinearMap + g.toLinearMap)) =
        M.map f.toLinearMap + M.map g.toLinearMap := CStarMatrix.ext fun _ _ => rfl
    rw [hadd]
    exact add_nonneg (f.map_cstarMatrix_nonneg' k M hM) (g.map_cstarMatrix_nonneg' k M hM)

/-- Finite sum of completely positive maps. -/
noncomputable def cpSum {ι A₁ A₂ : Type*} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    [PartialOrder A₁] [PartialOrder A₂] [StarOrderedRing A₁] [StarOrderedRing A₂]
    (s : Finset ι) (f : ι → (A₁ →CP A₂)) : A₁ →CP A₂ where
  toLinearMap := ∑ i ∈ s, (f i).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hsum : M.map (⇑(∑ i ∈ s, (f i).toLinearMap)) = ∑ i ∈ s, M.map ⇑(f i).toLinearMap := by
      apply CStarMatrix.ext; intro a b
      rw [CStarMatrix.map_apply, LinearMap.sum_apply, cstarMatrix_sum_apply]
      rfl
    rw [hsum]
    exact Finset.sum_nonneg fun i _ => (f i).map_cstarMatrix_nonneg' k M hM

/-- Composition of two completely positive maps. -/
noncomputable def cpComp {A₁ A₂ A₃ : Type*} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    [NonUnitalCStarAlgebra A₃] [PartialOrder A₁] [PartialOrder A₂] [PartialOrder A₃]
    [StarOrderedRing A₁] [StarOrderedRing A₂] [StarOrderedRing A₃]
    (g : A₂ →CP A₃) (f : A₁ →CP A₂) : A₁ →CP A₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hcomp : M.map (⇑(g.toLinearMap.comp f.toLinearMap)) =
        (M.map ⇑f.toLinearMap).map ⇑g.toLinearMap := CStarMatrix.ext fun _ _ => rfl
    rw [hcomp]
    exact g.map_cstarMatrix_nonneg' k (M.map ⇑f.toLinearMap) (f.map_cstarMatrix_nonneg' k M hM)

/-- Principal submatrix extraction `Y ↦ (Y (emb p) (emb q))` is completely positive. -/
noncomputable def cpExtract {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    (emb : Fin n → ι) :
    CStarMatrix ι ι ℂ →CP CStarMatrix (Fin n) (Fin n) ℂ :=
  let L : CStarMatrix ι ι ℂ →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun := fun Y => CStarMatrix.ofMatrix fun p q => Y (emb p) (emb q)
      map_add' := fun _ _ => CStarMatrix.ext fun _ _ => rfl
      map_smul' := fun _ _ => CStarMatrix.ext fun _ _ => rfl }
  { toLinearMap := L
    map_cstarMatrix_nonneg' := fun k M hM => by
      let R := posCfc (fun t => Real.sqrt (max t 0)) M
      have hR : star R * R = M := posCfc_sqrt_mul_self hM
      let p₀ : Fin n := ⟨0, hn⟩
      let W : ι → CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin n) (Fin n) ℂ) :=
        fun x => CStarMatrix.ofMatrix fun c a =>
          CStarMatrix.ofMatrix fun r p => if r = p₀ then (R c a) x (emb p) else 0
      have hW_app : ∀ x c a r p, (W x c a) r p = if r = p₀ then (R c a) x (emb p) else 0 :=
        fun _ _ _ _ _ => rfl
      have hdecomp : M.map ⇑L = ∑ x : ι, star (W x) * W x := by
        apply CStarMatrix.ext; intro a b
        apply CStarMatrix.ext; intro p q
        rw [CStarMatrix.map_apply, cstarMatrix_sum_apply, cstarMatrix_sum_apply]
        change (M a b) (emb p) (emb q) = ∑ x : ι, ((star (W x) * W x) a b) p q
        rw [← hR]
        have hlhs : ((star R * R) a b) (emb p) (emb q) =
            ∑ c : Fin k, ∑ x : ι, star ((R c a) x (emb p)) * (R c b) x (emb q) := by
          change (∑ c : Fin k, star (R c a) * R c b) (emb p) (emb q) = _
          rw [cstarMatrix_sum_apply]
          refine Finset.sum_congr rfl fun c _ => rfl
        rw [hlhs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        change ∑ c : Fin k, star ((R c a) x (emb p)) * (R c b) x (emb q) =
          (∑ c : Fin k, star (W x c a) * W x c b) p q
        rw [cstarMatrix_sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        change star ((R c a) x (emb p)) * (R c b) x (emb q) =
          ∑ r : Fin n, star ((W x c a) r p) * (W x c b) r q
        rw [Finset.sum_eq_single p₀]
        · simp [hW_app]
        · intro r _ hr; simp [hW_app, hr]
        · intro h; exact absurd (Finset.mem_univ p₀) h
      rw [hdecomp]
      exact Finset.sum_nonneg fun x _ => star_mul_self_nonneg (W x) }

/-- Principal submatrix extraction along an injective `emb` is norm-contractive. -/
lemma norm_cpExtract_le {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    {emb : Fin n → ι} (hemb : Function.Injective emb) (Y : CStarMatrix ι ι ℂ) :
    ‖cpExtract hn emb Y‖ ≤ ‖Y‖ := by
  classical
  let P : CStarMatrix ι ι ℂ :=
    CStarMatrix.ofMatrix fun u v => if u = v ∧ u ∈ Set.range emb then 1 else 0
  have hP_app : ∀ u v, P u v = if u = v ∧ u ∈ Set.range emb then 1 else 0 := fun _ _ => rfl
  have hP_proj : IsStarProjection P := by
    refine ⟨?_, ?_⟩
    · apply CStarMatrix.ext; intro u v
      change ∑ w : ι, P u w * P w v = P u v
      rw [Finset.sum_eq_single u]
      · by_cases huv : u = v
        · subst huv; by_cases hu : u ∈ Set.range emb <;> simp [hP_app, hu]
        · simp [hP_app, huv]
      · intro w _ hwu; simp [hP_app, Ne.symm hwu]
      · intro h; exact absurd (Finset.mem_univ u) h
    · apply CStarMatrix.ext; intro u v
      change star (P v u) = P u v
      by_cases huv : u = v
      · subst huv; by_cases hu : u ∈ Set.range emb <;> simp [hP_app, hu]
      · simp [hP_app, huv, Ne.symm huv]
  have hP_norm : ‖P‖ ≤ 1 := norm_le_one_of_isStarProjection hP_proj
  let embedFun : CStarMatrix (Fin n) (Fin n) ℂ → ι → ι → ℂ := fun Z u v =>
    if hu : u ∈ Set.range emb then
      if hv : v ∈ Set.range emb then Z hu.choose hv.choose else 0
    else 0
  let embed : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] CStarMatrix ι ι ℂ :=
    { toFun := fun Z => CStarMatrix.ofMatrix (embedFun Z)
      map_zero' := by
        apply CStarMatrix.ext; intro u v
        change embedFun 0 u v = 0
        dsimp [embedFun]; split_ifs <;> rfl
      map_add' := fun Z₁ Z₂ => by
        apply CStarMatrix.ext; intro u v
        change embedFun (Z₁ + Z₂) u v = embedFun Z₁ u v + embedFun Z₂ u v
        dsimp [embedFun]; split_ifs <;> simp
      map_smul' := fun c Z => by
        apply CStarMatrix.ext; intro u v
        change embedFun (c • Z) u v = c * embedFun Z u v
        dsimp [embedFun]; split_ifs <;> simp
      map_mul' := fun Z₁ Z₂ => by
        apply CStarMatrix.ext; intro u v
        change (if hu : u ∈ Set.range emb then
          if hv : v ∈ Set.range emb then (Z₁ * Z₂) hu.choose hv.choose else 0 else 0) =
          ∑ w : ι, (if hu : u ∈ Set.range emb then
            if hw : w ∈ Set.range emb then Z₁ hu.choose hw.choose else 0 else 0) *
            (if hw : w ∈ Set.range emb then
            if hv : v ∈ Set.range emb then Z₂ hw.choose hv.choose else 0 else 0)
        by_cases hu : u ∈ Set.range emb
        · by_cases hv : v ∈ Set.range emb
          · simp only [hu, hv, ↓reduceDIte]
            change ∑ p : Fin n, Z₁ hu.choose p * Z₂ p hv.choose = _
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image (fun a _ b _ h => hemb h)]
              refine Finset.sum_congr rfl fun p _ => ?_
              have hp : emb p ∈ Set.range emb := ⟨p, rfl⟩
              have hch : hp.choose = p := hemb hp.choose_spec
              simp only [hp, ↓reduceDIte, hch]
            · intro w _ hw
              have hnw : w ∉ Set.range emb := by
                rintro ⟨p, rfl⟩; exact hw (Finset.mem_image_of_mem emb (Finset.mem_univ p))
              simp [hnw]
          · simp [hu, hv]
        · simp [hu]
      map_star' := fun Z => by
        apply CStarMatrix.ext; intro u v
        change (if hu : u ∈ Set.range emb then
          if hv : v ∈ Set.range emb then (star Z) hu.choose hv.choose else 0 else 0) =
          star (if hv : v ∈ Set.range emb then
            if hu : u ∈ Set.range emb then Z hv.choose hu.choose else 0 else 0)
        by_cases hu : u ∈ Set.range emb <;> by_cases hv : v ∈ Set.range emb <;> simp [hu, hv]; rfl }
  have hembed_inj : Function.Injective embed := by
    intro Z₁ Z₂ h
    apply CStarMatrix.ext; intro p q
    have hpq := congrArg (fun M : CStarMatrix ι ι ℂ => M (emb p) (emb q)) h
    have hp : emb p ∈ Set.range emb := ⟨p, rfl⟩
    have hq : emb q ∈ Set.range emb := ⟨q, rfl⟩
    have hcp : hp.choose = p := hemb hp.choose_spec
    have hcq : hq.choose = q := hemb hq.choose_spec
    change embedFun Z₁ (emb p) (emb q) = embedFun Z₂ (emb p) (emb q) at hpq
    simpa only [embedFun, hp, hq, ↓reduceDIte, hcp, hcq] using hpq
  have heq : embed (cpExtract hn emb Y) = P * Y * P := by
    apply CStarMatrix.ext; intro u v
    change (if hu : u ∈ Set.range emb then
      if hv : v ∈ Set.range emb then Y (emb hu.choose) (emb hv.choose) else 0 else 0) =
      ((P * Y) * P) u v
    have hrhs : ((P * Y) * P) u v =
        if u ∈ Set.range emb ∧ v ∈ Set.range emb then Y u v else 0 := by
      change ∑ w : ι, (∑ z : ι, P u z * Y z w) * P w v = _
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single u]
        · simp only [hP_app]; split_ifs <;> simp_all
        · intro z _ hzu; simp [hP_app, Ne.symm hzu]
        · intro h; exact absurd (Finset.mem_univ u) h
      · intro w _ hwv; simp [hP_app, hwv]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [hrhs]
    by_cases hu : u ∈ Set.range emb <;> by_cases hv : v ∈ Set.range emb
    · simp only [hu, hv, ↓reduceDIte, and_self, ↓reduceIte, hu.choose_spec, hv.choose_spec]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  have hiso := NonUnitalStarAlgHom.norm_map embed hembed_inj (cpExtract hn emb Y)
  rw [← hiso, heq]
  calc ‖P * Y * P‖ ≤ ‖P * Y‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ (‖P‖ * ‖Y‖) * ‖P‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖Y‖) * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)) hP_norm
          (norm_nonneg _) (by positivity)
    _ = ‖Y‖ := by ring

/-- Multiplying constant matrices by a nonnegative `h ∈ C(Gr k n_k, ℝ)` and embedding via
`singleA r k` is completely positive into `AlgebraA r`. -/
noncomputable def cpSingleMulNonneg (r : ℕ+ → ℕ+) (k : ℕ+)
    (h : C(Gr (k : ℕ) (blockDim r k), ℝ)) (hh : ∀ x, 0 ≤ h x) :
    CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ →CP AlgebraA r :=
  let L : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ →ₗ[ℂ] AlgebraA r :=
    { toFun := fun Z => singleA r k
        ⟨fun x => (h x : ℂ) • Z,
          (Complex.continuous_ofReal.comp h.continuous).smul continuous_const⟩
      map_add' := fun Z₁ Z₂ => by
        rw [← singleAHom_apply, ← singleAHom_apply, ← singleAHom_apply, ← map_add]
        congr 1; ext x i j; simp [smul_add]
      map_smul' := fun c Z => by
        rw [← singleAHom_apply, ← singleAHom_apply, RingHom.id_apply, ← map_smul]
        congr 1; ext x i j; simp [smul_comm] }
  { toLinearMap := L
    map_cstarMatrix_nonneg' := fun d M hM => by
      let R := posCfc (fun t => Real.sqrt (max t 0)) M
      have hR : star R * R = M := posCfc_sqrt_mul_self hM
      let S : CStarMatrix (Fin d) (Fin d) (AlgebraA r) :=
        CStarMatrix.ofMatrix fun c a => singleA r k
          ⟨fun x => (Real.sqrt (h x) : ℂ) • R c a,
            (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h.continuous)).smul
              continuous_const⟩
      have heq : M.map ⇑L = star S * S := by
        apply CStarMatrix.ext; intro a b
        rw [CStarMatrix.map_apply]
        change singleA r k ⟨fun x => (h x : ℂ) • M a b, _⟩ = ∑ c : Fin d, star (S c a) * S c b
        have hrhs : ∑ c : Fin d, star (S c a) * S c b =
            singleA r k (∑ c : Fin d,
              star (⟨fun x => (Real.sqrt (h x) : ℂ) • R c a,
                (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h.continuous)).smul
                  continuous_const⟩ : B r k) *
              ⟨fun x => (Real.sqrt (h x) : ℂ) • R c b,
                (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h.continuous)).smul
                  continuous_const⟩) := by
          rw [← singleAHom_apply, map_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [map_mul, map_star]; rfl
        rw [hrhs]
        congr 1
        ext x i j
        have hsum_eval : (∑ c : Fin d,
            star (⟨fun x => (Real.sqrt (h x) : ℂ) • R c a,
              (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h.continuous)).smul
                continuous_const⟩ : B r k) *
            ⟨fun x => (Real.sqrt (h x) : ℂ) • R c b,
              (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h.continuous)).smul
                continuous_const⟩) x =
            ∑ c : Fin d, (h x : ℂ) • (star (R c a) * R c b) := by
          induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
          | empty => simp
          | insert c s hc ih =>
            rw [Finset.sum_insert hc, Finset.sum_insert hc, ContinuousMap.add_apply, ih]
            congr 1
            change star ((Real.sqrt (h x) : ℂ) • R c a) * ((Real.sqrt (h x) : ℂ) • R c b) = _
            rw [star_smul, smul_mul_smul_comm]
            congr 1
            simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hh x)]
        rw [hsum_eval, ← hR]
        change ((h x : ℂ) • (∑ c : Fin d, star (R c a) * R c b)) i j =
          (∑ c : Fin d, (h x : ℂ) • (star (R c a) * R c b)) i j
        rw [Finset.smul_sum]
      rw [heq]
      exact star_mul_self_nonneg S }

/-- Property 2 of Theorem 1.1(i): `AlgebraA r` is nuclear (Choi--Effros CPAP). -/
theorem isNuclear_algebraA (r : ℕ+ → ℕ+) : IsNuclear (AlgebraA r) := by
  classical
  intro F ε hε
  -- Step 1: pick uniform truncation level M so every a ∈ F has tail norm < ε / 3
  have hM_each : ∀ a : AlgebraA r, ∃ M : ℕ, ‖truncI r M a.snd - a.snd‖ < ε / 3 := fun a => by
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (tendsto_truncI r a.snd)) (ε / 3) (by positivity)
    exact ⟨M, by simpa [dist_eq_norm] using hM M le_rfl⟩
  choose Ma hMa using fun a : F => hM_each a.1
  let M : ℕ := F.attach.sup Ma
  have htail : ∀ a ∈ F, ‖truncI r M a.snd - a.snd‖ < ε / 3 := by
    intro a ha
    have hle : Ma ⟨a, ha⟩ ≤ M := Finset.le_sup (f := Ma) (Finset.mem_attach F ⟨a, ha⟩)
    have hnorm_le : ‖truncI r M a.snd - a.snd‖ ≤ ‖truncI r (Ma ⟨a, ha⟩) a.snd - a.snd‖ := by
      rw [norm_sub_rev, norm_sub_rev (truncI r (Ma ⟨a, ha⟩) a.snd)]
      refine norm_sub_truncI_le r M a.snd (norm_nonneg _) fun j hj => ?_
      have hj' : Ma ⟨a, ha⟩ < (j : ℕ) := lt_of_le_of_lt hle hj
      have hcoord : idealCoord (a.snd - truncI r (Ma ⟨a, ha⟩) a.snd) j = idealCoord a.snd j := by
        rw [idealCoord_sub, idealCoord_truncI,
          ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hj')), sub_zero]
      rw [← hcoord]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (a.snd.1 - (truncI r (Ma ⟨a, ha⟩) a.snd).1) j
    exact lt_of_le_of_lt hnorm_le (hMa ⟨a, ha⟩)
  -- Step 2: for each i : Fin M, build finite open cover and partition of unity
  have hcover_each : ∀ i : Fin M,
      ∃ (m : ℕ) (pts : Fin m → Gr (succPNat i.1 : ℕ) (blockDim r (succPNat i.1)))
        (h : Fin m → C(Gr (succPNat i.1 : ℕ) (blockDim r (succPNat i.1)), ℝ)),
        (∀ j W, 0 ≤ h j W) ∧
        (∀ W, ∑ j : Fin m, h j W = 1) ∧
        (∀ j W, h j W ≠ 0 → ∀ a ∈ F,
          ‖idealCoord a.snd (succPNat i.1) W - idealCoord a.snd (succPNat i.1) (pts j)‖ < ε / 3) := by
    intro i
    let X := Gr (succPNat i.1 : ℕ) (blockDim r (succPNat i.1))
    have hball_pt : ∀ V : X, ∃ δ : ℝ, 0 < δ ∧
        ∀ W ∈ Metric.ball V δ, ∀ a ∈ F,
          ‖idealCoord a.snd (succPNat i.1) W - idealCoord a.snd (succPNat i.1) V‖ < ε / 3 := by
      intro V
      have heach : ∀ a : F, ∃ δ : ℝ, 0 < δ ∧
          ∀ W ∈ Metric.ball V δ,
            ‖idealCoord a.1.snd (succPNat i.1) W - idealCoord a.1.snd (succPNat i.1) V‖ < ε / 3 := by
        intro a
        have hcont : Continuous (idealCoord a.1.snd (succPNat i.1)) :=
          (idealCoord a.1.snd (succPNat i.1)).continuous
        obtain ⟨δ, hδ, hδ_prop⟩ :=
          Metric.continuous_iff.mp hcont V (ε / 3) (by positivity)
        refine ⟨δ, hδ, fun W hW => ?_⟩
        rw [Metric.mem_ball] at hW
        have hlt := hδ_prop W hW
        rwa [dist_eq_norm] at hlt
      choose δa hδa_pos hδa_prop using heach
      by_cases hF : F.Nonempty
      · let s : Finset ℝ := F.attach.image δa
        have hs : s.Nonempty := by
          obtain ⟨a, ha⟩ := hF
          exact ⟨δa ⟨a, ha⟩, Finset.mem_image_of_mem δa (Finset.mem_attach F ⟨a, ha⟩)⟩
        let δ := s.min' hs
        have hδ_pos : 0 < δ := by
          obtain ⟨a, _, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
          dsimp only [δ]; rw [← hmin]; exact hδa_pos a
        refine ⟨δ, hδ_pos, fun W hW a ha => hδa_prop ⟨a, ha⟩ W ?_⟩
        rw [Metric.mem_ball] at hW ⊢
        exact lt_of_lt_of_le hW
          (Finset.min'_le s _ (Finset.mem_image_of_mem δa (Finset.mem_attach F ⟨a, ha⟩)))
      · refine ⟨1, zero_lt_one, fun _ _ a ha => absurd ⟨a, ha⟩ hF⟩
    choose δ hδ_pos hδ_prop using hball_pt
    obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover
      (fun V : X => Metric.ball V (δ V)) (fun V => Metric.isOpen_ball)
      (fun W _ => Set.mem_iUnion.mpr ⟨W, Metric.mem_ball_self (hδ_pos W)⟩)
    let m := t.card
    let et : Fin m ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    let pts : Fin m → X := fun j => (et j).1
    let g : Fin m → C(X, ℝ) := fun j =>
      ⟨fun W => max (δ (pts j) - dist W (pts j)) 0,
        ((continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const)⟩
    have hg_nonneg : ∀ j W, 0 ≤ g j W := fun _ _ => le_max_right _ _
    let S : C(X, ℝ) := ∑ j : Fin m, g j
    have hS_val : ∀ W : X, S W = ∑ j : Fin m, g j W := fun W => by
      dsimp only [S]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousMap.add_apply, ih]
    have hS_pos : ∀ W : X, 0 < S W := by
      intro W
      have hW_mem : W ∈ ⋃ V ∈ t, Metric.ball V (δ V) := ht_cover (Set.mem_univ W)
      simp only [Set.mem_iUnion] at hW_mem
      obtain ⟨V, hVt, hWV⟩ := hW_mem
      let j₀ : Fin m := et.symm ⟨V, hVt⟩
      have hpts : pts j₀ = V := by simp [pts, j₀]
      have hpos : 0 < g j₀ W := by
        change 0 < max (δ (pts j₀) - dist W (pts j₀)) 0
        rw [hpts, lt_max_iff]; left
        rw [Metric.mem_ball] at hWV; linarith
      rw [hS_val W]
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => hg_nonneg j W) (Finset.mem_univ j₀))
    let h : Fin m → C(X, ℝ) := fun j =>
      ⟨fun W => g j W / S W, (g j).continuous.div S.continuous (fun W => ne_of_gt (hS_pos W))⟩
    refine ⟨m, pts, h, ?_, ?_, ?_⟩
    · intro j W; exact div_nonneg (hg_nonneg j W) (le_of_lt (hS_pos W))
    · intro W
      change ∑ j : Fin m, g j W / S W = 1
      rw [← Finset.sum_div, ← hS_val W, div_self (ne_of_gt (hS_pos W))]
    · intro j W hne a ha
      have hg_pos : 0 < g j W := by
        by_contra hle; push Not at hle
        have h0 : g j W = 0 := le_antisymm hle (hg_nonneg j W)
        exact hne (by change g j W / S W = 0; rw [h0, zero_div])
      have hball : W ∈ Metric.ball (pts j) (δ (pts j)) := by
        rw [Metric.mem_ball]
        change 0 < max (δ (pts j) - dist W (pts j)) 0 at hg_pos
        rw [lt_max_iff] at hg_pos
        rcases hg_pos with h1 | h2
        · linarith
        · exact absurd h2 (lt_irrefl 0)
      exact hδ_prop (pts j) W hball a ha
  choose m pts h hh_nonneg hh_sum hh_osc using hcover_each
  -- Step 3: build index type ι and block-diagonal *-hom φ₀ : AlgebraA r →⋆ₐ[ℂ] M_ι(ℂ)
  let ι := Unit ⊕ (Σ i : Fin M, Fin (m i) × Fin (blockDim r (succPNat i.1)))
  let φEntry : AlgebraA r → ι → ι → ℂ := fun a u v =>
    match u, v with
    | Sum.inl (), Sum.inl () => charInfty r a
    | Sum.inr ⟨i₁, j₁, p₁⟩, Sum.inr ⟨i₂, j₂, p₂⟩ =>
        if hi : i₁ = i₂ then
          if j₁ = hi ▸ j₂ then evalHom r (succPNat i₁.1) (pts i₁ j₁) a p₁ (hi ▸ p₂) else 0
        else 0
    | _, _ => 0
  let φ₀ : AlgebraA r →⋆ₐ[ℂ] CStarMatrix ι ι ℂ :=
    { toFun := fun a => CStarMatrix.ofMatrix (φEntry a)
      map_one' := by
        apply CStarMatrix.ext; intro u v
        change φEntry 1 u v = (1 : CStarMatrix ι ι ℂ) u v
        rcases u with ⟨⟩ | ⟨i₁, j₁, p₁⟩ <;> rcases v with ⟨⟩ | ⟨i₂, j₂, p₂⟩
        · simp [φEntry, CStarMatrix.one_apply]
        · simp [φEntry, CStarMatrix.one_apply]
        · simp [φEntry, CStarMatrix.one_apply]
        · simp only [φEntry, CStarMatrix.one_apply]
          by_cases hi : i₁ = i₂
          · subst hi
            by_cases hj : j₁ = j₂
            · subst hj
              simp only [↓reduceDIte, ↓reduceIte, map_one, CStarMatrix.one_apply,
                Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and]
            · simp [hj]
          · simp [hi]
      map_zero' := by
        apply CStarMatrix.ext; intro u v
        change φEntry 0 u v = 0
        rcases u with ⟨⟩ | ⟨i₁, j₁, p₁⟩ <;> rcases v with ⟨⟩ | ⟨i₂, j₂, p₂⟩
        · simp [φEntry]
        · rfl
        · rfl
        · dsimp [φEntry]
          split_ifs with h1 h2
          · subst h1; simp [zero_mul]; rfl
          · rfl
          · rfl
      map_add' := fun a b => by
        apply CStarMatrix.ext; intro u v
        change φEntry (a + b) u v = φEntry a u v + φEntry b u v
        rcases u with ⟨⟩ | ⟨i₁, j₁, p₁⟩ <;> rcases v with ⟨⟩ | ⟨i₂, j₂, p₂⟩
        · simp [φEntry, map_add]
        · simp [φEntry]
        · simp [φEntry]
        · dsimp [φEntry]
          split_ifs with h1 h2
          · subst h1
            exact congrArg (fun M : CStarMatrix _ _ ℂ => M p₁ p₂)
              (map_add (evalHom r (succPNat i₁.1) (pts i₁ j₁)) a b)
          · exact (add_zero 0).symm
          · exact (add_zero 0).symm
      map_mul' := fun a b => by
        apply CStarMatrix.ext; intro u v
        change φEntry (a * b) u v = ∑ w : ι, φEntry a u w * φEntry b w v
        rw [Fintype.sum_sum_type, Fintype.sum_unique]
        rcases u with ⟨⟩ | ⟨i₁, j₁, p₁⟩ <;> rcases v with ⟨⟩ | ⟨i₂, j₂, p₂⟩
        · simp [φEntry, map_mul]
        · simp [φEntry]
        · simp [φEntry]
        · simp only [φEntry, zero_mul, zero_add]
          rw [Fintype.sum_sigma, Finset.sum_eq_single i₁]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single j₁]
            · by_cases hi : i₁ = i₂
              · subst hi
                by_cases hj : j₁ = j₂
                · subst hj
                  simp only [↓reduceDIte, ↓reduceIte, map_mul]; rfl
                · simp [hj]
              · simp [hi]
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ j₁) h
          · intro i _ hi; simp [Ne.symm hi]
          · intro h; exact absurd (Finset.mem_univ i₁) h
      commutes' := fun c => by
        apply CStarMatrix.ext; intro u v
        change φEntry (algebraMap ℂ (AlgebraA r) c) u v =
          (algebraMap ℂ (CStarMatrix ι ι ℂ) c) u v
        have hrhs : (algebraMap ℂ (CStarMatrix ι ι ℂ) c) u v = if u = v then c else 0 := by
          rw [Algebra.algebraMap_eq_smul_one, CStarMatrix.smul_apply, CStarMatrix.one_apply]
          split_ifs <;> simp
        rw [hrhs]
        rcases u with ⟨⟩ | ⟨i₁, j₁, p₁⟩ <;> rcases v with ⟨⟩ | ⟨i₂, j₂, p₂⟩
        · simp only [φEntry, AlgHomClass.commutes, ↓reduceIte]; rfl
        · simp [φEntry]
        · simp [φEntry]
        · simp only [φEntry]
          by_cases hi : i₁ = i₂
          · subst hi
            by_cases hj : j₁ = j₂
            · subst hj
              simp only [↓reduceDIte, ↓reduceIte, Algebra.algebraMap_eq_smul_one]
              by_cases hp : p₁ = p₂
              · subst hp
                have h0 : (0 : B r (succPNat i₁.1)) (pts i₁ j₁) p₁ p₁ = 0 := rfl
                simp only [evalHom_apply, Unitization.fst_smul, Unitization.fst_one,
                  Unitization.snd_smul, Unitization.snd_one, smul_zero, idealCoord_zero,
                  CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply_eq,
                  h0, add_zero, smul_eq_mul, mul_one, ↓reduceIte]
              · have h0 : (0 : B r (succPNat i₁.1)) (pts i₁ j₁) p₁ p₂ = 0 := rfl
                simp only [evalHom_apply, Unitization.fst_smul, Unitization.fst_one,
                  Unitization.snd_smul, Unitization.snd_one, smul_zero, idealCoord_zero,
                  CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply_ne hp,
                  h0, add_zero, smul_zero]
                symm; rw [ite_eq_right_iff]; intro h; cases h; exact absurd rfl hp
            · simp only [↓reduceDIte, hj, ↓reduceIte]
              symm; rw [ite_eq_right_iff]; intro h; cases h; exact absurd rfl hj
          · simp only [hi, ↓reduceDIte]
            symm; rw [ite_eq_right_iff]; intro h; cases h; exact absurd rfl hi
      map_star' := fun a => by
        apply CStarMatrix.ext; intro u v
        change φEntry (star a) u v = star (φEntry a v u)
        rcases u with ⟨⟩ | ⟨i₁, j₁, p₁⟩ <;> rcases v with ⟨⟩ | ⟨i₂, j₂, p₂⟩
        · simp [φEntry, map_star]
        · simp [φEntry]
        · simp [φEntry]
        · simp only [φEntry]
          by_cases hi : i₁ = i₂
          · subst hi
            by_cases hj : j₁ = j₂
            · subst hj; simp only [↓reduceDIte, ↓reduceIte, map_star]; rfl
            · simp [hj, Ne.symm hj]
          · simp [hi, Ne.symm hi] }
  -- Step 4: build CP map ψ₀ : M_ι(ℂ) →CP AlgebraA r
  let E_M : AlgebraA r := ∑ i : Fin M, unitSummand r (succPNat i.1)
  have hE_proj : IsStarProjection E_M := by
    refine ⟨?_, ?_⟩
    · change E_M * E_M = E_M
      dsimp only [E_M]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact unitSummand_mul_self r (succPNat i.1)
      · intro j _ hji
        exact unitSummand_mul_ne r (fun heq => hji (Fin.ext (by
          have := congrArg (fun p : ℕ+ => (p : ℕ)) heq; dsimp [succPNat] at this; omega)))
      · intro h; exact absurd (Finset.mem_univ i) h
    · change star E_M = E_M
      dsimp only [E_M]
      rw [star_sum]
      refine Finset.sum_congr rfl fun i _ => unitSummand_star r (succPNat i.1)
  let pInfty : AlgebraA r := 1 - E_M
  have hpInfty_proj : IsStarProjection pInfty := by
    refine ⟨?_, ?_⟩
    · change (1 - E_M) * (1 - E_M) = 1 - E_M
      rw [sub_mul, one_mul, mul_sub, mul_one, hE_proj.isIdempotentElem.eq]; abel
    · change star (1 - E_M) = 1 - E_M
      rw [star_sub, star_one, hE_proj.isSelfAdjoint.star_eq]
  let pInftyHom : ℂ →⋆ₙₐ[ℂ] AlgebraA r :=
    { toFun := fun c => c • pInfty
      map_zero' := zero_smul _ _
      map_add' := fun c₁ c₂ => add_smul _ _ _
      map_smul' := fun c₁ c₂ => mul_smul _ _ _
      map_mul' := fun c₁ c₂ => by rw [smul_mul_smul_comm, hpInfty_proj.isIdempotentElem.eq]
      map_star' := fun c => by rw [star_smul, hpInfty_proj.isSelfAdjoint.star_eq] }
  let embInfty : Fin 1 → ι := fun _ => Sum.inl ()
  have hembInfty_inj : Function.Injective embInfty := fun a b _ => Subsingleton.elim a b
  let extractInfty : CStarMatrix ι ι ℂ →CP ℂ :=
    cpComp (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
      (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm.toStarAlgHom)
      (cpExtract zero_lt_one embInfty)
  let ψInfty : CStarMatrix ι ι ℂ →CP AlgebraA r :=
    cpComp (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap pInftyHom) extractInfty
  let embBlock : (i : Fin M) → Fin (m i) → Fin (blockDim r (succPNat i.1)) → ι :=
    fun i j p => Sum.inr ⟨i, j, p⟩
  have hembBlock_inj : ∀ i j, Function.Injective (embBlock i j) := by
    intro i j p q hpq
    injection hpq with h1
    have h2 : (⟨i, j, p⟩ : Σ i : Fin M, Fin (m i) × Fin (blockDim r (succPNat i.1))).2 =
        (⟨i, j, q⟩ : Σ i : Fin M, Fin (m i) × Fin (blockDim r (succPNat i.1))).2 := by
      cases h1; rfl
    exact congrArg Prod.snd h2
  let ψBlockB : (i : Fin M) → CStarMatrix ι ι ℂ → B r (succPNat i.1) := fun i Y =>
    ∑ j : Fin (m i),
      (⟨fun W => (h i j W : ℂ) • cpExtract (blockDim_pos r (succPNat i.1)) (embBlock i j) Y,
        (Complex.continuous_ofReal.comp (h i j).continuous).smul continuous_const⟩ : B r (succPNat i.1))
  let ψBlockCP : (i : Fin M) → CStarMatrix ι ι ℂ →CP AlgebraA r := fun i =>
    cpSum Finset.univ fun j : Fin (m i) =>
      cpComp (cpSingleMulNonneg r (succPNat i.1) (h i j) (hh_nonneg i j))
        (cpExtract (blockDim_pos r (succPNat i.1)) (embBlock i j))
  let ψ₀ : CStarMatrix ι ι ℂ →CP AlgebraA r :=
    cpAdd ψInfty (cpSum Finset.univ ψBlockCP)
  -- Step 5: verify membership of ψ₀ Y in ahSubalg r M and its components
  have hψ₀_eq : ∀ Y : CStarMatrix ι ι ℂ,
      ψ₀ Y = (Y (Sum.inl ()) (Sum.inl ())) • pInfty +
        ∑ i : Fin M, singleA r (succPNat i.1) (ψBlockB i Y) := by
    intro Y
    change (Y (Sum.inl ()) (Sum.inl ())) • pInfty +
      (∑ i : Fin M, (ψBlockCP i).toLinearMap) Y = _
    rw [LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ j : Fin (m i), (cpComp (cpSingleMulNonneg r (succPNat i.1) (h i j) (hh_nonneg i j))
      (cpExtract (blockDim_pos r (succPNat i.1)) (embBlock i j))).toLinearMap) Y =
      singleA r (succPNat i.1) (ψBlockB i Y)
    rw [LinearMap.sum_apply, ← singleAHom_apply, map_sum]
    rfl
  have hψ₀_mem : ∀ Y : CStarMatrix ι ι ℂ, ψ₀ Y ∈ ahSubalg r M := by
    intro Y k hk
    rw [hψ₀_eq Y]
    have hE_coord : idealCoord E_M.snd k = 0 := by
      have hsnd : E_M.snd = ∑ i : Fin M, singleI r (succPNat i.1) 1 := by
        dsimp only [E_M, unitSummand, singleA]
        rw [unitization_inr_sum, Unitization.snd_inr]
      rw [hsnd, idealCoord_sum]
      apply Finset.sum_eq_zero; intro i _
      apply idealCoord_singleI_ne; intro heq
      have := congrArg (fun p : ℕ+ => (p : ℕ)) heq; dsimp [succPNat] at this; omega
    have hsum_coord : idealCoord (∑ i : Fin M, singleA r (succPNat i.1) (ψBlockB i Y)).snd k = 0 := by
      have hsnd : (∑ i : Fin M, singleA r (succPNat i.1) (ψBlockB i Y)).snd =
          ∑ i : Fin M, singleI r (succPNat i.1) (ψBlockB i Y) := by
        simp only [singleA]
        rw [unitization_inr_sum, Unitization.snd_inr]
      rw [hsnd, idealCoord_sum]
      apply Finset.sum_eq_zero; intro i _
      apply idealCoord_singleI_ne; intro heq
      have := congrArg (fun p : ℕ+ => (p : ℕ)) heq; dsimp [succPNat] at this; omega
    simp only [pInfty, Unitization.snd_add, Unitization.snd_smul, idealCoord_add, idealCoord_smul,
      hsum_coord, add_zero]
    have hp : idealCoord (1 - E_M : AlgebraA r).snd k = 0 := by
      have h1 : (1 - E_M : AlgebraA r).snd = -E_M.snd := by
        change (1 : AlgebraA r).snd - E_M.snd = -E_M.snd; rw [Unitization.snd_one, zero_sub]
      rw [h1]; change -(idealCoord E_M.snd k) = 0; rw [hE_coord, neg_zero]
    rw [hp, smul_zero]
  have hψ₀_fst : ∀ Y : CStarMatrix ι ι ℂ, (ψ₀ Y).fst = Y (Sum.inl ()) (Sum.inl ()) := by
    intro Y
    rw [hψ₀_eq Y]
    have hEfst : E_M.fst = 0 := by
      dsimp only [E_M, unitSummand, singleA]
      rw [unitization_inr_sum, Unitization.fst_inr]
    have hsfst : (∑ i : Fin M, singleA r (succPNat i.1) (ψBlockB i Y)).fst = 0 := by
      simp only [singleA]
      rw [unitization_inr_sum, Unitization.fst_inr]
    rw [Unitization.fst_add, hsfst, add_zero, Unitization.fst_smul]
    have hpfst : pInfty.fst = 1 := by
      change (1 : AlgebraA r).fst - E_M.fst = 1; rw [Unitization.fst_one, hEfst, sub_zero]
    rw [hpfst, smul_eq_mul, mul_one]
  have hψ₀_comp : ∀ (Y : CStarMatrix ι ι ℂ) (i : Fin M),
      (ψ₀ Y).fst • (1 : B r (succPNat i.1)) + idealCoord (ψ₀ Y).snd (succPNat i.1) = ψBlockB i Y := by
    intro Y i
    rw [hψ₀_fst Y, hψ₀_eq Y]
    have hE_coord : idealCoord E_M.snd (succPNat i.1) = 1 := by
      have hsnd : E_M.snd = ∑ l : Fin M, singleI r (succPNat l.1) 1 := by
        dsimp only [E_M, unitSummand, singleA]
        rw [unitization_inr_sum, Unitization.snd_inr]
      rw [hsnd, idealCoord_sum, Finset.sum_eq_single i]
      · exact idealCoord_singleI_self r (succPNat i.1) 1
      · intro l _ hli
        apply idealCoord_singleI_ne; intro heq
        apply hli; apply Fin.ext
        have := congrArg (fun p : ℕ+ => (p : ℕ)) heq; dsimp [succPNat] at this; omega
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsum_coord : idealCoord (∑ l : Fin M, singleA r (succPNat l.1) (ψBlockB l Y)).snd
        (succPNat i.1) = ψBlockB i Y := by
      have hsnd : (∑ l : Fin M, singleA r (succPNat l.1) (ψBlockB l Y)).snd =
          ∑ l : Fin M, singleI r (succPNat l.1) (ψBlockB l Y) := by
        simp only [singleA]
        rw [unitization_inr_sum, Unitization.snd_inr]
      rw [hsnd, idealCoord_sum, Finset.sum_eq_single i]
      · exact idealCoord_singleI_self r (succPNat i.1) (ψBlockB i Y)
      · intro l _ hli
        apply idealCoord_singleI_ne; intro heq
        apply hli; apply Fin.ext
        have := congrArg (fun p : ℕ+ => (p : ℕ)) heq; dsimp [succPNat] at this; omega
      · intro h; exact absurd (Finset.mem_univ i) h
    have hp_coord : idealCoord pInfty.snd (succPNat i.1) = -1 := by
      have h1 : pInfty.snd = -E_M.snd := by
        change (1 : AlgebraA r).snd - E_M.snd = -E_M.snd; rw [Unitization.snd_one, zero_sub]
      rw [h1]; change -(idealCoord E_M.snd (succPNat i.1)) = -1; rw [hE_coord]
    rw [Unitization.snd_add, Unitization.snd_smul, idealCoord_add, idealCoord_smul,
      hp_coord, hsum_coord, smul_neg, add_neg_cancel_left]
  -- Step 6: contractivity of ψ₀ via norm_ahSubalg_le
  have hψBlockB_val : ∀ (i : Fin M) (Y : CStarMatrix ι ι ℂ) W,
      (ψBlockB i Y) W = ∑ j : Fin (m i),
        (h i j W : ℂ) • cpExtract (blockDim_pos r (succPNat i.1)) (embBlock i j) Y := by
    intro i Y W
    dsimp only [ψBlockB]
    induction (Finset.univ : Finset (Fin (m i))) using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousMap.add_apply, ih]; rfl
  have hψ₀_norm : ∀ Y : CStarMatrix ι ι ℂ, ‖ψ₀ Y‖ ≤ ‖Y‖ := by
    intro Y
    refine norm_ahSubalg_le r M ⟨ψ₀ Y, hψ₀_mem Y⟩ (norm_nonneg Y) ?_ ?_
    · rw [hψ₀_fst Y]
      have h1 := norm_cpExtract_le zero_lt_one hembInfty_inj Y
      have h2 : ‖cpExtract zero_lt_one embInfty Y‖ = ‖Y (Sum.inl ()) (Sum.inl ())‖ := by
        have h3 := NonUnitalStarAlgHom.norm_map (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).toStarAlgHom
          (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).injective (Y (Sum.inl ()) (Sum.inl ()))
        rw [← h3]; congr 1
      linarith
    · intro i
      rw [hψ₀_comp Y i, ContinuousMap.norm_le _ (norm_nonneg Y)]
      intro W
      rw [hψBlockB_val i Y W]
      calc ‖∑ j : Fin (m i), ((h i j W : ℂ) •
              cpExtract (blockDim_pos r (succPNat i.1)) (embBlock i j) Y)‖
          ≤ ∑ j : Fin (m i), ‖(h i j W : ℂ) •
              cpExtract (blockDim_pos r (succPNat i.1)) (embBlock i j) Y‖ := norm_sum_le _ _
        _ = ∑ j : Fin (m i), h i j W *
              ‖cpExtract (blockDim_pos r (succPNat i.1)) (embBlock i j) Y‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hh_nonneg i j W)]
        _ ≤ ∑ j : Fin (m i), h i j W * ‖Y‖ := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left
                (norm_cpExtract_le (blockDim_pos r (succPNat i.1)) (hembBlock_inj i j) Y)
                (hh_nonneg i j W)
        _ = (∑ j : Fin (m i), h i j W) * ‖Y‖ := (Finset.sum_mul _ _ _).symm
        _ = ‖Y‖ := by rw [hh_sum i W, one_mul]
  -- Step 7: approximation ‖ψ₀ (φ₀ a) - a‖ < ε for all a ∈ F
  have happrox : ∀ a ∈ F, ‖ψ₀ (φ₀ a) - a‖ < ε := by
    intro a ha
    let aM : AlgebraA r := Unitization.inl a.fst + Unitization.inr (truncI r M a.snd)
    have haM_mem : aM ∈ ahSubalg r M := by
      intro k hk
      have hsnd : aM.snd = truncI r M a.snd := by simp [aM]
      rw [hsnd, idealCoord_truncI, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hk))]
    have hdiff_tail : ‖aM - a‖ < ε / 3 := by
      have hd : aM - a = Unitization.inr (truncI r M a.snd - a.snd) := by
        apply Unitization.ext
        · change (a.fst + 0) - a.fst = 0; simp
        · change (0 + truncI r M a.snd) - a.snd = truncI r M a.snd - a.snd; rw [zero_add]
      rw [hd, Unitization.norm_inr]
      exact htail a ha
    have hdiff_head : ‖ψ₀ (φ₀ a) - aM‖ ≤ ε / 3 := by
      have hmem : ψ₀ (φ₀ a) - aM ∈ ahSubalg r M := sub_mem (hψ₀_mem (φ₀ a)) haM_mem
      refine norm_ahSubalg_le r M ⟨ψ₀ (φ₀ a) - aM, hmem⟩ (by positivity) ?_ ?_
      · have hfst0 : (ψ₀ (φ₀ a) - aM).fst = 0 := by
          change (ψ₀ (φ₀ a)).fst - aM.fst = 0
          rw [hψ₀_fst (φ₀ a)]
          have h1 : (φ₀ a) (Sum.inl ()) (Sum.inl ()) = a.fst := rfl
          have h2 : aM.fst = a.fst := by simp [aM]
          rw [h1, h2, sub_self]
        rw [hfst0, norm_zero]; positivity
      · intro i
        have hcomp_eq :
            (ψ₀ (φ₀ a) - aM).fst • (1 : B r (succPNat i.1)) +
              idealCoord (ψ₀ (φ₀ a) - aM).snd (succPNat i.1) =
            ψBlockB i (φ₀ a) - (a.fst • 1 + idealCoord a.snd (succPNat i.1)) := by
          have h1 := hψ₀_comp (φ₀ a) i
          have h2 : aM.fst • (1 : B r (succPNat i.1)) + idealCoord aM.snd (succPNat i.1) =
              a.fst • 1 + idealCoord a.snd (succPNat i.1) := by
            have hfst : aM.fst = a.fst := by simp [aM]
            have hsnd : aM.snd = truncI r M a.snd := by simp [aM]
            rw [hfst, hsnd, idealCoord_truncI,
              ite_eq_left_iff.mpr (fun h => absurd (by change i.1 + 1 ≤ M; omega) h)]
          have hsf : (ψ₀ (φ₀ a) - aM).fst = (ψ₀ (φ₀ a)).fst - aM.fst := rfl
          have hss : (ψ₀ (φ₀ a) - aM).snd = (ψ₀ (φ₀ a)).snd - aM.snd := rfl
          rw [← h1, ← h2, hsf, hss, sub_smul, idealCoord_sub]
          abel
        rw [hcomp_eq, ContinuousMap.norm_le _ (by positivity)]
        intro W
        have hsub_val : (ψBlockB i (φ₀ a) - (a.fst • 1 + idealCoord a.snd (succPNat i.1))) W =
            ∑ j : Fin (m i), ((h i j W : ℂ) •
              (idealCoord a.snd (succPNat i.1) (pts i j) - idealCoord a.snd (succPNat i.1) W)) := by
          rw [ContinuousMap.sub_apply, hψBlockB_val i (φ₀ a) W]
          have h1 : (a.fst • (1 : B r (succPNat i.1)) + idealCoord a.snd (succPNat i.1)) W =
              ∑ j : Fin (m i), (h i j W : ℂ) •
                (a.fst • 1 + idealCoord a.snd (succPNat i.1) W) := by
            rw [← Finset.sum_smul]
            have hsumC : (∑ j : Fin (m i), (h i j W : ℂ)) = 1 := by
              rw [← Complex.ofReal_sum, hh_sum i W, Complex.ofReal_one]
            rw [hsumC, one_smul]; rfl
          rw [h1, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hextr : cpExtract (blockDim_pos r (succPNat i.1)) (embBlock i j) (φ₀ a) =
              evalHom r (succPNat i.1) (pts i j) a := by
            apply CStarMatrix.ext; intro p q
            change φEntry a (Sum.inr ⟨i, j, p⟩) (Sum.inr ⟨i, j, q⟩) = _
            simp [φEntry]
          rw [hextr, ← smul_sub, evalHom_apply]
          congr 1; abel
        rw [hsub_val]
        calc ‖∑ j : Fin (m i), ((h i j W : ℂ) •
                (idealCoord a.snd (succPNat i.1) (pts i j) - idealCoord a.snd (succPNat i.1) W))‖
            ≤ ∑ j : Fin (m i), ‖(h i j W : ℂ) •
                (idealCoord a.snd (succPNat i.1) (pts i j) - idealCoord a.snd (succPNat i.1) W)‖ :=
              norm_sum_le _ _
          _ = ∑ j : Fin (m i), h i j W *
                ‖idealCoord a.snd (succPNat i.1) (pts i j) - idealCoord a.snd (succPNat i.1) W‖ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hh_nonneg i j W)]
          _ ≤ ∑ j : Fin (m i), h i j W * (ε / 3) := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hj0 : h i j W = 0
              · rw [hj0, zero_mul, zero_mul]
              · refine mul_le_mul_of_nonneg_left ?_ (hh_nonneg i j W)
                rw [norm_sub_rev]
                exact le_of_lt (hh_osc i j W hj0 a ha)
          _ = (∑ j : Fin (m i), h i j W) * (ε / 3) := (Finset.sum_mul _ _ _).symm
          _ = ε / 3 := by rw [hh_sum i W, one_mul]
    calc ‖ψ₀ (φ₀ a) - a‖ = ‖(ψ₀ (φ₀ a) - aM) + (aM - a)‖ := by abel_nf
      _ ≤ ‖ψ₀ (φ₀ a) - aM‖ + ‖aM - a‖ := norm_add_le _ _
      _ < ε / 3 + ε / 3 := add_lt_add_of_le_of_lt hdiff_head hdiff_tail
      _ < ε := by linarith
  -- Step 8: transport along Fintype.equivFin ι : ι ≃ Fin N
  let N := Fintype.card ι
  let eι : ι ≃ Fin N := Fintype.equivFin ι
  let eMat : CStarMatrix ι ι ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin N) (Fin N) ℂ := CStarMatrix.reindexₐ ℂ ℂ eι
  let φ : AlgebraA r →CP CStarMatrix (Fin N) (Fin N) ℂ :=
    CompletelyPositiveMapClass.toCompletelyPositiveLinearMap (eMat.toStarAlgHom.comp φ₀)
  let ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP AlgebraA r :=
    cpComp ψ₀ (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap eMat.symm.toStarAlgHom)
  refine ⟨N, φ, ψ, ?_, ?_, ?_⟩
  · intro x
    exact NonUnitalStarAlgHom.norm_apply_le (eMat.toStarAlgHom.comp φ₀) x
  · intro y
    have h1 := hψ₀_norm (eMat.symm y)
    have h2 : ‖eMat.symm.toStarAlgHom y‖ = ‖y‖ :=
      NonUnitalStarAlgHom.norm_map eMat.symm.toStarAlgHom eMat.symm.injective y
    change ‖ψ₀ (eMat.symm y)‖ ≤ ‖y‖
    rw [← h2]; exact h1
  · intro a ha
    have hcancel : ψ (φ a) = ψ₀ (φ₀ a) := by
      change ψ₀ (eMat.symm (eMat (φ₀ a))) = ψ₀ (φ₀ a)
      rw [StarAlgEquiv.symm_apply_apply]
    rw [hcancel]
    exact happrox a ha

end BlackadarHandelman
