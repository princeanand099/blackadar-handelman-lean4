import BlackadarHandelman.Structure.Basic

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra

namespace BlackadarHandelman

/-! ### 3. Type I / CCR Property of `AlgebraA r` -/

/-- Schur's lemma for self-adjoint operators commuting with an irreducible `*-representation`. -/
lemma schur_selfAdjoint {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : IsIrreducibleRep π)
    {T : H →L[ℂ] H} (hT_sa : IsSelfAdjoint T) (hT_comm : ∀ a : A, T * π a = π a * T) :
    ∃ c : ℂ, T = c • (1 : H →L[ℂ] H) := by
  have : Nontrivial H := hπ.1
  have hne : (spectrum ℂ T).Nonempty := spectrum.nonempty T
  obtain ⟨c, hc⟩ := hne
  have hspec_eq : ∀ z ∈ spectrum ℂ T, z = c := by
    intro z hz
    by_contra hzc
    let δ : ℝ := dist z c / 2
    have hδ : 0 < δ := half_pos (dist_pos.mpr hzc)
    let g₁ : ℂ → ℂ := fun w => ((max (1 - dist w z / δ) 0 : ℝ) : ℂ)
    let g₂ : ℂ → ℂ := fun w => ((max (1 - dist w c / δ) 0 : ℝ) : ℂ)
    have hg₁_cont : Continuous g₁ :=
      Complex.continuous_ofReal.comp
        (((continuous_const.sub ((continuous_id.dist continuous_const).div_const δ)).max
          continuous_const))
    have hg₂_cont : Continuous g₂ :=
      Complex.continuous_ofReal.comp
        (((continuous_const.sub ((continuous_id.dist continuous_const).div_const δ)).max
          continuous_const))
    have hprod0 : ∀ w : ℂ, g₁ w * g₂ w = 0 := by
      intro w
      have htri : 2 * δ ≤ dist w z + dist w c := by
        have h1 : dist z c ≤ dist z w + dist w c := dist_triangle z w c
        rw [dist_comm z w] at h1
        dsimp [δ]; linarith
      by_cases h1 : δ ≤ dist w z
      · have hle : 1 - dist w z / δ ≤ 0 := by
          have : 1 ≤ dist w z / δ := (one_le_div hδ).mpr h1
          linarith
        simp [g₁, max_eq_right hle]
      · have h2 : δ ≤ dist w c := by linarith
        have hle : 1 - dist w c / δ ≤ 0 := by
          have : 1 ≤ dist w c / δ := (one_le_div hδ).mpr h2
          linarith
        simp [g₂, max_eq_right hle]
    have hnormT : IsStarNormal T := hT_sa.isStarNormal
    have hmul0 : cfc g₁ T * cfc g₂ T = 0 := by
      rw [← cfc_mul g₁ g₂ T hg₁_cont.continuousOn hg₂_cont.continuousOn]
      have hcongr : cfc (fun w => g₁ w * g₂ w) T = cfc (fun _ : ℂ => (0 : ℂ)) T :=
        cfc_congr fun w _ => hprod0 w
      rw [hcongr, cfc_const_zero]
    have h1_ne : cfc g₁ T ≠ 0 := by
      intro h0
      have hmem : g₁ z ∈ spectrum ℂ (cfc g₁ T) := by
        rw [cfc_map_spectrum (R := ℂ) (f := g₁) (a := T) hnormT hg₁_cont.continuousOn]
        exact ⟨z, hz, rfl⟩
      have hg1z : g₁ z = 1 := by simp [g₁]
      rw [h0, hg1z, spectrum.zero_eq, Set.mem_singleton_iff] at hmem
      exact one_ne_zero hmem
    have h2_ne : cfc g₂ T ≠ 0 := by
      intro h0
      have hmem : g₂ c ∈ spectrum ℂ (cfc g₂ T) := by
        rw [cfc_map_spectrum (R := ℂ) (f := g₂) (a := T) hnormT hg₂_cont.continuousOn]
        exact ⟨c, hc, rfl⟩
      have hg2c : g₂ c = 1 := by simp [g₂]
      rw [h0, hg2c, spectrum.zero_eq, Set.mem_singleton_iff] at hmem
      exact one_ne_zero hmem
    let K : Submodule ℂ H := LinearMap.ker (cfc g₁ T).toLinearMap
    have hK_closed : IsClosed (K : Set H) := by
      have : (K : Set H) = ⇑(cfc g₁ T) ⁻¹' {0} :=
        Set.ext fun v => by
          change (cfc g₁ T) v = 0 ↔ (cfc g₁ T) v ∈ ({0} : Set H)
          exact Set.mem_singleton_iff.symm
      rw [this]
      exact isClosed_singleton.preimage (cfc g₁ T).continuous
    have hK_inv : ∀ a : A, ∀ v ∈ K, π a v ∈ K := by
      intro a v hv
      have hv0 : cfc g₁ T v = 0 := hv
      change cfc g₁ T (π a v) = 0
      have hcomm : Commute (cfc g₁ T) (π a) := hT_sa.commute_cfc (hT_comm a) g₁
      have hmul : (cfc g₁ T * π a) v = (π a * cfc g₁ T) v := congrArg (fun S => S v) hcomm.eq
      change (cfc g₁ T * π a) v = 0
      rw [hmul]
      change π a (cfc g₁ T v) = 0
      rw [hv0, map_zero]
    rcases hπ.2 K hK_closed hK_inv with hbot | htop
    · have hex : ∃ v : H, cfc g₂ T v ≠ 0 := by
        by_contra h; push Not at h; exact h2_ne (ContinuousLinearMap.ext h)
      obtain ⟨v, hv⟩ := hex
      have hmem : cfc g₂ T v ∈ K := by
        change (cfc g₁ T * cfc g₂ T) v = 0; rw [hmul0]; rfl
      rw [hbot] at hmem
      exact hv hmem
    · apply h1_ne
      apply ContinuousLinearMap.ext; intro v
      have hmem : v ∈ K := by rw [htop]; trivial
      exact hmem
  refine ⟨c, ?_⟩
  have hnormT : IsStarNormal T := hT_sa.isStarNormal
  calc T = cfc (id : ℂ → ℂ) T := (cfc_id' ℂ T).symm
    _ = cfc (fun _ : ℂ => c) T := cfc_congr fun z hz => hspec_eq z hz
    _ = c • (1 : H →L[ℂ] H) := by rw [cfc_const (R := ℂ) c T, Algebra.algebraMap_eq_smul_one]

/-- Every character `χ : C(X, ℂ) →⋆ₐ[ℂ] ℂ` on a compact space `X` is point evaluation. -/
lemma character_eq_eval_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (χ : C(X, ℂ) →⋆ₐ[ℂ] ℂ) : ∃ x₀ : X, ∀ f : C(X, ℂ), χ f = f x₀ := by
  classical
  by_contra h
  push Not at h
  have hker : ∀ x : X, ∃ f : C(X, ℂ), χ f = 0 ∧ f x ≠ 0 := by
    intro x
    obtain ⟨f, hf⟩ := h x
    refine ⟨f - ContinuousMap.const X (χ f), ?_, ?_⟩
    · rw [map_sub]
      have hc : ContinuousMap.const X (χ f) = algebraMap ℂ C(X, ℂ) (χ f) := by ext y; simp
      rw [hc, AlgHomClass.commutes]; exact sub_self (χ f)
    · intro h0
      apply hf
      change f x - χ f = 0 at h0
      exact (sub_eq_zero.mp h0).symm
  choose fx hfx_ker hfx_ne using hker
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => { y : X | fx x y ≠ 0 })
    (fun x => isOpen_ne_fun (fx x).continuous continuous_const)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hfx_ne y⟩)
  let F : C(X, ℂ) := ∑ x ∈ t, star (fx x) * fx x
  have hF_ker : χ F = 0 := by
    dsimp only [F]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro x _
    rw [map_mul, map_star, hfx_ker x, mul_zero]
  have hF_ne : ∀ y : X, F y ≠ 0 := by
    intro y
    have hy : y ∈ ⋃ x ∈ t, { z : X | fx x z ≠ 0 } := ht_cover (Set.mem_univ y)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hy
    obtain ⟨x₀, hx₀t, hx₀ne⟩ := hy
    have hval_all : ∀ s : Finset X, (∑ x ∈ s, star (fx x) * fx x) y =
        ∑ x ∈ s, star (fx x y) * fx x y := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousMap.add_apply, ih]; rfl
    have hval : F y = ∑ x ∈ t, star (fx x y) * fx x y := hval_all t
    have hre_eq : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
      simp [Complex.mul_re, Complex.normSq_apply]
    have hre : 0 < (F y).re := by
      rw [hval, Complex.re_sum]
      have hterm_nonneg : ∀ x ∈ t, 0 ≤ (star (fx x y) * fx x y).re := fun x _ => by
        rw [hre_eq]; exact Complex.normSq_nonneg _
      have hterm_pos : 0 < (star (fx x₀ y) * fx x₀ y).re := by
        rw [hre_eq]; exact Complex.normSq_pos.mpr hx₀ne
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nonneg hx₀t)
    intro h0
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  let G : C(X, ℂ) := ⟨fun y => (F y)⁻¹, F.continuous.inv₀ hF_ne⟩
  have hGF : G * F = 1 := by ext y; exact inv_mul_cancel₀ (hF_ne y)
  have h10 : (1 : ℂ) = 0 := by
    calc (1 : ℂ) = χ 1 := (map_one χ).symm
      _ = χ (G * F) := by rw [hGF]
      _ = χ G * χ F := map_mul χ G F
      _ = χ G * 0 := by rw [hF_ker]
      _ = 0 := mul_zero _
  exact one_ne_zero h10

/-- Property 3 of Theorem 1.1(i): `AlgebraA r` is CCR (liminal, hence Type I). -/
theorem isCCR_algebraA (r : ℕ+ → ℕ+) : IsCCR (AlgebraA r) := by
  intro H _ _ _ π hπ
  have : Nontrivial H := hπ.1
  suffices hfin : FiniteDimensional ℂ H by
    intro a
    exact (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := H)).mpr hfin |>.clm_comp (π a)
  -- Step 1: every central projection e_k = unitSummand r k maps to 0 or 1
  have he_dich : ∀ k : ℕ+, π (unitSummand r k) = 0 ∨ π (unitSummand r k) = 1 := by
    intro k
    let K : Submodule ℂ H := LinearMap.ker (π (unitSummand r k)).toLinearMap
    have hK_closed : IsClosed (K : Set H) := by
      have : (K : Set H) = (π (unitSummand r k)) ⁻¹' {0} := by
        ext v; change (π (unitSummand r k)) v = 0 ↔ (π (unitSummand r k)) v ∈ ({0} : Set H); simp
      rw [this]
      exact isClosed_singleton.preimage (π (unitSummand r k)).continuous
    have hK_inv : ∀ a : AlgebraA r, ∀ v ∈ K, π a v ∈ K := by
      intro a v hv
      have hv0 : π (unitSummand r k) v = 0 := hv
      change (π (unitSummand r k) * π a) v = 0
      rw [← map_mul, unitSummand_comm, map_mul]
      change π a (π (unitSummand r k) v) = 0
      rw [hv0, map_zero]
    rcases hπ.2 K hK_closed hK_inv with hbot | htop
    · right
      apply ContinuousLinearMap.ext; intro v
      have hmem : π (unitSummand r k) v - v ∈ K := by
        change π (unitSummand r k) (π (unitSummand r k) v - v) = 0
        rw [map_sub]
        change (π (unitSummand r k) * π (unitSummand r k)) v - π (unitSummand r k) v = 0
        rw [← map_mul, unitSummand_mul_self, sub_self]
      rw [hbot] at hmem
      exact sub_eq_zero.mp hmem
    · left
      apply ContinuousLinearMap.ext; intro v
      have hmem : v ∈ K := by rw [htop]; trivial
      exact hmem
  by_cases hall : ∀ k : ℕ+, π (unitSummand r k) = 0
  · -- Case 1: π vanishes on IdealI r, hence π a = a.fst • 1, so dim H = 1
    have hvanish : ∀ x : IdealI r, π (Unitization.inr x) = 0 := by
      intro x
      have htrunc : ∀ M : ℕ, π (Unitization.inr (truncI r M x)) = 0 := by
        intro M
        have hsum : (Unitization.inr (truncI r M x) : AlgebraA r) =
            ∑ i : Fin M, singleA r (succPNat i.1) (idealCoord x (succPNat i.1)) := by
          change Unitization.inrNonUnitalStarAlgHom ℂ (IdealI r) (truncI r M x) = _
          unfold truncI singleA
          rw [map_sum]
          rfl
        rw [hsum, map_sum]
        apply Finset.sum_eq_zero
        intro i _
        rw [← unitSummand_mul_singleA_self r (succPNat i.1), map_mul, hall, zero_mul]
      have htend : Filter.Tendsto (fun M : ℕ => π (Unitization.inr (truncI r M x)))
          Filter.atTop (𝓝 (π (Unitization.inr x))) :=
        ((NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous π).comp
          (Unitization.isometry_inr (𝕜 := ℂ)).continuous).continuousAt.tendsto.comp
          (tendsto_truncI r x)
      have htend0 : Filter.Tendsto (fun M : ℕ => π (Unitization.inr (truncI r M x)))
          Filter.atTop (𝓝 0) := by
        simp_rw [htrunc]; exact tendsto_const_nhds
      exact tendsto_nhds_unique htend htend0
    have hπ_scalar : ∀ a : AlgebraA r, π a = a.fst • (1 : H →L[ℂ] H) := by
      intro a
      have ha := Unitization.inl_fst_add_inr_snd_eq a
      conv_lhs => rw [← ha]
      rw [map_add, hvanish, add_zero]
      have h1 : (Unitization.inl a.fst : AlgebraA r) = a.fst • (1 : AlgebraA r) := by
        apply Unitization.ext
        · change a.fst = a.fst * 1; exact (mul_one _).symm
        · change (0 : IdealI r) = a.fst • 0; exact (smul_zero _).symm
      rw [h1, map_smul, map_one]
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    let K : Submodule ℂ H := Submodule.span ℂ {v₀}
    have hK_fin : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v₀)
    have hK_closed : IsClosed (K : Set H) := Submodule.closed_of_finiteDimensional K
    have hK_inv : ∀ a : AlgebraA r, ∀ v ∈ K, π a v ∈ K := by
      intro a v hv; rw [hπ_scalar a]; exact K.smul_mem a.fst hv
    rcases hπ.2 K hK_closed hK_inv with hbot | htop
    · exfalso
      have hvmem : v₀ ∈ K := Submodule.subset_span (Set.mem_singleton v₀)
      rw [hbot] at hvmem; exact hv₀ hvmem
    · exact (LinearEquiv.ofTop K htop).finiteDimensional
  · -- Case 2: ∃ k, π (unitSummand r k) = 1; then π factors through B r k and then M_{n_k}(ℂ)
    push Not at hall
    obtain ⟨k, hk_ne⟩ := hall
    have hk : π (unitSummand r k) = 1 := (he_dich k).resolve_left hk_ne
    let X := Gr (k : ℕ) (blockDim r k)
    let n := blockDim r k
    let ρ : B r k →⋆ₐ[ℂ] (H →L[ℂ] H) :=
      { toFun := fun g => π (singleA r k g)
        map_one' := hk
        map_zero' := by rw [← singleAHom_apply, map_zero, map_zero]
        map_add' := fun g₁ g₂ => by rw [← singleAHom_apply, map_add, map_add]; rfl
        map_mul' := fun g₁ g₂ => by rw [← singleAHom_apply, map_mul, map_mul]; rfl
        commutes' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one, ← singleAHom_apply, map_smul, map_smul,
            singleAHom_apply, ← unitSummand, hk, Algebra.algebraMap_eq_smul_one]
        map_star' := fun g => by rw [← singleAHom_apply, map_star, map_star]; rfl }
    have hπ_eq_ρ : ∀ a : AlgebraA r, π a = ρ (a.fst • 1 + idealCoord a.snd k) := by
      intro a
      calc π a = 1 * π a := (one_mul _).symm
        _ = π (unitSummand r k) * π a := by rw [hk]
        _ = π (unitSummand r k * a) := (map_mul π _ _).symm
        _ = π (singleA r k (a.fst • 1 + idealCoord a.snd k)) := by rw [unitSummand_mul_algebraA]
        _ = ρ (a.fst • 1 + idealCoord a.snd k) := rfl
    let scalarMap : C(X, ℂ) →⋆ₐ[ℂ] B r k :=
      { toFun := fun f =>
          ⟨fun V => (f V) • (1 : CStarMatrix (Fin n) (Fin n) ℂ),
            f.continuous.smul continuous_const⟩
        map_one' := by ext V i j; simp
        map_zero' := by ext V i j; simp
        map_add' := fun f₁ f₂ => by ext V i j; simp [add_smul]
        map_mul' := fun f₁ f₂ => by ext V i j; simp [mul_assoc, mul_left_comm]
        commutes' := fun c => by ext V i j; simp [Algebra.algebraMap_eq_smul_one]
        map_star' := fun f => by ext V i j; simp }
    have hscalar_comm : ∀ (f : C(X, ℂ)) (a : AlgebraA r),
        ρ (scalarMap f) * π a = π a * ρ (scalarMap f) := by
      intro f a
      rw [hπ_eq_ρ a, ← map_mul, ← map_mul]
      congr 1; ext V i j
      change (((f V) • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) * (a.fst • 1 + idealCoord a.snd k) V) i j =
        (((a.fst • 1 + idealCoord a.snd k) V) * ((f V) • 1)) i j
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    have hscalar_val : ∀ f : C(X, ℂ), ∃ c : ℂ, ρ (scalarMap f) = c • (1 : H →L[ℂ] H) := by
      intro f
      let f₁ : C(X, ℂ) := ((1 / 2 : ℂ)) • (f + star f)
      let f₂ : C(X, ℂ) := ((-Complex.I / 2 : ℂ)) • (f - star f)
      have hf₁_sa : IsSelfAdjoint f₁ := by
        change star f₁ = f₁; ext V; simp [f₁, add_comm]
      have hf₂_sa : IsSelfAdjoint f₂ := by
        change star f₂ = f₂; ext V; simp [f₂]; ring
      have hf_eq : f = f₁ + Complex.I • f₂ := by
        ext V
        simp only [f₁, f₂, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          ContinuousMap.sub_apply, ContinuousMap.star_apply, smul_eq_mul]
        ring_nf; rw [Complex.I_sq]; ring
      obtain ⟨c₁, hc₁⟩ := schur_selfAdjoint hπ (hf₁_sa.map (ρ.comp scalarMap))
        (fun a => hscalar_comm f₁ a)
      obtain ⟨c₂, hc₂⟩ := schur_selfAdjoint hπ (hf₂_sa.map (ρ.comp scalarMap))
        (fun a => hscalar_comm f₂ a)
      change ρ (scalarMap f₁) = c₁ • (1 : H →L[ℂ] H) at hc₁
      change ρ (scalarMap f₂) = c₂ • (1 : H →L[ℂ] H) at hc₂
      refine ⟨c₁ + Complex.I * c₂, ?_⟩
      calc ρ (scalarMap f) = ρ (scalarMap (f₁ + Complex.I • f₂)) := by rw [← hf_eq]
        _ = ρ (scalarMap f₁) + Complex.I • ρ (scalarMap f₂) := by
          rw [map_add scalarMap, map_add ρ, map_smul scalarMap Complex.I f₂, map_smul ρ Complex.I]
        _ = (c₁ + Complex.I * c₂) • (1 : H →L[ℂ] H) := by
          rw [hc₁, hc₂, smul_smul, add_smul]
    choose χFun hχFun using hscalar_val
    have hsmul_inj : ∀ {c₁ c₂ : ℂ}, c₁ • (1 : H →L[ℂ] H) = c₂ • (1 : H →L[ℂ] H) → c₁ = c₂ := by
      intro c₁ c₂ h
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
      exact smul_left_injective ℂ hv₀ (congrArg (fun S : H →L[ℂ] H => S v₀) h)
    let χ : C(X, ℂ) →⋆ₐ[ℂ] ℂ :=
      { toFun := χFun
        map_one' := hsmul_inj (by
          have h1 : scalarMap 1 = 1 := scalarMap.map_one'
          have h2 : ρ 1 = 1 := hk
          rw [← hχFun 1, h1, h2, one_smul])
        map_zero' := hsmul_inj (by rw [← hχFun 0, map_zero, map_zero, zero_smul])
        map_add' := fun f₁ f₂ => hsmul_inj (by
          rw [← hχFun (f₁ + f₂), map_add, map_add, hχFun f₁, hχFun f₂, add_smul])
        map_mul' := fun f₁ f₂ => hsmul_inj (by
          rw [← hχFun (f₁ * f₂), map_mul, map_mul, hχFun f₁, hχFun f₂, smul_mul_smul_comm, one_mul])
        commutes' := fun c => hsmul_inj (by
          rw [← hχFun (algebraMap ℂ C(X, ℂ) c), AlgHomClass.commutes, AlgHomClass.commutes,
            Algebra.algebraMap_eq_smul_one]; rfl)
        map_star' := fun f => hsmul_inj (by
          rw [← hχFun (star f), map_star, map_star, hχFun f, star_smul, star_one]) }
    obtain ⟨V₀, hV₀⟩ := character_eq_eval_of_compact χ
    have hρ_eval : ∀ g : B r k, ρ g = ρ (ContinuousMap.const X (g V₀)) := by
      intro g
      apply sub_eq_zero.mp
      let h := g - ContinuousMap.const X (g V₀)
      have hh0 : h V₀ = 0 := sub_self (g V₀)
      have hsub_eq : ρ g - ρ (ContinuousMap.const X (g V₀)) = ρ h := (map_sub ρ _ _).symm
      rw [hsub_eq]
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuous_iff.mp h.continuous V₀ ε hε
      let φ : C(X, ℂ) :=
        ⟨fun W => ((min (dist W V₀ / δ) 1 : ℝ) : ℂ),
          Complex.continuous_ofReal.comp
            (((continuous_id.dist continuous_const).div_const δ).min continuous_const)⟩
      have hφ0 : φ V₀ = 0 := by simp [φ]
      have hρφ0 : ρ (scalarMap φ) = 0 := by
        have h1 : ρ (scalarMap φ) = χ φ • (1 : H →L[ℂ] H) := hχFun φ
        rw [h1, hV₀ φ, hφ0, zero_smul]
      have hmul0 : ρ (scalarMap φ * h) = 0 := by rw [map_mul, hρφ0, zero_mul]
      calc ‖ρ h‖ = ‖ρ h - ρ (scalarMap φ * h)‖ := by rw [hmul0, sub_zero]
        _ = ‖ρ (h - scalarMap φ * h)‖ := by rw [← map_sub ρ]
        _ ≤ ‖h - scalarMap φ * h‖ := NonUnitalStarAlgHom.norm_apply_le ρ _
        _ ≤ ε := by
          rw [ContinuousMap.norm_le _ (le_of_lt hε)]
          intro W
          have hW_eq : (h - scalarMap φ * h) W = ((1 : ℂ) - φ W) • h W := by
            change h W - ((φ W) • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) * h W = _
            rw [smul_mul_assoc, one_mul, sub_smul, one_smul]
          rw [hW_eq, norm_smul]
          by_cases hdist : dist W V₀ < δ
          · have hre_ge : 0 ≤ min (dist W V₀ / δ) 1 :=
              le_min (div_nonneg dist_nonneg (le_of_lt hδ)) zero_le_one
            have hre_le : min (dist W V₀ / δ) 1 ≤ 1 := min_le_right _ _
            have h1sub : ‖(1 : ℂ) - φ W‖ ≤ 1 := by
              change ‖(1 : ℂ) - ((min (dist W V₀ / δ) 1 : ℝ) : ℂ)‖ ≤ 1
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
                Real.norm_of_nonneg (by linarith)]
              linarith
            have hhW : ‖h W‖ < ε := by
              have hlt := hδ_prop W hdist
              simpa [dist_eq_norm, hh0] using hlt
            calc ‖(1 : ℂ) - φ W‖ * ‖h W‖ ≤ 1 * ε :=
                  mul_le_mul h1sub (le_of_lt hhW) (norm_nonneg _) zero_le_one
              _ = ε := one_mul ε
          · have hge : 1 ≤ dist W V₀ / δ := (one_le_div hδ).mpr (not_lt.mp hdist)
            have hφ1 : φ W = 1 := by simp [φ, min_eq_right hge]
            rw [hφ1, sub_self, norm_zero, zero_mul]
            exact le_of_lt hε
    -- The orbit {ρ(const M) v₀ | M ∈ M_n(ℂ)} is a finite-dimensional nonzero π-invariant subspace
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    let ev : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] H :=
      { toFun := fun M => ρ (ContinuousMap.const X M) v₀
        map_add' := fun M₁ M₂ => by
          have : ContinuousMap.const X (M₁ + M₂) = ContinuousMap.const X M₁ + ContinuousMap.const X M₂ := rfl
          rw [this, map_add]; rfl
        map_smul' := fun c M => by
          have : ContinuousMap.const X (c • M) = c • ContinuousMap.const X M := rfl
          rw [this, map_smul]; rfl }
    let K : Submodule ℂ H := LinearMap.range ev
    have : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
      CStarMatrix.ofMatrixL.toLinearEquiv.finiteDimensional
    have hK_fin : FiniteDimensional ℂ K := LinearMap.finiteDimensional_range ev
    have hK_closed : IsClosed (K : Set H) := Submodule.closed_of_finiteDimensional K
    have hK_inv : ∀ a : AlgebraA r, ∀ v ∈ K, π a v ∈ K := by
      intro a v hv
      rcases hv with ⟨M, rfl⟩
      refine ⟨(a.fst • 1 + idealCoord a.snd k) V₀ * M, ?_⟩
      change ρ (ContinuousMap.const X ((a.fst • 1 + idealCoord a.snd k) V₀ * M)) v₀ =
        π a (ρ (ContinuousMap.const X M) v₀)
      rw [hπ_eq_ρ a, hρ_eval (a.fst • 1 + idealCoord a.snd k)]
      have hmul : ContinuousMap.const X ((a.fst • 1 + idealCoord a.snd k) V₀ * M) =
          ContinuousMap.const X ((a.fst • 1 + idealCoord a.snd k) V₀) * ContinuousMap.const X M := rfl
      rw [hmul, map_mul]; rfl
    rcases hπ.2 K hK_closed hK_inv with hbot | htop
    · exfalso
      have hvmem : v₀ ∈ K := ⟨1, by
        change ρ (ContinuousMap.const X 1) v₀ = v₀
        have h1 : ContinuousMap.const X (1 : CStarMatrix (Fin n) (Fin n) ℂ) = 1 := rfl
        have h2 : ρ 1 = 1 := hk
        rw [h1, h2]; rfl⟩
      rw [hbot] at hvmem; exact hv₀ hvmem
    · exact (LinearEquiv.ofTop K htop).finiteDimensional

end BlackadarHandelman
