import BlackadarHandelman.Grassmannian.Part02c_Curvature

/-!
# Chern–Weil Theory: Chern Forms and the Five Fundamental Theorems

Defines `chernForm P r` via `EvenFormAlg` and proves:
1. Naturality (`chernForm_pullback`)
2. Closedness (`extDeriv_chernForm`)
3. Vanishing above rank (`chernForm_eq_zero_of_rank_lt`)
4. Block-diagonal multiplicativity (`chernForm_blockDiag`)
5. Homotopy / Transgression (`chernForm_homotopy_exact`) with pullback-natural `chernTransgression`
-/

open scoped Matrix.Norms.Elementwise Matrix BigOperators Topology
open Filter Set ContinuousLinearMap

namespace BlackadarHandelman.ChernWeil

variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

lemma extDeriv_complex_smul {p : ℕ} (c : ℂ) {ω : Form E p} {x : E}
    (hω : DifferentiableAt ℝ ω x) :
    extDeriv (fun y => c • ω y) x = c • extDeriv ω x := by
  let L : (E [⋀^Fin p]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin p]→L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun α => c • α
        map_add' := smul_add c
        map_smul' := fun r α => by ext w; simp [Complex.real_smul]; ring }
      ‖c‖ (fun α => by
        refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (α.le_opNorm w) (norm_nonneg c))
  have hfd : fderiv ℝ (fun y => c • ω y) x = L.comp (fderiv ℝ ω x) :=
    (L.hasFDerivAt.comp x hω.hasFDerivAt).fderiv
  ext v
  simp only [extDeriv, _root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    hfd, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [L, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, zsmul_eq_mul]
  ring

noncomputable def curvMatAlg {N : ℕ} (P : E → Matrix (Fin N) (Fin N) ℂ) (x : E) :
    Matrix (Fin N) (Fin N) (EvenFormAlg E) :=
  Matrix.of (fun i j => EvenFormAlg.ofTwoForm (matFormEntry (scaledCurv P) i j x))

/-- The total Chern form `det(I_N + (i/2π) F_P)` in the commutative algebra `EvenFormAlg E`. -/
noncomputable def totalChernAlg {N : ℕ} (P : E → Matrix (Fin N) (Fin N) ℂ) (x : E) :
    EvenFormAlg E :=
  ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + curvMatAlg P x).det

/-- The `r`-th Chern form `c_r(P) : Form E (2 * r)` extracted as the degree-`2r` component
of `det(I_N + (i/2π) F_P)`. -/
noncomputable def chernForm {N : ℕ} (P : E → Matrix (Fin N) (Fin N) ℂ) (r : ℕ) :
    Form E (2 * r) :=
  fun x => (totalChernAlg P x).coeff r

lemma chernForm_zero {N : ℕ} (P : E → Matrix (Fin N) (Fin N) ℂ) (x : E) :
    chernForm P 0 x = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := by
  -- Evaluate degree-0 component of det(1 + curvMatAlg P x) via ring hom eval0 : EvenFormAlg E →+* ℂ
  let eval0 : EvenFormAlg E →+* ℂ :=
    { toFun := fun a => a.coeff 0 (fun i => i.elim0)
      map_one' := by simp [EvenFormAlg.one_coeff]
      map_mul' := fun a b => by
        rw [EvenFormAlg.mul_coeff, Fin.sum_univ_one]
        simp only [Fin.val_zero, Nat.sub_zero, castAlt_apply, wedgeAlt_apply]
        have h : ∀ f : Equiv.Perm (Fin (0 + 0)) → ℂ, (∑ σ : Equiv.Perm (Fin (0 + 0)), f σ) = f 1 := fun f => by
          rw [Finset.sum_eq_single 1 (fun σ _ hne => absurd (Equiv.ext (fun i => i.elim0)) hne) (by simp)]
        rw [h]; simp
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hdet : eval0 (totalChernAlg P x) = 1 := by
    rw [totalChernAlg, RingHom.map_det]
    have hmat : eval0.mapMatrix ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + curvMatAlg P x) = 1 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
        eval0, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, EvenFormAlg.add_coeff,
        ContinuousAlternatingMap.add_apply]
      have h0 : (curvMatAlg P x i j).coeff 0 = 0 := by simp [curvMatAlg, EvenFormAlg.ofTwoForm]
      rw [h0]
      change _ + (0 : ℂ) = _
      rw [add_zero]
      split_ifs <;> simp [EvenFormAlg.one_coeff]
    rw [hmat, Matrix.det_one]
  ext v
  have hv : v = fun i => i.elim0 := funext (fun i => i.elim0)
  rw [hv]
  exact hdet

set_option maxHeartbeats 400000 in
/-- Smoothness of `chernForm P r` on any open set `Ω` where `P` is smooth. -/
theorem chernForm_isSmoothOn {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) (r : ℕ) :
    IsSmoothFormOn Ω (chernForm P r) := by
  have hF : IsSmoothMatFormOn Ω (scaledCurv P) := isSmoothMatFormOn_scaledCurv hΩ hP
  let A : E → Matrix (Fin N) (Fin N) (EvenFormAlg E) := fun x => 1 + curvMatAlg P x
  have hmul : ∀ {f g : E → EvenFormAlg E},
      (∀ k, IsSmoothFormOn Ω (fun x => (f x).coeff k)) →
      (∀ k, IsSmoothFormOn Ω (fun x => (g x).coeff k)) →
      ∀ k, IsSmoothFormOn Ω (fun x => (f x * g x).coeff k) := by
    intro f g hf hg k
    have heq : (fun x => (f x * g x).coeff k) = fun x => ∑ i : Fin (k + 1),
        castAlt (by have := i.isLt; omega : 2 * i.val + 2 * (k - i.val) = 2 * k)
          (wedgeAlt ((f x).coeff i.val) ((g x).coeff (k - i.val))) :=
      funext (fun x => EvenFormAlg.mul_coeff (f x) (g x) k)
    rw [heq]
    exact ContDiffOn.sum (fun i _ => castForm_isSmoothOn _ (wedge_isSmoothOn (hf i.val) (hg (k - i.val))))
  have hprod : ∀ (s : Finset (Fin N)) (f : Fin N → E → EvenFormAlg E),
      (∀ a ∈ s, ∀ k, IsSmoothFormOn Ω (fun x => (f a x).coeff k)) →
      ∀ k, IsSmoothFormOn Ω (fun x => (∏ a ∈ s, f a x).coeff k) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
      intro k
      have heq : (fun x : E => (∏ a ∈ (∅ : Finset (Fin N)), f a x).coeff k) = fun _ => (1 : EvenFormAlg E).coeff k := by
        funext x; simp
      rw [heq]; exact contDiffOn_const
    | insert a s ha ih =>
      have hfs : ∀ b ∈ s, ∀ k, IsSmoothFormOn Ω (fun x => (f b x).coeff k) :=
        fun b hb => hf b (Finset.mem_insert_of_mem hb)
      intro k
      have heq : (fun x => (∏ b ∈ insert a s, f b x).coeff k) =
          fun x => (f a x * ∏ b ∈ s, f b x).coeff k := by
        funext x; rw [Finset.prod_insert ha]
      rw [heq]
      exact hmul (hf a (Finset.mem_insert_self a s)) (ih hfs) k
  have hentry : ∀ i j k, IsSmoothFormOn Ω (fun x => (A x i j).coeff k) := by
    intro i j k
    have h1 : IsSmoothFormOn Ω (fun _ : E => ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) i j).coeff k) :=
      contDiffOn_const
    have h2 : IsSmoothFormOn Ω (fun x => (curvMatAlg P x i j).coeff k) := by
      by_cases hk : k = 1
      · subst hk
        have heq : (fun x => (curvMatAlg P x i j).coeff 1) = matFormEntry (scaledCurv P) i j := by
          ext x v; simp [curvMatAlg, EvenFormAlg.ofTwoForm]
        rw [heq]; exact hF i j
      · have heq : (fun x => (curvMatAlg P x i j).coeff k) = fun _ => 0 := by
          ext x v; simp [curvMatAlg, EvenFormAlg.ofTwoForm, hk]
        rw [heq]; exact contDiffOn_const
    exact h1.add h2
  have hsum_gen : ∀ (s : Finset (Equiv.Perm (Fin N))) (g : Equiv.Perm (Fin N) → EvenFormAlg E),
      (∑ σ ∈ s, Equiv.Perm.sign σ • g σ).coeff r =
      ∑ σ ∈ s, (if Equiv.Perm.sign σ = 1 then (g σ).coeff r else -(g σ).coeff r) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, EvenFormAlg.add_coeff, ih]
      congr 1
      rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h | h <;> simp [h]
  have hfun_eq : chernForm P r = fun x => ∑ σ : Equiv.Perm (Fin N),
      (if Equiv.Perm.sign σ = 1 then (∏ i : Fin N, A x (σ i) i).coeff r
       else -(∏ i : Fin N, A x (σ i) i).coeff r) := by
    funext x
    change (Matrix.det (A x)).coeff r = _
    rw [Matrix.det_apply]
    exact hsum_gen Finset.univ _
  rw [hfun_eq]
  refine ContDiffOn.sum (fun σ _ => ?_)
  have hp := hprod Finset.univ (fun i x => A x (σ i) i) (fun i _ => hentry (σ i) i) r
  split_ifs
  · exact hp
  · exact hp.neg

/-! ### Theorem 1: Naturality under pullback -/

theorem chernForm_pullback {Ω' : Set E'} {Ω : Set E} {N : ℕ}
    {f : E' → E} {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω') (hmaps : MapsTo f Ω' Ω)
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) (r : ℕ) :
    ∀ x ∈ Ω', pullbackForm f (chernForm P r) x = chernForm (P ∘ f) r x := by
  intro x hx
  have hsc := pullbackMatForm_scaledCurv hΩ' hΩ hf hmaps hP x hx
  let φ : EvenFormAlg E →+* EvenFormAlg E' := EvenFormAlg.pullbackHom (fderiv ℝ f x)
  have hmat : ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + curvMatAlg P (f x)).map φ =
      (1 : Matrix (Fin N) (Fin N) (EvenFormAlg E')) + curvMatAlg (P ∘ f) x := by
    ext i j k v
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, map_add, curvMatAlg,
      Matrix.of_apply, EvenFormAlg.add_coeff, ContinuousAlternatingMap.add_apply]
    congr 1
    · split_ifs <;> simp [φ, map_one, map_zero]
    · by_cases hk : k = 1
      · subst hk
        have h1 : matFormEntry (pullbackMatForm f (scaledCurv P)) i j x =
            matFormEntry (scaledCurv (P ∘ f)) i j x := by
          ext w; exact congrArg (fun α => α w i j) hsc
        simpa [φ, EvenFormAlg.pullbackHom, EvenFormAlg.ofTwoForm, pullbackForm, matFormEntry_apply] using congrArg (· v) h1
      · simp [φ, EvenFormAlg.pullbackHom, EvenFormAlg.ofTwoForm, hk]
  have hdet : φ (totalChernAlg P (f x)) = totalChernAlg (P ∘ f) x := by
    rw [totalChernAlg, totalChernAlg, RingHom.map_det, RingHom.mapMatrix_apply, hmat]
  exact congrArg (fun a => a.coeff r) hdet

/-! ### Homogeneity helper for `curvMatAlg` and `Polynomial` determinant -/

lemma evenFormAlg_homog_mul {a b : EvenFormAlg E} {d₁ d₂ : ℕ}
    (ha : ∀ k ≠ d₁, a.coeff k = 0) (hb : ∀ k ≠ d₂, b.coeff k = 0) :
    ∀ k ≠ d₁ + d₂, (a * b).coeff k = 0 := by
  intro k hk
  rw [EvenFormAlg.mul_coeff]
  apply Finset.sum_eq_zero; intro i _
  by_cases hi : i.val = d₁
  · have h2 : k - i.val ≠ d₂ := by have := i.isLt; omega
    rw [hb (k - i.val) h2, wedgeAlt_zero_right, castAlt_zero]
  · rw [ha i.val hi, wedgeAlt_zero_left, castAlt_zero]

lemma curvMatAlg_pow_coeff {N : ℕ} (P : E → Matrix (Fin N) (Fin N) ℂ) (x : E) :
    ∀ j : ℕ, ∀ i l : Fin N,
      ((curvMatAlg P x ^ j) i l).coeff j = matFormEntry (matFormPow (scaledCurv P) j) i l x ∧
      ∀ k ≠ j, ((curvMatAlg P x ^ j) i l).coeff k = 0 := by
  intro j
  induction j with
  | zero =>
    intro i l
    simp only [pow_zero, matFormPow, Matrix.one_apply]
    split_ifs with h
    · subst h; refine ⟨?_, ?_⟩
      · ext v; simp [EvenFormAlg.one_coeff, matFormEntry_matZeroForm]
      · intro k hk; simp [EvenFormAlg.one_coeff, hk]
    · refine ⟨?_, ?_⟩
      · ext v; simp [matFormEntry_matZeroForm, h]
      · intro k _; simp
  | succ j ih =>
    intro i l
    rw [pow_succ, Matrix.mul_apply]
    have hsum : ∀ k, (∑ m : Fin N, (curvMatAlg P x ^ j) i m * curvMatAlg P x m l).coeff k =
        ∑ m : Fin N, ((curvMatAlg P x ^ j) i m * curvMatAlg P x m l).coeff k := by
      intro k
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
    have hterm_hom : ∀ m : Fin N, ∀ k ≠ j + 1,
        ((curvMatAlg P x ^ j) i m * curvMatAlg P x m l).coeff k = 0 := by
      intro m
      refine evenFormAlg_homog_mul (ih i m).2 (fun k hk => ?_)
      simp [curvMatAlg, EvenFormAlg.ofTwoForm, hk]
    refine ⟨?_, fun k hk => by rw [hsum]; exact Finset.sum_eq_zero (fun m _ => hterm_hom m k hk)⟩
    rw [hsum]
    change ∑ m : Fin N, ((curvMatAlg P x ^ j) i m * curvMatAlg P x m l).coeff (j + 1) =
      castAlt (by omega : 2 * j + 2 = 2 * (j + 1))
        (∑ m : Fin N, wedgeAlt (matFormEntry (matFormPow (scaledCurv P) j) i m x)
          (matFormEntry (scaledCurv P) m l x))
    rw [castAlt_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [EvenFormAlg.mul_coeff]
    have hsingle : ∀ idx : Fin (j + 1 + 1), idx ≠ ⟨j, by omega⟩ →
        castAlt (by have := idx.isLt; omega : 2 * idx.val + 2 * (j + 1 - idx.val) = 2 * (j + 1))
          (wedgeAlt (((curvMatAlg P x ^ j) i m).coeff idx.val) ((curvMatAlg P x m l).coeff (j + 1 - idx.val))) = 0 := by
      intro idx hne
      have hne' : idx.val ≠ j := fun h => hne (Fin.ext h)
      rw [(ih i m).2 idx.val hne', wedgeAlt_zero_left, castAlt_zero]
    rw [Finset.sum_eq_single ⟨j, by omega⟩ (fun idx _ hne => hsingle idx hne) (by simp)]
    have h1 : (curvMatAlg P x m l).coeff (j + 1 - j) =
        castAlt (by omega) (matFormEntry (scaledCurv P) m l x) := by
      ext v
      have hsub : j + 1 - j = 1 := by omega
      simp [curvMatAlg, EvenFormAlg.ofTwoForm, hsub, castAlt_apply]
    rw [(ih i m).1, h1, EvenFormAlg.wedgeAlt_castAlt_right, castAlt_trans]

/-- Each `X^r` coefficient of `det(1 + X • curvMatAlg P x)` is homogeneous of degree `r`
and its `r`-th component is `chernForm P r x`. -/
lemma poly_det_curvMatAlg_coeff {N : ℕ} (P : E → Matrix (Fin N) (Fin N) ℂ) (x : E) :
    let poly := ((1 : Matrix (Fin N) (Fin N) (Polynomial (EvenFormAlg E))) +
      (Polynomial.X : Polynomial (EvenFormAlg E)) • (curvMatAlg P x).map (⇑Polynomial.C)).det
    ∀ r : ℕ, (poly.coeff r).coeff r = chernForm P r x ∧ ∀ k ≠ r, (poly.coeff r).coeff k = 0 := by
  intro poly
  -- First prove homogeneity of every poly.coeff r (since each entry 1 + X • M_{ij} has coeff 0 in deg 0 and coeff 1 in deg 1)
  have hhom : ∀ r k, k ≠ r → (poly.coeff r).coeff k = 0 := by
    -- By induction on Finset for product of linear polynomials a + b X where a is deg 0 and b is deg 1
    have hprod_hom : ∀ {ι : Type} (s : Finset ι) (f : ι → Polynomial (EvenFormAlg E)),
        (∀ a ∈ s, ∀ d k, k ≠ d → ((f a).coeff d).coeff k = 0) →
        ∀ d k, k ≠ d → ((∏ a ∈ s, f a).coeff d).coeff k = 0 := by
      classical
      intro ι s f hf
      induction s using Finset.induction_on with
      | empty =>
        intro d k hk
        simp only [Finset.prod_empty, Polynomial.coeff_one]
        split_ifs with hd
        · subst hd; simp [EvenFormAlg.one_coeff, hk]
        · simp
      | insert a s ha ih =>
        have hfs : ∀ b ∈ s, ∀ d k, k ≠ d → ((f b).coeff d).coeff k = 0 :=
          fun b hb => hf b (Finset.mem_insert_of_mem hb)
        intro d k hk
        rw [Finset.prod_insert ha, Polynomial.coeff_mul]
        have hsum_c : ∀ (u : Finset (ℕ × ℕ)) (g : ℕ × ℕ → EvenFormAlg E),
            (∑ p ∈ u, g p).coeff k = ∑ p ∈ u, (g p).coeff k := by
          intro u g
          induction u using Finset.induction_on with
          | empty => simp
          | insert b t hb iht => simp [Finset.sum_insert hb, iht]
        rw [hsum_c]
        apply Finset.sum_eq_zero; intro p hp
        have hpd : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
        refine evenFormAlg_homog_mul (hf a (Finset.mem_insert_self a s) p.1)
          (ih hfs p.2) k (by omega)
    intro r k hk
    dsimp only [poly]
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    have hsum_c : (∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ •
        ∏ i : Fin N, ((1 : Matrix (Fin N) (Fin N) (Polynomial (EvenFormAlg E))) +
          (Polynomial.X : Polynomial (EvenFormAlg E)) • (curvMatAlg P x).map (⇑Polynomial.C)) (σ i) i).coeff r).coeff k =
        ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ •
        ∏ i : Fin N, ((1 : Matrix (Fin N) (Fin N) (Polynomial (EvenFormAlg E))) +
          (Polynomial.X : Polynomial (EvenFormAlg E)) • (curvMatAlg P x).map (⇑Polynomial.C)) (σ i) i).coeff r).coeff k := by
      induction (Finset.univ : Finset (Equiv.Perm (Fin N))) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, EvenFormAlg.add_coeff, ih]
    rw [hsum_c]
    apply Finset.sum_eq_zero; intro σ _
    have hp := hprod_hom Finset.univ
      (fun i : Fin N => ((1 : Matrix (Fin N) (Fin N) (Polynomial (EvenFormAlg E))) +
        (Polynomial.X : Polynomial (EvenFormAlg E)) • (curvMatAlg P x).map (⇑Polynomial.C)) (σ i) i)
      (fun i _ d m hmd => by
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul, Polynomial.coeff_add]
        rcases d with _ | d'
        · simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero]
          split_ifs
          · simp [EvenFormAlg.one_coeff, hmd]
          · simp
        · rw [Polynomial.coeff_X_mul]
          have h10 : ((if σ i = i then (1 : Polynomial (EvenFormAlg E)) else 0).coeff (d' + 1)) = 0 := by
            split_ifs
            · simp [Polynomial.coeff_one]
            · simp
          rw [h10, zero_add, Polynomial.coeff_C]
          split_ifs with hd'
          · subst hd'; simp [curvMatAlg, EvenFormAlg.ofTwoForm, hmd]
          · simp)
      r k hk
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simpa [hs] using hp
    · simpa [hs] using hp
  -- Now evaluate poly at X = 1 to get totalChernAlg P x = ∑ r, poly.coeff r
  have heval1 : Polynomial.eval 1 poly = totalChernAlg P x := by
    dsimp only [poly]
    change Polynomial.evalRingHom (1 : EvenFormAlg E) _ = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, Polynomial.coe_evalRingHom]
    split_ifs <;> simp
  intro r
  refine ⟨?_, hhom r⟩
  rw [chernForm, ← heval1, Polynomial.eval_eq_sum_range]
  have hsum_c : (∑ i ∈ Finset.range (poly.natDegree + 1), poly.coeff i * (1 : EvenFormAlg E) ^ i).coeff r =
      ∑ i ∈ Finset.range (poly.natDegree + 1), (poly.coeff i).coeff r := by
    simp_rw [one_pow, mul_one]
    induction (Finset.range (poly.natDegree + 1)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_c]
  by_cases hr : r < poly.natDegree + 1
  · rw [Finset.sum_eq_single r (fun i _ hi => hhom i r (Ne.symm hi)) (fun h => absurd (Finset.mem_range.mpr hr) h)]
  · have h0 : poly.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, EvenFormAlg.zero_coeff]
    symm
    apply Finset.sum_eq_zero; intro i hi
    have hne : r ≠ i := by have := Finset.mem_range.mp hi; omega
    exact hhom i r hne

/-! ### Theorem 2: Closedness of Chern forms -/

set_option maxHeartbeats 400000 in
theorem extDeriv_chernForm {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (hΩ : IsOpen Ω) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω)
    (hproj : ∀ x ∈ Ω, P x * P x = P x) (r : ℕ) :
    ∀ x ∈ Ω, extDeriv (chernForm P r) x = 0 := by
  -- Strong induction on r using Newton's identity!
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : chernForm P 0 = fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 :=
        funext (chernForm_zero P)
      rw [h0]; ext v; simp [extDeriv, _root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    · -- Newton's identity at every y ∈ Ω:
      have hnewt : ∀ y ∈ Ω, (r : ℂ) • chernForm P r y =
          ∑ j : Fin r,
            ((-1 : ℂ) ^ j.val) • castAlt (by have := j.isLt; omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
              (wedge (chernForm P (r - 1 - j.val)) (matTrace (matFormPow (scaledCurv P) (j.val + 1))) y) := by
        intro y _
        have hN := matrix_newton_identity (curvMatAlg P y) r hr
        have hpoly := poly_det_curvMatAlg_coeff P y
        set poly : Polynomial (EvenFormAlg E) :=
          ((1 : Matrix (Fin N) (Fin N) (Polynomial (EvenFormAlg E))) +
            (Polynomial.X : Polynomial (EvenFormAlg E)) • (curvMatAlg P y).map (⇑Polynomial.C)).det
        have hNr := congrArg (fun a : EvenFormAlg E => a.coeff r) hN
        have hL : ((r : EvenFormAlg E) * poly.coeff r).coeff r = (r : ℂ) • chernForm P r y := by
          have hr_alg : (r : EvenFormAlg E) = (r : ℂ) • (1 : EvenFormAlg E) := by
            rw [← map_natCast (algebraMap ℂ (EvenFormAlg E)) r, Algebra.algebraMap_eq_smul_one]
          rw [hr_alg, smul_mul_assoc, one_mul, EvenFormAlg.smul_coeff, (hpoly r).1]
        rw [hL] at hNr
        rw [hNr]
        have hsum_c : ∀ (s : Finset ℕ) (g : ℕ → EvenFormAlg E),
            (∑ j ∈ s, g j).coeff r = ∑ j ∈ s, (g j).coeff r := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
        rw [hsum_c, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro j _
        have hjlt : j.val < r := j.isLt
        set a_j : EvenFormAlg E := poly.coeff (r - 1 - j.val)
        set b_j : EvenFormAlg E := (curvMatAlg P y ^ (j.val + 1)).trace
        have hneg_mul : ∀ (m : ℕ) (z : EvenFormAlg E),
            ((-1 : EvenFormAlg E) ^ m * z).coeff r = ((-1 : ℂ) ^ m) • z.coeff r := by
          intro m z
          induction m with
          | zero => ext v; simp
          | succ m ihm =>
            rw [pow_succ, mul_assoc, mul_comm (-1 : EvenFormAlg E) z, ← mul_assoc, mul_neg_one,
              EvenFormAlg.neg_coeff, ihm, pow_succ]
            ext v; simp [mul_neg]
        rw [mul_assoc, hneg_mul j.val (a_j * b_j)]
        congr 1
        rw [EvenFormAlg.mul_coeff]
        have htr_val : b_j.coeff (j.val + 1) = matTrace (matFormPow (scaledCurv P) (j.val + 1)) y := by
          dsimp only [b_j]; rw [Matrix.trace]
          have hsc : ∀ (s : Finset (Fin N)) (g : Fin N → EvenFormAlg E),
              (∑ i ∈ s, g i).coeff (j.val + 1) = ∑ i ∈ s, (g i).coeff (j.val + 1) := by
            intro s g; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
          rw [hsc]
          simp only [matTrace]
          apply Finset.sum_congr rfl; intro i _
          exact (curvMatAlg_pow_coeff P y (j.val + 1) i i).1
        have hsingle : ∀ idx : Fin (r + 1), idx ≠ ⟨r - 1 - j.val, by omega⟩ →
            castAlt (by have := idx.isLt; omega : 2 * idx.val + 2 * (r - idx.val) = 2 * r)
              (wedgeAlt (a_j.coeff idx.val) (b_j.coeff (r - idx.val))) = 0 := by
          intro idx hne
          have hne' : idx.val ≠ r - 1 - j.val := fun h => hne (Fin.ext h)
          rw [(hpoly (r - 1 - j.val)).2 idx.val hne', wedgeAlt_zero_left, castAlt_zero]
        rw [Finset.sum_eq_single ⟨r - 1 - j.val, by omega⟩ (fun idx _ hne => hsingle idx hne) (by simp)]
        have htr_gen : ∀ (m : ℕ) (hm : m = j.val + 1), b_j.coeff m =
            castAlt (by omega) (matTrace (matFormPow (scaledCurv P) (j.val + 1)) y) := by
          intro m hm; subst hm; rw [htr_val, castAlt_rfl]
        have htr_sub := htr_gen (r - (r - 1 - j.val)) (by omega)
        rw [(hpoly (r - 1 - j.val)).1, htr_sub, EvenFormAlg.wedgeAlt_castAlt_right, castAlt_trans]
        rfl
      have hd_tr_scaled : ∀ j : ℕ, extDeriv (matTrace (matFormPow (scaledCurv P) (j + 1))) x = 0 := by
        intro j
        have hsc_pow : ∀ m : ℕ, matFormPow (scaledCurv P) m =
            fun y => ((Complex.I / (2 * (Real.pi : ℂ))) ^ m) • matFormPow (projCurv P) m y := by
          intro m
          induction m with
          | zero => ext y v a b; simp [matFormPow]
          | succ m ihm =>
            ext y v a b
            have h1 : ∀ c d, matFormEntry (matFormPow (scaledCurv P) m) c d y =
                ((Complex.I / (2 * (Real.pi : ℂ))) ^ m) • matFormEntry (matFormPow (projCurv P) m) c d y := by
              intro c d; ext w; exact congrArg (fun α => α w c d) (congrFun ihm y)
            change (∑ k : Fin N, wedgeAlt (matFormEntry (matFormPow (scaledCurv P) m) a k y)
              (matFormEntry (scaledCurv P) k b y)) (v ∘ finCongr _) =
              (Complex.I / (2 * (Real.pi : ℂ))) ^ (m + 1) *
                (∑ k : Fin N, wedgeAlt (matFormEntry (matFormPow (projCurv P) m) a k y)
                  (matFormEntry (projCurv P) k b y)) (v ∘ finCongr _)
            simp_rw [h1, matFormEntry_scaledCurv, wedgeAlt_smul_left, wedgeAlt_smul_right,
              smul_smul, ← Finset.smul_sum, ContinuousAlternatingMap.smul_apply, smul_eq_mul, pow_succ]
        have htr_eq : matTrace (matFormPow (scaledCurv P) (j + 1)) =
            fun y => ((Complex.I / (2 * (Real.pi : ℂ))) ^ (j + 1)) • matTrace (matFormPow (projCurv P) (j + 1)) y := by
          ext y v
          simp only [matTrace, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          exact congrArg (fun α => α v i i) (congrFun (hsc_pow (j + 1)) y)
        rw [htr_eq]
        have hωd : DifferentiableAt ℝ (matTrace (matFormPow (projCurv P) (j + 1))) x :=
          ((isSmoothFormOn_matTrace (isSmoothMatFormOn_matFormPow (isSmoothMatFormOn_projCurv hΩ hP) (j + 1))).contDiffAt
            (hΩ.mem_nhds hx)).differentiableAt (by simp)
        rw [extDeriv_complex_smul _ hωd, extDeriv_matTrace_projCurv_pow hΩ hP hproj (j + 1) x hx]
        ext v; simp
      have hev : (fun y => (r : ℂ) • chernForm P r y) =ᶠ[𝓝 x]
          (fun y => ∑ j : Fin r,
            ((-1 : ℂ) ^ j.val) • castAlt (by have := j.isLt; omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
              (wedge (chernForm P (r - 1 - j.val)) (matTrace (matFormPow (scaledCurv P) (j.val + 1))) y)) := by
        filter_upwards [hΩ.mem_nhds hx] with y hy using hnewt y hy
      have hL : extDeriv (fun y => (r : ℂ) • chernForm P r y) x = (r : ℂ) • extDeriv (chernForm P r) x := by
        have : (fun y => (r : ℂ) • chernForm P r y) = (r : ℝ) • chernForm P r := by
          ext y v; simp [Complex.real_smul]
        rw [this]
        have := _root_.extDeriv_smul (r : ℝ) (chernForm P r) (x := x)
        ext v; simpa [extDeriv, Complex.real_smul] using congrArg (· v) this
      have hR : extDeriv (fun y => ∑ j : Fin r,
          ((-1 : ℂ) ^ j.val) • castAlt (by have := j.isLt; omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
            (wedge (chernForm P (r - 1 - j.val)) (matTrace (matFormPow (scaledCurv P) (j.val + 1))) y)) x = 0 := by
        have hterm : ∀ j : Fin r,
            extDeriv (fun y => ((-1 : ℂ) ^ j.val) • castAlt (by have := j.isLt; omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
              (wedge (chernForm P (r - 1 - j.val)) (matTrace (matFormPow (scaledCurv P) (j.val + 1))) y)) x = 0 := by
          intro j
          have hjlt : j.val < r := j.isLt
          have hsign : (fun y => ((-1 : ℂ) ^ j.val) • castAlt (by omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
              (wedge (chernForm P (r - 1 - j.val)) (matTrace (matFormPow (scaledCurv P) (j.val + 1))) y)) =
              ((-1 : ℝ) ^ j.val) • castForm (by omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
                (wedge (chernForm P (r - 1 - j.val)) (matTrace (matFormPow (scaledCurv P) (j.val + 1)))) := by
            ext y v; simp [castForm, Complex.real_smul]
          rw [hsign]
          change _root_.extDeriv (((-1 : ℝ) ^ j.val) • _) x = 0
          rw [_root_.extDeriv_smul]
          have hcast := extDeriv_castForm (Ω := Ω) (by omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
            (ω := wedge (chernForm P (r - 1 - j.val)) (matTrace (matFormPow (scaledCurv P) (j.val + 1)))) x hx
          change ((-1 : ℝ) ^ j.val) • extDeriv (castForm _ _) x = 0
          rw [hcast]
          have h1s := chernForm_isSmoothOn hΩ hP (r - 1 - j.val)
          have h2s := isSmoothFormOn_matTrace (isSmoothMatFormOn_matFormPow (isSmoothMatFormOn_scaledCurv hΩ hP) (j.val + 1))
          rw [extDeriv_wedge_on hΩ h1s h2s x hx]
          have hd1 : extDeriv (chernForm P (r - 1 - j.val)) x = 0 := ih (r - 1 - j.val) (by omega) x hx
          have hd2 : extDeriv (matTrace (matFormPow (scaledCurv P) (j.val + 1))) x = 0 := hd_tr_scaled j.val
          simp [wedge, hd1, hd2, castAlt_zero]
        have hdiff_j : ∀ j : Fin r, DifferentiableAt ℝ (fun y =>
            ((-1 : ℂ) ^ j.val) • castAlt (by have := j.isLt; omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
              (wedge (chernForm P (r - 1 - j.val)) (matTrace (matFormPow (scaledCurv P) (j.val + 1))) y)) x := by
          intro j
          have h1s := chernForm_isSmoothOn hΩ hP (r - 1 - j.val)
          have h2s := isSmoothFormOn_matTrace (isSmoothMatFormOn_matFormPow (isSmoothMatFormOn_scaledCurv hΩ hP) (j.val + 1))
          have hsign : (fun y => ((-1 : ℂ) ^ j.val) • castAlt (by have := j.isLt; omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
              (wedge (chernForm P (r - 1 - j.val)) (matTrace (matFormPow (scaledCurv P) (j.val + 1))) y)) =
              ((-1 : ℝ) ^ j.val) • castForm (by have := j.isLt; omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
                (wedge (chernForm P (r - 1 - j.val)) (matTrace (matFormPow (scaledCurv P) (j.val + 1)))) := by
            ext y v; simp [castForm, Complex.real_smul]
          rw [hsign]
          have hs := (contDiffOn_const (c := (-1 : ℝ) ^ j.val)).smul
            (castForm_isSmoothOn (by have := j.isLt; omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
              (wedge_isSmoothOn h1s h2s))
          exact (hs.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
        have hsum_d : ∀ (s : Finset (Fin r)),
            extDeriv (fun y => ∑ j ∈ s, ((-1 : ℂ) ^ j.val) • castAlt (by have := j.isLt; omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
              (wedge (chernForm P (r - 1 - j.val)) (matTrace (matFormPow (scaledCurv P) (j.val + 1))) y)) x = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            exact extDeriv_zero_form x
          | insert a s ha ihs =>
            simp only [Finset.sum_insert ha]
            have hda := hdiff_j a
            have hds : DifferentiableAt ℝ (fun y => ∑ j ∈ s,
                ((-1 : ℂ) ^ j.val) • castAlt (by have := j.isLt; omega : 2 * (r - 1 - j.val) + 2 * (j.val + 1) = 2 * r)
                  (wedge (chernForm P (r - 1 - j.val)) (matTrace (matFormPow (scaledCurv P) (j.val + 1))) y)) x :=
              DifferentiableAt.fun_sum (fun j _ => hdiff_j j)
            change _root_.extDeriv _ x = 0
            rw [_root_.extDeriv_fun_add hda hds]
            change extDeriv _ x + extDeriv _ x = 0
            rw [hterm a, ihs, add_zero]
        exact hsum_d Finset.univ
      have hEq : (r : ℂ) • extDeriv (chernForm P r) x = 0 := by
        rw [← hL]
        change _root_.extDeriv _ x = 0
        rw [hev.extDeriv_eq]
        exact hR
      have hrne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      ext v
      have hv := congrArg (· v) hEq
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_left hrne

/-! ### Theorem 3: Vanishing above rank -/

set_option maxHeartbeats 400000 in
theorem chernForm_eq_zero_of_rank_lt {Ω : Set E} {N : ℕ}
    {P : E → Matrix (Fin N) (Fin N) ℂ}
    (_hΩ : IsOpen Ω) (_hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω)
    (hproj : ∀ x ∈ Ω, P x * P x = P x)
    {x : E} (hx : x ∈ Ω)
    (hHerm : (P x).IsHermitian) {rank r : ℕ}
    (htrace : Matrix.trace (P x) = (rank : ℂ)) (hlt : rank < r) :
    chernForm P r x = 0 := by
  -- Spectral theorem for Hermitian projection P x: P x = U * diagonal d * Uᴴ with d i ∈ {0, 1}
  let U : Matrix (Fin N) (Fin N) ℂ := (hHerm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  let Uinv : Matrix (Fin N) (Fin N) ℂ := star U
  let d : Fin N → ℝ := hHerm.eigenvalues
  have hUUinv : U * Uinv = 1 := Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2
  have hUinvU : Uinv * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2
  have hspec : P x = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uinv := by
    have h := hHerm.spectral_theorem
    simpa [U, Uinv, d, Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal,
      Function.comp_def] using h
  -- Each eigenvalue d i is 0 or 1 since (P x)^2 = P x
  have hd01 : ∀ i : Fin N, d i = 0 ∨ d i = 1 := by
    have hsq : Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ)) =
        Matrix.diagonal (fun i => (d i : ℂ)) := by
      have h1 : Uinv * (P x * P x) * U = Uinv * P x * U := by rw [hproj x hx]
      rw [hspec] at h1
      have hL : Uinv * (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uinv *
          (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uinv)) * U =
          Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ)) := by
        simp only [Matrix.mul_assoc]
        have : Uinv * U = 1 := hUinvU
        calc Uinv * (U * (Matrix.diagonal (fun i => (d i : ℂ)) * (Uinv * (U * (Matrix.diagonal (fun i => (d i : ℂ)) * (Uinv * U))))))
            = (Uinv * U) * (Matrix.diagonal (fun i => (d i : ℂ)) * ((Uinv * U) * (Matrix.diagonal (fun i => (d i : ℂ)) * (Uinv * U)))) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ)) := by
              rw [this]; simp
      have hR : Uinv * (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uinv) * U =
          Matrix.diagonal (fun i => (d i : ℂ)) := by
        calc Uinv * (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uinv) * U
            = (Uinv * U) * Matrix.diagonal (fun i => (d i : ℂ)) * (Uinv * U) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (d i : ℂ)) := by rw [hUinvU]; simp
      rw [hL, hR] at h1; exact h1
    intro i
    have hi := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) hsq
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hi
    have hreal : d i * d i = d i := by exact_mod_cast hi
    have : d i * (d i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  -- Support S = {i | d i = 1} has cardinality = rank
  let S : Finset (Fin N) := Finset.univ.filter (fun i => d i = 1)
  have hScard : S.card = rank := by
    have htr : Matrix.trace (P x) = ∑ i : Fin N, (d i : ℂ) := by
      rw [hspec, Matrix.trace_mul_cycle, hUinvU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr] at htrace
    have hsum_S : ∑ i : Fin N, (d i : ℂ) = (S.card : ℂ) := by
      have h1 : ∀ i : Fin N, (d i : ℂ) = if d i = 1 then 1 else 0 := by
        intro i; rcases hd01 i with h0 | h1
        · simp [h0]
        · simp [h1]
      simp_rw [h1, Finset.sum_boole]
      rfl
    rw [hsum_S] at htrace
    exact_mod_cast htrace
  -- Conjugate curvMatAlg P x by U in EvenFormAlg E
  let φ : ℂ →+* EvenFormAlg E := algebraMap ℂ (EvenFormAlg E)
  let UA : Matrix (Fin N) (Fin N) (EvenFormAlg E) := φ.mapMatrix U
  let UinvA : Matrix (Fin N) (Fin N) (EvenFormAlg E) := φ.mapMatrix Uinv
  have hU_mul : UA * UinvA = 1 := by
    change φ.mapMatrix U * φ.mapMatrix Uinv = 1
    rw [← map_mul, hUUinv, map_one]
  have hU_mul' : UinvA * UA = 1 := by
    change φ.mapMatrix Uinv * φ.mapMatrix U = 1
    rw [← map_mul, hUinvU, map_one]
  let M' : Matrix (Fin N) (Fin N) (EvenFormAlg E) := UinvA * curvMatAlg P x * UA
  -- Show det(1 + curvMatAlg P x) = det(1 + M')
  have hdet_eq : totalChernAlg P x = ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + M').det := by
    rw [totalChernAlg]
    have hconj : (1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + curvMatAlg P x =
        UA * ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + M') * UinvA := by
      calc (1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + curvMatAlg P x
          = UA * UinvA + (UA * UinvA) * curvMatAlg P x * (UA * UinvA) := by
            rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
        _ = UA * UinvA + UA * (UinvA * curvMatAlg P x * UA) * UinvA := by
            simp only [Matrix.mul_assoc]
        _ = UA * ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + M') * UinvA := by
            simp only [M', mul_add, add_mul, Matrix.mul_one]
    rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_comm (UA.det * _), ← mul_assoc,
      ← Matrix.det_mul, hU_mul', Matrix.det_one, one_mul]
  -- Since P x * F_P x = F_P x and F_P x * P x = F_P x, M' i j = 0 whenever i ∉ S or j ∉ S!
  have hM'_hom : ∀ i j k, k ≠ 1 → (M' i j).coeff k = 0 := by
    intro i j k hk
    simp only [M', Matrix.mul_apply, UA, UinvA, RingHom.mapMatrix_apply, Matrix.map_apply]
    have hsc : ∀ (s : Finset (Fin N)) (g : Fin N → EvenFormAlg E),
        (∑ a ∈ s, g a).coeff k = ∑ a ∈ s, (g a).coeff k := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
    rw [hsc]
    apply Finset.sum_eq_zero; intro b _
    rw [Finset.sum_mul, hsc]
    apply Finset.sum_eq_zero; intro a _
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp [curvMatAlg, EvenFormAlg.ofTwoForm, hk]
  have hM'_zero : ∀ i j : Fin N, i ∉ S → M' i j = 0 := by
    intro i j hi
    have hdi : d i = 0 := by
      rcases hd01 i with h0 | h1
      · exact h0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hi
    -- Use D * M' = M' where D = diagonal d
    have hP_left : φ.mapMatrix (P x) * curvMatAlg P x = curvMatAlg P x := by
      have hPL := projCurv_mul_P_left hproj x hx
      ext a b k v
      by_cases hk : k = 1
      · subst hk
        simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
        have hsc : (∑ c : Fin N, φ (P x a c) * curvMatAlg P x c b).coeff 1 =
            ∑ c : Fin N, (P x a c) • matFormEntry (scaledCurv P) c b x := by
          have : ∀ (s : Finset (Fin N)) (g : Fin N → EvenFormAlg E),
              (∑ c ∈ s, g c).coeff 1 = ∑ c ∈ s, (g c).coeff 1 := by
            intro s g; induction s using Finset.induction_on with
            | empty => simp
            | insert c s hc ihs => simp [Finset.sum_insert hc, ihs]
          rw [this]
          apply Finset.sum_congr rfl; intro c _
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, EvenFormAlg.smul_coeff]
          simp [curvMatAlg, EvenFormAlg.ofTwoForm]
        rw [hsc]
        have hPL' := congrArg (fun α => α v a b) hPL
        simp only [matMulLeft, matFormOfEntries_apply, ContinuousAlternatingMap.sum_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, matFormEntry_apply] at hPL'
        simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, matFormEntry_scaledCurv, curvMatAlg, Matrix.of_apply, EvenFormAlg.ofTwoForm,
          ↓reduceDIte, castAlt_rfl, matFormEntry_apply]
        rw [← hPL']
        simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
      · have h0 : (φ.mapMatrix (P x) * curvMatAlg P x) a b =
            ∑ c : Fin N, (P x a c) • curvMatAlg P x c b := by
          simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
          apply Finset.sum_congr rfl; intro c _
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        rw [h0]
        have hsc : ∀ (s : Finset (Fin N)), (∑ c ∈ s, (P x a c) • curvMatAlg P x c b).coeff k =
            ∑ c ∈ s, (P x a c) • (curvMatAlg P x c b).coeff k := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert c s hc ihs => simp [Finset.sum_insert hc, ihs]
        rw [hsc]; simp [curvMatAlg, EvenFormAlg.ofTwoForm, hk]
    have hD_M' : (Matrix.diagonal (fun m => φ (d m : ℂ))) * M' = M' := by
      have hdiag : φ.mapMatrix (Matrix.diagonal (fun m => (d m : ℂ))) =
          Matrix.diagonal (fun m => φ (d m : ℂ)) := by
        ext a b; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal, Matrix.of_apply]
        split_ifs <;> simp
      have hspecA : φ.mapMatrix (P x) = UA * Matrix.diagonal (fun m => φ (d m : ℂ)) * UinvA := by
        rw [hspec, map_mul, map_mul, hdiag]
      calc Matrix.diagonal (fun m => φ (d m : ℂ)) * M'
          = (UinvA * UA) * Matrix.diagonal (fun m => φ (d m : ℂ)) * (UinvA * curvMatAlg P x * UA) := by
            rw [hU_mul', Matrix.one_mul]
        _ = UinvA * ((UA * Matrix.diagonal (fun m => φ (d m : ℂ)) * UinvA) * curvMatAlg P x) * UA := by
            simp only [Matrix.mul_assoc]
        _ = UinvA * (φ.mapMatrix (P x) * curvMatAlg P x) * UA := by rw [← hspecA]
        _ = M' := by rw [hP_left]
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) (EvenFormAlg E) => M i j) hD_M'
    simp only [Matrix.diagonal_mul, hdi, Complex.ofReal_zero, map_zero, zero_mul] at hij
    exact hij.symm
  -- Now expand det(1 + M') = ∑ σ, sgn(σ) ∏ i, (1 + M') (σ i) i and show every term has coeff r = 0!
  rw [chernForm, hdet_eq, Matrix.det_apply]
  have hsum_c : (∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ •
      ∏ i : Fin N, ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + M') (σ i) i).coeff r =
      ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) •
        (∏ i : Fin N, ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + M') (σ i) i).coeff r := by
    induction (Finset.univ : Finset (Equiv.Perm (Fin N))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ihs =>
      simp only [Finset.sum_insert ha, EvenFormAlg.add_coeff, ihs]
      congr 1; rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h | h <;> simp [h]
  rw [hsum_c]
  apply Finset.sum_eq_zero; intro σ _
  -- Degree bound: product of factors with deg ≤ d_i has coeff k = 0 for k > ∑ d_i
  have hdeg_prod : ∀ {ι : Type} (t : Finset ι) (f : ι → EvenFormAlg E),
      (∀ a ∈ t, ∀ k, 1 < k → (f a).coeff k = 0) →
      ∀ k, t.card < k → (∏ a ∈ t, f a).coeff k = 0 := by
    classical
    intro ι t f hf
    induction t using Finset.induction_on with
    | empty =>
      intro k hk
      simp only [Finset.prod_empty, Finset.card_empty] at hk ⊢
      simp [EvenFormAlg.one_coeff, hk.ne']
    | insert a t ha iht =>
      intro k hk
      rw [Finset.card_insert_of_notMem ha] at hk
      rw [Finset.prod_insert ha, EvenFormAlg.mul_coeff]
      apply Finset.sum_eq_zero; intro idx _
      by_cases h1 : 1 < idx.val
      · rw [hf a (Finset.mem_insert_self a t) idx.val h1, wedgeAlt_zero_left, castAlt_zero]
      · have h2 : t.card < k - idx.val := by omega
        rw [iht (fun b hb => hf b (Finset.mem_insert_of_mem hb)) (k - idx.val) h2,
          wedgeAlt_zero_right, castAlt_zero]
  -- Split ∏ i ∈ univ into ∏ i ∈ S and ∏ i ∈ Sᶜ
  have hterm0 : (∏ i : Fin N, ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + M') (σ i) i).coeff r = 0 := by
    by_cases hfix : ∀ i : Fin N, σ i ∉ S → σ i = i
    · -- Every factor with σ i ∉ S is just 1!
      have hcompl : ∀ i ∈ (Finset.univ.filter (fun i : Fin N => σ i ∈ S))ᶜ,
          ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + M') (σ i) i = 1 := by
        intro i hi
        have hnot : σ i ∉ S := by simpa using hi
        have heq : σ i = i := hfix i hnot
        rw [Matrix.add_apply, hM'_zero (σ i) i hnot, add_zero, Matrix.one_apply]; simp [heq]
      let T : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => σ i ∈ S)
      have hTcard : T.card = S.card := by
        refine Finset.card_bij (fun i _ => σ i)
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun i₁ _ i₂ _ h => σ.injective h)
          (fun j hj => ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, by simp⟩)
      have hprod_eq : ∏ i : Fin N, ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + M') (σ i) i =
          ∏ i ∈ T, ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + M') (σ i) i := by
        rw [← Finset.prod_mul_prod_compl T]
        rw [Finset.prod_eq_one hcompl, mul_one]
      rw [hprod_eq]
      have hTlt : T.card < r := by omega
      refine hdeg_prod T (fun i => ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + M') (σ i) i)
        (fun i _ k hk => ?_) r hTlt
      simp only [Matrix.add_apply, Matrix.one_apply, EvenFormAlg.add_coeff]
      have h1 : (if σ i = i then (1 : EvenFormAlg E) else 0).coeff k = 0 := by
        have hk0 : k ≠ 0 := by omega
        split_ifs <;> simp [EvenFormAlg.one_coeff, hk0]
      rw [h1, zero_add, hM'_hom (σ i) i k (by omega)]
    · push Not at hfix
      obtain ⟨i, hi_not, hne⟩ := hfix
      have hfac0 : ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + M') (σ i) i = 0 := by
        rw [Matrix.add_apply, hM'_zero (σ i) i hi_not, add_zero, Matrix.one_apply]; simp [hne]
      have hprod0 : ∏ j : Fin N, ((1 : Matrix (Fin N) (Fin N) (EvenFormAlg E)) + M') (σ j) j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hfac0
      rw [hprod0, EvenFormAlg.zero_coeff]
  rw [hterm0]; ext v; simp

/-! ### Theorem 4: Block-diagonal multiplicativity -/

/-- Block-diagonal combination of two square matrix-valued maps `P` and `Q`. -/
def blockDiagMat {N₁ N₂ : ℕ}
    (P : E → Matrix (Fin N₁) (Fin N₁) ℂ) (Q : E → Matrix (Fin N₂) (Fin N₂) ℂ) :
    E → Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ :=
  fun x => (Matrix.fromBlocks (P x) 0 0 (Q x)).reindex finSumFinEquiv finSumFinEquiv

lemma contDiffOn_blockDiagMat {Ω : Set E} {N₁ N₂ : ℕ}
    {P : E → Matrix (Fin N₁) (Fin N₁) ℂ} {Q : E → Matrix (Fin N₂) (Fin N₂) ℂ}
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P Ω) (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (blockDiagMat P Q) Ω := by
  let L : (Matrix (Fin N₁) (Fin N₁) ℂ × Matrix (Fin N₂) (Fin N₂) ℂ) →L[ℝ]
      Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun pq => (Matrix.fromBlocks pq.1 0 0 pq.2).reindex finSumFinEquiv finSumFinEquiv
        map_add' := fun pq₁ pq₂ => by
          ext i j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
          cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
        map_smul' := fun c pq => by
          ext i j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
          cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp }
      1 (fun pq => by
        rw [one_mul]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg pq)).2 (fun i =>
          (pi_norm_le_iff_of_nonneg (norm_nonneg pq)).2 (fun j => ?_))
        change ‖(Matrix.fromBlocks pq.1 0 0 pq.2) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)‖ ≤ ‖pq‖
        rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂
        · simp only [Matrix.fromBlocks_apply₁₁]
          exact ((norm_le_pi_norm (pq.1 i₁) j₁).trans (norm_le_pi_norm pq.1 i₁)).trans (le_max_left _ _)
        · simp [norm_nonneg]
        · simp [norm_nonneg]
        · simp only [Matrix.fromBlocks_apply₂₂]
          exact ((norm_le_pi_norm (pq.2 i₂) j₂).trans (norm_le_pi_norm pq.2 i₂)).trans (le_max_right _ _))
  exact L.contDiff.comp_contDiffOn (hP.prodMk hQ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma blockDiagMat_mul {N₁ N₂ : ℕ}
    (P : E → Matrix (Fin N₁) (Fin N₁) ℂ) (Q : E → Matrix (Fin N₂) (Fin N₂) ℂ) (x : E) :
    blockDiagMat P Q x * blockDiagMat P Q x = blockDiagMat (fun y => P y * P y) (fun y => Q y * Q y) x := by
  simp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem chernForm_blockDiag {N₁ N₂ : ℕ}
    (P : E → Matrix (Fin N₁) (Fin N₁) ℂ) (Q : E → Matrix (Fin N₂) (Fin N₂) ℂ)
    (r : ℕ) (x : E) :
    chernForm (blockDiagMat P Q) r x =
      ∑ i : Fin (r + 1),
        castAlt (by have := i.isLt; omega : 2 * i.val + 2 * (r - i.val) = 2 * r)
          (wedge (chernForm P i.val) (chernForm Q (r - i.val)) x) := by
  -- Show totalChernAlg (blockDiagMat P Q) x = totalChernAlg P x * totalChernAlg Q x!
  have htot : totalChernAlg (blockDiagMat P Q) x = totalChernAlg P x * totalChernAlg Q x := by
    have hcurv : curvMatAlg (blockDiagMat P Q) x =
        (Matrix.fromBlocks (curvMatAlg P x) 0 0 (curvMatAlg Q x)).reindex finSumFinEquiv finSumFinEquiv := by
      -- First check matExtDeriv (blockDiagMat P Q) is block-diagonal
      have hd_entry : ∀ a b : Fin (N₁ + N₂),
          matFormEntry (matExtDeriv (blockDiagMat P Q)) a b =
            match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
            | Sum.inl i₁, Sum.inl j₁ => matFormEntry (matExtDeriv P) i₁ j₁
            | Sum.inr i₂, Sum.inr j₂ => matFormEntry (matExtDeriv Q) i₂ j₂
            | _, _ => fun _ => 0 := by
        intro a b
        cases ha : finSumFinEquiv.symm a with
        | inl i₁ =>
          cases hb : finSumFinEquiv.symm b with
          | inl j₁ =>
            have h0 : matFormEntry (matZeroForm (blockDiagMat P Q)) a b = matFormEntry (matZeroForm P) i₁ j₁ := by
              ext y v; simp [matFormEntry_matZeroForm, blockDiagMat, Matrix.reindex_apply,
                Matrix.submatrix_apply, ha, hb]
            change extDeriv (matFormEntry (matZeroForm (blockDiagMat P Q)) a b) = _
            rw [h0]; rfl
          | inr j₂ =>
            have h0 : matFormEntry (matZeroForm (blockDiagMat P Q)) a b = fun _ => 0 := by
              ext y v; simp [matFormEntry_matZeroForm, blockDiagMat, Matrix.reindex_apply,
                Matrix.submatrix_apply, ha, hb]
            change extDeriv (matFormEntry (matZeroForm (blockDiagMat P Q)) a b) = fun _ => 0
            rw [h0]; ext y v; exact congrArg (· v) (extDeriv_zero_form y)
        | inr i₂ =>
          cases hb : finSumFinEquiv.symm b with
          | inl j₁ =>
            have h0 : matFormEntry (matZeroForm (blockDiagMat P Q)) a b = fun _ => 0 := by
              ext y v; simp [matFormEntry_matZeroForm, blockDiagMat, Matrix.reindex_apply,
                Matrix.submatrix_apply, ha, hb]
            change extDeriv (matFormEntry (matZeroForm (blockDiagMat P Q)) a b) = fun _ => 0
            rw [h0]; ext y v; exact congrArg (· v) (extDeriv_zero_form y)
          | inr j₂ =>
            have h0 : matFormEntry (matZeroForm (blockDiagMat P Q)) a b = matFormEntry (matZeroForm Q) i₂ j₂ := by
              ext y v; simp [matFormEntry_matZeroForm, blockDiagMat, Matrix.reindex_apply,
                Matrix.submatrix_apply, ha, hb]
            change extDeriv (matFormEntry (matZeroForm (blockDiagMat P Q)) a b) = _
            rw [h0]; rfl
      -- Hence scaledCurv (blockDiagMat P Q) is block-diagonal
      have hsc_entry : ∀ a b : Fin (N₁ + N₂),
          matFormEntry (scaledCurv (blockDiagMat P Q)) a b x =
            match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
            | Sum.inl i₁, Sum.inl j₁ => matFormEntry (scaledCurv P) i₁ j₁ x
            | Sum.inr i₂, Sum.inr j₂ => matFormEntry (scaledCurv Q) i₂ j₂ x
            | _, _ => 0 := by
        intro a b
        rw [matFormEntry_scaledCurv, projCurv, matFormEntry_matMulLeft]
        have hsum_split : ∀ f : Fin (N₁ + N₂) → ContinuousAlternatingMap ℝ E ℂ (Fin 2),
            ∑ c : Fin (N₁ + N₂), f c =
              (∑ c₁ : Fin N₁, f (finSumFinEquiv (Sum.inl c₁))) +
              (∑ c₂ : Fin N₂, f (finSumFinEquiv (Sum.inr c₂))) := fun f => by
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        cases ha : finSumFinEquiv.symm a with
        | inl i₁ =>
          cases hb : finSumFinEquiv.symm b with
          | inl j₁ =>
            dsimp only []
            rw [matFormEntry_scaledCurv, projCurv, matFormEntry_matMulLeft]
            congr 1; rw [hsum_split]
            have hR0 : ∑ c₂ : Fin N₂, blockDiagMat P Q x a (finSumFinEquiv (Sum.inr c₂)) •
                matFormEntry (matWedge (matExtDeriv (blockDiagMat P Q)) (matExtDeriv (blockDiagMat P Q)))
                  (finSumFinEquiv (Sum.inr c₂)) b x = 0 := by
              apply Finset.sum_eq_zero; intro c₂ _
              have h0 : blockDiagMat P Q x a (finSumFinEquiv (Sum.inr c₂)) = 0 := by
                simp [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply, ha]
              rw [h0]; ext v; simp
            rw [hR0, add_zero]
            apply Finset.sum_congr rfl; intro c₁ _
            have hP_ac : blockDiagMat P Q x a (finSumFinEquiv (Sum.inl c₁)) = P x i₁ c₁ := by
              simp [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply, ha]
            rw [hP_ac]; congr 1
            rw [matFormEntry_matWedge, matFormEntry_matWedge, hsum_split]
            have hW0 : ∑ k₂ : Fin N₂, wedge (matFormEntry (matExtDeriv (blockDiagMat P Q))
                (finSumFinEquiv (Sum.inl c₁)) (finSumFinEquiv (Sum.inr k₂)))
                (matFormEntry (matExtDeriv (blockDiagMat P Q)) (finSumFinEquiv (Sum.inr k₂)) b) x = 0 := by
              apply Finset.sum_eq_zero; intro k₂ _
              rw [hd_entry]; simp [wedge]
            rw [hW0, add_zero]
            apply Finset.sum_congr rfl; intro k₁ _
            rw [hd_entry, hd_entry]; simp [hb]
          | inr j₂ =>
            rw [hsum_split]
            have hL0 : ∑ c₁ : Fin N₁, blockDiagMat P Q x a (finSumFinEquiv (Sum.inl c₁)) •
                matFormEntry (matWedge (matExtDeriv (blockDiagMat P Q)) (matExtDeriv (blockDiagMat P Q)))
                  (finSumFinEquiv (Sum.inl c₁)) b x = 0 := by
              apply Finset.sum_eq_zero; intro c₁ _
              rw [matFormEntry_matWedge, hsum_split]
              have h1 : ∑ k₁ : Fin N₁, wedge (matFormEntry (matExtDeriv (blockDiagMat P Q))
                  (finSumFinEquiv (Sum.inl c₁)) (finSumFinEquiv (Sum.inl k₁)))
                  (matFormEntry (matExtDeriv (blockDiagMat P Q)) (finSumFinEquiv (Sum.inl k₁)) b) x = 0 := by
                apply Finset.sum_eq_zero; intro k₁ _
                rw [hd_entry (finSumFinEquiv (Sum.inl k₁)) b]; simp [hb, wedge]
              have h2 : ∑ k₂ : Fin N₂, wedge (matFormEntry (matExtDeriv (blockDiagMat P Q))
                  (finSumFinEquiv (Sum.inl c₁)) (finSumFinEquiv (Sum.inr k₂)))
                  (matFormEntry (matExtDeriv (blockDiagMat P Q)) (finSumFinEquiv (Sum.inr k₂)) b) x = 0 := by
                apply Finset.sum_eq_zero; intro k₂ _
                rw [hd_entry (finSumFinEquiv (Sum.inl c₁)) (finSumFinEquiv (Sum.inr k₂))]; simp [wedge]
              rw [h1, h2, add_zero]; ext v; simp
            have hR0 : ∑ c₂ : Fin N₂, blockDiagMat P Q x a (finSumFinEquiv (Sum.inr c₂)) •
                matFormEntry (matWedge (matExtDeriv (blockDiagMat P Q)) (matExtDeriv (blockDiagMat P Q)))
                  (finSumFinEquiv (Sum.inr c₂)) b x = 0 := by
              apply Finset.sum_eq_zero; intro c₂ _
              have h0 : blockDiagMat P Q x a (finSumFinEquiv (Sum.inr c₂)) = 0 := by
                simp [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply, ha]
              rw [h0]; ext v; simp
            dsimp only []
            rw [hL0, hR0, add_zero]; ext v; simp
        | inr i₂ =>
          cases hb : finSumFinEquiv.symm b with
          | inl j₁ =>
            rw [hsum_split]
            have hL0 : ∑ c₁ : Fin N₁, blockDiagMat P Q x a (finSumFinEquiv (Sum.inl c₁)) •
                matFormEntry (matWedge (matExtDeriv (blockDiagMat P Q)) (matExtDeriv (blockDiagMat P Q)))
                  (finSumFinEquiv (Sum.inl c₁)) b x = 0 := by
              apply Finset.sum_eq_zero; intro c₁ _
              have h0 : blockDiagMat P Q x a (finSumFinEquiv (Sum.inl c₁)) = 0 := by
                simp [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply, ha]
              rw [h0]; ext v; simp
            have hR0 : ∑ c₂ : Fin N₂, blockDiagMat P Q x a (finSumFinEquiv (Sum.inr c₂)) •
                matFormEntry (matWedge (matExtDeriv (blockDiagMat P Q)) (matExtDeriv (blockDiagMat P Q)))
                  (finSumFinEquiv (Sum.inr c₂)) b x = 0 := by
              apply Finset.sum_eq_zero; intro c₂ _
              rw [matFormEntry_matWedge, hsum_split]
              have h1 : ∑ k₁ : Fin N₁, wedge (matFormEntry (matExtDeriv (blockDiagMat P Q))
                  (finSumFinEquiv (Sum.inr c₂)) (finSumFinEquiv (Sum.inl k₁)))
                  (matFormEntry (matExtDeriv (blockDiagMat P Q)) (finSumFinEquiv (Sum.inl k₁)) b) x = 0 := by
                apply Finset.sum_eq_zero; intro k₁ _
                rw [hd_entry (finSumFinEquiv (Sum.inr c₂)) (finSumFinEquiv (Sum.inl k₁))]; simp [wedge]
              have h2 : ∑ k₂ : Fin N₂, wedge (matFormEntry (matExtDeriv (blockDiagMat P Q))
                  (finSumFinEquiv (Sum.inr c₂)) (finSumFinEquiv (Sum.inr k₂)))
                  (matFormEntry (matExtDeriv (blockDiagMat P Q)) (finSumFinEquiv (Sum.inr k₂)) b) x = 0 := by
                apply Finset.sum_eq_zero; intro k₂ _
                rw [hd_entry (finSumFinEquiv (Sum.inr k₂)) b]; simp [hb, wedge]
              rw [h1, h2, add_zero]; ext v; simp
            dsimp only []
            rw [hL0, hR0, add_zero]; ext v; simp
          | inr j₂ =>
            dsimp only []
            rw [matFormEntry_scaledCurv, projCurv, matFormEntry_matMulLeft]
            congr 1; rw [hsum_split]
            have hL0 : ∑ c₁ : Fin N₁, blockDiagMat P Q x a (finSumFinEquiv (Sum.inl c₁)) •
                matFormEntry (matWedge (matExtDeriv (blockDiagMat P Q)) (matExtDeriv (blockDiagMat P Q)))
                  (finSumFinEquiv (Sum.inl c₁)) b x = 0 := by
              apply Finset.sum_eq_zero; intro c₁ _
              have h0 : blockDiagMat P Q x a (finSumFinEquiv (Sum.inl c₁)) = 0 := by
                simp [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply, ha]
              rw [h0]; ext v; simp
            rw [hL0, zero_add]
            apply Finset.sum_congr rfl; intro c₂ _
            have hQ_ac : blockDiagMat P Q x a (finSumFinEquiv (Sum.inr c₂)) = Q x i₂ c₂ := by
              simp [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply, ha]
            rw [hQ_ac]; congr 1
            rw [matFormEntry_matWedge, matFormEntry_matWedge, hsum_split]
            have hW0 : ∑ k₁ : Fin N₁, wedge (matFormEntry (matExtDeriv (blockDiagMat P Q))
                (finSumFinEquiv (Sum.inr c₂)) (finSumFinEquiv (Sum.inl k₁)))
                (matFormEntry (matExtDeriv (blockDiagMat P Q)) (finSumFinEquiv (Sum.inl k₁)) b) x = 0 := by
              apply Finset.sum_eq_zero; intro k₁ _
              rw [hd_entry]; simp [wedge]
            rw [hW0, zero_add]
            apply Finset.sum_congr rfl; intro k₂ _
            rw [hd_entry, hd_entry]; simp [hb]
      ext a b
      simp only [curvMatAlg, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, hsc_entry]
      cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;>
        simp [Matrix.fromBlocks, EvenFormAlg.ofTwoForm]
    rw [totalChernAlg, totalChernAlg, totalChernAlg, hcurv]
    have h1 : (1 : Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) (EvenFormAlg E)) =
        (Matrix.fromBlocks (1 : Matrix (Fin N₁) (Fin N₁) (EvenFormAlg E)) 0 0
          (1 : Matrix (Fin N₂) (Fin N₂) (EvenFormAlg E))).reindex finSumFinEquiv finSumFinEquiv := by
      ext a b
      simp only [Matrix.one_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases ha : finSumFinEquiv.symm a with
      | inl i₁ =>
        cases hb : finSumFinEquiv.symm b with
        | inl j₁ =>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
          have : a = b ↔ i₁ = j₁ := by
            rw [← finSumFinEquiv.symm.injective.eq_iff, ha, hb]; simp
          simp [this]
        | inr j₂ =>
          have : a ≠ b := fun h => by rw [h, hb] at ha; exact absurd ha (by simp)
          simp [this]
      | inr i₂ =>
        cases hb : finSumFinEquiv.symm b with
        | inl j₁ =>
          have : a ≠ b := fun h => by rw [h, hb] at ha; exact absurd ha (by simp)
          simp [this]
        | inr j₂ =>
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
          have : a = b ↔ i₂ = j₂ := by
            rw [← finSumFinEquiv.symm.injective.eq_iff, ha, hb]; simp
          simp [this]
    rw [h1]
    have hadd : (Matrix.fromBlocks (1 : Matrix (Fin N₁) (Fin N₁) (EvenFormAlg E)) 0 0 1).reindex finSumFinEquiv finSumFinEquiv +
        (Matrix.fromBlocks (curvMatAlg P x) 0 0 (curvMatAlg Q x)).reindex finSumFinEquiv finSumFinEquiv =
        (Matrix.fromBlocks (1 + curvMatAlg P x) 0 0 (1 + curvMatAlg Q x)).reindex finSumFinEquiv finSumFinEquiv := by
      ext a b
      simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> simp [Matrix.fromBlocks]
    rw [hadd, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  rw [chernForm, htot, EvenFormAlg.mul_coeff]
  rfl

/-! ### Theorem 5: Homotopy / Transgression with Pullback Naturality -/

/-- Canonical Chern–Weil transgression `(2r - 1)`-form for a homotopy `H : ℝ × E → M_N(ℂ)`
with `r ≥ 1`, defined via fiber integration `∫ t in 0..1, ι_{∂/∂t} (chernForm H r)`. -/
noncomputable def chernTransgression {N : ℕ}
    (H : ℝ × E → Matrix (Fin N) (Fin N) ℂ) (r : ℕ) (hr : 1 ≤ r) : Form E (2 * r - 1) :=
  fiberIntegral (castForm (by omega : 2 * r = (2 * r - 1) + 1) (chernForm H r))

theorem chernTransgression_isSmoothOn [FiniteDimensional ℝ E] {N : ℕ}
    {I_open : Set ℝ} {Ω : Set E} (hI : IsOpen I_open) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ I_open)
    (hΩ : IsOpen Ω) {H : ℝ × E → Matrix (Fin N) (Fin N) ℂ}
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (I_open ×ˢ Ω)) (r : ℕ) (hr : 1 ≤ r) :
    IsSmoothFormOn Ω (chernTransgression H r hr) :=
  fiberIntegral_isSmoothOn hI hIcc hΩ
    (castForm_isSmoothOn _ (chernForm_isSmoothOn (hI.prod hΩ) hH r))

/-- Exact pullback naturality of `chernTransgression`. -/
theorem chernTransgression_pullback {N : ℕ}
    {I_open : Set ℝ} {Ω' : Set E'} {Ω : Set E}
    (hI : IsOpen I_open) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ I_open)
    (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω)
    {f : E' → E} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω') (hmaps : MapsTo f Ω' Ω)
    {H : ℝ × E → Matrix (Fin N) (Fin N) ℂ}
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (I_open ×ˢ Ω)) (r : ℕ) (hr : 1 ≤ r) :
    ∀ x' ∈ Ω', pullbackForm f (chernTransgression H r hr) x' =
      chernTransgression (H ∘ Prod.map id f) r hr x' := by
  intro x' hx'
  have hω : IsSmoothFormOn (I_open ×ˢ Ω)
      (castForm (by omega : 2 * r = (2 * r - 1) + 1) (chernForm H r)) :=
    castForm_isSmoothOn _ (chernForm_isSmoothOn (hI.prod hΩ) hH r)
  have hf_diff : DifferentiableAt ℝ f x' :=
    (hf.contDiffAt (hΩ'.mem_nhds hx')).differentiableAt (by simp)
  rw [chernTransgression, ← fiberIntegral_pullback f _ hIcc hω (hmaps hx') hf_diff]
  rw [chernTransgression, fiberIntegral, fiberIntegral]
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hmap_prod : MapsTo (Prod.map (id : ℝ → ℝ) f) (I_open ×ˢ Ω') (I_open ×ˢ Ω) :=
    fun p hp => ⟨hp.1, hmaps hp.2⟩
  have hf_prod : ContDiffOn ℝ (⊤ : ℕ∞) (Prod.map (id : ℝ → ℝ) f) (I_open ×ˢ Ω') :=
    contDiffOn_fst.prodMk (hf.comp contDiffOn_snd (fun p hp => hp.2))
  have hpb := chernForm_pullback (hI.prod hΩ') (hI.prod hΩ) hf_prod hmap_prod hH r (t, x') ⟨hIcc ht, hx'⟩
  simp only [sliceContract]
  congr 1
  ext v
  simp only [pullbackForm, castForm, castAlt_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg (· (v ∘ finCongr (by omega))) hpb

/-- Homotopy / Transgression theorem: for a smooth homotopy of projections `H` on `I_open ×ˢ Ω`
and any `r ≥ 1`, `chernForm H_1 r - chernForm H_0 r = extDeriv (chernTransgression H r)`. -/
theorem chernForm_homotopy_exact [FiniteDimensional ℝ E] {N : ℕ}
    {I_open : Set ℝ} {Ω : Set E} (hI : IsOpen I_open) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ I_open)
    (hΩ : IsOpen Ω) {H : ℝ × E → Matrix (Fin N) (Fin N) ℂ}
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (I_open ×ˢ Ω))
    (hproj : ∀ p ∈ I_open ×ˢ Ω, H p * H p = H p)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ x ∈ Ω, chernForm (fun y => H (1, y)) r x - chernForm (fun y => H (0, y)) r x =
      castAlt (by omega : (2 * r - 1) + 1 = 2 * r) (extDeriv (chernTransgression H r hr) x) := by
  intro x hx
  let ω : Form (ℝ × E) ((2 * r - 1) + 1) :=
    castForm (by omega : 2 * r = (2 * r - 1) + 1) (chernForm H r)
  have hω_smooth : IsSmoothFormOn (I_open ×ˢ Ω) ω :=
    castForm_isSmoothOn _ (chernForm_isSmoothOn (hI.prod hΩ) hH r)
  have hω_closed : ∀ p ∈ I_open ×ˢ Ω, extDeriv ω p = 0 := by
    intro p hp
    rw [extDeriv_castForm (Ω := I_open ×ˢ Ω) (by omega) p hp,
      extDeriv_chernForm (hI.prod hΩ) hH hproj r p hp, castAlt_zero]
  have hcartan := extDeriv_fiberIntegral hI hIcc hΩ hω_smooth hω_closed hx
  have hpb1 : pullbackForm (fun y : E => ((1 : ℝ), y)) (chernForm H r) x =
      chernForm (fun y => H (1, y)) r x :=
    chernForm_pullback hΩ (hI.prod hΩ) (contDiffOn_const.prodMk contDiffOn_id)
      (fun y hy => ⟨hIcc (by simp), hy⟩) hH r x hx
  have hpb0 : pullbackForm (fun y : E => ((0 : ℝ), y)) (chernForm H r) x =
      chernForm (fun y => H (0, y)) r x :=
    chernForm_pullback hΩ (hI.prod hΩ) (contDiffOn_const.prodMk contDiffOn_id)
      (fun y hy => ⟨hIcc (by simp), hy⟩) hH r x hx
  rw [chernTransgression, hcartan, castAlt_sub]
  rw [← hpb1, ← hpb0]
  ext v
  simp only [ContinuousAlternatingMap.sub_apply, castAlt_apply, pullbackForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ω, castForm]
  rfl

end BlackadarHandelman.ChernWeil
