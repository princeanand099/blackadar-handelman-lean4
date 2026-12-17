import ChallengeDefs
import BlackadarHandelman.CuntzBasics
import BlackadarHandelman.Quasitraces
import Mathlib.Analysis.Matrix.Spectrum

open scoped ComplexOrder ENNReal NNReal Topology CStarAlgebra Matrix BigOperators

namespace BlackadarHandelman

@[simp] private lemma ofMatrix_eval {m n R : Type*} (M : m → n → R) (i : m) (j : n) :
    CStarMatrix.ofMatrix M i j = M i j := rfl

lemma blockDiag_apply {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {p q : ℕ+} (a : CStarMatrix (Fin p) (Fin p) A) (b : CStarMatrix (Fin q) (Fin q) A)
    (i j : Fin ((p : ℕ) + (q : ℕ))) :
    PosMat.blockDiag a b i j =
      if hi : i.val < p then
        if hj : j.val < p then a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < p then 0
        else b ⟨i.val - p, by have := i.isLt; omega⟩
               ⟨j.val - p, by have := j.isLt; omega⟩ := by
  unfold PosMat.blockDiag
  simp only [ofMatrix_eval]
  by_cases hi : i.val < p
  · by_cases hj : j.val < p
    · rw [dif_pos hi, dif_pos hj]
      have hi' : i = Fin.castAdd (q : ℕ) ⟨i.val, hi⟩ := Fin.ext rfl
      have hj' : j = Fin.castAdd (q : ℕ) ⟨j.val, hj⟩ := Fin.ext rfl
      conv_lhs => rw [hi', hj']
      rw [Fin.addCases_left, Fin.addCases_left]
    · rw [dif_pos hi, dif_neg hj]
      have hi' : i = Fin.castAdd (q : ℕ) ⟨i.val, hi⟩ := Fin.ext rfl
      have hj' : j = Fin.natAdd (p : ℕ) ⟨j.val - p, by have := j.isLt; omega⟩ :=
        Fin.ext (by simp; omega)
      conv_lhs => rw [hi', hj']
      rw [Fin.addCases_left, Fin.addCases_right]
  · by_cases hj : j.val < p
    · rw [dif_neg hi, dif_pos hj]
      have hi' : i = Fin.natAdd (p : ℕ) ⟨i.val - p, by have := i.isLt; omega⟩ :=
        Fin.ext (by simp; omega)
      have hj' : j = Fin.castAdd (q : ℕ) ⟨j.val, hj⟩ := Fin.ext rfl
      conv_lhs => rw [hi', hj']
      rw [Fin.addCases_right, Fin.addCases_left]
    · rw [dif_neg hi, dif_neg hj]
      have hi' : i = Fin.natAdd (p : ℕ) ⟨i.val - p, by have := i.isLt; omega⟩ :=
        Fin.ext (by simp; omega)
      have hj' : j = Fin.natAdd (p : ℕ) ⟨j.val - p, by have := j.isLt; omega⟩ :=
        Fin.ext (by simp; omega)
      conv_lhs => rw [hi', hj']
      rw [Fin.addCases_right, Fin.addCases_right]

/-! ### Section 1: Grassmannian Obstruction and Lemma 5.1 -/

/-- Proposition 3.4 obstruction on `Gr(k, (r k + 1) * k)`: if there exists a continuous map
`x : Gr k n_k → M_{D * n_k, k * n_k}(ℂ)` with `‖x(V)ᴴ * x(V) - diag_k(V.1)‖ < 1/4`
for all `V ∈ Gr k n_k`, then `D ≥ k`. -/
def GrassmannianObstruction (r : ℕ+ → ℕ+) : Prop :=
  ∀ (k : ℕ+) (D : ℕ),
    (∃ x : C(Gr (k : ℕ) (blockDim r k),
        CStarMatrix (Fin (D * blockDim r k)) (Fin ((k : ℕ) * blockDim r k)) ℂ),
      ∀ V : Gr (k : ℕ) (blockDim r k),
        ‖(x V).conjTranspose * (x V) -
          CStarMatrix.ofMatrix (fun i j : Fin ((k : ℕ) * blockDim r k) =>
            if i.val / blockDim r k = j.val / blockDim r k then
              V.1 ⟨i.val % blockDim r k, Nat.mod_lt _ (by unfold blockDim; positivity)⟩
                  ⟨j.val % blockDim r k, Nat.mod_lt _ (by unfold blockDim; positivity)⟩
            else 0)‖ < (1 : ℝ) / 4) →
    (k : ℕ) ≤ D

section Lemma51

/-- Flatten a `p × q` rectangular block matrix of `n × n` complex matrices into a `(p * n) × (q * n)`
complex `CStarMatrix`. -/
private noncomputable def rectBlockFlatten {p q n : ℕ} (hn : 0 < n)
    (M : CStarMatrix (Fin p) (Fin q) (CStarMatrix (Fin n) (Fin n) ℂ)) :
    CStarMatrix (Fin (p * n)) (Fin (q * n)) ℂ :=
  CStarMatrix.ofMatrix fun i j =>
    M ⟨i.val / n, Nat.div_lt_of_lt_mul (mul_comm p n ▸ i.isLt)⟩
      ⟨j.val / n, Nat.div_lt_of_lt_mul (mul_comm q n ▸ j.isLt)⟩
      ⟨i.val % n, Nat.mod_lt _ hn⟩
      ⟨j.val % n, Nat.mod_lt _ hn⟩

private lemma rectBlockFlatten_conjTranspose {p q n : ℕ} (hn : 0 < n)
    (M : CStarMatrix (Fin p) (Fin q) (CStarMatrix (Fin n) (Fin n) ℂ)) :
    (rectBlockFlatten hn M).conjTranspose = rectBlockFlatten hn M.conjTranspose := by
  ext i j
  rfl

private lemma rectBlockFlatten_mul {p q m n : ℕ} (hn : 0 < n)
    (A : CStarMatrix (Fin p) (Fin q) (CStarMatrix (Fin n) (Fin n) ℂ))
    (B : CStarMatrix (Fin q) (Fin m) (CStarMatrix (Fin n) (Fin n) ℂ)) :
    rectBlockFlatten hn A * rectBlockFlatten hn B = rectBlockFlatten hn (A * B) := by
  ext i j
  simp only [CStarMatrix.mul_apply, rectBlockFlatten, ofMatrix_eval]
  let e : Fin q × Fin n ≃ Fin (q * n) :=
    { toFun := fun ⟨r, s⟩ => ⟨r.val * n + s.val, by
        have hr : r.val + 1 ≤ q := r.isLt
        have : r.val * n + s.val < (r.val + 1) * n := by nlinarith [s.isLt]
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right n hr)⟩
      invFun := fun idx =>
        (⟨idx.val / n, Nat.div_lt_of_lt_mul (mul_comm q n ▸ idx.isLt)⟩,
         ⟨idx.val % n, Nat.mod_lt _ hn⟩)
      left_inv := fun ⟨r, s⟩ => by
        ext
        · dsimp
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt s.isLt, zero_add]
        · dsimp
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
      right_inv := fun idx => by
        ext; dsimp; exact Nat.div_add_mod' idx.val n }
  rw [← Fintype.sum_equiv e
    (fun rs : Fin q × Fin n =>
      A ⟨i.val / n, Nat.div_lt_of_lt_mul (mul_comm p n ▸ i.isLt)⟩ rs.1
        ⟨i.val % n, Nat.mod_lt _ hn⟩ rs.2 *
      B rs.1 ⟨j.val / n, Nat.div_lt_of_lt_mul (mul_comm m n ▸ j.isLt)⟩
        rs.2 ⟨j.val % n, Nat.mod_lt _ hn⟩)
    (fun idx : Fin (q * n) =>
      A ⟨i.val / n, Nat.div_lt_of_lt_mul (mul_comm p n ▸ i.isLt)⟩
        ⟨idx.val / n, Nat.div_lt_of_lt_mul (mul_comm q n ▸ idx.isLt)⟩
        ⟨i.val % n, Nat.mod_lt _ hn⟩ ⟨idx.val % n, Nat.mod_lt _ hn⟩ *
      B ⟨idx.val / n, Nat.div_lt_of_lt_mul (mul_comm q n ▸ idx.isLt)⟩
        ⟨j.val / n, Nat.div_lt_of_lt_mul (mul_comm m n ▸ j.isLt)⟩
        ⟨idx.val % n, Nat.mod_lt _ hn⟩ ⟨j.val % n, Nat.mod_lt _ hn⟩)
    (fun ⟨r, s⟩ => by
      have hd : (r.val * n + s.val) / n = r.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt s.isLt, zero_add]
      have hm : (r.val * n + s.val) % n = s.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
      simp only [e, Equiv.coe_fn_mk, hd, hm]),
    Fintype.sum_prod_type]
  have hsum_eval : ∀ (S : Finset (Fin q)) (f : Fin q → CStarMatrix (Fin n) (Fin n) ℂ)
      (r s : Fin n), (∑ x ∈ S, f x) r s = ∑ x ∈ S, f x r s := by
    intro S f r s
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CStarMatrix.add_apply, ih]
  rw [hsum_eval]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [CStarMatrix.mul_apply]

/-- Square block flattening as a `StarAlgHom`, so its operator norm is `≤ 1`. -/
private noncomputable def sqBlockFlattenHom {p n : ℕ} (hn : 0 < n) :
    CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin n) (Fin n) ℂ) →⋆ₐ[ℂ]
      CStarMatrix (Fin (p * n)) (Fin (p * n)) ℂ where
  toFun := rectBlockFlatten hn
  map_one' := by
    ext i j
    simp only [rectBlockFlatten, ofMatrix_eval, CStarMatrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      by_cases hd : i.val / n = j.val / n
      · have hne : i.val % n ≠ j.val % n := by
          intro hm; apply hij; ext
          calc i.val = n * (i.val / n) + i.val % n := (Nat.div_add_mod i.val n).symm
            _ = n * (j.val / n) + j.val % n := by rw [hd, hm]
            _ = j.val := Nat.div_add_mod j.val n
        have hd' : (⟨i.val / n, Nat.div_lt_of_lt_mul (mul_comm p n ▸ i.isLt)⟩ : Fin p) =
            ⟨j.val / n, Nat.div_lt_of_lt_mul (mul_comm p n ▸ j.isLt)⟩ := Fin.ext hd
        have hm' : (⟨i.val % n, Nat.mod_lt _ hn⟩ : Fin n) ≠ ⟨j.val % n, Nat.mod_lt _ hn⟩ :=
          fun h => hne (congrArg Fin.val h)
        rw [if_pos hd', CStarMatrix.one_apply, if_neg hm']
      · have hd' : (⟨i.val / n, Nat.div_lt_of_lt_mul (mul_comm p n ▸ i.isLt)⟩ : Fin p) ≠
            ⟨j.val / n, Nat.div_lt_of_lt_mul (mul_comm p n ▸ j.isLt)⟩ := fun h => hd (congrArg Fin.val h)
        rw [if_neg hd']; rfl
  map_mul' A B := (rectBlockFlatten_mul hn A B).symm
  map_zero' := by ext i j; simp [rectBlockFlatten, ofMatrix_eval]
  map_add' A B := by ext i j; simp [rectBlockFlatten, ofMatrix_eval]
  commutes' c := by
    ext i j
    simp only [Algebra.algebraMap_eq_smul_one, CStarMatrix.smul_apply, CStarMatrix.one_apply,
      rectBlockFlatten, ofMatrix_eval]
    by_cases hij : i = j
    · subst hij; simp [Algebra.algebraMap_eq_smul_one]
    · rw [if_neg hij, smul_zero]
      by_cases hd : i.val / n = j.val / n
      · have hne : i.val % n ≠ j.val % n := by
          intro hm; apply hij; ext
          calc i.val = n * (i.val / n) + i.val % n := (Nat.div_add_mod i.val n).symm
            _ = n * (j.val / n) + j.val % n := by rw [hd, hm]
            _ = j.val := Nat.div_add_mod j.val n
        have hd' : (⟨i.val / n, Nat.div_lt_of_lt_mul (mul_comm p n ▸ i.isLt)⟩ : Fin p) =
            ⟨j.val / n, Nat.div_lt_of_lt_mul (mul_comm p n ▸ j.isLt)⟩ := Fin.ext hd
        have hm' : (⟨i.val % n, Nat.mod_lt _ hn⟩ : Fin n) ≠ ⟨j.val % n, Nat.mod_lt _ hn⟩ :=
          fun h => hne (congrArg Fin.val h)
        rw [if_pos hd']; change c * (if (⟨i.val % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨j.val % n, Nat.mod_lt _ hn⟩ then (1 : ℂ) else 0) = 0
        rw [if_neg hm', mul_zero]
      · have hd' : (⟨i.val / n, Nat.div_lt_of_lt_mul (mul_comm p n ▸ i.isLt)⟩ : Fin p) ≠
            ⟨j.val / n, Nat.div_lt_of_lt_mul (mul_comm p n ▸ j.isLt)⟩ := fun h => hd (congrArg Fin.val h)
        rw [if_neg hd']; change c * (0 : ℂ) = 0; rw [mul_zero]
  map_star' A := by
    change rectBlockFlatten hn A.conjTranspose = (rectBlockFlatten hn A).conjTranspose
    exact (rectBlockFlatten_conjTranspose hn A).symm

/-- Exact `k`-fold diagonal matrix `diag_k(a)` of size `k : ℕ+` (without trailing zero block). -/
noncomputable def exactDiagPos {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (k : ℕ+) (a : A) (ha : 0 ≤ a) : PosMat A :=
  ⟨k, CStarMatrix.ofMatrix fun i j => if i = j then a else 0, by
    let s : CStarMatrix (Fin k) (Fin k) A :=
      CStarMatrix.ofMatrix fun i j => if i = j then posCfc (fun t => Real.sqrt (max t 0)) a else 0
    have hs : s.conjTranspose * s =
        CStarMatrix.ofMatrix fun i j => if i = j then a else 0 := by
      ext i j
      simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, s, ofMatrix_eval]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp only [ite_true]
          exact posCfc_sqrt_mul_self ha
        · simp [hij]
      · intro l _ hli; simp [hli]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← hs]
    exact conjTranspose_mul_self_nonneg s⟩

lemma exactDiagPos_le_nsmul {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (k : ℕ+) (a : A) (ha : 0 ≤ a) :
    CuntzSubequiv (exactDiagPos k a ha) ((PosMat.ofElem a ha).nsmul k) := by
  have hgen : ∀ (n : ℕ),
      CuntzSubequiv (exactDiagPos ⟨n + 1, Nat.succ_pos n⟩ a ha)
        ((PosMat.ofElem a ha).nsmul (n + 1)) := by
    intro n
    induction n with
    | zero =>
      have h1 : exactDiagPos ⟨0 + 1, Nat.succ_pos 0⟩ a ha = PosMat.ofElem a ha := by
        refine Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext ?_))
        ext i j; fin_cases i; fin_cases j
        rfl
      rw [h1]
      exact CuntzSubequiv.le_oplus_zero_right (PosMat.ofElem a ha)
    | succ m ih =>
      have hstep : CuntzSubequiv (exactDiagPos ⟨m + 2, Nat.succ_pos _⟩ a ha)
          ((PosMat.ofElem a ha).oplus (exactDiagPos ⟨m + 1, Nat.succ_pos _⟩ a ha)) := by
        intro ε hε
        let e_sz : Fin (1 + (m + 1)) ≃ Fin (m + 2) := finCongr (by omega)
        let P : CStarMatrix (Fin ((PosMat.ofElem a ha).oplus (exactDiagPos ⟨m + 1, Nat.succ_pos _⟩ a ha)).1)
            (Fin (exactDiagPos ⟨m + 2, Nat.succ_pos _⟩ a ha).1) A :=
          CStarMatrix.ofMatrix fun i j => if i.val = j.val then 1 else 0
        refine ⟨P, ?_⟩
        have hPeq : P.conjTranspose * ((PosMat.ofElem a ha).oplus (exactDiagPos ⟨m + 1, Nat.succ_pos _⟩ a ha)).2.1 * P =
            (exactDiagPos ⟨m + 2, Nat.succ_pos _⟩ a ha).2.1 := by
          ext i j
          simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, P, ofMatrix_eval]
          let i' : Fin ((PosMat.ofElem a ha).oplus (exactDiagPos ⟨m + 1, Nat.succ_pos _⟩ a ha)).1 :=
            ⟨i.val, by change i.val < 1 + (m + 1); have := i.isLt; change i.val < m + 2 at this; omega⟩
          let j' : Fin ((PosMat.ofElem a ha).oplus (exactDiagPos ⟨m + 1, Nat.succ_pos _⟩ a ha)).1 :=
            ⟨j.val, by change j.val < 1 + (m + 1); have := j.isLt; change j.val < m + 2 at this; omega⟩
          rw [Finset.sum_eq_single j']
          · rw [Finset.sum_eq_single i']
            · simp only [i', j', ite_true, star_one, one_mul, mul_one]
              change PosMat.blockDiag (PosMat.ofElem a ha).2.1
                (exactDiagPos ⟨m + 1, Nat.succ_pos _⟩ a ha).2.1 i' j' = if i = j then a else 0
              erw [blockDiag_apply]
              dsimp only [i', j', PosMat.ofElem, exactDiagPos]
              by_cases h1 : i.val < (1 : ℕ+)
              · by_cases h2 : j.val < (1 : ℕ+)
                · erw [dif_pos h1, dif_pos h2]
                  have hij : i = j := Fin.ext (by change i.val < 1 at h1; change j.val < 1 at h2; omega)
                  erw [if_pos hij]; rfl
                · erw [dif_pos h1, dif_neg h2]
                  have hne : i ≠ j := fun h => h2 (h ▸ h1)
                  erw [if_neg hne]
              · by_cases h2 : j.val < (1 : ℕ+)
                · erw [dif_neg h1, dif_pos h2]
                  have hne : i ≠ j := fun h => h1 (h.symm ▸ h2)
                  erw [if_neg hne]
                · erw [dif_neg h1, dif_neg h2]
                  change (if (⟨i.val - 1, _⟩ : Fin (m + 1)) = ⟨j.val - 1, _⟩ then a else 0) = if i = j then a else 0
                  change ¬ i.val < 1 at h1; change ¬ j.val < 1 at h2
                  refine if_congr ⟨?_, ?_⟩ rfl rfl
                  · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
                  · rintro rfl; exact Fin.ext rfl
            · intro l _ hli
              have hne : l.val ≠ i.val := fun h => hli (Fin.ext h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ i') h
          · intro l _ hlj
            have hne : l.val ≠ j.val := fun h => hlj (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ j') h
        rw [hPeq, sub_self, norm_zero]; exact hε
      exact CuntzSubequiv.trans hstep (CuntzSubequiv.oplus_mono (CuntzSubequiv.refl _) ih)
  have hk : k = ⟨(k : ℕ) - 1 + 1, Nat.succ_pos _⟩ := Subtype.ext (by change (k : ℕ) = (k : ℕ) - 1 + 1; have := k.pos; omega)
  rw [hk]
  exact hgen ((k : ℕ) - 1)

lemma exactDiag_one_eq_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (D : ℕ+) :
    (exactDiagPos D (1 : A) zero_le_one).2.1 = (1 : CStarMatrix (Fin D) (Fin D) A) := by
  ext i j
  change (if i = j then (1 : A) else 0) = (1 : CStarMatrix (Fin D) (Fin D) A) i j
  exact CStarMatrix.one_apply.symm

/-- Stronger `B_k`-level obstruction: if `(aElemPos r 1).nsmul k ≾ (PosMat.one A).nsmul D ⊕ w`
where every entry of `w` vanishes at coordinate `k` (e.g., `w ∈ InAlgDirectSum` with cutoff `< k`),
then `k ≤ D`. -/
theorem quotient_obstruction_aElem_with_vanishing (r : ℕ+ → ℕ+)
    (h_obs : GrassmannianObstruction r) (k : ℕ+) (D : ℕ)
    (w : PosMat (AlgebraA r))
    (hw : ∀ V : Gr (k : ℕ) (blockDim r k),
      (mapMatStarAlgHom (evalSummandPoint r k V) w.2.1) = 0)
    (hsub : CuntzSubequiv ((aElemPos r 1).nsmul k) (((PosMat.one (AlgebraA r)).nsmul D).oplus w)) :
    (k : ℕ) ≤ D := by
  have hn : 0 < blockDim r k := Quasitraces.blockDim_pos r k
  have hk_pos : (0 : ℝ) < (k : ℕ) := by exact_mod_cast k.pos
  have hsub1 : CuntzSubequiv (exactDiagPos k (aElem r 1) (aElem_nonneg r 1))
      (((PosMat.one (AlgebraA r)).nsmul D).oplus w) :=
    CuntzSubequiv.trans (exactDiagPos_le_nsmul k (aElem r 1) (aElem_nonneg r 1)) hsub
  have hε : 0 < (1 : ℝ) / (4 * (k : ℕ)) := by positivity
  obtain ⟨y, hy⟩ := hsub1 ((1 : ℝ) / (4 * (k : ℕ))) hε
  have hnsmul_sz : ∀ m : ℕ, ((PosMat.one (AlgebraA r)).nsmul m).1.val = m + 1 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => change 1 + ((PosMat.one (AlgebraA r)).nsmul m).1.val = m + 2; omega
  have hnsmul_eval : ∀ (m : ℕ) (V : Gr (k : ℕ) (blockDim r k))
      (i j : Fin ((PosMat.one (AlgebraA r)).nsmul m).1),
      evalSummandPoint r k V (((PosMat.one (AlgebraA r)).nsmul m).2.1 i j) =
        if i = j ∧ i.val < m then 1 else 0 := by
    intro m V
    induction m with
    | zero =>
      intro i j
      change evalSummandPoint r k V 0 = if i = j ∧ i.val < 0 then 1 else 0
      simp
    | succ m ih =>
      intro i j
      change evalSummandPoint r k V (PosMat.blockDiag (PosMat.one (AlgebraA r)).2.1
        ((PosMat.one (AlgebraA r)).nsmul m).2.1 i j) = _
      erw [blockDiag_apply]
      by_cases hi : i.val < ((PosMat.one (AlgebraA r)).1 : ℕ)
      · by_cases hj : j.val < ((PosMat.one (AlgebraA r)).1 : ℕ)
        · rw [dif_pos hi, dif_pos hj]
          have h11 : (PosMat.one (AlgebraA r)).2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ = 1 := by
            change (1 : CStarMatrix (Fin 1) (Fin 1) (AlgebraA r)) ⟨i.val, hi⟩ ⟨j.val, hj⟩ = 1
            rw [CStarMatrix.one_apply, if_pos (Fin.ext (by change i.val < 1 at hi; change j.val < 1 at hj; omega))]
          rw [h11, map_one, if_pos ⟨Fin.ext (by change i.val < 1 at hi; change j.val < 1 at hj; omega), by change i.val < 1 at hi; omega⟩]
        · rw [dif_pos hi, dif_neg hj, map_zero, if_neg (fun h => hj (by rw [← h.1]; exact hi))]
      · by_cases hj : j.val < ((PosMat.one (AlgebraA r)).1 : ℕ)
        · rw [dif_neg hi, dif_pos hj, map_zero, if_neg (fun h => hi (by rw [h.1]; exact hj))]
        · rw [dif_neg hi, dif_neg hj, ih]
          change ¬ i.val < 1 at hi; change ¬ j.val < 1 at hj
          refine if_congr ⟨?_, ?_⟩ rfl rfl
          · rintro ⟨h1, h2⟩
            have hval : i.val - 1 = j.val - 1 := congrArg Fin.val h1
            change i.val - 1 < m at h2
            exact ⟨Fin.ext (by omega), by omega⟩
          · rintro ⟨rfl, h2⟩
            exact ⟨Fin.ext rfl, by change i.val - 1 < m; omega⟩
  have hD_le : D ≤ (((PosMat.one (AlgebraA r)).nsmul D).oplus w).1 := by
    change D ≤ ((PosMat.one (AlgebraA r)).nsmul D).1.val + w.1.val
    rw [hnsmul_sz]; omega
  let x_mat : Gr (k : ℕ) (blockDim r k) →
      CStarMatrix (Fin D) (Fin (k : ℕ)) (CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) :=
    fun V => CStarMatrix.ofMatrix fun i j =>
      ((Real.sqrt (k : ℕ) : ℝ) : ℂ) •
        evalSummandPoint r k V (y ⟨i.val, lt_of_lt_of_le i.isLt hD_le⟩ j)
  have hx_cont : Continuous (fun V : Gr (k : ℕ) (blockDim r k) => rectBlockFlatten hn (x_mat V)) := by
    have h_entry : ∀ (a : Fin (D * blockDim r k)) (b : Fin ((k : ℕ) * blockDim r k)),
        Continuous (fun V : Gr (k : ℕ) (blockDim r k) => rectBlockFlatten hn (x_mat V) a b) := by
      intro a b
      dsimp [rectBlockFlatten, x_mat]
      have hev_cont : ∀ z : AlgebraA r, Continuous (fun V : Gr (k : ℕ) (blockDim r k) =>
          evalSummandPoint r k V z) := by
        intro z
        change Continuous (fun V => z.fst • (1 : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) +
          ((z.snd.1 : lp (B r) ∞) k) V)
        exact continuous_const.add ((z.snd.1 : lp (B r) ∞) k).continuous
      have hcoord : Continuous (fun M : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ =>
          M ⟨a.val % blockDim r k, Nat.mod_lt _ hn⟩ ⟨b.val % blockDim r k, Nat.mod_lt _ hn⟩) :=
        (continuous_apply _).comp ((continuous_apply _).comp CStarMatrix.ofMatrixL.symm.continuous)
      exact continuous_const.mul (hcoord.comp (hev_cont _))
    exact CStarMatrix.ofMatrixL.continuous.comp
      (continuous_pi fun a => continuous_pi fun b => h_entry a b)
  apply h_obs k D
  refine ⟨⟨fun V => rectBlockFlatten hn (x_mat V), hx_cont⟩, fun V => ?_⟩
  let π := evalSummandPoint r k V
  let yV : CStarMatrix (Fin (((PosMat.one (AlgebraA r)).nsmul D).oplus w).1) (Fin (k : ℕ))
      (CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) :=
    CStarMatrix.ofMatrix fun i j => π (y i j)
  let BV := mapMatStarAlgHom π (((PosMat.one (AlgebraA r)).nsmul D).oplus w).2.1
  let AV : CStarMatrix (Fin (k : ℕ)) (Fin (k : ℕ))
      (CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ) :=
    mapMatStarAlgHom π (exactDiagPos k (aElem r 1) (aElem_nonneg r 1)).2.1
  have hBV_entry : ∀ i j,
      BV i j = if i = j ∧ i.val < D then 1 else 0 := by
    intro i j
    change π (PosMat.blockDiag ((PosMat.one (AlgebraA r)).nsmul D).2.1 w.2.1 i j) = _
    erw [blockDiag_apply]
    by_cases hi : i.val < (((PosMat.one (AlgebraA r)).nsmul D).1 : ℕ)
    · by_cases hj : j.val < (((PosMat.one (AlgebraA r)).nsmul D).1 : ℕ)
      · rw [dif_pos hi, dif_pos hj]
        have h1 := hnsmul_eval D V ⟨i.val, hi⟩ ⟨j.val, hj⟩
        change π (((PosMat.one (AlgebraA r)).nsmul D).2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩) = _ at h1
        rw [h1]
        have hiff : (⟨i.val, hi⟩ : Fin ((PosMat.one (AlgebraA r)).nsmul D).1) = ⟨j.val, hj⟩ ∧ i.val < D ↔ i = j ∧ i.val < D := by
          simp only [Fin.ext_iff]
        simp only [hiff]
      · rw [dif_pos hi, dif_neg hj, map_zero, if_neg (fun h => hj (by rw [← h.1]; exact hi))]
    · by_cases hj : j.val < (((PosMat.one (AlgebraA r)).nsmul D).1 : ℕ)
      · rw [dif_neg hi, dif_pos hj, map_zero, if_neg (fun h => hi (by rw [h.1]; exact hj))]
      · rw [dif_neg hi, dif_neg hj]
        have hw0 : ∀ a b : Fin (w.1 : ℕ), π (w.2.1 a b) = 0 := fun a b =>
          congrArg (fun M : CStarMatrix (Fin (w.1 : ℕ)) (Fin (w.1 : ℕ)) _ => M a b) (hw V)
        rw [hw0]
        have hnot : ¬ (i.val < D) := by have := hnsmul_sz D; omega
        simp [hnot]
  have hx_sq : (x_mat V).conjTranspose * (x_mat V) = ((k : ℕ) : ℂ) • (yV.conjTranspose * BV * yV) := by
    refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
    change ∑ r' : Fin D, star (x_mat V r' i) * x_mat V r' j =
      ((k : ℕ) : ℂ) • ∑ l, (∑ m, star (yV m i) * BV m l) * yV l j
    rw [Finset.smul_sum]
    have hrhs : ∀ l : Fin (((PosMat.one (AlgebraA r)).nsmul D).oplus w).1,
        (∑ m, star (yV m i) * BV m l) * yV l j =
          if l.val < D then star (π (y l i)) * π (y l j) else 0 := by
      intro l
      rw [Finset.sum_eq_single l]
      · rw [hBV_entry l l]; by_cases hl : l.val < D <;> simp [hl, yV]
      · intro m _ hml
        rw [hBV_entry m l, if_neg (fun h => hml h.1), mul_zero]
      · intro h; exact absurd (Finset.mem_univ l) h
    simp_rw [hrhs, smul_ite, smul_zero]
    rw [← Finset.sum_filter]
    let eD : Fin D → Fin (((PosMat.one (AlgebraA r)).nsmul D).oplus w).1 :=
      fun r => ⟨r.val, lt_of_lt_of_le r.isLt hD_le⟩
    have hsum_eq : (∑ r : Fin D, ((k : ℕ) : ℂ) • (star (π (y (eD r) i)) * π (y (eD r) j))) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin (((PosMat.one (AlgebraA r)).nsmul D).oplus w).1 => l.val < D),
          ((k : ℕ) : ℂ) • (star (π (y l i)) * π (y l j)) := by
      refine Finset.sum_bij (fun r _ => eD r) ?_ ?_ ?_ ?_
      · intro r _; simp [eD, r.isLt]
      · intro r₁ _ r₂ _ h; exact Fin.ext (congrArg (fun x => x.val) h)
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact ⟨⟨l.val, hl⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro r _; rfl
    rw [← hsum_eq]
    refine Finset.sum_congr rfl fun r' _ => ?_
    dsimp [x_mat, eD]
    have hsmul : ∀ z : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ,
        ((Real.sqrt (k : ℕ) : ℝ) : ℂ) • (((Real.sqrt (k : ℕ) : ℝ) : ℂ) • z) = ((k : ℕ) : ℂ) • z := by
      intro z
      rw [← mul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hk_pos.le, Complex.ofReal_natCast]
    have hstar : ∀ z : CStarMatrix (Fin (blockDim r k)) (Fin (blockDim r k)) ℂ,
        star (((Real.sqrt (k : ℕ) : ℝ) : ℂ) • z) = ((Real.sqrt (k : ℕ) : ℝ) : ℂ) • star z := by
      intro z; rw [star_smul, Complex.star_def, Complex.conj_ofReal]
    change star (((Real.sqrt (k : ℕ) : ℝ) : ℂ) • π _) * (((Real.sqrt (k : ℕ) : ℝ) : ℂ) • π _) = _
    rw [hstar, smul_mul_assoc, mul_smul_comm]
    exact hsmul _
  have hAV_eq : ((k : ℕ) : ℂ) • AV =
      CStarMatrix.ofMatrix fun i j : Fin (k : ℕ) => if i = j then V.1 else 0 := by
    refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
    change ((k : ℕ) : ℂ) • π (if i = j then aElem r 1 else 0) = if i = j then V.1 else 0
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
      change ((k : ℕ) : ℂ) • ((0 : ℂ) • 1 + ((aElemI r 1).1 k) V) = V.1
      rw [zero_smul, zero_add]
      have h1k : (1 : ℕ+) ≤ k := k.one_le
      dsimp [aElemI]; rw [if_pos h1k]
      change ((k : ℕ) : ℂ) • (((1 : ℂ) / (k : ℂ)) • V.1) = V.1
      rw [smul_smul, mul_one_div_cancel (by exact_mod_cast k.pos.ne'), one_smul]
    · rw [if_neg hij, if_neg hij, map_zero, smul_zero]
  have hflat_lhs : (rectBlockFlatten hn (x_mat V)).conjTranspose * (rectBlockFlatten hn (x_mat V)) -
      CStarMatrix.ofMatrix (fun i j : Fin ((k : ℕ) * blockDim r k) =>
        if i.val / blockDim r k = j.val / blockDim r k then
          V.1 ⟨i.val % blockDim r k, Nat.mod_lt _ hn⟩ ⟨j.val % blockDim r k, Nat.mod_lt _ hn⟩
        else 0) =
      sqBlockFlattenHom hn (((k : ℕ) : ℂ) • (yV.conjTranspose * BV * yV - AV)) := by
    rw [rectBlockFlatten_conjTranspose, rectBlockFlatten_mul, hx_sq]
    rw [smul_sub]
    change rectBlockFlatten hn (((k : ℕ) : ℂ) • (yV.conjTranspose * BV * yV)) - _ =
      sqBlockFlattenHom hn (((k : ℕ) : ℂ) • (yV.conjTranspose * BV * yV) - ((k : ℕ) : ℂ) • AV)
    rw [map_sub]
    congr 1
    rw [hAV_eq]
    ext i j
    simp only [sqBlockFlattenHom, StarAlgHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, rectBlockFlatten, ofMatrix_eval]
    by_cases hd : i.val / blockDim r k = j.val / blockDim r k
    · have hd' : (⟨i.val / blockDim r k, Nat.div_lt_of_lt_mul (mul_comm (k : ℕ) (blockDim r k) ▸ i.isLt)⟩ : Fin (k : ℕ)) =
          ⟨j.val / blockDim r k, Nat.div_lt_of_lt_mul (mul_comm (k : ℕ) (blockDim r k) ▸ j.isLt)⟩ := Fin.ext hd
      rw [if_pos hd, if_pos hd']
    · have hd' : (⟨i.val / blockDim r k, Nat.div_lt_of_lt_mul (mul_comm (k : ℕ) (blockDim r k) ▸ i.isLt)⟩ : Fin (k : ℕ)) ≠
          ⟨j.val / blockDim r k, Nat.div_lt_of_lt_mul (mul_comm (k : ℕ) (blockDim r k) ▸ j.isLt)⟩ :=
        fun h => hd (congrArg Fin.val h)
      rw [if_neg hd, if_neg hd']; rfl
  rw [show (⟨fun V => rectBlockFlatten hn (x_mat V), hx_cont⟩ :
      C(Gr (k : ℕ) (blockDim r k), _)) V = rectBlockFlatten hn (x_mat V) from rfl,
    hflat_lhs]
  calc ‖sqBlockFlattenHom hn (((k : ℕ) : ℂ) • (yV.conjTranspose * BV * yV - AV))‖
      ≤ ‖((k : ℕ) : ℂ) • (yV.conjTranspose * BV * yV - AV)‖ :=
        starAlgHom_norm_le (sqBlockFlattenHom hn) _
    _ = (k : ℕ) * ‖yV.conjTranspose * BV * yV - AV‖ := by
        rw [norm_smul, Complex.norm_natCast]
    _ = (k : ℕ) * ‖mapMatStarAlgHom π (y.conjTranspose *
          (((PosMat.one (AlgebraA r)).nsmul D).oplus w).2.1 * y -
          (exactDiagPos k (aElem r 1) (aElem_nonneg r 1)).2.1)‖ := by
        congr 2
        refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
        change (yV.conjTranspose * BV * yV - AV) i j =
          π ((y.conjTranspose * (((PosMat.one (AlgebraA r)).nsmul D).oplus w).2.1 * y -
            (exactDiagPos k (aElem r 1) (aElem_nonneg r 1)).2.1) i j)
        erw [CStarMatrix.sub_apply, CStarMatrix.sub_apply, map_sub]
        congr 1
        · erw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          erw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, map_mul, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          erw [CStarMatrix.conjTranspose_apply, CStarMatrix.conjTranspose_apply, map_mul, map_star]
          rfl
    _ ≤ (k : ℕ) * ‖y.conjTranspose * (((PosMat.one (AlgebraA r)).nsmul D).oplus w).2.1 * y -
          (exactDiagPos k (aElem r 1) (aElem_nonneg r 1)).2.1‖ := by
        gcongr; exact starAlgHom_norm_le (mapMatStarAlgHom π) _
    _ < (k : ℕ) * ((1 : ℝ) / (4 * (k : ℕ))) := by gcongr
    _ = (1 : ℝ) / 4 := by field_simp [hk_pos.ne']

/-- **Lemma 5.1**: Assuming `GrassmannianObstruction r`, if `k • [a_1] ≾ D • [1]` in `W(AlgebraA r)`,
then `k ≤ D`. -/
theorem quotient_obstruction_aElem (r : ℕ+ → ℕ+) (h_obs : GrassmannianObstruction r)
    (k : ℕ+) (D : ℕ)
    (hsub : CuntzSubequiv ((aElemPos r 1).nsmul k) ((PosMat.one (AlgebraA r)).nsmul D)) :
    (k : ℕ) ≤ D := by
  refine quotient_obstruction_aElem_with_vanishing r h_obs k D (PosMat.zero (AlgebraA r)) ?_ ?_
  · intro V; refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_); exact map_zero (evalSummandPoint r k V)
  · exact CuntzSubequiv.trans hsub (CuntzSubequiv.le_oplus_zero_right _)

end Lemma51

/-! ### Section 2: Matrix Rank Dimension Function `d_∞` and `dimOfQuasitrace (charInfty r)` -/

section RankDimFunc

/-- Eigenvalues of a positive `CStarMatrix` over `ℂ` are nonnegative. -/
lemma eigenvalues_nonneg_of_nonneg {p : ℕ+}
    (M : CStarMatrix (Fin p) (Fin p) ℂ) (hM : 0 ≤ M)
    (hHerm : (CStarMatrix.ofMatrix.symm M).IsHermitian) (i : Fin p) :
    0 ≤ hHerm.eigenvalues i := by
  let U_mat : Matrix (Fin p) (Fin p) ℂ := hHerm.eigenvectorUnitary
  let U : CStarMatrix (Fin p) (Fin p) ℂ := CStarMatrix.ofMatrix U_mat
  have hU_mul : U.conjTranspose * U = 1 :=
    congrArg CStarMatrix.ofMatrix (Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2)
  have hM_eq : M = U * CStarMatrix.ofMatrix (Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ))) *
      U.conjTranspose := by
    apply CStarMatrix.ofMatrix.symm.injective
    exact hHerm.spectral_theorem
  have had_nn : 0 ≤ U.conjTranspose * M * U := by
    have hsq := posCfc_sqrt_mul_self hM
    let R := posCfc (fun t => Real.sqrt (max t 0)) M
    have h1 : U.conjTranspose * M * U = (R * U).conjTranspose * (R * U) := by
      change star U * M * U = star (R * U) * (R * U)
      rw [← hsq, star_mul]; noncomm_ring
    rw [h1]; exact conjTranspose_mul_self_nonneg _
  have hdiag : U.conjTranspose * M * U =
      CStarMatrix.ofMatrix (Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ))) := by
    conv_lhs => rw [hM_eq]
    calc U.conjTranspose * (U * CStarMatrix.ofMatrix (Matrix.diagonal fun i => (hHerm.eigenvalues i : ℂ)) *
            U.conjTranspose) * U
        = (U.conjTranspose * U) * CStarMatrix.ofMatrix (Matrix.diagonal fun i => (hHerm.eigenvalues i : ℂ)) *
            (U.conjTranspose * U) := by noncomm_ring
      _ = _ := by rw [hU_mul, one_mul, mul_one]
  rw [hdiag] at had_nn
  let S := posCfc (fun t => Real.sqrt (max t 0))
    (CStarMatrix.ofMatrix (Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ))))
  have hS : CStarMatrix.ofMatrix (Matrix.diagonal fun i => (hHerm.eigenvalues i : ℂ)) = star S * S :=
    (posCfc_sqrt_mul_self had_nn).symm
  have hcomp : (0 : ℂ) ≤ (CStarMatrix.ofMatrix (Matrix.diagonal fun i => (hHerm.eigenvalues i : ℂ))) i i := by
    rw [hS]
    have hsum : (star S * S) i i = ∑ k : Fin p, star (S k i) * S k i := by rfl
    rw [hsum]
    exact Finset.sum_nonneg fun k _ => star_mul_self_nonneg (S k i)
  have hval : (CStarMatrix.ofMatrix (Matrix.diagonal fun i => (hHerm.eigenvalues i : ℂ))) i i =
      (hHerm.eigenvalues i : ℂ) := by simp [Matrix.diagonal_apply]
  rw [hval] at hcomp
  exact Complex.zero_le_real.mp hcomp

/-- On a positive `p × p` complex matrix `M`, `posCfc f M` has trace equal to `∑ i, f (ev i)`. -/
private lemma trace_posCfc_complex_eq_sum_eigenvalues {p : ℕ+}
    (M : CStarMatrix (Fin p) (Fin p) ℂ) (hM : 0 ≤ M)
    (f : ℝ → ℝ) (hf : Continuous f) :
    let hHerm : (CStarMatrix.ofMatrix.symm M).IsHermitian :=
      congrArg CStarMatrix.ofMatrix.symm hM.isSelfAdjoint
    (∑ i : Fin p, (posCfc f M) i i).re = ∑ i : Fin p, f (hHerm.eigenvalues i) := by
  intro hHerm
  let U_mat : Matrix (Fin p) (Fin p) ℂ := hHerm.eigenvectorUnitary
  let U : CStarMatrix (Fin p) (Fin p) ℂ := CStarMatrix.ofMatrix U_mat
  have hU_mul : U.conjTranspose * U = 1 :=
    congrArg CStarMatrix.ofMatrix (Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2)
  have hU_mul' : U * U.conjTranspose = 1 :=
    congrArg CStarMatrix.ofMatrix (Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2)
  let adU : CStarMatrix (Fin p) (Fin p) ℂ →⋆ₐ[ℂ] CStarMatrix (Fin p) (Fin p) ℂ :=
    { toFun := fun X => U.conjTranspose * X * U
      map_one' := by simp [hU_mul]
      map_mul' := fun X Y => by
        calc U.conjTranspose * (X * Y) * U
            = U.conjTranspose * X * (U * U.conjTranspose) * Y * U := by
              rw [hU_mul', mul_one]; noncomm_ring
          _ = (U.conjTranspose * X * U) * (U.conjTranspose * Y * U) := by noncomm_ring
      map_zero' := by simp
      map_add' := fun X Y => by noncomm_ring
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hU_mul]
      map_star' := fun X => by
        change star U * star X * U = star (star U * X * U)
        rw [star_mul, star_mul, star_star]; noncomm_ring }
  have hdiag : adU M = CStarMatrix.ofMatrix (Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ))) := by
    have hM_eq : M = U * CStarMatrix.ofMatrix (Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ))) *
        U.conjTranspose := by
      apply CStarMatrix.ofMatrix.symm.injective
      exact hHerm.spectral_theorem
    change U.conjTranspose * M * U = _
    conv_lhs => rw [hM_eq]
    calc U.conjTranspose * (U * CStarMatrix.ofMatrix (Matrix.diagonal fun i => (hHerm.eigenvalues i : ℂ)) *
            U.conjTranspose) * U
        = (U.conjTranspose * U) * CStarMatrix.ofMatrix (Matrix.diagonal fun i => (hHerm.eigenvalues i : ℂ)) *
            (U.conjTranspose * U) := by noncomm_ring
      _ = _ := by rw [hU_mul, one_mul, mul_one]
  have hcfc_diag : posCfc f (adU M) =
      CStarMatrix.ofMatrix (Matrix.diagonal (fun i => (f (hHerm.eigenvalues i) : ℂ))) := by
    rw [hdiag]
    let diagHom : (Fin p → ℂ) →⋆ₐ[ℂ] CStarMatrix (Fin p) (Fin p) ℂ :=
      { toFun := fun v => CStarMatrix.ofMatrix (Matrix.diagonal v)
        map_one' := by
          ext i j; change Matrix.diagonal (1 : Fin p → ℂ) i j = (1 : CStarMatrix (Fin p) (Fin p) ℂ) i j
          rw [CStarMatrix.one_apply, Matrix.diagonal_apply]; rfl
        map_mul' := fun v w => by
          ext i j; change Matrix.diagonal (v * w) i j = ∑ k, Matrix.diagonal v i k * Matrix.diagonal w k j
          simp [Matrix.diagonal_apply]; by_cases h : i = j <;> simp [h]
        map_zero' := by ext i j; simp [Matrix.diagonal_apply]
        map_add' := fun v w => by
          ext i j; change Matrix.diagonal (v + w) i j = Matrix.diagonal v i j + Matrix.diagonal w i j
          simp [Matrix.diagonal_apply]; split_ifs <;> simp
        commutes' := fun c => by
          ext i j
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          change Matrix.diagonal (c • (1 : Fin p → ℂ)) i j = (c • (1 : CStarMatrix (Fin p) (Fin p) ℂ)) i j
          rw [Matrix.diagonal_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply]
          split_ifs <;> simp
        map_star' := fun v => by
          ext i j
          change Matrix.diagonal (star v) i j = star (Matrix.diagonal v j i)
          simp only [Matrix.diagonal_apply, Pi.star_apply]
          by_cases hij : i = j
          · subst hij; simp
          · rw [if_neg hij, if_neg (Ne.symm hij), star_zero] }
    have hnn_diag : 0 ≤ (fun i : Fin p => (hHerm.eigenvalues i : ℂ)) := fun i =>
      Complex.zero_le_real.mpr (eigenvalues_nonneg_of_nonneg M hM hHerm i)
    have hmap := posCfc_map_starAlgHom diagHom hf hnn_diag
    have hpi : posCfc f (fun i : Fin p => (hHerm.eigenvalues i : ℂ)) =
        fun i : Fin p => (f (hHerm.eigenvalues i) : ℂ) := by
      ext i
      let ev_i : (Fin p → ℂ) →⋆ₐ[ℂ] ℂ :=
        { toFun := fun v => v i, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl,
          map_star' := fun _ => rfl }
      have h1 := posCfc_map_starAlgHom ev_i hf hnn_diag
      change ev_i (posCfc f (fun i => (hHerm.eigenvalues i : ℂ))) = _
      rw [h1]
      change cfc (fun z : ℂ => (f z.re : ℂ)) (algebraMap ℂ ℂ (hHerm.eigenvalues i : ℂ)) = (f (hHerm.eigenvalues i) : ℂ)
      rw [cfc_algebraMap (R := ℂ) (A := ℂ) (hHerm.eigenvalues i : ℂ) (fun z : ℂ => (f z.re : ℂ))]
      simp
    change posCfc f (diagHom (fun i => (hHerm.eigenvalues i : ℂ))) =
      diagHom (fun i => (f (hHerm.eigenvalues i) : ℂ))
    rw [← hmap, hpi]
  have htr : ∑ i : Fin p, (posCfc f M) i i = ∑ i : Fin p, (adU (posCfc f M)) i i := by
    change Matrix.trace (CStarMatrix.ofMatrix.symm (posCfc f M)) =
      Matrix.trace (U_matᴴ * CStarMatrix.ofMatrix.symm (posCfc f M) * U_mat)
    have huu : U_mat * U_matᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2
    rw [Matrix.trace_mul_cycle, huu, Matrix.one_mul]
  rw [htr, posCfc_map_starAlgHom adU hf hM, hcfc_diag]
  simp [ofMatrix_eval, Matrix.diagonal_apply]

/-- Number of strictly positive eigenvalues of a positive `CStarMatrix` over `ℂ`. -/
noncomputable def posEigCount {p : ℕ+}
    (M : CStarMatrix (Fin p) (Fin p) ℂ) (hM : 0 ≤ M) : ℕ :=
  let hHerm : (CStarMatrix.ofMatrix.symm M).IsHermitian :=
    congrArg CStarMatrix.ofMatrix.symm hM.isSelfAdjoint
  (Finset.univ.filter (fun i : Fin p => 0 < hHerm.eigenvalues i)).card

/-- `posEigCount M` equals `Matrix.rank (CStarMatrix.ofMatrix.symm M)`. -/
private lemma posEigCount_eq_matrix_rank {p : ℕ+}
    (M : CStarMatrix (Fin p) (Fin p) ℂ) (hM : 0 ≤ M) :
    posEigCount M hM = (CStarMatrix.ofMatrix.symm M).rank := by
  let hHerm : (CStarMatrix.ofMatrix.symm M).IsHermitian :=
    congrArg CStarMatrix.ofMatrix.symm hM.isSelfAdjoint
  have hspec := hHerm.spectral_theorem
  let U_mat : Matrix (Fin p) (Fin p) ℂ := hHerm.eigenvectorUnitary
  have hU_inv : IsUnit U_mat :=
    ⟨⟨U_mat, U_matᴴ, Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2,
      Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2⟩, rfl⟩
  have hUs_inv : IsUnit (star U_mat) :=
    ⟨⟨U_matᴴ, U_mat, Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2,
      Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2⟩, rfl⟩
  have hrank_eq : (CStarMatrix.ofMatrix.symm M).rank =
      (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hHerm.eigenvalues)).rank := by
    conv_lhs => rw [hspec]
    change (U_mat * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hHerm.eigenvalues) * star U_mat).rank = _
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hUs_inv),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hU_inv)]
  rw [hrank_eq, Matrix.rank_diagonal, Fintype.card_subtype]
  dsimp [posEigCount]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  change 0 < hHerm.eigenvalues i ↔ (hHerm.eigenvalues i : ℂ) ≠ 0
  rw [ne_eq, Complex.ofReal_eq_zero]
  have hnn := eigenvalues_nonneg_of_nonneg M hM hHerm i
  exact ⟨ne_of_gt, fun hne => lt_of_le_of_ne hnn (Ne.symm hne)⟩

/-- `dimOfQuasitrace (charInfty r) a` equals `(posEigCount (charInfty(a)) : ℝ)`. -/
lemma dimOfQuasitrace_charInfty_eq_posEigCount (r : ℕ+ → ℕ+) (a : PosMat (AlgebraA r)) :
    let M := mapMatStarAlgHom (charInfty r) a.2.1
    have hM : 0 ≤ M := by
      dsimp [M]; rw [← posCfc_sqrt_mul_self a.2.2, map_mul, map_star]
      exact star_mul_self_nonneg _
    dimOfQuasitrace (charInfty r) a = (posEigCount M hM : ℝ) := by
  intro M hM
  let hHerm : (CStarMatrix.ofMatrix.symm M).IsHermitian :=
    congrArg CStarMatrix.ofMatrix.symm hM.isSelfAdjoint
  unfold dimOfQuasitrace
  have hterm : ∀ n : ℕ,
      (traceMat (charInfty r) (posCfc (fun t : ℝ => Real.rpow (max t 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) a.2.1)).re =
      ∑ i : Fin a.1, Real.rpow (max (hHerm.eigenvalues i) 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    have hcont : Continuous (fun t : ℝ => Real.rpow (max t 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) :=
      (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr (by positivity))
    have hmap := posCfc_map_starAlgHom (mapMatStarAlgHom (charInfty r)) hcont a.2.2
    have htr_eq : traceMat (charInfty r) (posCfc (fun t : ℝ => Real.rpow (max t 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) a.2.1) =
        ∑ i : Fin a.1, (posCfc (fun t : ℝ => Real.rpow (max t 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) M) i i := by
      rw [← hmap]; rfl
    rw [htr_eq]
    exact trace_posCfc_complex_eq_sum_eigenvalues M hM _ hcont
  simp_rw [hterm]
  have htend : Filter.Tendsto
      (fun n : ℕ => ∑ i : Fin a.1, Real.rpow (max (hHerm.eigenvalues i) 0) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (posEigCount M hM : ℝ)) := by
    have hcard : (posEigCount M hM : ℝ) = ∑ i : Fin a.1, if 0 < hHerm.eigenvalues i then (1 : ℝ) else 0 := by
      simp [posEigCount]
    rw [hcard]
    refine tendsto_finset_sum _ fun i _ => ?_
    have hnn := eigenvalues_nonneg_of_nonneg M hM hHerm i
    by_cases hpos : 0 < hHerm.eigenvalues i
    · rw [if_pos hpos, max_eq_left hnn]
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa only [Nat.cast_add, Nat.cast_one] using this
      have hc := (Real.continuousAt_const_rpow hpos.ne').tendsto.comp h0
      rw [Real.rpow_zero] at hc; exact hc
    · rw [if_neg hpos]
      have hzero : hHerm.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) hnn
      rw [hzero, max_self]
      have hev : ∀ n : ℕ, Real.rpow (0 : ℝ) ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) = 0 := fun n =>
        Real.zero_rpow (by positivity)
      simp_rw [hev]; exact tendsto_const_nhds
  exact htend.limUnder_eq

/-- Matrix rank is monotone under Cuntz subequivalence on `M_p(ℂ)`. -/
private lemma matrix_rank_le_of_cuntzSubequiv {p q : ℕ+}
    (A : CStarMatrix (Fin p) (Fin p) ℂ) (B : CStarMatrix (Fin q) (Fin q) ℂ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsub : CuntzSubequiv (⟨p, A, hA⟩ : PosMat ℂ) (⟨q, B, hB⟩ : PosMat ℂ)) :
    posEigCount A hA ≤ posEigCount B hB := by
  rw [posEigCount_eq_matrix_rank A hA, posEigCount_eq_matrix_rank B hB]
  let hHerm : (CStarMatrix.ofMatrix.symm A).IsHermitian :=
    congrArg CStarMatrix.ofMatrix.symm hA.isSelfAdjoint
  by_cases hR : posEigCount A hA = 0
  · rw [← posEigCount_eq_matrix_rank A hA, hR]; exact Nat.zero_le _
  · let S := Finset.univ.filter (fun i : Fin p => 0 < hHerm.eigenvalues i)
    have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hR)
    let lamMin : ℝ := S.inf' hS_ne hHerm.eigenvalues
    have hlam_pos : 0 < lamMin := (Finset.lt_inf'_iff hS_ne).mpr fun i hi =>
      (Finset.mem_filter.mp hi).2
    obtain ⟨x, hx⟩ := hsub (lamMin / 2) (by positivity)
    have hrank_mul : (CStarMatrix.ofMatrix.symm (x.conjTranspose * B * x)).rank ≤
        (CStarMatrix.ofMatrix.symm B).rank := by
      have h1 : CStarMatrix.ofMatrix.symm (x.conjTranspose * B * x) =
          (CStarMatrix.ofMatrix.symm x.conjTranspose) * (CStarMatrix.ofMatrix.symm B) *
            (CStarMatrix.ofMatrix.symm x) := rfl
      rw [h1]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    refine le_trans ?_ hrank_mul
    let M_A : Matrix (Fin p) (Fin p) ℂ := CStarMatrix.ofMatrix.symm A
    let M_C : Matrix (Fin p) (Fin p) ℂ := CStarMatrix.ofMatrix.symm (x.conjTranspose * B * x)
    let b := hHerm.eigenvectorBasis
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin p)) := Submodule.span ℂ (b '' (S : Set (Fin p)))
    have hdimW : Module.finrank ℂ W = M_A.rank := by
      rw [← posEigCount_eq_matrix_rank A hA]
      have hli : LinearIndependent ℂ (fun i : S => b i.1) :=
        b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
      have hspan : Submodule.span ℂ (Set.range (fun i : S => b i.1)) = W := by
        dsimp [W]; congr 1; ext v; simp
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe]; rfl
    rw [← hdimW]
    let T : EuclideanSpace ℂ (Fin p) →ₗ[ℂ] EuclideanSpace ℂ (Fin p) :=
      (EuclideanSpace.equiv (Fin p) ℂ).symm.toLinearMap.comp
        (M_C.mulVecLin.comp (EuclideanSpace.equiv (Fin p) ℂ).toLinearMap)
    have hT_inj : Function.Injective (T.domRestrict W) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v, hv⟩ hv0
      by_contra hne
      have hv_ne : v ≠ 0 := fun h => hne (Subtype.ext h)
      have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hAv : lamMin * ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanLin M_A v)).re := by
        have hdecomp : v = ∑ i ∈ S, (b.repr v i) • b i := by
          have hmem : v ∈ Submodule.span ℂ (Set.range (fun i : S => b i.1)) := by
            have : Set.range (fun i : S => b i.1) = b '' (S : Set (Fin p)) := by ext x; simp
            rw [this]; exact hv
          have hzero_out : ∀ i : Fin p, i ∉ S → b.repr v i = 0 := by
            intro i hi
            rw [b.repr_apply_apply]
            refine Submodule.span_induction (p := fun w _ => @inner ℂ _ _ (b i) w = 0) ?_ ?_ ?_ ?_ hmem
            · rintro _ ⟨⟨j, hj⟩, rfl⟩
              exact b.orthonormal.2 (fun h => hi (h ▸ hj))
            · simp
            · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
            · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
          conv_lhs => rw [← b.sum_repr v]
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          intro i _ hi; rw [hzero_out i hi, zero_smul]
        have hnorm_sq : ‖v‖ ^ 2 = ∑ i ∈ S, ‖b.repr v i‖ ^ 2 := by
          rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
          rw [← Finset.sum_subset (f := fun i => ‖b.repr v i‖ ^ 2) (Finset.subset_univ S)]
          · intro i _ hi
            have hzero_i : b.repr v i = 0 := by
              rw [b.repr_apply_apply]
              have hmem : v ∈ Submodule.span ℂ (Set.range (fun i : S => b i.1)) := by
                have : Set.range (fun i : S => b i.1) = b '' (S : Set (Fin p)) := by ext x; simp
                rw [this]; exact hv
              refine Submodule.span_induction (p := fun w _ => @inner ℂ _ _ (b i) w = 0) ?_ ?_ ?_ ?_ hmem
              · rintro _ ⟨⟨j, hj⟩, rfl⟩; exact b.orthonormal.2 (fun h => hi (h ▸ hj))
              · simp
              · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
              · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
            simp [hzero_i]
        have hMA_v : Matrix.toEuclideanLin M_A v = ∑ i ∈ S, (b.repr v i * (hHerm.eigenvalues i : ℂ)) • b i := by
          conv_lhs => rw [hdecomp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          have hev : Matrix.toEuclideanLin M_A (b i) = (hHerm.eigenvalues i : ℂ) • b i := by
            ext j
            change (M_A *ᵥ (hHerm.eigenvectorBasis i).ofLp) j = ((hHerm.eigenvalues i : ℂ) • b i).ofLp j
            rw [hHerm.mulVec_eigenvectorBasis i]; rfl
          rw [hev, smul_smul, mul_comm]
        have hinner : inner ℂ v (Matrix.toEuclideanLin M_A v) =
            ∑ i ∈ S, ((‖b.repr v i‖ ^ 2 : ℝ) : ℂ) * (hHerm.eigenvalues i : ℂ) := by
          rw [hMA_v]
          conv_lhs => arg 2; rw [hdecomp]
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [inner_sum, Finset.sum_eq_single i]
          · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
            simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one]
            have hcm : (starRingEnd ℂ) (b.repr v i) * (b.repr v i) = ((‖b.repr v i‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.conj_mul', Complex.ofReal_pow]
            calc (starRingEnd ℂ) (b.repr v i) * (b.repr v i * (hHerm.eigenvalues i : ℂ))
                = ((starRingEnd ℂ) (b.repr v i) * b.repr v i) * (hHerm.eigenvalues i : ℂ) := by ring
              _ = ((‖b.repr v i‖ ^ 2 : ℝ) : ℂ) * (hHerm.eigenvalues i : ℂ) := by rw [hcm]
          · intro j _ hji
            rw [inner_smul_left, inner_smul_right, b.orthonormal.2 (Ne.symm hji), mul_zero, mul_zero]
          · intro h; exact absurd hi h
        rw [hinner, Complex.re_sum, hnorm_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi) (sq_nonneg _)
      have hMCv_zero : Matrix.toEuclideanLin M_C v = 0 := hv0
      have hdiff_v : Matrix.toEuclideanLin (M_C - M_A) v = -Matrix.toEuclideanLin M_A v := by
        rw [map_sub, LinearMap.sub_apply, hMCv_zero, zero_sub]
      have hnorm_bound : ‖Matrix.toEuclideanLin (M_C - M_A) v‖ ≤ ‖x.conjTranspose * B * x - A‖ * ‖v‖ := by
        let M_diff : CStarMatrix (Fin p) (Fin p) ℂ := x.conjTranspose * B * x - A
        have hM_diff_sa : M_diff.conjTranspose = M_diff := by
          have h1 : IsSelfAdjoint (x.conjTranspose * B * x) := by
            change (x.conjTranspose * B * x).conjTranspose = x.conjTranspose * B * x
            ext i j
            simp only [CStarMatrix.conjTranspose_apply, CStarMatrix.mul_apply, star_sum, star_mul, star_star]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun m _ => ?_
            have hBh : star (B l m) = B m l := congrArg (fun N => N m l) hB.isSelfAdjoint.star_eq
            rw [hBh]; ring
          exact h1.sub hA.isSelfAdjoint
        let w : WithCStarModule ℂ (Fin p → ℂ) := (WithCStarModule.equiv ℂ _).symm (fun i => star (v.ofLp i))
        have hw_norm : ‖w‖ = ‖v‖ := by
          have h1 : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
            rw [CStarModule.norm_sq_eq (A := ℂ), EuclideanSpace.norm_sq_eq]
            have hsum : inner ℂ w w = ((∑ i : Fin p, ‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
              change ∑ i : Fin p, w i * star (w i) = _
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              change star (v.ofLp i) * star (star (v.ofLp i)) = _
              rw [mul_comm]
              rw [star_star, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
            rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          nlinarith [norm_nonneg w, norm_nonneg v]
        have hres_norm : ‖CStarMatrix.toCLM M_diff w‖ = ‖Matrix.toEuclideanLin (M_C - M_A) v‖ := by
          have h1 : ‖CStarMatrix.toCLM M_diff w‖ ^ 2 = ‖Matrix.toEuclideanLin (M_C - M_A) v‖ ^ 2 := by
            rw [CStarModule.norm_sq_eq (A := ℂ), EuclideanSpace.norm_sq_eq]
            have hentry : ∀ j : Fin p, (CStarMatrix.toCLM M_diff w) j = star ((Matrix.toEuclideanLin (M_C - M_A) v).ofLp j) := by
              intro j
              change ∑ i : Fin p, star (v.ofLp i) * M_diff i j =
                star (∑ i : Fin p, (M_C - M_A) j i * v.ofLp i)
              rw [star_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [star_mul]
              have hji : star ((M_C - M_A) j i) = M_diff i j :=
                congrArg (fun N => N i j) hM_diff_sa
              rw [hji]
            have hsum : inner ℂ (CStarMatrix.toCLM M_diff w) (CStarMatrix.toCLM M_diff w) =
                ((∑ j : Fin p, ‖(Matrix.toEuclideanLin (M_C - M_A) v).ofLp j‖ ^ 2 : ℝ) : ℂ) := by
              change ∑ j : Fin p, (CStarMatrix.toCLM M_diff w) j * star ((CStarMatrix.toCLM M_diff w) j) = _
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hentry j, star_star, mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
            rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          nlinarith [norm_nonneg (CStarMatrix.toCLM M_diff w), norm_nonneg (Matrix.toEuclideanLin (M_C - M_A) v)]
        rw [← hres_norm, ← hw_norm, CStarMatrix.norm_def]
        exact ContinuousLinearMap.le_opNorm (CStarMatrix.toCLM M_diff) w
      have hre_le : (inner ℂ v (Matrix.toEuclideanLin M_A v)).re ≤
          ‖x.conjTranspose * B * x - A‖ * ‖v‖ ^ 2 := by
        calc (inner ℂ v (Matrix.toEuclideanLin M_A v)).re
            ≤ ‖inner ℂ v (Matrix.toEuclideanLin M_A v)‖ := Complex.re_le_norm _
          _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin M_A v‖ := norm_inner_le_norm _ _
          _ = ‖v‖ * ‖Matrix.toEuclideanLin (M_C - M_A) v‖ := by rw [hdiff_v, norm_neg]
          _ ≤ ‖v‖ * (‖x.conjTranspose * B * x - A‖ * ‖v‖) := by gcongr
          _ = ‖x.conjTranspose * B * x - A‖ * ‖v‖ ^ 2 := by ring
      have hlt : ‖x.conjTranspose * B * x - A‖ * ‖v‖ ^ 2 < (lamMin / 2) * ‖v‖ ^ 2 :=
        mul_lt_mul_of_pos_right hx (sq_pos_of_pos hv_norm_pos)
      nlinarith [sq_pos_of_pos hv_norm_pos]
    have h1 : Module.finrank ℂ W = Module.finrank ℂ (LinearMap.range (T.domRestrict W)) :=
      (LinearEquiv.ofInjective _ hT_inj).finrank_eq
    have h2 : Module.finrank ℂ (LinearMap.range (T.domRestrict W)) ≤ Module.finrank ℂ (LinearMap.range T) :=
      Submodule.finrank_mono (by rintro _ ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩)
    have h3 : Module.finrank ℂ (LinearMap.range T) = M_C.rank := by
      let eqv : EuclideanSpace ℂ (Fin p) ≃ₗ[ℂ] (Fin p → ℂ) := (EuclideanSpace.equiv (Fin p) ℂ).toLinearEquiv
      have hrange : LinearMap.range T = Submodule.map eqv.symm.toLinearMap (LinearMap.range M_C.mulVecLin) := by
        change LinearMap.range (eqv.symm.toLinearMap.comp (M_C.mulVecLin.comp eqv.toLinearMap)) = _
        rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ eqv.range]
      rw [hrange]
      exact eqv.symm.finrank_map_eq _
    exact h1.trans_le (h2.trans_eq h3)

/-- The matrix-rank dimension function `d_∞(a) = dimOfQuasitrace (charInfty r) a` on `AlgebraA r`. -/
noncomputable def dimFuncInfty (r : ℕ+ → ℕ+) : DimFunc (AlgebraA r) where
  toFun := dimOfQuasitrace (charInfty r)
  nonneg' := fun a => by
    have h := dimOfQuasitrace_charInfty_eq_posEigCount r a
    dsimp only at h; rw [h]; positivity
  map_zero' := by
    have h := dimOfQuasitrace_charInfty_eq_posEigCount r (PosMat.zero (AlgebraA r))
    dsimp only at h; rw [h]
    have h0 : mapMatStarAlgHom (charInfty r) (PosMat.zero (AlgebraA r)).2.1 = 0 := by
      ext i j; exact map_zero (charInfty r)
    simp only [Nat.cast_eq_zero, posEigCount_eq_matrix_rank, h0]
    exact Matrix.rank_zero
  map_one' := by
    have h := dimOfQuasitrace_charInfty_eq_posEigCount r (PosMat.one (AlgebraA r))
    dsimp only at h; rw [h]
    have h1 : mapMatStarAlgHom (charInfty r) (PosMat.one (AlgebraA r)).2.1 = 1 := by
      ext i j; fin_cases i; fin_cases j; exact map_one (charInfty r)
    simp only [posEigCount_eq_matrix_rank, h1]
    have : (CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin (1 : ℕ+)) (Fin (1 : ℕ+)) ℂ)).rank = 1 := by
      change (1 : Matrix (Fin 1) (Fin 1) ℂ).rank = 1
      simp [Matrix.rank_one]
    exact_mod_cast this
  map_oplus' a b := by
    have ha := dimOfQuasitrace_charInfty_eq_posEigCount r a
    have hb := dimOfQuasitrace_charInfty_eq_posEigCount r b
    have hab := dimOfQuasitrace_charInfty_eq_posEigCount r (a.oplus b)
    dsimp only at ha hb hab; rw [ha, hb, hab]
    simp only [posEigCount_eq_matrix_rank, ← Nat.cast_add]
    congr 1
    let Ma := CStarMatrix.ofMatrix.symm (mapMatStarAlgHom (charInfty r) a.2.1)
    let Mb := CStarMatrix.ofMatrix.symm (mapMatStarAlgHom (charInfty r) b.2.1)
    let Mab := CStarMatrix.ofMatrix.symm (mapMatStarAlgHom (charInfty r) (a.oplus b).2.1)
    let e : Fin ((a.oplus b).1 : ℕ) ≃ Fin (a.1 : ℕ) ⊕ Fin (b.1 : ℕ) :=
      finSumFinEquiv.symm
    have hMab_eq : Mab = (Matrix.fromBlocks Ma 0 0 Mb).submatrix e e := by
      ext i j
      change charInfty r (PosMat.blockDiag a.2.1 b.2.1 i j) =
        Matrix.fromBlocks Ma 0 0 Mb (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
      erw [blockDiag_apply]
      obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
      erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      cases si with
      | inl i₁ =>
        cases sj with
        | inl j₁ =>
          simp only [finSumFinEquiv_apply_left, Fin.val_castAdd]
          erw [dif_pos i₁.isLt, dif_pos j₁.isLt]; rfl
        | inr j₂ =>
          have hnot : ¬ ((a.1 : ℕ) + j₂.val < a.1) := by omega
          simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
          erw [dif_pos i₁.isLt, dif_neg hnot]; exact map_zero _
      | inr i₂ =>
        cases sj with
        | inl j₁ =>
          have hnot : ¬ ((a.1 : ℕ) + i₂.val < a.1) := by omega
          simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
          erw [dif_neg hnot, dif_pos j₁.isLt]; exact map_zero _
        | inr j₂ =>
          have hnot1 : ¬ ((a.1 : ℕ) + i₂.val < a.1) := by omega
          have hnot2 : ¬ ((a.1 : ℕ) + j₂.val < a.1) := by omega
          simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
          erw [dif_neg hnot1, dif_neg hnot2]
          have hi2 : (⟨(a.1 : ℕ) + i₂.val - (a.1 : ℕ), by rw [Nat.add_sub_cancel_left]; exact i₂.isLt⟩ : Fin (b.1 : ℕ)) = i₂ :=
            Fin.ext (Nat.add_sub_cancel_left (a.1 : ℕ) i₂.val)
          have hj2 : (⟨(a.1 : ℕ) + j₂.val - (a.1 : ℕ), by rw [Nat.add_sub_cancel_left]; exact j₂.isLt⟩ : Fin (b.1 : ℕ)) = j₂ :=
            Fin.ext (Nat.add_sub_cancel_left (a.1 : ℕ) j₂.val)
          change charInfty r (b.2.1 ⟨(a.1 : ℕ) + i₂.val - (a.1 : ℕ), _⟩ ⟨(a.1 : ℕ) + j₂.val - (a.1 : ℕ), _⟩) = charInfty r (b.2.1 i₂ j₂)
          rw [hi2, hj2]
    change Mab.rank = Ma.rank + Mb.rank
    rw [hMab_eq, Matrix.rank_submatrix _ e e]
    let φ : (Fin (a.1 : ℕ) ⊕ Fin (b.1 : ℕ) → ℂ) ≃ₗ[ℂ] (Fin (a.1 : ℕ) → ℂ) × (Fin (b.1 : ℕ) → ℂ) :=
      LinearEquiv.sumArrowLequivProdArrow (Fin (a.1 : ℕ)) (Fin (b.1 : ℕ)) ℂ ℂ
    have hmap : Submodule.map φ.toLinearMap (LinearMap.range (Matrix.fromBlocks Ma 0 0 Mb).mulVecLin) =
        (LinearMap.range Ma.mulVecLin).prod (LinearMap.range Mb.mulVecLin) := by
      ext ⟨u, v⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod]
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, hw⟩
        have hu : u = (φ ((Matrix.fromBlocks Ma 0 0 Mb).mulVecLin w)).1 := (congrArg Prod.fst hw).symm
        have hv : v = (φ ((Matrix.fromBlocks Ma 0 0 Mb).mulVecLin w)).2 := (congrArg Prod.snd hw).symm
        refine ⟨⟨w ∘ Sum.inl, ?_⟩, ⟨w ∘ Sum.inr, ?_⟩⟩
        · rw [hu]; ext i; simp [φ, Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
        · rw [hv]; ext j; simp [φ, Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      · rintro ⟨⟨w₁, rfl⟩, ⟨w₂, rfl⟩⟩
        refine ⟨(Matrix.fromBlocks Ma 0 0 Mb).mulVecLin (Sum.elim w₁ w₂), ⟨Sum.elim w₁ w₂, rfl⟩, ?_⟩
        ext i <;> simp [φ, Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    let eprod : ((LinearMap.range Ma.mulVecLin).prod (LinearMap.range Mb.mulVecLin)) ≃ₗ[ℂ]
        (LinearMap.range Ma.mulVecLin) × (LinearMap.range Mb.mulVecLin) :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    dsimp [Matrix.rank]
    rw [← φ.finrank_map_eq, hmap, eprod.finrank_eq, Module.finrank_prod]
  mono' := fun {a b} hsub => by
    have ha := dimOfQuasitrace_charInfty_eq_posEigCount r a
    have hb := dimOfQuasitrace_charInfty_eq_posEigCount r b
    dsimp only at ha hb; rw [ha, hb]
    have hsubC : CuntzSubequiv (a.map (charInfty r)) (b.map (charInfty r)) :=
      CuntzSubequiv.map_starAlgHom (charInfty r) hsub
    exact_mod_cast matrix_rank_le_of_cuntzSubequiv _ _ _ _ hsubC

private lemma dimFuncInfty_of_fst_zero (r : ℕ+ → ℕ+) (a : PosMat (AlgebraA r))
    (h0 : ∀ i j, (a.2.1 i j).fst = 0) : dimFuncInfty r a = 0 := by
  change dimOfQuasitrace (charInfty r) a = 0
  have h := dimOfQuasitrace_charInfty_eq_posEigCount r a
  dsimp only at h; rw [h]
  have hM0 : mapMatStarAlgHom (charInfty r) a.2.1 = 0 := by
    ext i j; exact h0 i j
  simp only [Nat.cast_eq_zero, posEigCount_eq_matrix_rank, hM0]
  exact Matrix.rank_zero

lemma dimFuncInfty_aElemPos (r : ℕ+ → ℕ+) (N : ℕ+) :
    dimFuncInfty r (aElemPos r N) = 0 :=
  dimFuncInfty_of_fst_zero r _ (fun i j => by
    fin_cases i; fin_cases j; rfl)

lemma dimFuncInfty_inAlgDirectSum (r : ℕ+ → ℕ+) {w : PosMat (AlgebraA r)}
    (hw : InAlgDirectSum w) : dimFuncInfty r w = 0 := by
  obtain ⟨M, hM⟩ := hw
  exact dimFuncInfty_of_fst_zero r w (fun i j => (hM i j).1)

end RankDimFunc


end BlackadarHandelman
