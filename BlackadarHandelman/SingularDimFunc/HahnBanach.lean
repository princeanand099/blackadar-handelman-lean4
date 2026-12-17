import ChallengeDefs
import BlackadarHandelman.CuntzBasics
import BlackadarHandelman.Quasitraces
import BlackadarHandelman.SingularDimFunc.ObstructionAndRank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.Zorn

open scoped ComplexOrder ENNReal NNReal Topology CStarAlgebra Matrix BigOperators

namespace BlackadarHandelman

/-! ### Section 3: Cuntz Semigroup, Buffer Inequality, and `ℚ`-Hahn–Banach (Lemma 5.2 & Prop 5.3) -/

section HahnBanachConstruction

private def cuntzSetoid (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Setoid (PosMat A) where
  r a b := CuntzSubequiv a b ∧ CuntzSubequiv b a
  iseqv :=
    { refl := fun a => ⟨CuntzSubequiv.refl a, CuntzSubequiv.refl a⟩
      symm := fun ⟨h1, h2⟩ => ⟨h2, h1⟩
      trans := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨CuntzSubequiv.trans h1 h3, CuntzSubequiv.trans h4 h2⟩ }

private def CuntzMonoid (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :=
  Quotient (cuntzSetoid A)

private noncomputable def toW {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : PosMat A) : CuntzMonoid A :=
  Quotient.mk (cuntzSetoid A) a

private noncomputable instance {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Zero (CuntzMonoid A) := ⟨toW (PosMat.zero A)⟩

private noncomputable instance {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Add (CuntzMonoid A) :=
  ⟨Quotient.lift₂ (fun a b => toW (a.oplus b)) (fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ =>
    Quotient.sound ⟨CuntzSubequiv.oplus_mono h1 h3, CuntzSubequiv.oplus_mono h2 h4⟩)⟩

private noncomputable instance {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    AddCommMonoid (CuntzMonoid A) where
  add := (· + ·)
  zero := 0
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
    Quotient.sound ⟨CuntzSubequiv.oplus_assoc a b c, CuntzSubequiv.oplus_assoc_symm a b c⟩
  zero_add := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound ⟨CuntzSubequiv.trans (CuntzSubequiv.oplus_comm _ _) (CuntzSubequiv.oplus_zero_right a),
      CuntzSubequiv.trans (CuntzSubequiv.le_oplus_zero_right a) (CuntzSubequiv.oplus_comm _ _)⟩
  add_zero := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound ⟨CuntzSubequiv.oplus_zero_right a, CuntzSubequiv.le_oplus_zero_right a⟩
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound ⟨CuntzSubequiv.oplus_comm a b, CuntzSubequiv.oplus_comm b a⟩
  nsmul := nsmulRec

private lemma toW_nsmul {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (n : ℕ) (a : PosMat A) : n • toW a = toW (a.nsmul n) := by
  induction n with
  | zero => rfl
  | succ m ih => rw [succ_nsmul', ih]; rfl

private noncomputable instance {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Preorder (CuntzMonoid A) where
  le := Quotient.lift₂ CuntzSubequiv (fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ =>
    propext ⟨fun h => CuntzSubequiv.trans h2 (CuntzSubequiv.trans h h3),
      fun h => CuntzSubequiv.trans h1 (CuntzSubequiv.trans h h4)⟩)
  le_refl := fun x => Quotient.inductionOn x CuntzSubequiv.refl
  le_trans := fun x y z => Quotient.inductionOn₃ x y z fun _ _ _ => CuntzSubequiv.trans

private lemma w_add_le_add {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {x₁ x₂ y₁ y₂ : CuntzMonoid A} (h1 : x₁ ≤ x₂) (h2 : y₁ ≤ y₂) : x₁ + y₁ ≤ x₂ + y₂ :=
  Quotient.inductionOn₂ x₁ x₂
    (fun _ _ => Quotient.inductionOn₂ y₁ y₂ (fun _ _ h1 h2 => CuntzSubequiv.oplus_mono h1 h2)) h1 h2

private lemma w_nsmul_le_nsmul {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (n : ℕ) {x y : CuntzMonoid A} (h : x ≤ y) : n • x ≤ n • y := by
  induction n with
  | zero => simp
  | succ m ih => rw [succ_nsmul', succ_nsmul']; exact w_add_le_add h ih

private lemma w_zero_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (x : CuntzMonoid A) : (0 : CuntzMonoid A) ≤ x :=
  Quotient.inductionOn x CuntzSubequiv.zero_le

private lemma posMat_le_nsmul_one {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : PosMat A) : CuntzSubequiv a ((PosMat.one A).nsmul a.1) := by
  have hle : a.2.1 ≤ (‖a.2.1‖ + 1) • (1 : CStarMatrix (Fin a.1) (Fin a.1) A) :=
    le_trans (Quasitraces.isSelfAdjoint_le_norm_smul_one a.2.2.isSelfAdjoint)
      (Quasitraces.smul_one_le_smul_one (A := CStarMatrix (Fin a.1) (Fin a.1) A)
        (show ‖a.2.1‖ ≤ ‖a.2.1‖ + 1 by linarith))
  have h1 : CuntzSubequiv a ⟨a.1, (‖a.2.1‖ + 1) • (1 : CStarMatrix (Fin a.1) (Fin a.1) A),
      le_trans a.2.2 hle⟩ := CuntzSubequiv.of_le a.2.2 (le_trans a.2.2 hle) hle
  have h2 : CuntzSubequiv ⟨a.1, (‖a.2.1‖ + 1) • (1 : CStarMatrix (Fin a.1) (Fin a.1) A),
      le_trans a.2.2 hle⟩ (exactDiagPos a.1 (1 : A) zero_le_one) := by
    have hsc := CuntzSubequiv.smul_le (by positivity : 0 ≤ ‖a.2.1‖ + 1) (exactDiagPos a.1 (1 : A) zero_le_one)
    have hmat : (‖a.2.1‖ + 1) • (1 : CStarMatrix (Fin a.1) (Fin a.1) A) =
        ((exactDiagPos a.1 (1 : A) zero_le_one).smul (‖a.2.1‖ + 1) (by positivity)).2.1 := by
      simp only [PosMat.smul, exactDiag_one_eq_one]
      exact (Complex.coe_smul (‖a.2.1‖ + 1) (1 : CStarMatrix (Fin a.1) (Fin a.1) A)).symm
    have heq_pm : (⟨a.1, (‖a.2.1‖ + 1) • (1 : CStarMatrix (Fin a.1) (Fin a.1) A), le_trans a.2.2 hle⟩ : PosMat A) =
        (exactDiagPos a.1 (1 : A) zero_le_one).smul (‖a.2.1‖ + 1) (by positivity) :=
      Sigma.ext rfl (heq_of_eq (Subtype.ext hmat))
    rw [heq_pm]; exact hsc
  have hone_eq : PosMat.ofElem (1 : A) zero_le_one = PosMat.one A := by
    have hmat : (PosMat.ofElem (1 : A) zero_le_one).2.1 = (PosMat.one A).2.1 := by
      ext i j; fin_cases i; fin_cases j; rfl
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hmat))
  have h3 : CuntzSubequiv (exactDiagPos a.1 (1 : A) zero_le_one) ((PosMat.one A).nsmul a.1) := by
    rw [← hone_eq]; exact exactDiagPos_le_nsmul a.1 (1 : A) zero_le_one
  exact CuntzSubequiv.trans h1 (CuntzSubequiv.trans h2 h3)

private lemma inAlgDirectSum_oplus {r : ℕ+ → ℕ+} {w₁ w₂ : PosMat (AlgebraA r)}
    (h1 : InAlgDirectSum w₁) (h2 : InAlgDirectSum w₂) : InAlgDirectSum (w₁.oplus w₂) := by
  obtain ⟨M₁, hM₁⟩ := h1
  obtain ⟨M₂, hM₂⟩ := h2
  refine ⟨max M₁ M₂, fun i j => ?_⟩
  change (PosMat.blockDiag w₁.2.1 w₂.2.1 i j).fst = 0 ∧
    ∀ k : ℕ+, max M₁ M₂ < k → (((PosMat.blockDiag w₁.2.1 w₂.2.1 i j).snd.1 : lp (B r) ∞) k) = 0
  erw [blockDiag_apply]
  by_cases hi : i.val < (w₁.1 : ℕ)
  · by_cases hj : j.val < (w₁.1 : ℕ)
    · rw [dif_pos hi, dif_pos hj]
      exact ⟨(hM₁ _ _).1, fun k hk => (hM₁ _ _).2 k (lt_of_le_of_lt (le_max_left _ _) hk)⟩
    · rw [dif_pos hi, dif_neg hj]; exact ⟨rfl, fun _ _ => rfl⟩
  · by_cases hj : j.val < (w₁.1 : ℕ)
    · rw [dif_neg hi, dif_pos hj]; exact ⟨rfl, fun _ _ => rfl⟩
    · rw [dif_neg hi, dif_neg hj]
      exact ⟨(hM₂ _ _).1, fun k hk => (hM₂ _ _).2 k (lt_of_le_of_lt (le_max_right _ _) hk)⟩

private lemma inAlgDirectSum_zero {r : ℕ+ → ℕ+} : InAlgDirectSum (PosMat.zero (AlgebraA r)) :=
  ⟨1, fun i j => ⟨rfl, fun _ _ => rfl⟩⟩

private lemma inAlgDirectSum_nsmul {r : ℕ+ → ℕ+} (n : ℕ) {w : PosMat (AlgebraA r)}
    (hw : InAlgDirectSum w) : InAlgDirectSum (w.nsmul n) := by
  induction n with
  | zero => exact inAlgDirectSum_zero
  | succ m ih => exact inAlgDirectSum_oplus hw ih

/-- **Key Buffer Inequality (Lemma 5.2)**: If
`m₁ • [1] + c₁ • [a_1] + [w₁] + [z] ≤ m₂ • [1] + c₂ • [a_1] + [w₂] + [z]` in `W(AlgebraA r)`
with `w₁, w₂ ∈ InAlgDirectSum`, then `m₁ + c₁ ≤ m₂ + c₂`. -/
private lemma buffer_inequality (r : ℕ+ → ℕ+) (h_obs : GrassmannianObstruction r)
    (m₁ m₂ c₁ c₂ : ℕ) (w₁ w₂ z : PosMat (AlgebraA r))
    (hw₁ : InAlgDirectSum w₁) (hw₂ : InAlgDirectSum w₂)
    (hle : m₁ • toW (PosMat.one (AlgebraA r)) + c₁ • toW (aElemPos r 1) + toW w₁ + toW z ≤
           m₂ • toW (PosMat.one (AlgebraA r)) + c₂ • toW (aElemPos r 1) + toW w₂ + toW z) :
    m₁ + c₁ ≤ m₂ + c₂ := by
  have hm_le : m₁ ≤ m₂ := by
    have hsub : CuntzSubequiv
        (((((PosMat.one (AlgebraA r)).nsmul m₁).oplus ((aElemPos r 1).nsmul c₁)).oplus w₁).oplus z)
        (((((PosMat.one (AlgebraA r)).nsmul m₂).oplus ((aElemPos r 1).nsmul c₂)).oplus w₂).oplus z) := by
      change toW _ ≤ toW _
      change toW ((PosMat.one (AlgebraA r)).nsmul m₁) + toW ((aElemPos r 1).nsmul c₁) + toW w₁ + toW z ≤
        toW ((PosMat.one (AlgebraA r)).nsmul m₂) + toW ((aElemPos r 1).nsmul c₂) + toW w₂ + toW z
      rw [← toW_nsmul, ← toW_nsmul, ← toW_nsmul, ← toW_nsmul]
      exact hle
    have hd := (dimFuncInfty r).mono hsub
    simp only [DimFunc.map_oplus, DimFunc.map_nsmul, DimFunc.map_one, mul_one,
      dimFuncInfty_aElemPos, mul_zero, add_zero, dimFuncInfty_inAlgDirectSum r hw₁,
      dimFuncInfty_inAlgDirectSum r hw₂] at hd
    exact_mod_cast (by linarith : (m₁ : ℝ) ≤ (m₂ : ℝ))
  by_cases hc : c₁ ≤ c₂
  · omega
  push_neg at hc
  let dc : ℕ := c₁ - c₂
  let dm : ℕ := m₂ - m₁
  have hdc_pos : 0 < dc := by omega
  let z' : PosMat (AlgebraA r) :=
    (((PosMat.one (AlgebraA r)).nsmul m₁).oplus ((aElemPos r 1).nsmul c₂)).oplus z
  have hle' : dc • toW (aElemPos r 1) + toW w₁ + toW z' ≤
      dm • toW (PosMat.one (AlgebraA r)) + toW w₂ + toW z' := by
    have h1 : m₁ • toW (PosMat.one (AlgebraA r)) + c₁ • toW (aElemPos r 1) + toW w₁ + toW z =
        dc • toW (aElemPos r 1) + toW w₁ + toW z' := by
      have hc1 : c₁ = dc + c₂ := by omega
      rw [hc1, add_nsmul]
      change _ = dc • toW (aElemPos r 1) + toW w₁ +
        (toW ((PosMat.one (AlgebraA r)).nsmul m₁) + toW ((aElemPos r 1).nsmul c₂) + toW z)
      rw [← toW_nsmul, ← toW_nsmul]; abel
    have h2 : m₂ • toW (PosMat.one (AlgebraA r)) + c₂ • toW (aElemPos r 1) + toW w₂ + toW z =
        dm • toW (PosMat.one (AlgebraA r)) + toW w₂ + toW z' := by
      have hm2 : m₂ = dm + m₁ := by omega
      rw [hm2, add_nsmul]
      change _ = dm • toW (PosMat.one (AlgebraA r)) + toW w₂ +
        (toW ((PosMat.one (AlgebraA r)).nsmul m₁) + toW ((aElemPos r 1).nsmul c₂) + toW z)
      rw [← toW_nsmul, ← toW_nsmul]; abel
    rw [← h1, ← h2]; exact hle
  have hstep : dc • toW (aElemPos r 1) + toW z' ≤
      dm • toW (PosMat.one (AlgebraA r)) + toW w₂ + toW z' :=
    le_trans (by
      have := w_add_le_add (le_refl (dc • toW (aElemPos r 1)))
        (w_add_le_add (w_zero_le (toW w₁)) (le_refl (toW z')))
      simpa [add_assoc] using this) hle'
  have hiter : ∀ L : ℕ, (L * dc) • toW (aElemPos r 1) + toW z' ≤
      (L * dm) • toW (PosMat.one (AlgebraA r)) + L • toW w₂ + toW z' := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      calc ((L + 1) * dc) • toW (aElemPos r 1) + toW z'
          = (L * dc) • toW (aElemPos r 1) + (dc • toW (aElemPos r 1) + toW z') := by
            rw [add_mul, one_mul, add_nsmul, add_assoc]
        _ ≤ (L * dc) • toW (aElemPos r 1) + (dm • toW (PosMat.one (AlgebraA r)) + toW w₂ + toW z') :=
            w_add_le_add le_rfl hstep
        _ = (dm • toW (PosMat.one (AlgebraA r)) + toW w₂) + ((L * dc) • toW (aElemPos r 1) + toW z') := by
            abel
        _ ≤ (dm • toW (PosMat.one (AlgebraA r)) + toW w₂) +
            ((L * dm) • toW (PosMat.one (AlgebraA r)) + L • toW w₂ + toW z') :=
            w_add_le_add le_rfl ih
        _ = ((L + 1) * dm) • toW (PosMat.one (AlgebraA r)) + (L + 1) • toW w₂ + toW z' := by
            rw [add_mul, one_mul, add_nsmul, succ_nsmul]; abel
  obtain ⟨M₂, hM₂⟩ := hw₂
  let L : ℕ := max (M₂ : ℕ) (z'.1 : ℕ) + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  let k : ℕ+ := ⟨L * dc, Nat.mul_pos hL_pos hdc_pos⟩
  have hk_gt : M₂ < k := by
    change (M₂ : ℕ) < L * dc
    have : (M₂ : ℕ) < L := by omega
    nlinarith
  have hbound_L : toW ((aElemPos r 1).nsmul k) ≤
      toW (((PosMat.one (AlgebraA r)).nsmul (L * dm + z'.1)).oplus (w₂.nsmul L)) := by
    calc toW ((aElemPos r 1).nsmul k)
        = (L * dc) • toW (aElemPos r 1) := (toW_nsmul (L * dc) (aElemPos r 1)).symm
      _ ≤ (L * dc) • toW (aElemPos r 1) + toW z' := by
          simpa using w_add_le_add (le_refl ((L * dc) • toW (aElemPos r 1))) (w_zero_le (toW z'))
      _ ≤ (L * dm) • toW (PosMat.one (AlgebraA r)) + L • toW w₂ + toW z' := hiter L
      _ ≤ (L * dm) • toW (PosMat.one (AlgebraA r)) + L • toW w₂ +
          (z'.1 : ℕ) • toW (PosMat.one (AlgebraA r)) := by
          refine w_add_le_add le_rfl ?_
          rw [toW_nsmul]
          exact posMat_le_nsmul_one z'
      _ = (L * dm + z'.1) • toW (PosMat.one (AlgebraA r)) + L • toW w₂ := by
          rw [add_nsmul (toW (PosMat.one (AlgebraA r))) (L * dm) (z'.1 : ℕ), add_assoc, add_comm (L • toW w₂), ← add_assoc]
      _ = toW (((PosMat.one (AlgebraA r)).nsmul (L * dm + z'.1)).oplus (w₂.nsmul L)) := by
          rw [toW_nsmul, toW_nsmul]; rfl
  have hw_vanish : ∀ V : Gr (k : ℕ) (blockDim r k),
      mapMatStarAlgHom (evalSummandPoint r k V) (w₂.nsmul L).2.1 = 0 := by
    have hgen : ∀ (m : ℕ) (V : Gr (k : ℕ) (blockDim r k)),
        mapMatStarAlgHom (evalSummandPoint r k V) (w₂.nsmul m).2.1 = 0 := by
      intro m V
      induction m with
      | zero => exact map_zero _
      | succ m ih =>
        refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => ?_)
        change evalSummandPoint r k V (PosMat.blockDiag w₂.2.1 (w₂.nsmul m).2.1 i j) = 0
        erw [blockDiag_apply]
        by_cases hi : i.val < (w₂.1 : ℕ)
        · by_cases hj : j.val < (w₂.1 : ℕ)
          · rw [dif_pos hi, dif_pos hj]
            change (w₂.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩).fst • 1 +
              (((w₂.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩).snd.1 : lp (B r) ∞) k) V = 0
            rw [(hM₂ _ _).1, (hM₂ _ _).2 k hk_gt]; simp
          · rw [dif_pos hi, dif_neg hj]; exact map_zero _
        · by_cases hj : j.val < (w₂.1 : ℕ)
          · rw [dif_neg hi, dif_pos hj]; exact map_zero _
          · rw [dif_neg hi, dif_neg hj]
            exact congrArg (fun M : CStarMatrix (Fin ((w₂.nsmul m).1 : ℕ)) (Fin ((w₂.nsmul m).1 : ℕ)) _ => M _ _) ih
    exact hgen L
  have hobs_res : (k : ℕ) ≤ L * dm + z'.1 :=
    quotient_obstruction_aElem_with_vanishing r h_obs k (L * dm + z'.1) (w₂.nsmul L)
      hw_vanish hbound_L
  have hL_gt : (z'.1 : ℕ) < L := by omega
  have hdc_le_dm : dc ≤ dm := by change L * dc ≤ L * dm + z'.1 at hobs_res; nlinarith
  omega

/-- The rational vector space `G_ℚ` generated by `CuntzMonoid A` modulo monoid additivity. -/
private noncomputable def relSubmodule (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Submodule ℚ (CuntzMonoid A →₀ ℚ) :=
  Submodule.span ℚ
    ({Finsupp.single (0 : CuntzMonoid A) (1 : ℚ)} ∪
     { v | ∃ x y : CuntzMonoid A,
        v = Finsupp.single (x + y) 1 - Finsupp.single x 1 - Finsupp.single y 1 })

private abbrev GQ (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :=
  (CuntzMonoid A →₀ ℚ) ⧸ relSubmodule A

private noncomputable def toGQ {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    CuntzMonoid A →+ GQ A where
  toFun x := Submodule.Quotient.mk (Finsupp.single x (1 : ℚ))
  map_zero' := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Or.inl rfl)
  map_add' x y := by
    rw [← Submodule.Quotient.mk_add, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    have hmem : Finsupp.single (x + y) (1 : ℚ) - Finsupp.single x 1 - Finsupp.single y 1 ∈
        relSubmodule A :=
      Submodule.subset_span (Or.inr ⟨x, y, rfl⟩)
    have hneg : -(Finsupp.single (x + y) (1 : ℚ) - Finsupp.single x 1 - Finsupp.single y 1) =
        Finsupp.single x 1 + Finsupp.single y 1 - Finsupp.single (x + y) 1 := by abel
    rw [← hneg]
    exact Submodule.neg_mem _ hmem

private lemma toGQ_nsmul {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (n : ℕ) (x : CuntzMonoid A) : toGQ (n • x) = (n : ℚ) • toGQ x := by
  rw [map_nsmul, Nat.cast_smul_eq_nsmul]

private lemma exists_rep_GQ {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (z : GQ A) : ∃ (N : ℕ+) (a b : CuntzMonoid A), (N : ℚ) • z = toGQ b - toGQ a := by
  refine Quotient.inductionOn' z fun f => ?_
  let N : ℕ+ := ⟨∏ x ∈ f.support, (f x).den, Finset.prod_pos fun x _ => (f x).pos⟩
  have hmul_int : ∀ x ∈ f.support, ∃ k : ℤ, (N : ℚ) * f x = (k : ℚ) := by
    intro x hx
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x => (f x).den) hx
    refine ⟨(f x).num * (m : ℤ), ?_⟩
    change ((∏ i ∈ f.support, (f i).den : ℕ) : ℚ) * f x = _
    rw [hm]; push_cast
    calc ((f x).den : ℚ) * (m : ℚ) * f x = (f x * ((f x).den : ℚ)) * (m : ℚ) := by ring
      _ = ((f x).num : ℚ) * (m : ℚ) := by rw [Rat.mul_den_eq_num]
  choose k hk using hmul_int
  let b : CuntzMonoid A := ∑ x ∈ f.support.attach, (k x.1 x.2).toNat • x.1
  let a : CuntzMonoid A := ∑ x ∈ f.support.attach, (-k x.1 x.2).toNat • x.1
  refine ⟨N, a, b, ?_⟩
  have hf_sum : (Submodule.Quotient.mk f : GQ A) = ∑ x ∈ f.support.attach, (f x.1) • toGQ x.1 := by
    have h1 : f = ∑ x ∈ f.support, f x • Finsupp.single x (1 : ℚ) := by
      conv_lhs => rw [← Finsupp.sum_single f]
      simp [Finsupp.sum, Finsupp.smul_single]
    conv_lhs => rw [h1]
    change Submodule.mkQ (relSubmodule A) (∑ x ∈ f.support, f x • Finsupp.single x (1 : ℚ)) = _
    rw [map_sum,
      ← Finset.sum_attach f.support (fun x => (relSubmodule A).mkQ (f x • Finsupp.single x (1 : ℚ)))]
    refine Finset.sum_congr rfl fun x _ => map_smul (relSubmodule A).mkQ (f x.1) _
  change (N : ℚ) • (Submodule.Quotient.mk f : GQ A) = toGQ b - toGQ a
  rw [hf_sum, Finset.smul_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul, hk x.1 x.2, toGQ_nsmul, toGQ_nsmul, ← sub_smul]
  congr 1
  exact_mod_cast (by omega : k x.1 x.2 = ((k x.1 x.2).toNat : ℤ) - ((-k x.1 x.2).toNat : ℤ))

/-- Grothendieck cancellation for `toGQ`: `toGQ X = toGQ Y` implies `∃ P s, P • X + s = P • Y + s`. -/
private lemma toGQ_eq_iff_cancel {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (X Y : CuntzMonoid A) (hXY : toGQ X = toGQ Y) :
    ∃ (P : ℕ+) (s : CuntzMonoid A), (P : ℕ) • X + s = (P : ℕ) • Y + s := by
  classical
  have hmem : Finsupp.single X (1 : ℚ) - Finsupp.single Y 1 ∈ relSubmodule A := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]; exact sub_eq_zero.mpr hXY
  rw [relSubmodule, Submodule.mem_span_iff_exists_finset_subset] at hmem
  obtain ⟨f_c, t_fin, ht_sub, hf_supp, hsum_eq⟩ := hmem
  let P : ℕ+ := ⟨∏ g ∈ t_fin, (f_c g).den, Finset.prod_pos fun g _ => (f_c g).pos⟩
  have hmul_int : ∀ g ∈ t_fin, ∃ k : ℤ, (P : ℚ) * f_c g = (k : ℚ) := by
    intro g hg
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun g => (f_c g).den) hg
    refine ⟨(f_c g).num * (m : ℤ), ?_⟩
    change ((∏ i ∈ t_fin, (f_c i).den : ℕ) : ℚ) * f_c g = _
    rw [hm]; push_cast
    calc ((f_c g).den : ℚ) * (m : ℚ) * f_c g = (f_c g * ((f_c g).den : ℚ)) * (m : ℚ) := by ring
      _ = ((f_c g).num : ℚ) * (m : ℚ) := by rw [Rat.mul_den_eq_num]
  choose kc hkc using hmul_int
  let evalPos : (CuntzMonoid A →₀ ℤ) → CuntzMonoid A :=
    fun f => ∑ x ∈ f.support, (f x).toNat • x
  let evalNeg : (CuntzMonoid A →₀ ℤ) → CuntzMonoid A :=
    fun f => ∑ x ∈ f.support, (-f x).toNat • x
  have heval_add : ∀ f₁ f₂ : CuntzMonoid A →₀ ℤ,
      evalPos (f₁ + f₂) + evalNeg f₁ + evalNeg f₂ =
      evalNeg (f₁ + f₂) + evalPos f₁ + evalPos f₂ := by
    intro f₁ f₂
    let U := f₁.support ∪ f₂.support
    have hsum_U : ∀ (f : CuntzMonoid A →₀ ℤ), f.support ⊆ U →
        evalPos f = ∑ x ∈ U, (f x).toNat • x ∧ evalNeg f = ∑ x ∈ U, (-f x).toNat • x := by
      intro f hsub
      exact ⟨Finset.sum_subset hsub (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]),
        Finset.sum_subset hsub (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx])⟩
    rw [(hsum_U (f₁ + f₂) Finsupp.support_add).1, (hsum_U (f₁ + f₂) Finsupp.support_add).2,
      (hsum_U f₁ Finset.subset_union_left).1, (hsum_U f₁ Finset.subset_union_left).2,
      (hsum_U f₂ Finset.subset_union_right).1, (hsum_U f₂ Finset.subset_union_right).2,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finsupp.add_apply, ← add_nsmul]
    congr 1; omega
  have heval_neg : ∀ f : CuntzMonoid A →₀ ℤ, evalPos (-f) = evalNeg f ∧ evalNeg (-f) = evalPos f := by
    intro f; constructor <;> simp [evalPos, evalNeg]
  let Bal (f : CuntzMonoid A →₀ ℤ) : Prop := ∃ s : CuntzMonoid A, evalPos f + s = evalNeg f + s
  have hBal_zero : Bal 0 := ⟨0, by simp [evalPos, evalNeg]⟩
  have hBal_neg : ∀ {f}, Bal f → Bal (-f) := fun ⟨s, hs⟩ =>
    ⟨s, by rw [(heval_neg _).1, (heval_neg _).2]; exact hs.symm⟩
  have hBal_add : ∀ {f₁ f₂}, Bal f₁ → Bal f₂ → Bal (f₁ + f₂) := by
    rintro f₁ f₂ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    refine ⟨evalNeg f₁ + evalNeg f₂ + s₁ + s₂, ?_⟩
    calc evalPos (f₁ + f₂) + (evalNeg f₁ + evalNeg f₂ + s₁ + s₂)
        = (evalPos (f₁ + f₂) + evalNeg f₁ + evalNeg f₂) + s₁ + s₂ := by abel
      _ = (evalNeg (f₁ + f₂) + evalPos f₁ + evalPos f₂) + s₁ + s₂ := by rw [heval_add]
      _ = evalNeg (f₁ + f₂) + (evalPos f₁ + s₁) + (evalPos f₂ + s₂) := by abel
      _ = evalNeg (f₁ + f₂) + (evalNeg f₁ + s₁) + (evalNeg f₂ + s₂) := by rw [hs₁, hs₂]
      _ = evalNeg (f₁ + f₂) + (evalNeg f₁ + evalNeg f₂ + s₁ + s₂) := by abel
  have hBal_zsmul : ∀ (k : ℤ) {f}, Bal f → Bal (k • f) := by
    intro k f hf
    have hnat : ∀ n : ℕ, Bal ((n : ℤ) • f) := by
      intro n; induction n with
      | zero => simpa using hBal_zero
      | succ m ih => rw [Nat.cast_succ, add_smul, one_smul]; exact hBal_add ih hf
    rcases Int.natAbs_eq k with hk | hk
    · rw [hk]; exact hnat k.natAbs
    · rw [hk, neg_smul]; exact hBal_neg (hnat k.natAbs)
  -- Each generator `g ∈ t_fin` lifts to `gZ` with `Bal gZ`
  have hgen_lift : ∀ g ∈ t_fin, ∃ gZ : CuntzMonoid A →₀ ℤ,
      (∀ x, (gZ x : ℚ) = g x) ∧ Bal gZ := by
    intro g hg
    rcases ht_sub hg with rfl | ⟨u, v, rfl⟩
    · refine ⟨Finsupp.single 0 1, fun x => by
          simp only [Finsupp.single_apply]; split_ifs <;> simp,
        ⟨0, by simp [evalPos, evalNeg]⟩⟩
    · refine ⟨Finsupp.single (u + v) 1 + (-Finsupp.single u 1) + (-Finsupp.single v 1),
        fun x => by
          simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.single_apply]
          split_ifs <;> push_cast <;> ring, ?_⟩
      let f1 : CuntzMonoid A →₀ ℤ := Finsupp.single (u + v) 1 + (-Finsupp.single u 1)
      have h1 := heval_add (Finsupp.single (u + v) 1) (-Finsupp.single u 1)
      have h2 := heval_add f1 (-Finsupp.single v 1)
      have hp1 : evalPos (Finsupp.single (u + v) 1) = u + v := by simp [evalPos]
      have hn1 : evalNeg (Finsupp.single (u + v) 1) = 0 := by simp [evalNeg]
      have hp2 : evalPos (-Finsupp.single u 1) = 0 := by rw [(heval_neg _).1]; simp [evalNeg]
      have hn2 : evalNeg (-Finsupp.single u 1) = u := by rw [(heval_neg _).2]; simp [evalPos]
      have hp3 : evalPos (-Finsupp.single v 1) = 0 := by rw [(heval_neg _).1]; simp [evalNeg]
      have hn3 : evalNeg (-Finsupp.single v 1) = v := by rw [(heval_neg _).2]; simp [evalPos]
      rw [hp1, hn1, hp2, hn2, add_zero, add_zero] at h1
      rw [hp3, hn3, add_zero] at h2
      refine ⟨evalNeg f1 + u + v, ?_⟩
      calc evalPos (f1 + -Finsupp.single v 1) + (evalNeg f1 + u + v)
          = (evalPos (f1 + -Finsupp.single v 1) + evalNeg f1 + v) + u := by abel
        _ = (evalNeg (f1 + -Finsupp.single v 1) + evalPos f1) + u := by rw [h2]
        _ = evalNeg (f1 + -Finsupp.single v 1) + (evalPos f1 + u) := by abel
        _ = evalNeg (f1 + -Finsupp.single v 1) + (evalNeg f1 + (u + v)) := by rw [h1]
        _ = evalNeg (f1 + -Finsupp.single v 1) + (evalNeg f1 + u + v) := by abel
  choose gZ hgZ_eq hgZ_bal using hgen_lift
  let F : CuntzMonoid A →₀ ℤ := ∑ g ∈ t_fin.attach, (kc g.1 g.2) • (gZ g.1 g.2)
  have hF_bal : Bal F := by
    dsimp [F]
    refine Finset.sum_induction _ Bal (fun _ _ => hBal_add) hBal_zero ?_
    intro g _; exact hBal_zsmul _ (hgZ_bal g.1 g.2)
  have hF_eq : F = ((P : ℕ) : ℤ) • Finsupp.single X 1 + (-(((P : ℕ) : ℤ) • Finsupp.single Y 1)) := by
    ext x
    apply Rat.intCast_injective
    have h1 : (F x : ℚ) = ∑ g ∈ t_fin.attach, (P : ℚ) * f_c g.1 * g.1 x := by
      dsimp [F]
      rw [Finsupp.finset_sum_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, ← hkc g.1 g.2, hgZ_eq g.1 g.2 x]
    have h2 : (∑ g ∈ t_fin.attach, (P : ℚ) * f_c g.1 * g.1 x) =
        (P : ℚ) * ((Finsupp.single X (1 : ℚ) - Finsupp.single Y (1 : ℚ) : CuntzMonoid A →₀ ℚ) x) := by
      rw [← hsum_eq, Finsupp.finsetSum_apply, Finset.mul_sum]
      rw [← Finset.sum_attach t_fin (fun g => (P : ℚ) * (f_c g • g) x)]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finsupp.smul_apply, smul_eq_mul, mul_assoc]
    rw [h1, h2]
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      smul_eq_mul, Finsupp.single_apply]
    split_ifs <;> push_cast <;> ring
  obtain ⟨s₀, hs₀⟩ := hF_bal
  have hadd_XY := heval_add (((P : ℕ) : ℤ) • Finsupp.single X 1) (-(((P : ℕ) : ℤ) • Finsupp.single Y 1))
  rw [← hF_eq] at hadd_XY
  have hpX : evalPos (((P : ℕ) : ℤ) • Finsupp.single X 1) = (P : ℕ) • X := by
    have : ((P : ℕ) : ℤ) • Finsupp.single X (1 : ℤ) = Finsupp.single X ((P : ℕ) : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]; dsimp [evalPos]
    rw [Finsupp.support_single_ne_zero _ (by exact_mod_cast P.pos.ne'), Finset.sum_singleton,
      Finsupp.single_eq_same]; simp
  have hnX : evalNeg (((P : ℕ) : ℤ) • Finsupp.single X 1) = 0 := by
    have : ((P : ℕ) : ℤ) • Finsupp.single X (1 : ℤ) = Finsupp.single X ((P : ℕ) : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]; dsimp [evalNeg]
    rw [Finsupp.support_single_ne_zero _ (by exact_mod_cast P.pos.ne'), Finset.sum_singleton,
      Finsupp.single_eq_same]
    have : (-((P : ℕ) : ℤ)).toNat = 0 := by omega
    rw [this, zero_smul]
  have hpY : evalPos (-(((P : ℕ) : ℤ) • Finsupp.single Y 1)) = 0 := by
    rw [(heval_neg _).1]
    have : ((P : ℕ) : ℤ) • Finsupp.single Y (1 : ℤ) = Finsupp.single Y ((P : ℕ) : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]; dsimp [evalNeg]
    rw [Finsupp.support_single_ne_zero _ (by exact_mod_cast P.pos.ne'), Finset.sum_singleton,
      Finsupp.single_eq_same]
    have : (-((P : ℕ) : ℤ)).toNat = 0 := by omega
    rw [this, zero_smul]
  have hnY : evalNeg (-(((P : ℕ) : ℤ) • Finsupp.single Y 1)) = (P : ℕ) • Y := by
    rw [(heval_neg _).2]
    have : ((P : ℕ) : ℤ) • Finsupp.single Y (1 : ℤ) = Finsupp.single Y ((P : ℕ) : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]; dsimp [evalPos]
    rw [Finsupp.support_single_ne_zero _ (by exact_mod_cast P.pos.ne'), Finset.sum_singleton,
      Finsupp.single_eq_same]; simp
  rw [hpX, hnX, hpY, hnY, add_zero, add_zero] at hadd_XY
  refine ⟨P, evalNeg F + s₀, ?_⟩
  calc (P : ℕ) • X + (evalNeg F + s₀)
      = (evalNeg F + (P : ℕ) • X) + s₀ := by abel
    _ = (evalPos F + (P : ℕ) • Y) + s₀ := by rw [← hadd_XY]
    _ = (P : ℕ) • Y + (evalPos F + s₀) := by abel
    _ = (P : ℕ) • Y + (evalNeg F + s₀) := by rw [hs₀]

/-- Positive cone on `GQ A` induced by the Cuntz preorder with cancellation buffer. -/
private def Cone (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Set (GQ A) :=
  { z | ∃ (n : ℕ+) (a b c : CuntzMonoid A), (n : ℚ) • z = toGQ b - toGQ a ∧ a + c ≤ b + c }

private lemma zero_mem_Cone {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    (0 : GQ A) ∈ Cone A :=
  ⟨1, 0, 0, 0, by simp, le_rfl⟩

private lemma add_mem_Cone {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {z₁ z₂ : GQ A} (h1 : z₁ ∈ Cone A) (h2 : z₂ ∈ Cone A) : z₁ + z₂ ∈ Cone A := by
  obtain ⟨n₁, a₁, b₁, c₁, heq₁, hle₁⟩ := h1
  obtain ⟨n₂, a₂, b₂, c₂, heq₂, hle₂⟩ := h2
  refine ⟨n₁ * n₂, (n₂ : ℕ) • a₁ + (n₁ : ℕ) • a₂, (n₂ : ℕ) • b₁ + (n₁ : ℕ) • b₂,
    (n₂ : ℕ) • c₁ + (n₁ : ℕ) • c₂, ?_, ?_⟩
  · have h_lhs : ((n₁ * n₂ : ℕ+) : ℚ) • (z₁ + z₂) =
        (n₂ : ℚ) • ((n₁ : ℚ) • z₁) + (n₁ : ℚ) • ((n₂ : ℚ) • z₂) := by
      rw [smul_add, smul_smul, smul_smul]; push_cast; rw [mul_comm (n₂ : ℚ) (n₁ : ℚ)]
    rw [h_lhs, heq₁, heq₂, map_add, map_add, toGQ_nsmul, toGQ_nsmul, toGQ_nsmul, toGQ_nsmul,
      smul_sub, smul_sub]
    abel
  · have h1' := w_nsmul_le_nsmul (n₂ : ℕ) hle₁
    have h2' := w_nsmul_le_nsmul (n₁ : ℕ) hle₂
    rw [nsmul_add, nsmul_add] at h1' h2'
    convert w_add_le_add h1' h2' using 1 <;> abel

private lemma smul_mem_Cone {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {q : ℚ} (hq : 0 ≤ q) {z : GQ A} (hz : z ∈ Cone A) : q • z ∈ Cone A := by
  obtain ⟨n, a, b, c, heq, hle⟩ := hz
  let m : ℕ+ := ⟨q.den, q.pos⟩
  let p : ℕ := q.num.toNat
  have hq_eq : q = (p : ℚ) / (m : ℚ) := by
    have hp : (p : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
    rw [← Rat.num_div_den q, ← hp]; rfl
  refine ⟨m * n, p • a, p • b, p • c, ?_, ?_⟩
  · have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.pos.ne'
    have h_lhs : ((m * n : ℕ+) : ℚ) • (q • z) = (p : ℚ) • ((n : ℚ) • z) := by
      rw [smul_smul, smul_smul]; congr 1; rw [hq_eq]; push_cast; field_simp [hm_ne]
    rw [h_lhs, heq, toGQ_nsmul, toGQ_nsmul, smul_sub]
  · have h' := w_nsmul_le_nsmul p hle
    rwa [nsmul_add, nsmul_add] at h'

private noncomputable def dimFuncToGQ {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (d : DimFunc A) : GQ A →ₗ[ℚ] ℝ := by
  let dW : CuntzMonoid A → ℝ := Quotient.lift d (fun _ _ ⟨h1, h2⟩ => le_antisymm (d.mono h1) (d.mono h2))
  let L : (CuntzMonoid A →₀ ℚ) →ₗ[ℚ] ℝ := Finsupp.linearCombination ℚ dW
  refine Submodule.liftQ (relSubmodule A) L ?_
  rw [relSubmodule, Submodule.span_le]
  rintro v (rfl | ⟨x, y, rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, L, Finsupp.linearCombination_single, one_smul]
    exact d.map_zero
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, L, Finsupp.linearCombination_single,
      one_smul]
    refine Quotient.inductionOn₂ x y fun a b => ?_
    change d (a.oplus b) - d a - d b = 0
    rw [d.map_oplus]; ring

private lemma dimFuncToGQ_toGQ {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (d : DimFunc A) (a : PosMat A) : dimFuncToGQ d (toGQ (toW a)) = d a := by
  change (Finsupp.linearCombination ℚ (Quotient.lift d _)) (Finsupp.single (toW a) 1) = d a
  erw [Finsupp.linearCombination_single, one_smul]; rfl

private lemma dimFuncToGQ_nonneg_of_Cone {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (d : DimFunc A) {z : GQ A} (hz : z ∈ Cone A) :
    0 ≤ dimFuncToGQ d z := by
  obtain ⟨n, a, b, c, heq, hle⟩ := hz
  have h1 : (n : ℝ) * dimFuncToGQ d z = dimFuncToGQ d (toGQ b) - dimFuncToGQ d (toGQ a) := by
    have := congrArg (dimFuncToGQ d) heq
    rw [map_smul, map_sub] at this
    simpa [Rat.smul_def] using this
  have hle_d : dimFuncToGQ d (toGQ a) + dimFuncToGQ d (toGQ c) ≤
      dimFuncToGQ d (toGQ b) + dimFuncToGQ d (toGQ c) := by
    refine Quotient.inductionOn₃ a b c (fun a₀ b₀ c₀ h => ?_) hle
    have h' := d.mono h
    simp only [DimFunc.map_oplus] at h'
    change dimFuncToGQ d (toGQ (toW a₀)) + dimFuncToGQ d (toGQ (toW c₀)) ≤
      dimFuncToGQ d (toGQ (toW b₀)) + dimFuncToGQ d (toGQ (toW c₀))
    rw [dimFuncToGQ_toGQ, dimFuncToGQ_toGQ, dimFuncToGQ_toGQ]
    exact h'
  have hn_pos : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  nlinarith

private noncomputable def uGQ (r : ℕ+ → ℕ+) : GQ (AlgebraA r) :=
  toGQ (toW (PosMat.one (AlgebraA r)))

private noncomputable def v1GQ (r : ℕ+ → ℕ+) : GQ (AlgebraA r) :=
  toGQ (toW (aElemPos r 1))

private lemma exists_upper_bound_Cone (r : ℕ+ → ℕ+) (z : GQ (AlgebraA r)) :
    ∃ q : ℚ, q • uGQ r - z ∈ Cone (AlgebraA r) := by
  obtain ⟨N, a, b, heq⟩ := exists_rep_GQ z
  refine Quotient.inductionOn₂ a b (fun a₀ b₀ heq => ?_) heq
  refine ⟨(b₀.1 : ℚ) / (N : ℚ), ?_⟩
  refine ⟨N, toW b₀, (b₀.1 : ℕ) • toW (PosMat.one (AlgebraA r)) + toW a₀, 0, ?_, ?_⟩
  · have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ hN_ne, heq, map_add, toGQ_nsmul]
    change _ = (b₀.1 : ℚ) • toGQ (toW (PosMat.one (AlgebraA r))) + toGQ ⟦a₀⟧ - toGQ ⟦b₀⟧
    dsimp [uGQ]; abel
  · rw [add_zero, add_zero]
    calc toW b₀ ≤ toW ((PosMat.one (AlgebraA r)).nsmul b₀.1) := posMat_le_nsmul_one b₀
      _ = (b₀.1 : ℕ) • toW (PosMat.one (AlgebraA r)) := (toW_nsmul _ _).symm
      _ ≤ (b₀.1 : ℕ) • toW (PosMat.one (AlgebraA r)) + toW a₀ := by
          simpa using w_add_le_add le_rfl (w_zero_le (toW a₀))

private noncomputable def gauge (r : ℕ+ → ℕ+) (z : GQ (AlgebraA r)) : ℝ :=
  sInf { t : ℝ | ∃ q : ℚ, t = (q : ℝ) ∧ q • uGQ r - z ∈ Cone (AlgebraA r) }

private lemma gauge_set_nonempty (r : ℕ+ → ℕ+) (z : GQ (AlgebraA r)) :
    { t : ℝ | ∃ q : ℚ, t = (q : ℝ) ∧ q • uGQ r - z ∈ Cone (AlgebraA r) }.Nonempty := by
  obtain ⟨q, hq⟩ := exists_upper_bound_Cone r z
  exact ⟨(q : ℝ), q, rfl, hq⟩

private lemma gauge_set_bddBelow (r : ℕ+ → ℕ+) (z : GQ (AlgebraA r)) :
    BddBelow { t : ℝ | ∃ q : ℚ, t = (q : ℝ) ∧ q • uGQ r - z ∈ Cone (AlgebraA r) } := by
  obtain ⟨q₀, hq₀⟩ := exists_upper_bound_Cone r (-z)
  refine ⟨-(q₀ : ℝ), ?_⟩
  rintro t ⟨q, rfl, hq⟩
  have hsum : (q + q₀) • uGQ r ∈ Cone (AlgebraA r) := by
    have : (q + q₀) • uGQ r = (q • uGQ r - z) + (q₀ • uGQ r - (-z)) := by rw [add_smul]; abel
    rw [this]; exact add_mem_Cone hq hq₀
  have hnn := dimFuncToGQ_nonneg_of_Cone (dimFuncInfty r) hsum
  rw [map_smul] at hnn
  have hu : dimFuncToGQ (dimFuncInfty r) (uGQ r) = 1 := by
    dsimp [uGQ]; rw [dimFuncToGQ_toGQ, DimFunc.map_one]
  rw [hu, Rat.smul_def, mul_one] at hnn
  push_cast at hnn; linarith

private lemma gauge_add_le (r : ℕ+ → ℕ+) (x y : GQ (AlgebraA r)) :
    gauge r (x + y) ≤ gauge r x + gauge r y := by
  have hle : ∀ (q₁ q₂ : ℚ), q₁ • uGQ r - x ∈ Cone (AlgebraA r) →
      q₂ • uGQ r - y ∈ Cone (AlgebraA r) → gauge r (x + y) ≤ (q₁ : ℝ) + (q₂ : ℝ) := by
    intro q₁ q₂ h1 h2
    have hmem : (q₁ + q₂) • uGQ r - (x + y) ∈ Cone (AlgebraA r) := by
      have : (q₁ + q₂) • uGQ r - (x + y) = (q₁ • uGQ r - x) + (q₂ • uGQ r - y) := by
        rw [add_smul]; abel
      rw [this]; exact add_mem_Cone h1 h2
    exact csInf_le (gauge_set_bddBelow r (x + y)) ⟨q₁ + q₂, by push_cast; rfl, hmem⟩
  have h1 : ∀ q₁ : ℚ, q₁ • uGQ r - x ∈ Cone (AlgebraA r) →
      gauge r (x + y) - (q₁ : ℝ) ≤ gauge r y := by
    intro q₁ h1
    refine le_csInf (gauge_set_nonempty r y) ?_
    rintro t ⟨q₂, rfl, h2⟩; linarith [hle q₁ q₂ h1 h2]
  have h2 : gauge r (x + y) - gauge r y ≤ gauge r x := by
    refine le_csInf (gauge_set_nonempty r x) ?_
    rintro t ⟨q₁, rfl, h1'⟩; linarith [h1 q₁ h1']
  linarith

private lemma gauge_smul (r : ℕ+ → ℕ+) {q : ℚ} (hq : 0 ≤ q) (x : GQ (AlgebraA r)) :
    gauge r (q • x) = (q : ℝ) * gauge r x := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp only [zero_smul, Rat.cast_zero, zero_mul]
    apply le_antisymm
    · exact csInf_le (gauge_set_bddBelow r 0) ⟨0, by simp, by simpa using zero_mem_Cone⟩
    · refine le_csInf (gauge_set_nonempty r 0) ?_
      rintro t ⟨q', rfl, hq'⟩
      rw [sub_zero] at hq'
      have hnn := dimFuncToGQ_nonneg_of_Cone (dimFuncInfty r) hq'
      rw [map_smul] at hnn
      have hu : dimFuncToGQ (dimFuncInfty r) (uGQ r) = 1 := by
        dsimp [uGQ]; rw [dimFuncToGQ_toGQ, DimFunc.map_one]
      rw [hu, Rat.smul_def, mul_one] at hnn
      exact hnn
  · apply le_antisymm
    · have hle : ∀ q' : ℚ, q' • uGQ r - x ∈ Cone (AlgebraA r) →
          gauge r (q • x) / (q : ℝ) ≤ (q' : ℝ) := by
        intro q' hq'
        have hmem : (q * q') • uGQ r - q • x ∈ Cone (AlgebraA r) := by
          have : (q * q') • uGQ r - q • x = q • (q' • uGQ r - x) := by rw [smul_sub, smul_smul]
          rw [this]; exact smul_mem_Cone hq hq'
        have h : gauge r (q • x) ≤ (q : ℝ) * (q' : ℝ) :=
          csInf_le (gauge_set_bddBelow r (q • x)) ⟨q * q', by push_cast; rfl, hmem⟩
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
        exact (div_le_iff₀ hqR).mpr (by linarith)
      have hdiv : gauge r (q • x) / (q : ℝ) ≤ gauge r x :=
        le_csInf (gauge_set_nonempty r x) (by rintro t ⟨q', rfl, hq'⟩; exact hle q' hq')
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      linarith [(div_le_iff₀ hqR).mp hdiv]
    · refine le_csInf (gauge_set_nonempty r (q • x)) ?_
      rintro t ⟨q', rfl, hq'⟩
      have hmem : (q⁻¹ * q') • uGQ r - x ∈ Cone (AlgebraA r) := by
        have : (q⁻¹ * q') • uGQ r - x = q⁻¹ • (q' • uGQ r - q • x) := by
          rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hq_pos.ne', one_smul]
        rw [this]; exact smul_mem_Cone (inv_nonneg.mpr hq) hq'
      have h : gauge r x ≤ (q : ℝ)⁻¹ * (q' : ℝ) := by
        have := csInf_le (gauge_set_bddBelow r x) ⟨q⁻¹ * q', by push_cast; rfl, hmem⟩
        simpa [gauge] using this
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      calc (q : ℝ) * gauge r x ≤ (q : ℝ) * ((q : ℝ)⁻¹ * (q' : ℝ)) := by gcongr
        _ = (q' : ℝ) := by field_simp [hqR.ne']

/-- Standard `ℚ`-Hahn–Banach extension theorem via Zorn's Lemma. -/
private theorem exists_extension_of_le_sublinear_rat
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (p : V → ℝ)
    (hp_add : ∀ x y, p (x + y) ≤ p x + p y)
    (hp_smul : ∀ (q : ℚ), 0 ≤ q → ∀ x, p (q • x) = (q : ℝ) * p x)
    (S₀ : Submodule ℚ V) (g₀ : S₀ →ₗ[ℚ] ℝ)
    (hg₀ : ∀ x : S₀, g₀ x ≤ p x) :
    ∃ f : V →ₗ[ℚ] ℝ, (∀ x : S₀, f x = g₀ x) ∧ (∀ x : V, f x ≤ p x) := by
  let P0 : V →ₗ.[ℚ] ℝ := { domain := S₀, toFun := g₀ }
  let S_dom : Set (V →ₗ.[ℚ] ℝ) := { f | P0 ≤ f ∧ ∀ x : f.domain, f x ≤ p x }
  have hP0_mem : P0 ∈ S_dom := ⟨le_rfl, hg₀⟩
  have hchain : ∀ c ⊆ S_dom, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S_dom, ∀ f ∈ c, f ≤ ub := by
    intro c hc hch y hy
    refine ⟨LinearPMap.sSup c hch.directedOn, ⟨?_, ?_⟩, fun f hf => LinearPMap.le_sSup hch.directedOn hf⟩
    · exact le_trans (hc hy).1 (LinearPMap.le_sSup hch.directedOn hy)
    · intro x
      haveI : Nonempty c := ⟨⟨y, hy⟩⟩
      have hx : x.1 ∈ ⨆ f : c, f.1.domain := by
        have hx0 : x.1 ∈ sSup (LinearPMap.domain '' c) := x.2
        rwa [sSup_image'] at hx0
      rw [Submodule.mem_iSup_of_directed] at hx
      · obtain ⟨⟨f, hf⟩, hxf⟩ := hx
        have heq : LinearPMap.sSup c hch.directedOn x = f ⟨x.1, hxf⟩ :=
          ((LinearPMap.le_sSup hch.directedOn hf).2 (x := ⟨x.1, hxf⟩) (y := x) rfl).symm
        rw [heq]; exact (hc hf).2 ⟨x.1, hxf⟩
      · rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
        rcases hch.total hf₁ hf₂ with h | h
        · exact ⟨⟨f₂, hf₂⟩, h.1, le_rfl⟩
        · exact ⟨⟨f₁, hf₁⟩, le_rfl, h.1⟩
  obtain ⟨m, hm_ge, hm_max⟩ := zorn_le_nonempty₀ S_dom hchain P0 hP0_mem
  have hm_S : m ∈ S_dom := hm_max.prop
  have htop : m.domain = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_contra hx_not
    have hsep : ∀ y z : m.domain, m y - p (y.1 - x) ≤ p (z.1 + x) - m z := by
      intro y z
      have h1 : m (y + z) ≤ p (y.1 + z.1) := hm_S.2 (y + z)
      rw [m.map_add] at h1
      have h2 : p (y.1 + z.1) ≤ p (y.1 - x) + p (z.1 + x) := by
        have : y.1 + z.1 = (y.1 - x) + (z.1 + x) := by abel
        rw [this]; exact hp_add _ _
      linarith
    let Aset : Set ℝ := { t | ∃ y : m.domain, t = m y - p (y.1 - x) }
    have hA_ne : Aset.Nonempty := ⟨m 0 - p (0 - x), 0, rfl⟩
    have hA_bdd : BddAbove Aset := ⟨p (0 + x) - m 0, by rintro _ ⟨y, rfl⟩; exact hsep y 0⟩
    let c : ℝ := sSup Aset
    have hc_ge : ∀ y : m.domain, m y - p (y.1 - x) ≤ c := fun y => le_csSup hA_bdd ⟨y, rfl⟩
    have hc_le : ∀ z : m.domain, c ≤ p (z.1 + x) - m z := fun z =>
      csSup_le hA_ne (by rintro _ ⟨y, rfl⟩; exact hsep y z)
    let m' : V →ₗ.[ℚ] ℝ := m.supSpanSingleton x c hx_not
    have hm'_le : m ≤ m' := by
      refine ⟨by rw [LinearPMap.domain_supSpanSingleton]; exact le_sup_left, ?_⟩
      intro y z hyz
      have h := LinearPMap.supSpanSingleton_apply_mk m x c hx_not y.1 y.2 0
      simp only [zero_smul, add_zero, RingHom.id_apply] at h
      have hz : (⟨y.1, by
          rw [LinearPMap.domain_supSpanSingleton]
          exact Submodule.mem_sup_left y.2⟩ : m'.domain) = z := Subtype.ext hyz
      rw [← hz]; exact h.symm
    have hm'_dom : ∀ w : m'.domain, m' w ≤ p w := by
      rintro ⟨w, hw⟩
      rw [LinearPMap.domain_supSpanSingleton, Submodule.mem_sup] at hw
      obtain ⟨y, hy, _, hq, rfl⟩ := hw
      rw [Submodule.mem_span_singleton] at hq
      obtain ⟨q, rfl⟩ := hq
      have hval : m' ⟨y + q • x, hw⟩ = m ⟨y, hy⟩ + (q : ℝ) * c := by
        rw [LinearPMap.supSpanSingleton_apply_mk m x c hx_not y hy q]
        simp [Rat.smul_def]
      rw [hval]
      rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
      · have hpos : (0 : ℚ) < -q := neg_pos.mpr hq_neg
        have hposR : (0 : ℝ) < (-q : ℚ) := by exact_mod_cast hpos
        let z : m.domain := ⟨(-q)⁻¹ • y, m.domain.smul_mem (-q)⁻¹ hy⟩
        have hstep := hc_ge z
        have hmz : m z = ((-q)⁻¹ : ℝ) * m ⟨y, hy⟩ := by
          change m ((-q)⁻¹ • ⟨y, hy⟩) = _
          rw [m.map_smul, Rat.smul_def]; push_cast; rfl
        have hpz : p (z.1 - x) = ((-q)⁻¹ : ℝ) * p (y + q • x) := by
          have : z.1 - x = (-q)⁻¹ • (y + q • x) := by
            dsimp [z]; rw [smul_add, smul_smul]
            have hq_ne : q ≠ 0 := hq_neg.ne
            have : (-q)⁻¹ * q = -1 := by field_simp [hq_ne]
            rw [this, neg_one_smul, sub_eq_add_neg]
          rw [this, hp_smul (-q)⁻¹ (inv_nonneg.mpr hpos.le)]; push_cast; rfl
        rw [hmz, hpz] at hstep
        have hmul := mul_le_mul_of_nonneg_left hstep hposR.le
        have hcancel : ((-q : ℚ) : ℝ) * (((-q)⁻¹ : ℝ) * m ⟨y, hy⟩ - ((-q)⁻¹ : ℝ) * p (y + q • x)) =
            m ⟨y, hy⟩ - p (y + q • x) := by
          have hqR_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_neg.ne
          push_cast at hposR ⊢; field_simp [hqR_ne]; ring
        rw [hcancel] at hmul
        push_cast at hmul; linarith
      · simp only [zero_smul, add_zero, Rat.cast_zero, zero_mul]
        exact hm_S.2 ⟨y, hy⟩
      · have hposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
        let z : m.domain := ⟨q⁻¹ • y, m.domain.smul_mem q⁻¹ hy⟩
        have hstep := hc_le z
        have hmz : m z = (q⁻¹ : ℝ) * m ⟨y, hy⟩ := by
          change m (q⁻¹ • ⟨y, hy⟩) = _
          rw [m.map_smul, Rat.smul_def]; push_cast; rfl
        have hpz : p (z.1 + x) = (q⁻¹ : ℝ) * p (y + q • x) := by
          have : z.1 + x = q⁻¹ • (y + q • x) := by
            dsimp [z]; rw [smul_add, smul_smul, inv_mul_cancel₀ hq_pos.ne', one_smul]
          rw [this, hp_smul q⁻¹ (inv_nonneg.mpr hq_pos.le)]; push_cast; rfl
        rw [hmz, hpz] at hstep
        have hmul := mul_le_mul_of_nonneg_left hstep hposR.le
        have hcancel : (q : ℝ) * ((q⁻¹ : ℝ) * p (y + q • x) - (q⁻¹ : ℝ) * m ⟨y, hy⟩) =
            p (y + q • x) - m ⟨y, hy⟩ := by
          field_simp [hposR.ne']
        rw [hcancel] at hmul
        linarith
    have hm'_mem : m' ∈ S_dom := ⟨le_trans hm_ge hm'_le, hm'_dom⟩
    have hm_eq : m' = m := le_antisymm (hm_max.le_of_ge hm'_mem hm'_le) hm'_le
    have hx_in : x ∈ m'.domain := by
      rw [LinearPMap.domain_supSpanSingleton]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    rw [hm_eq] at hx_in
    exact hx_not hx_in
  refine ⟨{ toFun := fun x => m ⟨x, htop.symm ▸ trivial⟩
            map_add' := fun x y => m.map_add ⟨x, _⟩ ⟨y, _⟩
            map_smul' := fun q x => m.map_smul q ⟨x, _⟩ },
    fun x => (hm_ge.2 (x := x) (y := ⟨x.1, htop.symm ▸ trivial⟩) rfl).symm,
    fun x => hm_S.2 ⟨x, htop.symm ▸ trivial⟩⟩

/-- **Proposition 5.3**: Assuming `GrassmannianObstruction r`, there exists a normalized dimension
function `d : DimFunc (AlgebraA r)` with `d (aElemPos r 1) = 1` and `d w = 0` for all
`w ∈ InAlgDirectSum`. -/
theorem exists_dimFunc_aElem_one_vanishing_directSum (r : ℕ+ → ℕ+)
    (h_obs : GrassmannianObstruction r) :
    ∃ d : DimFunc (AlgebraA r),
      d (aElemPos r 1) = 1 ∧
      (∀ a : PosMat (AlgebraA r), InAlgDirectSum a → d a = 0) := by
  let S₀ : Submodule ℚ (GQ (AlgebraA r)) :=
    Submodule.span ℚ ({uGQ r, v1GQ r} ∪ { z | ∃ w : PosMat (AlgebraA r), InAlgDirectSum w ∧ z = toGQ (toW w) })
  have hS₀_rep : ∀ z ∈ S₀, ∃ (q₁ q₂ : ℚ) (N : ℕ+) (w₁ w₂ : PosMat (AlgebraA r)),
      InAlgDirectSum w₁ ∧ InAlgDirectSum w₂ ∧
      (N : ℚ) • z = (N : ℚ) • (q₁ • uGQ r + q₂ • v1GQ r) + (toGQ (toW w₁) - toGQ (toW w₂)) := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro x ((rfl | rfl) | ⟨w, hw, rfl⟩)
      · exact ⟨1, 0, 1, PosMat.zero _, PosMat.zero _, inAlgDirectSum_zero, inAlgDirectSum_zero, by simp⟩
      · exact ⟨0, 1, 1, PosMat.zero _, PosMat.zero _, inAlgDirectSum_zero, inAlgDirectSum_zero, by simp⟩
      · refine ⟨0, 0, 1, w, PosMat.zero _, hw, inAlgDirectSum_zero, ?_⟩
        simp only [zero_smul, add_zero, smul_zero, zero_add, PNat.val_ofNat, Nat.cast_one, one_smul]
        change toGQ (toW w) = toGQ (toW w) - toGQ (0 : CuntzMonoid (AlgebraA r))
        rw [map_zero, sub_zero]
    · exact ⟨0, 0, 1, PosMat.zero _, PosMat.zero _, inAlgDirectSum_zero, inAlgDirectSum_zero, by simp⟩
    · rintro x y _ _ ⟨q₁, q₂, N₁, w₁, w₂, hw₁, hw₂, h1⟩ ⟨p₁, p₂, N₂, u₁, u₂, hu₁, hu₂, h2⟩
      refine ⟨q₁ + p₁, q₂ + p₂, N₁ * N₂, (w₁.nsmul N₂).oplus (u₁.nsmul N₁),
        (w₂.nsmul N₂).oplus (u₂.nsmul N₁),
        inAlgDirectSum_oplus (inAlgDirectSum_nsmul _ hw₁) (inAlgDirectSum_nsmul _ hu₁),
        inAlgDirectSum_oplus (inAlgDirectSum_nsmul _ hw₂) (inAlgDirectSum_nsmul _ hu₂), ?_⟩
      have h_lhs : ((N₁ * N₂ : ℕ+) : ℚ) • (x + y) =
          (N₂ : ℚ) • ((N₁ : ℚ) • x) + (N₁ : ℚ) • ((N₂ : ℚ) • y) := by
        rw [smul_add, smul_smul, smul_smul]; push_cast; rw [mul_comm (N₂ : ℚ) (N₁ : ℚ)]
      rw [h_lhs, h1, h2]
      have hw_add1 : toGQ (toW ((w₁.nsmul N₂).oplus (u₁.nsmul N₁))) =
          (N₂ : ℚ) • toGQ (toW w₁) + (N₁ : ℚ) • toGQ (toW u₁) := by
        change toGQ (toW (w₁.nsmul N₂) + toW (u₁.nsmul N₁)) = _
        rw [map_add, ← toW_nsmul, ← toW_nsmul, toGQ_nsmul, toGQ_nsmul]
      have hw_add2 : toGQ (toW ((w₂.nsmul N₂).oplus (u₂.nsmul N₁))) =
          (N₂ : ℚ) • toGQ (toW w₂) + (N₁ : ℚ) • toGQ (toW u₂) := by
        change toGQ (toW (w₂.nsmul N₂) + toW (u₂.nsmul N₁)) = _
        rw [map_add, ← toW_nsmul, ← toW_nsmul, toGQ_nsmul, toGQ_nsmul]
      rw [hw_add1, hw_add2]
      simp only [smul_add, smul_sub, smul_smul, add_smul, PNat.mul_coe, Nat.cast_mul, ← mul_assoc]
      rw [mul_comm (N₂ : ℚ) (N₁ : ℚ)]; abel
    · rintro c x _ ⟨q₁, q₂, N, w₁, w₂, hw₁, hw₂, h1⟩
      let M : ℕ+ := ⟨c.den, c.pos⟩
      have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.pos.ne'
      rcases le_or_gt 0 c with hc | hc
      · let p : ℕ := c.num.toNat
        have hc_eq : c = (p : ℚ) / (M : ℚ) := by
          have hp : (p : ℤ) = c.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hc)
          rw [← Rat.num_div_den c, ← hp]; rfl
        refine ⟨c * q₁, c * q₂, M * N, w₁.nsmul p, w₂.nsmul p,
          inAlgDirectSum_nsmul p hw₁, inAlgDirectSum_nsmul p hw₂, ?_⟩
        have h_lhs : ((M * N : ℕ+) : ℚ) • (c • x) = (p : ℚ) • ((N : ℚ) • x) := by
          rw [smul_smul, smul_smul]; congr 1; rw [hc_eq]; push_cast; field_simp [hM_ne]
        rw [h_lhs, h1, ← toW_nsmul, ← toW_nsmul, toGQ_nsmul, toGQ_nsmul, smul_add, smul_sub]
        congr 1
        simp only [smul_add, smul_smul, PNat.mul_coe, Nat.cast_mul]
        rw [hc_eq]; congr 1 <;> (congr 1; field_simp [hM_ne])
      · let p : ℕ := (-c.num).toNat
        have hc_eq : c = -((p : ℚ) / (M : ℚ)) := by
          have hp : (p : ℤ) = -c.num := Int.toNat_of_nonneg (by
            have : c.num < 0 := Rat.num_neg.mpr hc; omega)
          rw [← Rat.num_div_den c]
          have : (c.num : ℚ) = -(p : ℚ) := by exact_mod_cast (by omega : c.num = -(p : ℤ))
          rw [this]; change -(p : ℚ) / (c.den : ℚ) = -((p : ℚ) / (c.den : ℚ)); ring
        refine ⟨c * q₁, c * q₂, M * N, w₂.nsmul p, w₁.nsmul p,
          inAlgDirectSum_nsmul p hw₂, inAlgDirectSum_nsmul p hw₁, ?_⟩
        have h_lhs : ((M * N : ℕ+) : ℚ) • (c • x) = -((p : ℚ) • ((N : ℚ) • x)) := by
          rw [smul_smul, smul_smul, ← neg_smul]; congr 1; rw [hc_eq]; push_cast; field_simp [hM_ne]
        rw [h_lhs, h1, ← toW_nsmul, ← toW_nsmul, toGQ_nsmul, toGQ_nsmul, smul_add, smul_sub, neg_add, neg_sub]
        congr 1
        simp only [smul_add, smul_smul, neg_add, ← neg_smul, PNat.mul_coe, Nat.cast_mul]
        rw [hc_eq]; congr 1 <;> (congr 1; field_simp [hM_ne])
  -- Core dominance inequality on `S₀`: if `N • z = N • (q₁ • u + q₂ • v₁) + w₁ - w₂` and `t • u - z ∈ Cone`,
  -- then `q₁ + q₂ ≤ t`!
  have hdom_S₀ : ∀ (z : GQ (AlgebraA r)) (q₁ q₂ t : ℚ) (N : ℕ+) (w₁ w₂ : PosMat (AlgebraA r)),
      InAlgDirectSum w₁ → InAlgDirectSum w₂ →
      (N : ℚ) • z = (N : ℚ) • (q₁ • uGQ r + q₂ • v1GQ r) + (toGQ (toW w₁) - toGQ (toW w₂)) →
      t • uGQ r - z ∈ Cone (AlgebraA r) → q₁ + q₂ ≤ t := by
    intro z q₁ q₂ t N w₁ w₂ hw₁ hw₂ hz ht_cone
    obtain ⟨n, a, b, c, heq, hle⟩ := ht_cone
    let D : ℕ+ := ⟨q₁.den * q₂.den * t.den, by positivity⟩
    let M_all : ℕ+ := n * N * D
    have hZ_tq1 : ∃ K : ℤ, ((M_all : ℕ) : ℚ) * (t - q₁) = (K : ℚ) := by
      refine ⟨((n : ℕ) * (N : ℕ) : ℕ) * (t.num * q₁.den * q₂.den - q₁.num * q₂.den * t.den), ?_⟩
      change ((n : ℕ) * (N : ℕ) * (q₁.den * q₂.den * t.den) : ℕ) * (t - q₁) = _
      push_cast
      have ht := Rat.mul_den_eq_num t
      have hq1 := Rat.mul_den_eq_num q₁
      linear_combination (n : ℚ) * (N : ℚ) * (q₁.den : ℚ) * (q₂.den : ℚ) * ht -
        (n : ℚ) * (N : ℚ) * (q₂.den : ℚ) * (t.den : ℚ) * hq1
    have hZ_q2 : ∃ C : ℤ, ((M_all : ℕ) : ℚ) * q₂ = (C : ℚ) := by
      refine ⟨((n : ℕ) * (N : ℕ) : ℕ) * (q₂.num * q₁.den * t.den), ?_⟩
      change ((n : ℕ) * (N : ℕ) * (q₁.den * q₂.den * t.den) : ℕ) * q₂ = _
      push_cast
      have hq2 := Rat.mul_den_eq_num q₂
      linear_combination (n : ℚ) * (N : ℚ) * (q₁.den : ℚ) * (t.den : ℚ) * hq2
    obtain ⟨K, hK⟩ := hZ_tq1
    obtain ⟨C, hC⟩ := hZ_q2
    -- Split `K = K_pos - K_neg`, `C = C_pos - C_neg` into `ℕ`
    let Kp : ℕ := K.toNat
    let Kn : ℕ := (-K).toNat
    let Cp : ℕ := C.toNat
    let Cn : ℕ := (-C).toNat
    have hK_split : (K : ℚ) = (Kp : ℚ) - (Kn : ℚ) := by exact_mod_cast (by omega : K = (Kp : ℤ) - (Kn : ℤ))
    have hC_split : (C : ℚ) = (Cp : ℚ) - (Cn : ℚ) := by exact_mod_cast (by omega : C = (Cp : ℤ) - (Cn : ℤ))
    have hGQ_eq : toGQ (((N * D : ℕ+) : ℕ) • b + Kn • toW (PosMat.one (AlgebraA r)) +
          Cp • toW (aElemPos r 1) + ((n * D : ℕ+) : ℕ) • toW w₁) =
        toGQ (((N * D : ℕ+) : ℕ) • a + Kp • toW (PosMat.one (AlgebraA r)) +
          Cn • toW (aElemPos r 1) + ((n * D : ℕ+) : ℕ) • toW w₂) := by
      have h1 : ((N * D : ℕ+) : ℚ) • (toGQ b - toGQ a) = ((M_all : ℕ) : ℚ) • (t • uGQ r - z) := by
        rw [← heq, smul_smul]; congr 1; dsimp [M_all]; push_cast; ring
      have h2 : ((M_all : ℕ) : ℚ) • z = ((n * D : ℕ+) : ℚ) • ((N : ℚ) • z) := by
        rw [smul_smul]; congr 1; dsimp [M_all]; push_cast; ring
      have h3 : ((n * D : ℕ+) : ℚ) * (N : ℚ) = ((M_all : ℕ) : ℚ) := by
        dsimp [M_all]; push_cast; ring
      have hdiff : ((N * D : ℕ+) : ℚ) • (toGQ b - toGQ a) =
          (K : ℚ) • uGQ r - (C : ℚ) • v1GQ r - ((n * D : ℕ+) : ℚ) • (toGQ (toW w₁) - toGQ (toW w₂)) := by
        rw [h1, smul_sub, smul_smul, h2, hz, smul_add, smul_smul, smul_add, smul_smul, smul_smul,
          h3, ← hC]
        have h4 : (((M_all : ℕ) : ℚ) * t) • uGQ r - (((M_all : ℕ) : ℚ) * q₁) • uGQ r = (K : ℚ) • uGQ r := by
          rw [← sub_smul, ← mul_sub, hK]
        rw [← h4]; abel
      rw [map_add, map_add, map_add, map_add, map_add, map_add,
        toGQ_nsmul, toGQ_nsmul, toGQ_nsmul, toGQ_nsmul, toGQ_nsmul, toGQ_nsmul, toGQ_nsmul, toGQ_nsmul]
      change ((N * D : ℕ+) : ℚ) • toGQ b + (Kn : ℚ) • uGQ r + (Cp : ℚ) • v1GQ r +
            ((n * D : ℕ+) : ℚ) • toGQ (toW w₁) =
          ((N * D : ℕ+) : ℚ) • toGQ a + (Kp : ℚ) • uGQ r + (Cn : ℚ) • v1GQ r +
            ((n * D : ℕ+) : ℚ) • toGQ (toW w₂)
      rw [hK_split, hC_split, sub_smul, sub_smul, smul_sub, smul_sub] at hdiff
      -- Linear algebra in `GQ (AlgebraA r)`: rearrange `hdiff`!
      rw [← sub_eq_zero] at hdiff ⊢
      have heq_alg : (((N * D : ℕ+) : ℚ) • toGQ b + (Kn : ℚ) • uGQ r + (Cp : ℚ) • v1GQ r +
            ((n * D : ℕ+) : ℚ) • toGQ (toW w₁)) -
          (((N * D : ℕ+) : ℚ) • toGQ a + (Kp : ℚ) • uGQ r + (Cn : ℚ) • v1GQ r +
            ((n * D : ℕ+) : ℚ) • toGQ (toW w₂)) =
          ((N * D : ℕ+) : ℚ) • toGQ b - ((N * D : ℕ+) : ℚ) • toGQ a -
          (((Kp : ℚ) • uGQ r - (Kn : ℚ) • uGQ r) - ((Cp : ℚ) • v1GQ r - (Cn : ℚ) • v1GQ r) -
            (((n * D : ℕ+) : ℚ) • toGQ (toW w₁) - ((n * D : ℕ+) : ℚ) • toGQ (toW w₂))) := by abel
      rw [heq_alg, hdiff]
    obtain ⟨P, s, hPs⟩ := toGQ_eq_iff_cancel _ _ hGQ_eq
    -- Combine `hPs` with `a + c ≤ b + c` (scaled by `P * N * D`)!
    have hle_scaled : ((P : ℕ) * ((N * D : ℕ+) : ℕ)) • a + ((P : ℕ) * ((N * D : ℕ+) : ℕ)) • c ≤
        ((P : ℕ) * ((N * D : ℕ+) : ℕ)) • b + ((P : ℕ) * ((N * D : ℕ+) : ℕ)) • c := by
      have := w_nsmul_le_nsmul ((P : ℕ) * ((N * D : ℕ+) : ℕ)) hle
      rwa [nsmul_add, nsmul_add] at this
    -- Pick a representative `z_rep` of `((P * (N * D)) • a) + ((P * (N * D)) • c) + s`
    let Z_buf : CuntzMonoid (AlgebraA r) :=
      ((P : ℕ) * ((N * D : ℕ+) : ℕ)) • a + ((P : ℕ) * ((N * D : ℕ+) : ℕ)) • c + s
    obtain ⟨z_rep, hz_rep⟩ := Quotient.exists_rep Z_buf
    have hfinal : ((P : ℕ) * Kn) • toW (PosMat.one (AlgebraA r)) +
          ((P : ℕ) * Cp) • toW (aElemPos r 1) +
          toW (w₁.nsmul ((P : ℕ) * ((n * D : ℕ+) : ℕ))) + toW z_rep ≤
        ((P : ℕ) * Kp) • toW (PosMat.one (AlgebraA r)) +
          ((P : ℕ) * Cn) • toW (aElemPos r 1) +
          toW (w₂.nsmul ((P : ℕ) * ((n * D : ℕ+) : ℕ))) + toW z_rep := by
      change toW z_rep = Z_buf at hz_rep; rw [hz_rep, ← toW_nsmul, ← toW_nsmul]
      have hL_le : ((P : ℕ) * Kn) • toW (PosMat.one (AlgebraA r)) +
            ((P : ℕ) * Cp) • toW (aElemPos r 1) +
            ((P : ℕ) * ((n * D : ℕ+) : ℕ)) • toW w₁ +
            (((P : ℕ) * ((N * D : ℕ+) : ℕ)) • a + ((P : ℕ) * ((N * D : ℕ+) : ℕ)) • c + s) ≤
          ((P : ℕ) * Kn) • toW (PosMat.one (AlgebraA r)) +
            ((P : ℕ) * Cp) • toW (aElemPos r 1) +
            ((P : ℕ) * ((n * D : ℕ+) : ℕ)) • toW w₁ +
            (((P : ℕ) * ((N * D : ℕ+) : ℕ)) • b + ((P : ℕ) * ((N * D : ℕ+) : ℕ)) • c + s) := by
        refine w_add_le_add le_rfl ?_
        have := w_add_le_add hle_scaled (le_refl s)
        simpa [add_assoc] using this
      refine le_trans hL_le ?_
      have heq_side : ((P : ℕ) * Kn) • toW (PosMat.one (AlgebraA r)) +
            ((P : ℕ) * Cp) • toW (aElemPos r 1) +
            ((P : ℕ) * ((n * D : ℕ+) : ℕ)) • toW w₁ +
            (((P : ℕ) * ((N * D : ℕ+) : ℕ)) • b + ((P : ℕ) * ((N * D : ℕ+) : ℕ)) • c + s) =
          ((P : ℕ) * Kp) • toW (PosMat.one (AlgebraA r)) +
            ((P : ℕ) * Cn) • toW (aElemPos r 1) +
            ((P : ℕ) * ((n * D : ℕ+) : ℕ)) • toW w₂ +
            (((P : ℕ) * ((N * D : ℕ+) : ℕ)) • a + ((P : ℕ) * ((N * D : ℕ+) : ℕ)) • c + s) := by
        simp only [nsmul_add, ← mul_nsmul'] at hPs
        calc _ = (((P : ℕ) * ((N * D : ℕ+) : ℕ)) • b + ((P : ℕ) * Kn) • toW (PosMat.one (AlgebraA r)) +
                ((P : ℕ) * Cp) • toW (aElemPos r 1) + ((P : ℕ) * ((n * D : ℕ+) : ℕ)) • toW w₁ + s) +
                ((P : ℕ) * ((N * D : ℕ+) : ℕ)) • c := by abel
          _ = (((P : ℕ) * ((N * D : ℕ+) : ℕ)) • a + ((P : ℕ) * Kp) • toW (PosMat.one (AlgebraA r)) +
                ((P : ℕ) * Cn) • toW (aElemPos r 1) + ((P : ℕ) * ((n * D : ℕ+) : ℕ)) • toW w₂ + s) +
                ((P : ℕ) * ((N * D : ℕ+) : ℕ)) • c := by rw [hPs]
          _ = _ := by abel
      rw [heq_side]
    have hineq := buffer_inequality r h_obs _ _ _ _ _ _ z_rep
      (inAlgDirectSum_nsmul _ hw₁) (inAlgDirectSum_nsmul _ hw₂) hfinal
    have hP_pos : (0 : ℤ) < (P : ℕ) := by exact_mod_cast P.pos
    have hCK : C ≤ K := by
      have h1 : (P : ℕ) * (Kn + Cp) ≤ (P : ℕ) * (Kp + Cn) := by linarith
      have h2 : Kn + Cp ≤ Kp + Cn := Nat.le_of_mul_le_mul_left h1 P.pos
      omega
    have hM_pos : (0 : ℚ) < ((M_all : ℕ) : ℚ) := by exact_mod_cast M_all.pos
    have hCKQ : (C : ℚ) ≤ (K : ℚ) := by exact_mod_cast hCK
    rw [← hC, ← hK] at hCKQ
    nlinarith
  -- From `hdom_S₀`, `q₁ + q₂` is uniquely determined by `z ∈ S₀`, giving `g₀ : S₀ →ₗ[ℚ] ℝ` with `g₀ ≤ gauge`!
  have huniq : ∀ (z : GQ (AlgebraA r)) (q₁ q₂ p₁ p₂ : ℚ) (N₁ N₂ : ℕ+)
      (w₁ w₂ u₁ u₂ : PosMat (AlgebraA r)),
      InAlgDirectSum w₁ → InAlgDirectSum w₂ → InAlgDirectSum u₁ → InAlgDirectSum u₂ →
      (N₁ : ℚ) • z = (N₁ : ℚ) • (q₁ • uGQ r + q₂ • v1GQ r) + (toGQ (toW w₁) - toGQ (toW w₂)) →
      (N₂ : ℚ) • z = (N₂ : ℚ) • (p₁ • uGQ r + p₂ • v1GQ r) + (toGQ (toW u₁) - toGQ (toW u₂)) →
      q₁ + q₂ = p₁ + p₂ := by
    intro z q₁ q₂ p₁ p₂ N₁ N₂ w₁ w₂ u₁ u₂ hw₁ hw₂ hu₁ hu₂ h1 h2
    -- Apply `hdom_S₀` to `z - z = 0` with `t = 0` in both directions!
    have hsub : ((N₁ * N₂ : ℕ+) : ℚ) • (0 : GQ (AlgebraA r)) =
        ((N₁ * N₂ : ℕ+) : ℚ) • ((q₁ - p₁) • uGQ r + (q₂ - p₂) • v1GQ r) +
          (toGQ (toW ((w₁.nsmul N₂).oplus (u₂.nsmul N₁))) -
           toGQ (toW ((w₂.nsmul N₂).oplus (u₁.nsmul N₁)))) := by
      have hdiff : (N₂ : ℚ) • ((N₁ : ℚ) • z) - (N₁ : ℚ) • ((N₂ : ℚ) • z) = 0 := by
        rw [smul_smul, smul_smul, mul_comm (N₂ : ℚ) (N₁ : ℚ), sub_self]
      rw [h1, h2] at hdiff
      have hw_add1 : toGQ (toW ((w₁.nsmul N₂).oplus (u₂.nsmul N₁))) =
          (N₂ : ℚ) • toGQ (toW w₁) + (N₁ : ℚ) • toGQ (toW u₂) := by
        change toGQ (toW (w₁.nsmul N₂) + toW (u₂.nsmul N₁)) = _
        rw [map_add, ← toW_nsmul, ← toW_nsmul, toGQ_nsmul, toGQ_nsmul]
      have hw_add2 : toGQ (toW ((w₂.nsmul N₂).oplus (u₁.nsmul N₁))) =
          (N₂ : ℚ) • toGQ (toW w₂) + (N₁ : ℚ) • toGQ (toW u₁) := by
        change toGQ (toW (w₂.nsmul N₂) + toW (u₁.nsmul N₁)) = _
        rw [map_add, ← toW_nsmul, ← toW_nsmul, toGQ_nsmul, toGQ_nsmul]
      rw [smul_zero, hw_add1, hw_add2]
      rw [← hdiff]
      simp only [smul_add, smul_sub, smul_smul, sub_smul, PNat.mul_coe, Nat.cast_mul, ← mul_assoc]
      rw [mul_comm (N₂ : ℚ) (N₁ : ℚ)]; abel
    have hsub' : ((N₁ * N₂ : ℕ+) : ℚ) • (0 : GQ (AlgebraA r)) =
        ((N₁ * N₂ : ℕ+) : ℚ) • ((p₁ - q₁) • uGQ r + (p₂ - q₂) • v1GQ r) +
          (toGQ (toW ((w₂.nsmul N₂).oplus (u₁.nsmul N₁))) -
           toGQ (toW ((w₁.nsmul N₂).oplus (u₂.nsmul N₁)))) := by
      have := congrArg Neg.neg hsub
      simp only [smul_zero, neg_zero, neg_add, neg_sub] at this
      rw [smul_zero, this]
      simp only [smul_add, smul_sub, sub_smul, neg_add, neg_sub]
    have hle1 := hdom_S₀ 0 (q₁ - p₁) (q₂ - p₂) 0 (N₁ * N₂) _ _
      (inAlgDirectSum_oplus (inAlgDirectSum_nsmul _ hw₁) (inAlgDirectSum_nsmul _ hu₂))
      (inAlgDirectSum_oplus (inAlgDirectSum_nsmul _ hw₂) (inAlgDirectSum_nsmul _ hu₁))
      hsub (by simpa using zero_mem_Cone)
    have hle2 := hdom_S₀ 0 (p₁ - q₁) (p₂ - q₂) 0 (N₁ * N₂) _ _
      (inAlgDirectSum_oplus (inAlgDirectSum_nsmul _ hw₂) (inAlgDirectSum_nsmul _ hu₁))
      (inAlgDirectSum_oplus (inAlgDirectSum_nsmul _ hw₁) (inAlgDirectSum_nsmul _ hu₂))
      hsub' (by simpa using zero_mem_Cone)
    linarith
  -- Define `g₀ : S₀ →ₗ[ℚ] ℝ` via `Classical.choose` on `hS₀_rep`
  let g₀_fun : S₀ → ℝ := fun z =>
    let q₁ := (hS₀_rep z.1 z.2).choose
    let q₂ := (hS₀_rep z.1 z.2).choose_spec.choose
    ((q₁ + q₂ : ℚ) : ℝ)
  have hg₀_spec : ∀ (z : S₀) (q₁ q₂ : ℚ) (N : ℕ+) (w₁ w₂ : PosMat (AlgebraA r)),
      InAlgDirectSum w₁ → InAlgDirectSum w₂ →
      (N : ℚ) • z.1 = (N : ℚ) • (q₁ • uGQ r + q₂ • v1GQ r) + (toGQ (toW w₁) - toGQ (toW w₂)) →
      g₀_fun z = ((q₁ + q₂ : ℚ) : ℝ) := by
    intro z q₁ q₂ N w₁ w₂ hw₁ hw₂ hz
    dsimp [g₀_fun]
    congr 1
    let h := hS₀_rep z.1 z.2
    obtain ⟨hw₁', hw₂', hz'⟩ := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact huniq z.1 _ _ q₁ q₂ _ N _ _ w₁ w₂ hw₁' hw₂' hw₁ hw₂ hz' hz
  let g₀ : S₀ →ₗ[ℚ] ℝ :=
    { toFun := g₀_fun
      map_add' := fun x y => by
        obtain ⟨q₁, q₂, N₁, w₁, w₂, hw₁, hw₂, h1⟩ := hS₀_rep x.1 x.2
        obtain ⟨p₁, p₂, N₂, u₁, u₂, hu₁, hu₂, h2⟩ := hS₀_rep y.1 y.2
        rw [hg₀_spec x q₁ q₂ N₁ w₁ w₂ hw₁ hw₂ h1, hg₀_spec y p₁ p₂ N₂ u₁ u₂ hu₁ hu₂ h2]
        have hsum_rep : ((N₁ * N₂ : ℕ+) : ℚ) • (x + y).1 =
            ((N₁ * N₂ : ℕ+) : ℚ) • ((q₁ + p₁) • uGQ r + (q₂ + p₂) • v1GQ r) +
              (toGQ (toW ((w₁.nsmul N₂).oplus (u₁.nsmul N₁))) -
               toGQ (toW ((w₂.nsmul N₂).oplus (u₂.nsmul N₁)))) := by
          change ((N₁ * N₂ : ℕ+) : ℚ) • (x.1 + y.1) = _
          have h_lhs : ((N₁ * N₂ : ℕ+) : ℚ) • (x.1 + y.1) =
              (N₂ : ℚ) • ((N₁ : ℚ) • x.1) + (N₁ : ℚ) • ((N₂ : ℚ) • y.1) := by
            rw [smul_add, smul_smul, smul_smul]; push_cast; rw [mul_comm (N₂ : ℚ) (N₁ : ℚ)]
          rw [h_lhs, h1, h2]
          have hw_add1 : toGQ (toW ((w₁.nsmul N₂).oplus (u₁.nsmul N₁))) =
              (N₂ : ℚ) • toGQ (toW w₁) + (N₁ : ℚ) • toGQ (toW u₁) := by
            change toGQ (toW (w₁.nsmul N₂) + toW (u₁.nsmul N₁)) = _
            rw [map_add, ← toW_nsmul, ← toW_nsmul, toGQ_nsmul, toGQ_nsmul]
          have hw_add2 : toGQ (toW ((w₂.nsmul N₂).oplus (u₂.nsmul N₁))) =
              (N₂ : ℚ) • toGQ (toW w₂) + (N₁ : ℚ) • toGQ (toW u₂) := by
            change toGQ (toW (w₂.nsmul N₂) + toW (u₂.nsmul N₁)) = _
            rw [map_add, ← toW_nsmul, ← toW_nsmul, toGQ_nsmul, toGQ_nsmul]
          rw [hw_add1, hw_add2]
          simp only [smul_add, smul_sub, smul_smul, add_smul, PNat.mul_coe, Nat.cast_mul, ← mul_assoc]
          rw [mul_comm (N₂ : ℚ) (N₁ : ℚ)]; abel
        rw [hg₀_spec (x + y) (q₁ + p₁) (q₂ + p₂) (N₁ * N₂) _ _
          (inAlgDirectSum_oplus (inAlgDirectSum_nsmul _ hw₁) (inAlgDirectSum_nsmul _ hu₁))
          (inAlgDirectSum_oplus (inAlgDirectSum_nsmul _ hw₂) (inAlgDirectSum_nsmul _ hu₂))
          hsum_rep]
        push_cast; ring
      map_smul' := fun c x => by
        obtain ⟨q₁, q₂, N, w₁, w₂, hw₁, hw₂, h1⟩ := hS₀_rep x.1 x.2
        rw [hg₀_spec x q₁ q₂ N w₁ w₂ hw₁ hw₂ h1]
        simp only [RingHom.id_apply, Rat.smul_def]
        let M : ℕ+ := ⟨c.den, c.pos⟩
        have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.pos.ne'
        rcases le_or_gt 0 c with hc | hc
        · let p : ℕ := c.num.toNat
          have hc_eq : c = (p : ℚ) / (M : ℚ) := by
            have hp : (p : ℤ) = c.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hc)
            rw [← Rat.num_div_den c, ← hp]; rfl
          have hrep : ((M * N : ℕ+) : ℚ) • (c • x).1 =
              ((M * N : ℕ+) : ℚ) • ((c * q₁) • uGQ r + (c * q₂) • v1GQ r) +
                (toGQ (toW (w₁.nsmul p)) - toGQ (toW (w₂.nsmul p))) := by
            change ((M * N : ℕ+) : ℚ) • (c • x.1) = _
            have h_lhs : ((M * N : ℕ+) : ℚ) • (c • x.1) = (p : ℚ) • ((N : ℚ) • x.1) := by
              rw [smul_smul, smul_smul]; congr 1; rw [hc_eq]; push_cast; field_simp [hM_ne]
            rw [h_lhs, h1, ← toW_nsmul, ← toW_nsmul, toGQ_nsmul, toGQ_nsmul, smul_add, smul_sub]
            congr 1; simp only [smul_add, smul_smul, PNat.mul_coe, Nat.cast_mul]
            rw [hc_eq]; congr 1 <;> (congr 1; field_simp [hM_ne])
          rw [hg₀_spec (c • x) (c * q₁) (c * q₂) (M * N) _ _
            (inAlgDirectSum_nsmul p hw₁) (inAlgDirectSum_nsmul p hw₂) hrep]
          push_cast; ring
        · let p : ℕ := (-c.num).toNat
          have hc_eq : c = -((p : ℚ) / (M : ℚ)) := by
            have hp : (p : ℤ) = -c.num := Int.toNat_of_nonneg (by
              have : c.num < 0 := Rat.num_neg.mpr hc; omega)
            rw [← Rat.num_div_den c]
            have : (c.num : ℚ) = -(p : ℚ) := by exact_mod_cast (by omega : c.num = -(p : ℤ))
            rw [this]; change -(p : ℚ) / (c.den : ℚ) = -((p : ℚ) / (c.den : ℚ)); ring
          have hrep : ((M * N : ℕ+) : ℚ) • (c • x).1 =
              ((M * N : ℕ+) : ℚ) • ((c * q₁) • uGQ r + (c * q₂) • v1GQ r) +
                (toGQ (toW (w₂.nsmul p)) - toGQ (toW (w₁.nsmul p))) := by
            change ((M * N : ℕ+) : ℚ) • (c • x.1) = _
            have h_lhs : ((M * N : ℕ+) : ℚ) • (c • x.1) = -((p : ℚ) • ((N : ℚ) • x.1)) := by
              rw [smul_smul, smul_smul, ← neg_smul]; congr 1; rw [hc_eq]; push_cast; field_simp [hM_ne]
            rw [h_lhs, h1, ← toW_nsmul, ← toW_nsmul, toGQ_nsmul, toGQ_nsmul, smul_add, smul_sub, neg_add, neg_sub]
            congr 1; simp only [smul_add, smul_smul, neg_add, ← neg_smul, PNat.mul_coe, Nat.cast_mul]
            rw [hc_eq]; congr 1 <;> (congr 1; field_simp [hM_ne])
          rw [hg₀_spec (c • x) (c * q₁) (c * q₂) (M * N) _ _
            (inAlgDirectSum_nsmul p hw₂) (inAlgDirectSum_nsmul p hw₁) hrep]
          push_cast; ring }
  have hg₀_le : ∀ z : S₀, g₀ z ≤ gauge r z.1 := by
    intro z
    obtain ⟨q₁, q₂, N, w₁, w₂, hw₁, hw₂, hz⟩ := hS₀_rep z.1 z.2
    change g₀_fun z ≤ gauge r z.1
    rw [hg₀_spec z q₁ q₂ N w₁ w₂ hw₁ hw₂ hz]
    refine le_csInf (gauge_set_nonempty r z.1) ?_
    rintro t ⟨q, rfl, hq⟩
    exact_mod_cast hdom_S₀ z.1 q₁ q₂ q N w₁ w₂ hw₁ hw₂ hz hq
  -- Extend `g₀` to `f : GQ (AlgebraA r) →ₗ[ℚ] ℝ` via `ℚ`-Hahn–Banach!
  obtain ⟨f, hf_ext, hf_le⟩ :=
    exists_extension_of_le_sublinear_rat (gauge r) (gauge_add_le r) (fun q hq x => gauge_smul r hq x)
      S₀ g₀ hg₀_le
  have hu_mem : uGQ r ∈ S₀ := Submodule.subset_span (Or.inl (Or.inl rfl))
  have hv1_mem : v1GQ r ∈ S₀ := Submodule.subset_span (Or.inl (Or.inr rfl))
  have hw_mem : ∀ w : PosMat (AlgebraA r), InAlgDirectSum w → toGQ (toW w) ∈ S₀ := fun w hw =>
    Submodule.subset_span (Or.inr ⟨w, hw, rfl⟩)
  have hfu : f (uGQ r) = 1 := by
    rw [hf_ext ⟨uGQ r, hu_mem⟩]
    change g₀_fun ⟨uGQ r, hu_mem⟩ = 1
    rw [hg₀_spec ⟨uGQ r, hu_mem⟩ 1 0 1 (PosMat.zero _) (PosMat.zero _) inAlgDirectSum_zero
      inAlgDirectSum_zero (by simp)]
    norm_num
  have hfv1 : f (v1GQ r) = 1 := by
    rw [hf_ext ⟨v1GQ r, hv1_mem⟩]
    change g₀_fun ⟨v1GQ r, hv1_mem⟩ = 1
    rw [hg₀_spec ⟨v1GQ r, hv1_mem⟩ 0 1 1 (PosMat.zero _) (PosMat.zero _) inAlgDirectSum_zero
      inAlgDirectSum_zero (by simp)]
    norm_num
  have hfw : ∀ w : PosMat (AlgebraA r), InAlgDirectSum w → f (toGQ (toW w)) = 0 := by
    intro w hw
    rw [hf_ext ⟨toGQ (toW w), hw_mem w hw⟩]
    change g₀_fun ⟨toGQ (toW w), hw_mem w hw⟩ = 0
    rw [hg₀_spec ⟨toGQ (toW w), hw_mem w hw⟩ 0 0 1 w (PosMat.zero _) hw inAlgDirectSum_zero
      (by simp only [zero_smul, add_zero, smul_zero, zero_add, PNat.val_ofNat, Nat.cast_one, one_smul]; change toGQ (toW _) = toGQ (toW _) - toGQ (0 : CuntzMonoid (AlgebraA r)); rw [map_zero, sub_zero])]
    norm_num
  -- Package `a ↦ f (toGQ (toW a))` as a `DimFunc (AlgebraA r)`!
  have hmono : ∀ {a b : PosMat (AlgebraA r)}, CuntzSubequiv a b →
      f (toGQ (toW a)) ≤ f (toGQ (toW b)) := by
    intro a b hsub
    have hcone : toGQ (toW b) - toGQ (toW a) ∈ Cone (AlgebraA r) :=
      ⟨1, toW a, toW b, 0, by simp, by rw [add_zero, add_zero]; exact hsub⟩
    have hgauge : gauge r (toGQ (toW a) - toGQ (toW b)) ≤ 0 :=
      csInf_le (gauge_set_bddBelow r _) ⟨0, by simp, by
        rw [zero_smul, zero_sub, neg_sub]; exact hcone⟩
    have hle := (hf_le (toGQ (toW a) - toGQ (toW b))).trans hgauge
    rw [map_sub] at hle; linarith
  have hzero : f (toGQ (toW (PosMat.zero (AlgebraA r)))) = 0 := by
    change f (toGQ (0 : CuntzMonoid (AlgebraA r))) = 0
    rw [map_zero, map_zero]
  refine ⟨{ toFun := fun a => f (toGQ (toW a))
            nonneg' := fun a => by
              have := hmono (CuntzSubequiv.zero_le a)
              linarith
            map_zero' := hzero
            map_one' := hfu
            map_oplus' := fun a b => by
              change f (toGQ (toW a + toW b)) = f (toGQ (toW a)) + f (toGQ (toW b))
              rw [map_add, map_add]
            mono' := hmono }, hfv1, hfw⟩

end HahnBanachConstruction


end BlackadarHandelman
