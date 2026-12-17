import ChallengeDefs

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra
open BlackadarHandelman

namespace BlackadarHandelman.SanityChecks

/-- Concrete witness `r ≡ 1`: `blockDim r k = 2 * k`. -/
def rConstOne : ℕ+ → ℕ+ := fun _ => 1

/-- Explicit rank-1 orthogonal projection `diag(1, 0)` in `Gr 1 2`. -/
def proj12 : Gr 1 2 :=
  ⟨CStarMatrix.ofMatrix fun i j => if i = 0 ∧ j = 0 then (1 : ℂ) else 0, by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext i j
      change ∑ k : Fin 2, (if i = 0 ∧ k = 0 then (1 : ℂ) else 0) *
        (if k = 0 ∧ j = 0 then (1 : ℂ) else 0) = if i = 0 ∧ j = 0 then (1 : ℂ) else 0
      fin_cases i <;> fin_cases j <;> simp
    · ext i j
      change star (if j = 0 ∧ i = 0 then (1 : ℂ) else 0) = if i = 0 ∧ j = 0 then (1 : ℂ) else 0
      fin_cases i <;> fin_cases j <;> simp
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Nat.cast_one]
      change (1 : ℂ) + 0 = 1
      ring⟩

/-- The tautological projection `q_1` is nonzero (witnessed at `proj12 ∈ Gr 1 2`). -/
lemma tautProj_one_ne_zero : tautProj rConstOne 1 ≠ 0 := by
  intro h
  have hval := congrArg (fun f : B rConstOne 1 => f proj12 ⟨0, by decide⟩ ⟨0, by decide⟩) h
  have h1 : tautProj rConstOne 1 proj12 ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
    change (proj12.1 : CStarMatrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
    rfl
  have h0 : (0 : B rConstOne 1) proj12 ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := rfl
  rw [h1, h0] at hval
  exact one_ne_zero hval

/-- `aElem rConstOne 1` is nonzero, confirming non-vacuity of `aElem` and `IdealI`. -/
lemma aElem_one_ne_zero : aElem rConstOne 1 ≠ 0 := by
  intro h
  have hI : aElemI rConstOne 1 = 0 := Unitization.inr_injective h
  have hk : ((aElemI rConstOne 1).1 : lp (B rConstOne) ∞) 1 = 0 := by
    rw [hI]; rfl
  have hdef : ((aElemI rConstOne 1).1 : lp (B rConstOne) ∞) 1 =
      ((1 : ℂ) / ((1 : ℕ+) : ℂ)) • tautProj rConstOne 1 := by
    simp [aElemI]
  rw [hdef] at hk
  simp only [PNat.val_ofNat, Nat.cast_one, div_one, one_smul] at hk
  exact tautProj_one_ne_zero hk

/-- `charInfty r` is a tracial state on `AlgebraA r`, confirming non-vacuity of `IsTracialState`. -/
lemma charInfty_isTracialState (r : ℕ+ → ℕ+) : IsTracialState (charInfty r) := by
  refine ⟨fun x y => map_add _ x y, fun c x => map_smul _ c x, ?_, map_one _,
    fun x y => by rw [map_mul, map_mul, mul_comm]⟩
  intro x hx
  have hsq : star (posCfc (fun t => Real.sqrt (max t 0)) x) *
      posCfc (fun t => Real.sqrt (max t 0)) x = x := posCfc_sqrt_mul_self hx
  rw [← hsq, map_mul, map_star]
  exact star_mul_self_nonneg _

/-- `blockDiag` on `1 × 1` matrices produces a genuine `2 × 2` matrix with distinct entries. -/
lemma blockDiag_nontrivial :
    PosMat.blockDiag (p := 1) (q := 1)
      (CStarMatrix.ofMatrix fun _ _ => (1 : ℂ))
      (CStarMatrix.ofMatrix fun _ _ => (2 : ℂ)) ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : CStarMatrix (Fin ((1 : ℕ+) + (1 : ℕ+) : ℕ))
      (Fin ((1 : ℕ+) + (1 : ℕ+) : ℕ)) ℂ => M ⟨0, by decide⟩ ⟨0, by decide⟩) h
  have h1 : PosMat.blockDiag (p := 1) (q := 1)
      (CStarMatrix.ofMatrix fun _ _ => (1 : ℂ))
      (CStarMatrix.ofMatrix fun _ _ => (2 : ℂ)) ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := rfl
  have h0 : (0 : CStarMatrix (Fin ((1 : ℕ+) + (1 : ℕ+) : ℕ))
      (Fin ((1 : ℕ+) + (1 : ℕ+) : ℕ)) ℂ) ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := rfl
  rw [h1, h0] at h00
  exact one_ne_zero h00

end BlackadarHandelman.SanityChecks
