import ChallengeDefs
import BlackadarHandelman.Structure
import BlackadarHandelman.Quasitraces
import BlackadarHandelman.SingularDimFunc
import BlackadarHandelman.Grassmannian.Part04_Obstruction

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra

namespace BlackadarHandelman

/-- **Theorem 1.1** (Refutation of the First Blackadar--Handelman Conjecture), proved ground-up
by combining `theorem_1_1_i`, `Quasitraces.theorem_1_1_ii`, `exists_singular_dimFunc`,
`not_dense_ldf_of_singular`, and `grassmannianObstruction_holds`. -/
theorem theorem_1_1_proved (r : ℕ+ → ℕ+) :
    (TopologicalSpace.SeparableSpace (AlgebraA r) ∧
      IsNuclear (AlgebraA r) ∧
      IsCCR (AlgebraA r) ∧
      IsResiduallyFiniteDimensional (AlgebraA r) ∧
      IsStablyFinite (AlgebraA r) ∧
      IsAH (AlgebraA r)) ∧
    (∀ τ : QT1 (AlgebraA r),
      IsTracialState τ ∧
      ∀ N : ℕ+,
        HasSum (fun k : ℕ+ => if N ≤ k then
            (τ (unitSummand r k)).re / ((r k : ℕ) + 1 : ℝ) else 0)
          (dimOfQuasitrace τ (aElemPos r N)) ∧
        dimOfQuasitrace τ (aElemPos r N) ≤
          sSup ((fun k : ℕ+ => (1 : ℝ) / ((r k : ℕ) + 1 : ℝ)) '' {k : ℕ+ | N ≤ k})) ∧
    (∃ d : DimFunc (AlgebraA r),
      (∀ N : ℕ+, d (aElemPos r N) = 1) ∧
      (∀ a : PosMat (AlgebraA r), InAlgDirectSum a → d a = 0) ∧
      (∀ a : PosMat (AlgebraA r), d.reg a = dimOfQuasitrace (charInfty r) a)) ∧
    ¬ Dense (LDF (AlgebraA r)) :=
  ⟨theorem_1_1_i r,
   Quasitraces.theorem_1_1_ii r,
   exists_singular_dimFunc r (grassmannianObstruction_holds r),
   not_dense_ldf_of_singular r (grassmannianObstruction_holds r)⟩

end BlackadarHandelman
