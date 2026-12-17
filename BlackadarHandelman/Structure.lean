import BlackadarHandelman.Structure.Basic
import BlackadarHandelman.Structure.Nuclear
import BlackadarHandelman.Structure.CCR

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra

namespace BlackadarHandelman

/-! ### 7. Combined Theorem 1.1(i) (Proposition 4.1) -/

/-- **Theorem 1.1(i)** (Proposition 4.1): For every sequence `r : ℕ+ → ℕ+`, `AlgebraA r` is a
separable, unital (`CStarAlgebra`), nuclear, Type I (CCR), residually finite-dimensional,
stably finite AH C*-algebra. -/
theorem theorem_1_1_i (r : ℕ+ → ℕ+) :
    TopologicalSpace.SeparableSpace (AlgebraA r) ∧
      IsNuclear (AlgebraA r) ∧
      IsCCR (AlgebraA r) ∧
      IsResiduallyFiniteDimensional (AlgebraA r) ∧
      IsStablyFinite (AlgebraA r) ∧
      IsAH (AlgebraA r) :=
  ⟨separableSpace_algebraA r,
   isNuclear_algebraA r,
   isCCR_algebraA r,
   isResiduallyFiniteDimensional_algebraA r,
   isStablyFinite_algebraA r,
   isAH_algebraA r⟩

end BlackadarHandelman
