import ChallengeDefs
import BlackadarHandelman.MainTheorem

open scoped ComplexOrder NNReal ENNReal Topology CStarAlgebra
open BlackadarHandelman

namespace BlackadarHandelman

/-- **Theorem 1.1** (Refutation of the First Blackadar--Handelman Conjecture).
For any sequence `r : ℕ+ → ℕ+` of positive integers, let `A = Ĩ` be the minimal unitization
of `I = c₀-⨁_{k ≥ 1} C(Gr(k, (r_k + 1)k), M_{(r_k + 1)k}(ℂ))`, and let `a_N ∈ I_+ ⊂ A_+`
be the damped positive contraction `(0, …, 0, (1/N)q_N, (1/(N+1))q_{N+1}, …)`. Then:
(i) `A` is a separable, unital (`CStarAlgebra`), nuclear, Type I (CCR), residually
    finite-dimensional, stably finite AH C*-algebra;
(ii) every normalized 2-quasitrace `τ ∈ QT_1(A)` is a tracial state, and for every `N ≥ 1`,
    `d_τ(a_N) = ∑_{k ≥ N} τ(e_k) / (r_k + 1) ≤ sup_{k ≥ N} 1 / (r_k + 1)`;
(iii) there exists `d ∈ DF(A)` with `d(a_N) = 1` for all `N ≥ 1`, vanishing on the
    algebraic direct sum `⨁_{k ≥ 1} M_∞(B_k)_+`, and with lower-semicontinuous
    regularization `d̄ = d_{χ_∞}`;
and consequently `LDF(A)` is not dense in `DF(A)` in the topology of pointwise convergence. -/
theorem theorem_1_1 (r : ℕ+ → ℕ+) :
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
    ¬ Dense (LDF (AlgebraA r)) := by
  exact BlackadarHandelman.theorem_1_1_proved r

end BlackadarHandelman
