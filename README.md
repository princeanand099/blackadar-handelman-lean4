# Non-Density of Lower-Semicontinuous Dimension Functions on $C^*$-Algebras (Lean 4)

A complete, ground-up Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of **Theorem 1.1** refuting the First Blackadar–Handelman Conjecture: for every sequence $r : \mathbb{N}_+ \to \mathbb{N}_+$, the separable, unital, nuclear, CCR (Type I), residually finite-dimensional, stably finite AH $C^*$-algebra

$$A = \widetilde{I}, \qquad I = c_0\text{-}\bigoplus_{k \ge 1} C\big(\mathrm{Gr}(k, (r_k + 1)k),\, M_{(r_k + 1)k}(\mathbb{C})\big)$$

satisfies $\overline{\mathrm{LDF}(A)} \neq \mathrm{DF}(A)$ in the topology of pointwise convergence.

Every external literature theorem used in the proof (including CPAP nuclearity, CCR/Schur's lemma, quasitrace-to-trace on $A$ without Haagerup's theorem, Chern–Weil theory, Stokes' theorem, and top Chern class positivity on complex Grassmannians, plus the layer-cake LDF-to-quasitrace correspondence) is proved from scratch on top of Mathlib with **zero external axioms** and **zero `sorry`**.

## Verification Status

- **Toolchain**: `leanprover/lean4:v4.35.0` / Mathlib `v4.35.0`
- **Scale**: 26,355 LOC across 32 Lean files
- **Locked Challenge**: `comparator/Challenge.lean` contains strictly the single main theorem `BlackadarHandelman.theorem_1_1`
- **Kernel Axioms**: `'BlackadarHandelman.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **Comparator**: `lake comparator` accepts `Solution` against `Challenge` (`definition_names: []`, `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`)

## Repository Layout

| Path | Role |
| --- | --- |
| `comparator/ChallengeDefs.lean` | Locked definitions (`Gr`, `AlgebraA`, `aElemPos`, `PosMat`, `CuntzSubequiv`, `DimFunc`, `LDF`, `QT1`, `IsTracialState`, `IsNuclear`, `IsCCR`, `IsResiduallyFiniteDimensional`, `IsStablyFinite`, `IsAH`) |
| `comparator/Challenge.lean` | Locked single-theorem statement (`BlackadarHandelman.theorem_1_1`) |
| `comparator/Solution.lean` | Complete proof of `BlackadarHandelman.theorem_1_1` |
| `BlackadarHandelman/CuntzBasics.lean` | Foundational Cuntz subequivalence (`PosMat`, `posCfc`, `DimFunc`, cut-downs) |
| `BlackadarHandelman/Structure/` | Ground-up proof of Theorem 1.1(i): separability, CPAP nuclearity, CCR, RFD, stable finiteness, and AH over finite CW complexes (via explicit Schubert cell decomposition of `Gr(k, n)` using `Topology.CWComplex` + `RelCWComplex.Finite`) |
| `BlackadarHandelman/Quasitraces/` | Ground-up proof of Theorem 1.1(ii): intrinsic 1-quasitrace monotonicity & continuity, traciality on `AlgebraA r`, `HasSum` & `sSup` bounds |
| `BlackadarHandelman/Grassmannian/` | Ground-up proof of Proposition 3.4: smooth Grassmannian atlas & projection lift (`Part01`), differential forms & Chern–Weil theory (`Part02a–d`, `Part02`), pointwise strict positivity of $c_m(Q)^k$ (`Part03a`), Stokes' theorem (`Part03b`), and obstruction assembly (`Part04`) |
| `BlackadarHandelman/LdfQuasitrace.lean` | Ground-up layer-cake LDF-to-quasitrace construction and uniform $1/2$ bound on `LDF (AlgebraA r)` |
| `BlackadarHandelman/SingularDimFunc/` | Ground-up proof of Theorem 1.1(iii) and `¬ Dense (LDF (AlgebraA r))` |
| `BlackadarHandelman/MainTheorem.lean` | Final assembly of `BlackadarHandelman.theorem_1_1_proved` |
| `BlackadarHandelman/AuditAxioms.lean` | `#print axioms BlackadarHandelman.theorem_1_1` |
| `BlackadarHandelman/SanityChecks.lean` | Concrete non-vacuity witnesses for `ChallengeDefs` |

## Reproducing Local Verification

```bash
lake exe cache get
sha256sum -c statement_lock.sha256
lake build ChallengeDefs Challenge BlackadarHandelman Solution
lake env lean BlackadarHandelman/AuditAxioms.lean
lake env lean BlackadarHandelman/SanityChecks.lean
lake comparator
```

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
