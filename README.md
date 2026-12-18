# Refutation of the First Blackadar–Handelman Conjecture for Nuclear CCR Approximately Homogeneous $`C^*`$-Algebras

Prince Anand · December 2026

We prove in Lean 4 that for every sequence of positive integers $`r : \mathbb{N}_+ \to \mathbb{N}_+`$, setting $`n_k = (r_k + 1)k`$ and $`B_k = C(\mathrm{Gr}(k, n_k), M_{n_k}(\mathbb{C}))`$, the minimal unitization

$$
A = \widetilde{I}, \qquad I = c_0\text{-}\bigoplus_{k \ge 1} C(\mathrm{Gr}(k, (r_k + 1)k),\, M_{(r_k + 1)k}(\mathbb{C}))
$$

is a separable, unital, nuclear, CCR (liminal, hence Type I), residually finite-dimensional, stably finite, approximately homogeneous (AH) $`C^*`$-algebra over finite CW complexes such that every normalized 2-quasitrace $`\tau \in \mathrm{QT}_1(A)`$ is a tracial state satisfying

$$
d_\tau(a_N) = \sum_{k=N}^{\infty} \frac{\tau(e_k)}{r_k + 1} \le \sup_{k \ge N} \frac{1}{r_k + 1} \le \frac{1}{2},
$$

while there exists a singular normalized dimension function $`d \in \mathrm{DF}(A)`$ with $`d(a_N) = 1`$ for all $`N \ge 1`$, $`d = 0`$ on the algebraic direct sum $`\bigoplus_{k \ge 1} M_\infty(B_k)_+`$, and lower-semicontinuous regularization $`\bar{d} = d_{\chi_\infty}`$. In particular, $`\mathrm{LDF}(A)`$ is not dense in $`\mathrm{DF}(A)`$ in the topology of pointwise convergence, refuting the First Blackadar–Handelman Conjecture even within the class of nuclear Type I AH algebras.

*Manuscript:* [PDF](Blackadar%20Handelman%20Manuscript%20.pdf) · [LaTeX source](blackadar_handelman_manuscript%20.tex)

## Lean formalization

The Lean 4 development (pinned to `v4.35.0` in `lean-toolchain`, with Mathlib4 and `leanprover/comparator` pinned in `lakefile.toml`) formalizes Theorem 1.1 with no hypotheses and no external axioms, including ground-up proofs of Schubert finite CW-complex structure on complex Grassmannians, CPAP nuclearity, intrinsic 1-quasitrace-to-trace on $`A`$ without Haagerup's theorem, differential-geometric Chern–Weil theory and Stokes' theorem on $`\mathrm{Gr}(k, k+m)`$, and the Blackadar–Handelman layer-cake correspondence.

| Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (Refutation of First BH Conjecture) | `BlackadarHandelman.theorem_1_1` (`theorem_1_1_proved`) | `BlackadarHandelman/MainTheorem.lean`, `comparator/Challenge.lean`, `comparator/Solution.lean` |
| Section 2 (Cuntz subequivalence, dimension functions, cut-downs: Lemma 2.1) | `PosMat`, `posCfc`, `CuntzSubequiv`, `DimFunc`, `inAlgDirectSum_cutDown_aElemPos` | `comparator/ChallengeDefs.lean`, `BlackadarHandelman/CuntzBasics.lean` |
| Section 3 (CW structure, basic properties, CCR, nuclearity: Props. 3.1–3.4) | `finiteCWComplexGr`, `isAH_algebraA`, `isCCR_algebraA`, `isNuclear_algebraA`, `theorem_1_1_i` | `BlackadarHandelman/Structure.lean`, `BlackadarHandelman/Structure/` |
| Section 4 (1-quasitrace regularity, traciality, series bound: Lemma 4.1, Props. 4.2–4.3) | `qt1_tautProjA`, `qt1_hasSum_dimOfQuasitrace`, `qt1_dimOfQuasitrace_le_sSup`, `theorem_1_1_ii` | `BlackadarHandelman/Quasitraces.lean`, `BlackadarHandelman/Quasitraces/` |
| Section 5 (Grassmannian atlas, Chern–Weil theory, positivity, Stokes, obstruction: Props. 5.1–5.4) | `grassmannianObstruction_km`, `grassmannianObstruction_holds` | `BlackadarHandelman/Grassmannian/Part01_AtlasAndSmoothLift.lean`–`Part04_Obstruction.lean` |
| Section 6 (Layer-cake bound & singular dimension function: Props. 6.1–6.2) | `isQuasitrace_ldfQuasitrace`, `ldf_tautProjA_eq`, `ldf_aElemPos_le_half`, `exists_singular_dimFunc`, `not_dense_ldf_of_singular` | `BlackadarHandelman/LdfQuasitrace.lean`, `BlackadarHandelman/SingularDimFunc.lean`, `BlackadarHandelman/SingularDimFunc/` |

## Setup

Install `elan` if `lake` is not already available, then clone and build:

```bash
git clone https://github.com/princeanand099/blackadar-handelman-lean4.git
cd blackadar-handelman-lean4
lake exe cache get
lake build ChallengeDefs Challenge BlackadarHandelman Solution
```

## Verification

```bash
sha256sum -c statement_lock.sha256
lake env lean BlackadarHandelman/AuditAxioms.lean
lake env lean BlackadarHandelman/SanityChecks.lean
lake comparator
```

`BlackadarHandelman/AuditAxioms.lean` checks axiom dependencies of `BlackadarHandelman.theorem_1_1` (`propext`, `Classical.choice`, `Quot.sound`); `BlackadarHandelman/SanityChecks.lean` checks non-vacuity of the locked definitions; `lake comparator` checks the standalone challenge statement `BlackadarHandelman.theorem_1_1` in `comparator/Challenge.lean` against `comparator/Solution.lean`.

## Repository Documentation

- [`PROOF-PATH.md`](PROOF-PATH.md): Module dependency structure and proof architecture.
- [`PROGRESS.md`](PROGRESS.md): Module inventory (28 library modules).
- [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md): Axiom dependency record.
- [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`CITATION.cff`](CITATION.cff): References and citation metadata.

## Citation

```bibtex
@misc{Anand2026BlackadarHandelman,
  author       = {Prince Anand},
  title        = {{Refutation of the First Blackadar--Handelman Conjecture for Nuclear CCR Approximately Homogeneous $C^*$-Algebras}},
  howpublished = {\url{https://github.com/princeanand099/blackadar-handelman-lean4}},
  month        = {December},
  year         = {2026}
}
```
