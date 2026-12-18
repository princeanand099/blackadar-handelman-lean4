# Module Inventory

28 library modules under `BlackadarHandelman/`, together with the root import file `BlackadarHandelman.lean` and 3 standalone comparator modules under `comparator/` (32 Lean files total).

| Module | Contents |
| :--- | :--- |
| `BlackadarHandelman.CuntzBasics` | Continuous functional calculus `posCfc`, `PosMat`, Cuntz subequivalence, `DimFunc`, lower-semicontinuous regularization, `inAlgDirectSum_cutDown_aElemPos` (Lemma 2.1) |
| `BlackadarHandelman.Structure.GrassmannianCW.Helpers` | Matrix and flag-projection helpers for Schubert cells on complex Grassmannians |
| `BlackadarHandelman.Structure.GrassmannianCW.Schubert` | Explicit Schubert cell decomposition and characteristic maps for $`\mathrm{Gr}(k, n)`$ |
| `BlackadarHandelman.Structure.GrassmannianCW` | `finiteCWComplexGr`, `finiteCWComplexPUnit` using Mathlib `Topology.CWComplex` + `RelCWComplex.Finite` (Proposition 3.1) |
| `BlackadarHandelman.Structure.Basic` | Separability, residual finite-dimensionality, stable finiteness, and `isAH_algebraA` (Proposition 3.2) |
| `BlackadarHandelman.Structure.CCR` | `schur_selfAdjoint`, `character_eq_eval_of_compact`, `isCCR_algebraA` (Proposition 3.3) |
| `BlackadarHandelman.Structure.Nuclear` | Partition-of-unity CPAP construction and `isNuclear_algebraA` (Proposition 3.4) |
| `BlackadarHandelman.Structure` | Assembly of `theorem_1_1_i` |
| `BlackadarHandelman.Quasitraces.Monotonicity` | Monotonicity, unitary invariance, and Lipschitz continuity of 1-quasitraces (Lemma 4.1) |
| `BlackadarHandelman.Quasitraces.Traciality` | Central-trace identity and direct proof that every 1-quasitrace on $`A`$ is a tracial state (Proposition 4.2) |
| `BlackadarHandelman.Quasitraces` | `qt1_tautProjA`, fractional powers `posCfc_rpow_aElem`, `qt1_hasSum_dimOfQuasitrace`, `qt1_dimOfQuasitrace_le_sSup`, `theorem_1_1_ii` (Proposition 4.3) |
| `BlackadarHandelman.Grassmannian.Part01_AtlasAndSmoothLift` | Holomorphic permutation atlas, continuous polar lift, smooth isometry approximation, and complementary projection (Proposition 5.1) |
| `BlackadarHandelman.Grassmannian.Part02a_DiffForms` | Smooth differential forms, exterior product, exterior derivative, and pullback naturality (Proposition 5.2(a)) |
| `BlackadarHandelman.Grassmannian.Part02b_MatFormsHomotopy` | Matrix-valued forms, fiber integration, and Cartan's homotopy formula (Proposition 5.2(a)) |
| `BlackadarHandelman.Grassmannian.Part02c_Curvature` | Projection curvature 2-form, Bianchi identity, and Chern form definitions (Proposition 5.2(b)) |
| `BlackadarHandelman.Grassmannian.Part02d_ChernTheorems` | Closedness, vanishing above rank, Whitney product, and homotopy exactness of Chern forms (Proposition 5.2(b)) |
| `BlackadarHandelman.Grassmannian.Part02_ChernWeil` | Canonical transgression form $`\eta^{\mathrm{obs}}_{mk}(q, U)`$ witnessing exactness of $`c_m(Q)^{\wedge k}`$ (Proposition 5.2(c)) |
| `BlackadarHandelman.Grassmannian.Part03a_PositivityAtZero` | Evaluation of $`c_m(Q_0)^{\wedge k}`$ at $`Z = 0`$ and unitary transfer of strict positivity (Proposition 5.3(i)–(ii)) |
| `BlackadarHandelman.Grassmannian.Part03b_Stokes` | Stokes' theorem on $`\mathbb{R}^{2mk}`$ and global partition-of-unity obstruction on $`\mathrm{Gr}(k, k+m)`$ (Proposition 5.3(iii)–(iv)) |
| `BlackadarHandelman.Grassmannian.Part04_Obstruction` | `grassmannianObstruction_km`, `grassmannianObstruction_holds` (Proposition 5.4) |
| `BlackadarHandelman.LdfQuasitrace` | Layer-cake integral `ldfTauPos`, `isQuasitrace_ldfQuasitrace`, `ldf_tautProjA_eq`, `ldf_aElemPos_le_half` (Proposition 6.1) |
| `BlackadarHandelman.SingularDimFunc.ObstructionAndRank` | Quotient Cuntz-subequivalence obstruction on $`a_1`$ and rank formula $`d_{\chi_\infty}(a) = \mathrm{rank}(\chi_\infty(a))`$ |
| `BlackadarHandelman.SingularDimFunc.HahnBanach` | Buffer inequality on $`W(A)`$, rationalized Grothendieck group $`G_{\mathbb{Q}}`$, and Hahn–Banach state extension over $`\mathbb{Q}`$ |
| `BlackadarHandelman.SingularDimFunc.CutDownHelpers` | Cut-down comparison lemma and central-projection estimates identifying $`\bar{d} = d_{\chi_\infty}`$ |
| `BlackadarHandelman.SingularDimFunc` | `exists_singular_dimFunc`, `not_dense_ldf_of_singular` (Proposition 6.2) |
| `BlackadarHandelman.MainTheorem` | Final assembly of `BlackadarHandelman.theorem_1_1_proved` (Theorem 1.1) |
| `BlackadarHandelman.AuditAxioms` | `#print axioms BlackadarHandelman.theorem_1_1` |
| `BlackadarHandelman.SanityChecks` | Concrete non-vacuity witnesses for `ChallengeDefs` |
