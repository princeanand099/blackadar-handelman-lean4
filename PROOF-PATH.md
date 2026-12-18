# Proof Architecture

1. **Cuntz Subequivalence and Dimension Functions (Section 2)**
   - Building on the locked definitions in `comparator/ChallengeDefs.lean` (`PosMat`, `posCfc`, `CuntzSubequiv`, `DimFunc`, `DimFunc.reg`), `CuntzBasics` proves the foundational properties of continuous functional calculus on positive matrices, Cuntz subequivalence on $`M_\infty(A)_+`$, normalized dimension functions, and lower-semicontinuous regularizations, verifying Lemma 2.1 including `inAlgDirectSum_cutDown_aElemPos` ($`(a_N - \varepsilon)_+ \in \bigoplus_{k \ge 1} M_\infty(B_k)_+`$).

2. **Structural Regularity of $`A = \widetilde{I}`$ (Section 3)**
   - `Structure.GrassmannianCW` (with `Helpers` and `Schubert`) constructs an explicit finite CW-complex structure on $`\mathrm{Gr}(k, n)`$ via Schubert cells (`finiteCWComplexGr`, Proposition 3.1).
   - `Structure.Basic` proves separability, residual finite-dimensionality, stable finiteness, and the approximately homogeneous presentation `isAH_algebraA` (Proposition 3.2).
   - `Structure.CCR` classifies irreducible representations via central summand projections and Schur's lemma to establish `isCCR_algebraA` (Proposition 3.3).
   - `Structure.Nuclear` constructs explicit contractive completely positive factorizations via continuous partitions of unity on $`\mathrm{Gr}(k, n_k)`$, proving `isNuclear_algebraA` (Proposition 3.4).
   - `Structure` combines these into `theorem_1_1_i`.

3. **Quasitraces Without Haagerup's Theorem (Section 4)**
   - `Quasitraces.Monotonicity` proves unitary-conjugation invariance, monotonicity, and Lipschitz continuity for 1-quasitraces (Lemma 4.1).
   - `Quasitraces.Traciality` proves directly via blockwise central-trace approximations and finite-summand truncations that every 1-quasitrace on $`A`$ is a tracial state (Proposition 4.2).
   - `Quasitraces` computes $`\tau(q_k) = \tau(e_k)/(r_k + 1)`$ (`qt1_tautProjA`), identifies fractional powers $`a_N^{1/(n+1)}`$ (`posCfc_rpow_aElem`), and proves the unconditional series formula and supremum bound (`qt1_hasSum_dimOfQuasitrace`, `qt1_dimOfQuasitrace_le_sSup`, `theorem_1_1_ii`, Proposition 4.3).

4. **Grassmannian Chern–Weil Obstruction (Section 5)**
   - `Grassmannian.Part01_AtlasAndSmoothLift` equips $`\mathrm{Gr}(k, k+m)`$ with its holomorphic permutation atlas and lifts approximate continuous partial isometries ($`\|x^*x - P_{\mathrm{diag}}\| < 1/4`$) to smooth partial isometries with smooth complementary projections of trace $`D(k+m) - k^2`$ (Proposition 5.1).
   - `Grassmannian.Part02a_DiffForms` through `Part02_ChernWeil` build exterior calculus, curvature and Chern forms, and the pullback-natural transgression form $`\eta^{\mathrm{obs}}_{mk}(q, U)`$ witnessing $`c_m(Q)^{\wedge k} = d\eta^{\mathrm{obs}}_{mk}(q, U)`$ whenever $`D < k`$ (Proposition 5.2).
   - `Grassmannian.Part03a_PositivityAtZero` and `Part03b_Stokes` prove pointwise strict positivity of $`c_m(Q_\sigma)^{\wedge k}`$ in every permutation chart and rule out exact positive top-degree forms via Stokes' theorem and a smooth partition of unity (Proposition 5.3).
   - `Grassmannian.Part04_Obstruction` assembles these results to prove `grassmannianObstruction_km` and `grassmannianObstruction_holds` (Proposition 5.4).

5. **Singular Dimension Function and Non-Density (Section 6)**
   - `LdfQuasitrace` constructs the Blackadar–Handelman layer-cake 1-quasitrace `ldfQuasitrace` (`isQuasitrace_ldfQuasitrace`), applies Section 4 to obtain `ldf_tautProjA_eq`, and deduces the uniform bound $`d'(a_N) \le 1/2`$ (`ldf_aElemPos_le_half`, Proposition 6.1).
   - `SingularDimFunc` (with `ObstructionAndRank`, `HahnBanach`, and `CutDownHelpers`) lifts the Grassmannian obstruction to $`M_\infty(A)_+`$, establishes the buffer inequality on $`W(A)`$, extends a singular state via Hahn–Banach over $`\mathbb{Q}`$ (`exists_singular_dimFunc`), proves $`\bar{d} = d_{\chi_\infty}`$, and separates $`d`$ from $`\mathrm{LDF}(A)`$ via the open neighborhood $`\{d' \in \mathrm{DF}(A) : d'(a_1) > 3/4\}`$ (`not_dense_ldf_of_singular`, Proposition 6.2).
   - `MainTheorem` assembles `BlackadarHandelman.theorem_1_1_proved`.

6. **Verification**
   - `AuditAxioms` prints axiom dependencies for `BlackadarHandelman.theorem_1_1`.
   - `SanityChecks` verifies non-vacuity of the definitions in `ChallengeDefs`.
   - `comparator/` provides standalone statement definitions (`ChallengeDefs.lean`), the locked zero-hypothesis statement (`Challenge.lean`), and the re-export entry point (`Solution.lean`) checked by `lake comparator`.
