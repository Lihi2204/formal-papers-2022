# There Is No Complete Numerical Invariant for Smooth Conjugacy of Circle Diffeomorphisms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of **Philipp Kunde**, *There is no complete numerical invariant for smooth conjugacy of circle diffeomorphisms* (`arXiv:2209.02137`), including all definitions, lemmas, propositions, corollaries, Main Theorem A (smooth conjugacy and intermediate regularities from Hölder to $C^\infty$ at every Liouville rotation number), Section 5.1 realizations with singular and absolutely continuous conjugacies, and Section 6 Main Theorem B for free smooth $\mathbb{Z}^d$ actions ($d \ge 2$).

## Formalization Notes

### Formalization notes & Formal Repairs (`arXiv:2209.02137`)

During the machine-checked Lean 4 formalization of Philipp Kunde's *There is no complete numerical invariant for smooth conjugacy of circle diffeomorphisms* (`arXiv:2209.02137`), we identified two local parameter-range slips (neither affecting any main theorem or stage construction, since every AbC stage uses $t_n = q_n^{1 - 2n} \le 1/128 \le 1/20$) and one harmless display typo. Each local claim note is paired with a machine-checked counterexample on the same carrier together with the sharp amended theorem.

---

### 1. Piecewise Breakpoints of $\hat{h}_t$ Declared for $t \in (0, 1/4)$ (§4.1, `NoInvariantCircleDiffeos.tex` lines 442–456)

### Paper Statement
In Section 4.1 (`subsec:conj`, line 442), the model map $\hat{h}_t : [0, 1] \to [0, 1]$ is introduced with:

> *"For any $t \in (0, 1/4)$ we define a strictly increasing $C^{\infty}$ diffeomorphism $\hat{h}_t : [0, 1] \to [0, 1]$ as follows..."*

with 9 piecewise branches separated by the breakpoints
$$0 < t < 2t < \frac{1 - t + 8t^2}{2} < \frac{1 - t + 10t^2}{2} < \frac{1 + t - 10t^2}{2} < \frac{1 + t - 8t^2}{2} < 1 - 2t < 1 - t < 1.$$

### Issue & Machine-Checked Counterexample
For the middle interval $\left[\frac{1 - t + 10t^2}{2}, \frac{1 + t - 10t^2}{2}\right]$ to have non-inverted endpoints, one needs $20 t^2 \le 2 t$, i.e., $t \le 1/10$; moreover, for the adjacent intervals $\left[2t, \frac{1 - t + 8t^2}{2}\right]$ and $\left[\frac{1 + t - 8t^2}{2}, 1 - 2t\right]$ to be non-degenerate and strictly increasing with positive derivative throughout the smooth transition zones, $t \in (0, 1/4)$ is too wide:
- At $t = 1/5 \in (0, 1/4)$, $\frac{1 - t + 10t^2}{2} = \frac{3}{5} > \frac{2}{5} = \frac{1 + t - 10t^2}{2}$, and the literal 9-branch formula `hatHPiecewise (1/5)` fails to be monotone on $[0, 1]$ (`hatHPiecewise (1/5) (3/5) = 1 > 4/5 = hatHPiecewise (1/5) (4/5)`).
- Formalized in `Papers/arxiv-2209.02137/ModelMap.lean`:
  - `Papers.arxiv_2209_02137.not_wellOrdered_hatH_intervals_at_one_fifth`

### Adjusted formulation
Restricting to $0 < t \le 1/20$ makes all 10 breakpoints strictly ordered, ensures `hatHBase t` agrees identically with `hatHPiecewise t` on $[0, 1]$, is $C^\infty$ on $\mathbb{R}$, and satisfies $\hat{h}_t'(x) \ge t > 0$ everywhere. Every AbC stage in Sections 4–6 uses $t_n = q_n^{1 - 2n}$ with $q_n \ge 20$ (in fact $q_0 \ge 128$), so $0 < t_n \le 1/20$ holds automatically at every stage.
- Formalized in `Papers/arxiv-2209.02137/ModelMap.lean` and `Papers/arxiv-2209.02137/ConjugationMap.lean`:
  - `Papers.arxiv_2209_02137.hatHBase_eq_hatHPiecewise`
  - `Papers.arxiv_2209_02137.contDiff_hatHBase`
  - `Papers.arxiv_2209_02137.deriv_hatHBase_ge`
  - `Papers.arxiv_2209_02137.strictMono_hatHBase`
  - `Papers.arxiv_2209_02137.stageParamT_pos_and_le_one_twentieth`

---

### 2. Claim *"Due to $t_n < 1$ we have $M_n \subset L_n$"* in Lemma 5.2 (§5.1, `NoInvariantCircleDiffeos.tex` lines 758–761)

### Paper Statement
In the proof of Lemma 5.2 (`subsec:Abs`, lines 750–761), after defining the $(q_{n+1}^{-1}\mathbb{Z})/\mathbb{Z}$-grid union $L_n \subseteq \widetilde{L}_n$ inside the affine-slope-$t_n$ intervals
$$\left[\frac{k + 2t_n}{q_n}, \frac{k + (1 - t_n + 8t_n^2)/2}{q_n}\right] \cup \left[\frac{k + (1 + t_n - 8t_n^2)/2}{q_n}, \frac{k + 1 - 2t_n}{q_n}\right]$$
and the target union
$$M_n = \bigcup_{k=0}^{q_n - 1} \left(\left[\frac{k + 3t_n}{q_n} - \frac{t_n - 8t_n^2}{4q_n}, \frac{k + 3t_n}{q_n} + \frac{t_n - 2t_n^2}{4q_n}\right] \cup \left[\frac{k + 1 - 3t_n}{q_n} - \frac{t_n - 2t_n^2}{4q_n}, \frac{k + 1 - 3t_n}{q_n} + \frac{t_n - 8t_n^2}{4q_n}\right]\right),$$
line 761 asserts:

> *"Due to $t_n < 1$ we have $M_n \subset L_n$."*

### Issue & Machine-Checked Counterexample
Comparing the inner endpoints requires $\frac{13}{4} t_n - \frac{1}{2} t_n^2 \le \frac{1 - t_n + 8t_n^2}{2}$, i.e., $9 t_n^2 - \frac{15}{2} t_n + 1 \ge 0$, which fails for $t_n \in (1/6, 2/3)$ (while the first component of $M_n$ is nonempty for $t_n \le 1/5$, giving nonempty non-inclusion throughout $t_n \in (1/6, 1/5]$). Even more concretely, at $t_n = 1/5 \in (0, 1)$, the first component of $M_n$ ($k = 0$) is the singleton $[0.63/q_n, 0.63/q_n]$, whereas the two components of $\widetilde{L}_n$ ($k = 0$) are $[0.40/q_n, 0.56/q_n]$ and $[0.44/q_n, 0.60/q_n]$. Hence, for every $q \ge 1$, the point $(63 / (100 q) : \mathbb{R}) \bmod 1 \in \mathbb{S}^1$ belongs to $M_n$ (`singularTargetM q (1/5)`) but lies outside $\widetilde{L}_n$ (`singularOuterL q (1/5)`), and therefore outside every grid subset $L_n \subseteq \widetilde{L}_n$.
- Formalized in `Papers/arxiv-2209.02137/InvariantMeasures.lean`:
  - `Papers.arxiv_2209_02137.not_singularTargetM_subset_singularOuterL_at_one_fifth`

### Adjusted formulation & Unconditional Proof of Lemma 5.2
1. For $0 < t_n \le 1/20$ (which holds for every AbC stage $t_n = q_n^{1 - 2n}$), the inclusion $M_n \subseteq \widetilde{L}_n$ holds unconditionally:
   - `Papers.arxiv_2209_02137.singularTargetM_subset_singularOuterL_of_le_one_twentieth`
2. Moreover, Lemma 5.2 itself ($H_{\mathbf{a}}$ is singular for every `AbCScaleDenom` with `scale _ = 1`) is proved unconditionally without any extra hypotheses via a top-down nested open-cell Cantor construction on $(q_n^{-1}\mathbb{Z})$-intervals (`goodCells`), avoiding $(q_{n+1}^{-1}\mathbb{Z})$ boundary-rounding overhead altogether:
   - `Papers.arxiv_2209_02137.isSingularConjugacy_limitConjHomeo_of_scale_one`

---

### 3. Display Typo in Equation `eq:dAlpha` (§6, `NoInvariantCircleDiffeos.tex` line 862)

In Section 6 (line 862), equation `(6.2)` (`eq:dAlpha`) writes:
$$\alpha^{(i)}_{n+1} \coloneqq \alpha^{(i)}_n + \frac{3^{(i-1)\cdot n}}{l_n q_n^2} = \frac{p^{(i)}_n l_n q_n^2 + 3^{(i-1)\cdot n}}{l_n q_n^2}.$$
Since $\alpha^{(i)}_n = p^{(i)}_n / q_n$, bringing $\alpha^{(i)}_n$ over the common denominator $q_{n+1} = l_n q_n^2$ multiplies $p^{(i)}_n$ by $l_n q_n$ rather than $l_n q_n^2$, giving $p^{(i)}_{n+1} = p^{(i)}_n l_n q_n + 3^{(i-1)\cdot n}$. Both $l_n$ and $q_n$ are positive powers of $2$, so $p^{(i)}_n l_n q_n$ is still even and $p^{(i)}_{n+1}$ is still odd and coprime to $q_{n+1} = l_n q_n^2$, leaving all downstream estimates in Section 6 unchanged.
- Formalized in `Papers/arxiv-2209.02137/HigherRankActions.lean`:
  - `Papers.arxiv_2209_02137.zdNum`
  - `Papers.arxiv_2209_02137.odd_and_isCoprime_zdNum`
  - `Papers.arxiv_2209_02137.zdRat_succ`

## Source & Attribution

- **Title**: *There is no complete numerical invariant for smooth conjugacy of circle diffeomorphisms*
- **Author**: Philipp Kunde (University of Hamburg)
- **arXiv**: `arXiv:2209.02137v1` (<https://arxiv.org/abs/2209.02137v1>)
- **Copyright**: Copyright (c) 2022 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties
- **Adaptation Notice**: This directory (`Papers/arxiv-2209.02137/` and `Papers/arxiv-2209.02137.lean`) is an adapted AI-generated Lean 4 formalization translating and formalizing the mathematical statements and proofs of `arXiv:2209.02137`. No endorsement by the original author is implied.

## Module Architecture

All paper-specific declarations reside in `namespace Papers.arxiv_2209_02137` across 8 modular files imported by the umbrella module `Papers/arxiv-2209.02137.lean`:

| Module | Lines | Contents |
|---|---:|---|
| `Papers/arxiv-2209.02137/Basic.lean` | 1,395 | §§1–3: Regularity classes ($\mathcal{H}, \mathcal{H}^{0+\beta}, \mathcal{H}^k, \mathcal{H}^{k+\beta}, \mathcal{H}^\infty$), Lemmas 2.2–2.3, Polish space $\mathcal{H}^\infty_\alpha$, $E_0$, Feldman's criterion (`thm:Crit`), Strategy Bridges |
| `Papers/arxiv-2209.02137/ModelMap.lean` | 1,183 | §4.1 Part I: Smooth transition $\psi$, model diffeomorphism $\hat{h}_t$, breakpoint slip counterexample + sharp $0 < t \le 1/20$ repair, affine regions $\hat{I}_t, \hat{J}_t$, inverse Faà di Bruno |
| `Papers/arxiv-2209.02137/ConjugationMap.lean` | 674 | §4.1 Part II: $s$-scaled $q$-cyclic lifts, commutation `eq:equiv`, stage diffeomorphism $h_{\mathbf{a}, n}$, norm bound `eq:normh`, Lemma 4.7 (`lem:normH`) |
| `Papers/arxiv-2209.02137/AbCConvergence.lean` | 1,078 | §4.2: Lemma 4.8 (`lem:konj`), quantitative AbC convergence framework, Liouville parameter selection, Lemma 4.9 (`lem:conv`) |
| `Papers/arxiv-2209.02137/ConjHomeoAndR1.lean` | 691 | §5 Part I: Lemma 5.1 (`lem:convH`) uniform convergence $H_{\mathbf{a}, n} \to H_{\mathbf{a}}$, injectivity of $\Psi$, property `(R1)` |
| `Papers/arxiv-2209.02137/MainReduction.lean` | 1,340 | §5 Part II: Nested $K_n$ component separation, anti-Hölder property `(R2)`, Proposition 3.1 (`prop:Main`), Corollary 3.2, Theorem 3.3, Main Theorem A (`theo:A`) |
| `Papers/arxiv-2209.02137/InvariantMeasures.lean` | 1,339 | §5.1: Unique invariant measure $\mu_T = H_* m$, $C^2$ Denjoy–Herman ergodic dichotomy, $M_n \subset L_n$ slip counterexample + repair, Lemma 5.2 (singular $H_{\mathbf{a}}$), Lemma 5.3 (absolutely continuous $\overline{H}_{\mathbf{a}}$) |
| `Papers/arxiv-2209.02137/HigherRankActions.lean` | 1,233 | §6: $G_\delta$ Polish space $\mathcal{A}_d$ of free smooth $\mathbb{Z}^d$ circle actions, Lemma 6.2 (`lem:Indep`, Hančl), dyadic AbC construction, Proposition 6.1 (`prop:Main2`), Main Theorem B |

General textbook prerequisites were contributed to `PaperLib/` (with 1:1 `.tex` companions under `PaperLib/`):
- `PaperLib.Dynamics.Circle.SmoothDiffeoMetric`: $C^k$ norms $\lVert f \rVert_k$, symmetric norms $\vertiii{f}_k$, $C^k$ metrics $d_k$, and Polish metric $d_\infty$ on `SmoothCircleDiff`.
- `PaperLib.Dynamics.Circle.IrrationalRotationConjugacy`: Irrational-rotation centralizer (`exists_circleRotation_eq_of_commute_irrational`) and uniqueness of basepoint-fixing conjugacies.
- `PaperLib.Dynamics.Circle.DenjoyTheorem`: Denjoy's theorem for $C^1$ circle diffeomorphisms with bounded-variation log-derivative (minimality and topological conjugacy to `circleRotation`).
- `PaperLib.Dynamics.Circle.DenjoyErgodic`: $C^2$ bounded distortion (Denjoy–Koksma), Lebesgue ergodicity of $C^2$ circle diffeomorphisms with irrational rotation number, and equivalence-vs-singularity dichotomy for invariant probability measures.
- `PaperLib.NumberTheory.Transcendental.HanclIndependence`: Hančl's Theorem 2.1 (`hancl_linearIndependent_real`, `hancl_linearIndependent_real_succ`, `hancl_linearIndependent_real_of_dvd`) on $\mathbb{Q}$-linear independence of rapidly converging rational series.

## Complete Paper-to-Lean Mapping Table

All declarations below are in `namespace Papers.arxiv_2209_02137` unless explicitly prefixed by `Dynamics.` or `NumberTheory.`.

| Paper Item | TeX Label / Location | Lean Declaration(s) | Module |
|---|---|---|---|
| **Main Theorem A** | `theo:A` (§1, lines 206–208) | `main_theorem_A`, `main_theorem_A_not_isSmooth`, `no_complete_numerical_invariant_smooth_conjugacy` | `MainReduction.lean` |
| Definition 2.1 (Rotation number $\tau(f)$) | `def:RotationNumber` (§2.1, lines 235–241) | `Dynamics.circleRotationNumber`, `circleRotationNumber_conj_eq` | `SmoothDiffeoMetric.lean`, `Basic.lean` |
| Lemma 2.2 (Uniqueness of conjugacy to $R_\alpha$ up to rotation) | `lem:ConjRot` (§2.1, lines 245–248) | `exists_rot_comp_of_conj_irrational_rotation` | `Basic.lean` |
| Lemma 2.3 (Unique basepoint-fixing conjugacy $g(0)=0$) | `lem:ConjUniq` (§2.1, lines 275–277) | `existsUnique_orientPres_conj_of_conj_irrational_rotation` | `Basic.lean` |
| Regularity classes $\mathcal{H}, \mathcal{H}^{0+\beta}, \mathcal{H}^k, \mathcal{H}^{k+\beta}, \mathcal{H}^\infty, \mathcal{D}$ | §1 & §2.2 (lines 204, 300) | `orientPresHomeos`, `holderOrientPresHomeos`, `biHolderOrientPresHomeos`, `biHolderUnionOrientPresHomeos`, `ckOrientPresDiffeos`, `ckHolderOrientPresDiffeos`, `smoothOrientPresDiffeos`, `IsRegularityFromHolderToSmooth`, `AreConjugateIn`, `conjSetoid` | `Basic.lean` |
| Definition 2.5 ($C^k$ norm $\lVert f \rVert_k$, $\vertiii{f}_k$, metric $d_k$) | §2.2 (lines 302–312) | `Dynamics.ckNorm`, `Dynamics.symmCkNorm`, `Dynamics.ckDist` | `SmoothDiffeoMetric.lean` |
| Definition 2.6 ($\mathrm{Diff}^\infty(\mathbb{S}^1)$ convergence, Polish metric $d_\infty$) | §2.2 (lines 316–326) | `Dynamics.cInftyDist`, `Dynamics.tendsto_iff_forall_ckDist_tendsto`, `Dynamics.SmoothCircleDiff.instPolishSpace` | `SmoothDiffeoMetric.lean` |
| Polish subspace $\mathcal{H}^\infty_\alpha$ | §3 (line 397) | `HInftyAlpha`, `polishSpace_hInftyAlpha`, `borelSpace_hInftyAlpha`, `uncountable_hInftyAlpha` | `Basic.lean` |
| Definition 2.7 (Continuous / Borel reduction $E \precsim_C F$, $E \precsim_{\mathcal{B}} F$) | §2.3 (lines 331–343) | `IsContinuousReduction`, `IsBorelReduction`, `IsContinuousReduction.toIsBorelReduction` | `Basic.lean` |
| Definition 2.8 (Eventual equality $E_0$ on $\{0,1\}^\mathbb{N}$) | §2.3 (lines 352–357) | `eZeroSeq`, `eZeroBool`, `eZeroSeq_iff_exists_gt`, `eZeroBool_iff_eZeroSeq` | `Basic.lean` |
| Theorem 2.9 (Feldman's criterion via Hewitt–Savage) | `thm:Crit` (§2.3, lines 363–392) | `feldman_no_complete_numerical_invariant`, `feldman_no_complete_numerical_invariant_eZeroSeq`, `not_isSmooth_of_isBorelReduction_eZero` | `Basic.lean` |
| **Proposition 3.1** (Continuous injective $\Psi : \{0,1\}^\mathbb{N} \to \mathcal{H}^\infty_\alpha$ with `(R1)` & `(R2)`) | `prop:Main` (§3, lines 399–409) | `prop_main` | `MainReduction.lean` |
| **Corollary 3.2** ($E_0 \precsim_C E_{\mathcal{D}}$ on $\mathcal{H}^\infty_\alpha$ and $\mathcal{H}^\infty$) | §3 (lines 413–421) | `cor_3_2`, `cor_continuous_reduction_alpha`, `cor_continuous_reduction` | `MainReduction.lean`, `Basic.lean` |
| **Theorem 3.3** (No complete numerical Borel invariant on $\mathcal{H}^\infty_\alpha$) | §3 (lines 425–427) | `thm_3_3`, `thm_no_complete_invariant_alpha` | `MainReduction.lean`, `Basic.lean` |
| Stage AbC diffeomorphism $T_{\mathbf{a}, n} = H_{\mathbf{a}, n} \circ R_{\alpha_{n+1}} \circ H_{\mathbf{a}, n}^{-1}$ | `eq:AbC` (§4, lines 431–437) | `abcStageDiff`, `cumulConjDiff`, `abcStageDiff_eq_succ_conj` | `AbCConvergence.lean` |
| Smooth bump $\psi$ and model diffeomorphism $\hat{h}_t : [0, 1] \to [0, 1]$ | §4.1 (lines 442–457) | `smoothBumpPsi`, `hatHPiecewise`, `hatHBase`, `hatHBase_eq_hatHPiecewise`, `contDiff_hatHBase`, `hatHBaseHomeo` | `ModelMap.lean` |
| Slope intervals $\hat{I}_t$ (`eq:Slope`) and $\hat{J}_t$ (`eq:SlopeInv`) | `eq:Slope`, `eq:SlopeInv` (§4.1, lines 468–485) | `hatSlopeI`, `hatSlopeJ`, `hatHBase_sq_on_hatSlopeI`, `hatHBaseHomeo_symm_sq_slope` | `ModelMap.lean` |
| Stage parameter $t_n = q_n^{1-2n}$, cyclic lift $h_{q_n}$, stage map $h_{\mathbf{a}, n}$, commutation `eq:equiv` | `eq:t`, `eq:equiv` (§4.1, lines 489–498) | `stageParamT`, `scaledCyclicDiff`, `stageConjDiff`, `stageConjDiff_comm_rot_div` | `ConjugationMap.lean` |
| Stage $C^r$ norm bound $\vertiii{h_{\mathbf{a}, n}}_r \le C_{n, r} q_n^{N(n, r)}$ | `eq:normh` (§4.1, lines 500–503) | `symmCkNorm_stageConjDiff_le` | `ConjugationMap.lean` |
| Lemma 4.7 ($C^k$ norm bound on $H_{\mathbf{a}, n} = H_{\mathbf{a}, n-1} \circ h_{\mathbf{a}, n}$) | `lem:normH` (§4.1, lines 506–529) | `exists_symmCkNorm_comp_stageConjDiff_le` | `ConjugationMap.lean` |
| Lemma 4.8 ($d_k(h \circ R_\alpha \circ h^{-1}, h \circ R_\beta \circ h^{-1}) \le C_k \vertiii{h}_{k+1}^{k+1} \lvert \alpha - \beta \rvert$) | `lem:konj` (§4.2, lines 534–540) | `ckDist_conj_rot_le`, `conjRotConst_zero` | `AbCConvergence.lean` |
| Lemma 4.9 (Convergence of $T_{\mathbf{a}, n}$ and $\hat{T}_{\mathbf{a}, n}$ in $\mathcal{H}^\infty_\alpha$ and continuity) | `lem:conv`, `eq:qGrowth` (§4.2, lines 543–627) | `lem_conv_liouville`, `abc_convergence_of_step_bounds`, `buildLiouvilleAbCData` | `AbCConvergence.lean` |
| Lemma 5.1 (Uniform convergence $H_{\mathbf{a}, n} \to H_{\mathbf{a}}$ in $d_0$ with $H_{\mathbf{a}}(0)=0$) | `lem:convH` (§5, lines 633–659) | `existsUnique_conj_homeo_and_tendsto`, `limitConjHomeo`, `limitConjHomeo_spec` | `ConjHomeoAndR1.lean` |
| Proof of Proposition 3.1: injectivity, `(R1)`, and `(R2)` | §5 (lines 663–733) | `abc_limit_injective`, `abc_areConjugateIn_smooth_of_eZero`, `abc_not_holder_conjugate_of_not_eZero` | `ConjHomeoAndR1.lean`, `MainReduction.lean` |
| Unique invariant measure $\mu_T = H_* m$ and $C^2$ ergodic dichotomy | §5.1 (`subsec:Abs`, lines 736–742) | `invariantProbMeasure`, `unique_invariantProbMeasure_of_conj`, `isSingularConjugacy_iff_exists_null_conull`, `isAbsolutelyContinuousConjugacy_iff_maps_null_to_null` | `InvariantMeasures.lean` |
| Lemma 5.2 ($H_{\mathbf{a}}$ is singular) & Main Theorem A singular realization | §5.1 (lines 744–786) | `isSingularConjugacy_limitConjHomeo_of_scale_one`, `prop_main_singular`, `main_theorem_A_singular_and_absCont` | `InvariantMeasures.lean` |
| Lemma 5.3 ($\overline{H}_{\mathbf{a}}$ is absolutely continuous) & Main Theorem A abs.-cont. realization | §5.1 (lines 788–817) | `isAbsolutelyContinuousConjugacy_limitConjHomeo_of_scale_two_pow`, `prop_main_absCont`, `main_theorem_A_singular_and_absCont` | `InvariantMeasures.lean` |
| Space $\mathcal{A}_d$ of free smooth $\mathbb{Z}^d$ circle actions (Polish $G_\delta$ structure) | §6 (`sec:Higher`, lines 820–832) | `FreeSmoothZdCircleAction`, `isGδ_isFreeSmoothZdAction`, `instPolishSpaceFreeSmoothZdCircleAction`, `AreActionsConjugateIn`, `areActionsConjugateIn_iff_generators` | `HigherRankActions.lean` |
| **Main Theorem B** (No complete numerical Borel invariant for $\mathcal{D}$-conjugacy of free smooth $\mathbb{Z}^d$ circle actions) | §6 (`sec:Higher`, lines 822–824) | `main_theorem_B`, `main_theorem_B_not_isSmooth`, `no_complete_numerical_invariant_smooth_zd_action` | `HigherRankActions.lean` |
| **Proposition 6.1** (Continuous injective $\Phi : \{0,1\}^\mathbb{N} \to \mathcal{A}_d$ with `(R1)` & `(R2)`) | `prop:Main2` (§6, lines 828–838, 853–877) | `prop_main_2`, `cor_continuous_reduction_zd_action`, `linearIndependent_rat_zdLimitAlpha`, `odd_and_isCoprime_zdNum`, `zdRat_succ` | `HigherRankActions.lean` |
| Lemma 6.2 (Hančl's $\mathbb{Q}$-linear independence criterion) | `lem:Indep` (§6, lines 842–851) | `lem_indep_hancl`, `NumberTheory.hancl_linearIndependent_real_succ` | `HigherRankActions.lean`, `HanclIndependence.lean` |

## Sharpness

Two local parameter-range slips and one harmless middle-display typo in `NoInvariantCircleDiffeos.tex` were identified and resolved with paired machine-checked counterexamples and sharp amended theorems (see `README.md` (`## Formalization Notes`) for full details):
1. **§4.1 (line 442), breakpoints of $\hat{h}_t$ declared for $t \in (0, 1/4)$**: inverted at $t = 1/5 \in (0, 1/4)$ (`not_wellOrdered_hatH_intervals_at_one_fifth`), repaired sharply for $0 < t \le 1/20$ (`hatHBase_eq_hatHPiecewise`, `contDiff_hatHBase`), which holds at every AbC stage ($t_n = q_n^{1-2n} \le 1/128$).
2. **§5.1 Lemma 5.2 proof (line 761), *"Due to $t_n < 1$ we have $M_n \subset L_n$"***: false at $t_n = 1/5 \in (0, 1)$ (`not_singularTargetM_subset_singularOuterL_at_one_fifth`), repaired sharply for $0 < t_n \le 1/20$ (`singularTargetM_subset_singularOuterL_of_le_one_twentieth`), while Lemma 5.2 (`isSingularConjugacy_limitConjHomeo_of_scale_one`) is proved unconditionally.
3. **§6 equation `(6.2)` (`eq:dAlpha`, line 862)**: middle numerator display writes $p^{(i)}_n l_n q_n^2 + 3^{(i-1)n}$ instead of $p^{(i)}_n l_n q_n + 3^{(i-1)n}$; formalized with exact numerator recurrence `zdNum`, `zdRat_succ`, and coprimality `odd_and_isCoprime_zdNum`.
