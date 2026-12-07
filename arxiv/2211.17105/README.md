# Constructing 2-Uninorms on Bounded Lattices by Using Additive Generators (`arXiv:2211.17105v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Shudi Liang and Xue-ping Wang, *"Constructing 2-uninorms on bounded lattices by using additive generators"* (`arXiv:2211.17105v1`), inside `namespace Papers.arxiv_2211_17105` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the statement discrepancies identified when formalizing Shudi Liang and Xue-ping Wang, *"Constructing 2-uninorms on bounded lattices by using additive generators"* (`arXiv:2211.17105v1`, `main.tex`) under standard Lean axioms, together with the amended definitions/statements and compiling counterexamples inside `namespace Papers.arxiv_2211_17105`.

### 1. Definition 2.5 and Remark 2.1: Summand Strict Positivity (`main.tex:157–165`)

- **Source statement**: Definition 2.5 literally defines $a$ to be a summand of $x$ in $A$ (with $0 \in A \subseteq [-\infty, +\infty]$) via `∃ b ∈ A, x = a + b ∧ a * b > 0` (`IsStrictSummand`). Remark 2.1 immediately afterwards states that every nonzero $x \in A$ is a summand of itself and that each summand $a$ of $x$ satisfies $x a > 0$.
- **Note**: For any finite nonzero real $x \in A$, the unique $b \in [-\infty, +\infty]$ satisfying $x = x + b$ is $b = 0$, giving $x \cdot b = 0 \not> 0$ (`not_isStrictSummand_self_coe` in [Defs.lean](Papers/arxiv_2211_17105/Defs.lean)).
- **Formalization repair**: Replacing $a b > 0$ with $a b \ge 0$ (`IsSummand`) makes every nonzero $x \in A$ a summand of itself (`isSummand_self`) while preserving $x a > 0$ (`IsSummand.mul_pos`).

### 2. Theorem 3.1 and Eq. (3.1) (`main.tex:203–233, 239`)

- **Lower boundary $e_1 = a$**: Condition (iv) literally states $f(x) < 0 < f(a) \le f(y) \implies x \nparallel y$ (`IsLiteralIncTwoUninormGen`). When $e_1 = a$, $f(a) = f(e_1) = 0$ makes $0 < f(a)$ false and that clause vacuous, allowing monotonicity of Eq. (3.1) to fail on the four-element diamond lattice `Bool × Bool` (`exists_literalIncTwoUninormGen_not_isTwoUninorm_of_e₁_eq_a` in [IncreasingGen.lean](Papers/arxiv_2211_17105/IncreasingGen.lean)). Dropping $0 < f(a)$ in `IsIncTwoUninormGen` (or assuming $e_1 < a$ in `incTwoUninorm_isTwoUninorm_of_literal`) repairs the theorem.
- **Upper boundary $a = e_2 \neq 1_L$**: When $a = e_2$ and $a \neq 1_L$, any $x > a$ satisfies $f(a) < f(x)$ and $0 \le f(e_2) \le f(a)$, placing $(e_2, x)$ in the constant-$a$ branch of Eq. (3.1) so $\mathbb{U}(e_2, x) = a \neq x$ (`exists_literalIncTwoUninormGen_not_isTwoUninorm_of_a_eq_e₂` in [IncreasingGen.lean](Papers/arxiv_2211_17105/IncreasingGen.lean)). Requiring $a < e_2 \lor a = 1_L$ repairs the upper neutral-element law.
- **Incomparability guard in condition (ii)**: Restricting the $[0, f(a)]^2$ clause of condition (ii) to $x, y \notin I_a$ (`IsIncTwoUninormGen`, condition `(ii')`) strictly generalizes literal `(ii)` while still proving `incTwoUninorm_isTwoUninorm`, and is satisfied by Examples 3.2 and 3.3(v).
- **Proof notation typo (`main.tex:239`)**: Case (I) of the proof writes $[f(a), +\infty)$ rather than $(f(a), +\infty]$ as given in Eq. (3.1).

### 3. Theorem 3.2 and Eq. (3.2) (`main.tex:861–891`)

- **Condition (iii) inequality $e_1 < y$**: Literal condition (iii) writes $f(a) \le f(x) < 0 < f(y)$ and $e_1 < y \implies x \nparallel y$ (`IsLiteralDecTwoUninormGen`). Because $f$ is antitone with $f(e_1) = 0$, $e_1 < y$ implies $f(y) \le 0$, rendering literal (iii) vacuous for every antitone generator. On the 5-element pentagon lattice $N_5$, `IsLiteralDecTwoUninormGen` holds while monotonicity of Eq. (3.2) fails (`exists_literalDecTwoUninormGen_not_isTwoUninorm` in [DecreasingGen.lean](Papers/arxiv_2211_17105/DecreasingGen.lean)). Replacing $e_1 < y$ with $y < e_1$ restores duality with Theorem 3.1 (`decTwoUninorm_isTwoUninorm_of_repaired_iii`).
- **Boundary cases $e_1 = a$ and $a = e_2 \neq 1_L$**: Literal condition (iv) assumes $f(a) < 0$, failing when $e_1 = a$ even with amended condition (iii) (`exists_repairedIII_decGen_not_isTwoUninorm_of_e₁_eq_a`); omitting $a < e_2 \lor a = 1_L$ also fails when $a = e_2 \neq 1_L$ (`exists_literalDecTwoUninormGen_not_isTwoUninorm_of_a_eq_e₂` in [DecreasingGen.lean](Papers/arxiv_2211_17105/DecreasingGen.lean)).

### 4. Corollary 3.1 and Eq. (3.4) (`main.tex:894–999`)

- **Open upper endpoint $[f(a), +\infty)$ in Corollary 3.1 (i), (iii), (v) (`main.tex:903–904, 928–929, 958–959`)**: The constant-$a$ branch excludes $+\infty$. When $f(1_L) = +\infty$, pairs involving $1_L$ fall through to $\min$ or $\max$, breaking monotonicity on `Fin 3` (`exists_incUniNullnormLiteral_not_isUniNullnorm`, `exists_incNullUninormLiteral_not_isNullUninorm`, `exists_incNullnormLiteral_not_isNullnorm` in [Corollaries.lean](Papers/arxiv_2211_17105/Corollaries.lean)). Closing the interval to $[f(a), +\infty]$ restores agreement with Eq. (3.1).
- **Inherited condition (iii) in Corollary 3.1 (viii) (`main.tex:997`)**: Inheriting `e₁ < y` from Theorem 3.2 breaks monotonicity of `decUninorm` on $N_5$ (`exists_literalDecUninorm_not_isUninorm` in [UninormCorollaries.lean](Papers/arxiv_2211_17105/UninormCorollaries.lean)); replacing `e₁ < y` by `y < e₁` gives `IsDecUninormGen` and `decUninorm_isUninorm`.
- **Strict order parameters in Corollary 3.1 (i)–(iv) and Eq. (3.4)**: Definition 2.6 requires $e_1 < a$ for uni-nullnorms (and dually $a < e_2$ for null-uninorms), matching the guards in `incUniNullnorm_isUniNullnorm`, `decUniNullnorm_isUniNullnorm`, `IsIncNullUninormGen`, and `IsDecNullUninormGen`. In addition, the literal $(0, +\infty]^2$ region in Corollary 3.1 (ii) coincides pointwise with $[0, +\infty]^2$ via `decUniNullnorm_eq_decTwoUninorm`, and Corollary 3.1 (vii) (Eq. (3.4)) recovers the uninorm, t-norm, and t-conorm specializations.

### 5. Remark 3.1 (i): Cardinality Bound (`main.tex:1005–1006`)

- **Source statement**: The source remarks that no injective generator $f : L \to [-\infty, +\infty]$ can exist when the cardinality of $L$ strictly exceeds $\aleph_1$.
- **Note**: Because $|[-\infty, +\infty]| = \mathfrak{c} = 2^{\aleph_0}$ (`cardinal_mk_ereal`), injectivity into $[-\infty, +\infty]$ fails unconditionally when $|L| > \mathfrak{c}$ (`not_injective_to_ereal_of_continuum_lt` in [Remarks.lean](Papers/arxiv_2211_17105/Remarks.lean)). Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), $|L| > \aleph_1$ implies $|L| > \mathfrak{c}$ (`not_injective_to_ereal_of_aleph_one_lt_of_ch`), whereas under `¬ CH` the unit interval satisfies $|[0,1]| > \aleph_1$ yet still admits both increasing and decreasing additive generators (`exists_incGen_on_unitInterval_of_aleph_one_lt_continuum`).

### 6. Remark 3.1 (ii): Alternative Piecewise Representations (`main.tex:1008–1050`)

- **Increasing form $\mathbb{U}$ (`main.tex:1010–1028`)**: Closed interval endpoints cause branches to overlap at $(e_2, a)$ whenever $a < e_2$ (`incTwoUninormAltLiteral_branch_overlap` in [AltPiecewise.lean](Papers/arxiv_2211_17105/AltPiecewise.lean)), and the branch $[f(e_2), +\infty] \times [f(a), f(e_2)]$ outputs $x$ instead of $y$, violating $\mathbb{U}(e_2, 2) = 2$ on `Fin 4` (`exists_incTwoUninormAltLiteral_not_isTwoUninorm`). Moreover, pairs such as $f(x) < 0$ with $f(y) \in \mathcal{F}_a$ fall into the `incPseudoInv f (min (f x) (f y))` case rather than returning $y$. Replacing closed endpoints by open ones and restoring the `min` fallback yields `incTwoUninormAlt`, which coincides everywhere with `incTwoUninorm` (`incTwoUninormAlt_eq_incTwoUninorm`).
- **Decreasing form $\mathbb{U}_d$ (`main.tex:1031–1050`)**: The source prints `[f(0_L), +∞)` instead of `(f(0_L), +∞]`, closed `[f(a), f(e_1)] × [-∞, f(a)]`, `[0, f(a)]^2` without $f(x) + f(y) \le f(a)$ instead of `[f(a), 0]^2`, `\mathcal{F}_a` instead of `\mathcal{G}_a`, closed `[f(e_2), f(a)] × [-∞, f(e_2)]`, and `f(x) ≥ f(y)` instead of `f(x) ≤ f(y)` on `[-∞, f(e_2)]^2`. On `Fin 4`, `decTwoUninormAltLiteral` fails $\mathbb{U}_d(e_2, 3) = 3$ (`exists_decTwoUninormAltLiteral_not_isTwoUninorm`), while the corrected `decTwoUninormAlt` agrees everywhere with `decTwoUninorm` (`decTwoUninormAlt_eq_decTwoUninorm`).

### 7. Remark 3.1 (iii): Unit Interval `[0, 1]` Specialization (`main.tex:1051–1063`)

- **Note**: Dropping all conditions except (i) omits the upper-boundary guard $a < e_2 \lor a = 1$. Taking $e_1 = 0$, $a = e_2 = 1/2$, and $f(x) = x$ satisfies the remaining hypotheses while `incTwoUninormUnit` evaluates $(a, 1)$ to $a \neq 1$ (`exists_unitIntervalIncGen_a_eq_e₂_not_isTwoUninorm` in [Remarks.lean](Papers/arxiv_2211_17105/Remarks.lean)). Adding `a < e₂ ∨ a = ⊤` in `IsUnitIntervalIncGen` yields `incTwoUninormUnit_isTwoUninorm`.

### 8. Example 3.2 (Fig. 2, `main.tex:1224–1252`)

- **Condition (ii) prose omission (`main.tex:1234`)**: Checking condition (ii) mentions $i \in [5, 5.5]$ and overlooks $x_{5.6} \in I_{x_7}$. Literal condition (ii) fails at $(x_{5.6}, x_{6.6})$ (`eg2Gen_not_literal_cond_ii` in [Examples.lean](Papers/arxiv_2211_17105/Examples.lean)), while guarded condition `(ii')` holds and yields a 2-uninorm (`eg2Gen_isIncTwoUninormGen`, `eg2TwoUninorm_isTwoUninorm`).
- **Index typo (`main.tex:1240`)**: Condition (v) writes `$x_8$` where `$x_7$` ($= a$) is intended.
- **Explicit formula omission (`main.tex:1248`)**: The $\min$ branch omits $I_{x_4}$ in the mixed-sign domain $([x_0, x_4) \cup I_{x_4}) \times [x_4, x_{10}]$ and its symmetric counterpart. Evaluating the literal formula `eg2PaperLiteralOp` gives `eg2PaperLiteralOp eg2_x291 eg2_x5 = eg2_x7` while `(eg2PaperLiteralOp eg2_x5 eg2_x5).val = 6 < 7` despite `eg2_x291 ≤ eg2_x5`, breaking monotonicity (`eg2PaperLiteralOp_not_monotone` in [Examples.lean](Papers/arxiv_2211_17105/Examples.lean)). Restoring $I_{x_4}$ yields `eg2ExplicitOp`, which agrees pointwise with `incTwoUninorm` (`eg2ExplicitOp_eq_incTwoUninorm`).

### 9. Example 3.3 (Tables 3–7, `main.tex:1396–1486`)

- **Item (ii) (Table 4, `main.tex:1474–1476`)**: In $L_1$, $e_1$ and $x_3$ are incomparable (`l1_e1_incomp_x3` in [Examples.lean](Papers/arxiv_2211_17105/Examples.lean)), giving a counterexample to the paper's claim $e_1 \le x_3$ (`incTwoUninorm_eg3Gen2_evals` evaluates $\mathbb{U}(x_3, e_1) = x_3$ and $\mathbb{U}(x_3, x_3) = x_5$, which does not contradict monotonicity), and `incTwoUninorm eg3Gen2 .a .e2` is in fact a 2-uninorm (`eg3Gen2_twoUninorm_isTwoUninorm`). Modifying $f_2$ on `{x₃, x₄, x₅}` to `(4, 8, 12)` yields a repaired independence witness `eg3Gen2Repaired` whose `incTwoUninorm` fails monotonicity at `(.x3, .x4)` (`eg3Gen2Repaired_not_isTwoUninorm`).
- **Item (iii) (Table 5, `main.tex:1477–1479`)**: In $L_2$, `incTwoUninorm eg3Gen3 .a .e2 .x2 .x8 = .x2` and `incTwoUninorm eg3Gen3 .a .e2 .e1 .x8 = .a` (comparable since $x_2 < a$, `incTwoUninorm_eg3Gen3_x2_e1_x8`), and `incTwoUninorm eg3Gen3 .a .e2` is in fact a 2-uninorm (`eg3Gen3_twoUninorm_isTwoUninorm`). Theorem `exists_incGen_not_cond_iii_not_isTwoUninorm` constructs an explicit independence witness on a 5-element pentagon lattice $N_5$.
- **Item (iv) (`main.tex:1481`)**: The text writes `"f_3"` where `"f_4"` is intended.
- **Item (v) (Table 7, `main.tex:1483–1485`)**: `eg3Gen5` also fails literal condition (ii) at $(x_6, a)$ (`eg3Gen5_not_literal_cond_ii`) while satisfying the guarded condition `(ii')` (`eg3Gen5_conds_i_ii'_iii_iv`).

## Source & Attribution

- **Title**: *Constructing 2-uninorms on bounded lattices by using additive generators*
- **Author(s)**: Shudi Liang, Xue-ping Wang
- **Copyright**: Copyright © 2022 Shudi Liang, Xue-ping Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.17105 (`arXiv:2211.17105v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Exact formalized version**: `arXiv:2211.17105v1` (`main.tex`).
- **Mathematical scope**: Every compiled definition, lemma, theorem, corollary, remark, and worked example in Sections 2 and 3 of `arXiv:2211.17105v1` is formalized `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external axioms or unproved assumptions are introduced; the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`) appears only explicitly as a hypothesis/negation in the Remark 3.1 (i) dichotomy.
- **Canonical carriers reused**: `EReal` (`[-\infty, +\infty]`), `unitInterval` (`[0, 1]`), `IncompRel` (`Mathlib.Order.Comparable`), `Cardinal.mk_unitInterval` / `Cardinal.mk_real`, and `Cardinal.ContinuumHypothesis` (`PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom`).
- **Formalization notes & boundary conditions**: Several statements in `arXiv:2211.17105v1` omit boundary guards or contain index/endpoint typos (e.g., strict $ab > 0$ in Definition 2.5, boundary cases $e_1 = a$ and $a = e_2$ in Theorems 3.1–3.2, condition (iii)'s $e_1 < y$ in Theorem 3.2, open $[f(a), +\infty)$ endpoints in Corollary 3.1, and piecewise/example details in Remark 3.1 and Examples 3.2–3.3). Each repair and its accompanying machine-checked counterexample is documented in [Formalization Notes](#formalization-notes) above.

## Module Map

Entry module: [Papers/arxiv_2211_17105.lean](Papers/arxiv_2211_17105/)

| File | Paper section | Key declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2211_17105/Defs.lean) | Section 2 | `AreComparable`, `incompSet`, `IsLatticeTNorm`, `IsLatticeSNorm`, `IsUninorm`, `IsNullnorm`, `IsUniNullnorm`, `IsNullUninorm`, `IsTwoUninorm`, `incPseudoInv`, `decPseudoInv`, `IsStrictSummand`, `IsSummand`, `IsTwoUninorm.isUniNullnorm`, `IsTwoUninorm.isNullUninorm`, `IsTwoUninorm.isUninorm_of_eq_top`, `IsTwoUninorm.isUninorm_of_eq_bot`, `IsTwoUninorm.isNullnorm` |
| [ExampleLattices.lean](Papers/arxiv_2211_17105/ExampleLattices.lean) | Section 3 (Figs. 1–2, Tables 1–7) | `LatticeL1`, `LatticeL2`, `eg1Gen`, `eg1TableOp`, `Example32Lattice`, `eg2Gen`, `eg3Gen1`–`eg3Gen5` |
| [IncreasingGen.lean](Papers/arxiv_2211_17105/IncreasingGen.lean) | Section 3 (Lemma 3.1, Theorem 3.1, Eq. (3.1)) | `incIncompImage`, `mem_incompSet_of_le_of_apply_le`, `IsIncTwoUninormGen`, `IsLiteralIncTwoUninormGen`, `incTwoUninorm`, `incTwoUninorm_isTwoUninorm`, `incTwoUninorm_isTwoUninorm_of_literal`, boundary counterexamples on `Bool × Bool` |
| [DecreasingGen.lean](Papers/arxiv_2211_17105/DecreasingGen.lean) | Section 3 (Theorem 3.2, Eq. (3.2)) | `decIncompImage`, `IsDecTwoUninormGen`, `IsLiteralDecTwoUninormGen`, `decTwoUninorm`, `decTwoUninorm_eq_incTwoUninorm_neg`, `decTwoUninorm_isTwoUninorm`, `decTwoUninorm_isTwoUninorm_of_repaired_iii`, counterexamples on `N₅` and `Bool × Bool` |
| [Examples.lean](Papers/arxiv_2211_17105/Examples.lean) | Section 3 (Examples 3.1–3.3) | `incTwoUninorm_eg1Gen_eq_eg1TableOp`, `eg1TableOp_isTwoUninorm`, `eg2Gen_isIncTwoUninormGen`, `eg2TwoUninorm_isTwoUninorm`, `eg2ExplicitOp_eq_incTwoUninorm`, `eg2PaperLiteralOp_not_monotone`, `eg3Gen1`–`eg3Gen5` lemmas, `eg3Gen2_twoUninorm_isTwoUninorm`, `eg3Gen3_twoUninorm_isTwoUninorm`, `eg3Gen2Repaired_not_isTwoUninorm`, `exists_incGen_not_cond_iii_not_isTwoUninorm` |
| [Corollaries.lean](Papers/arxiv_2211_17105/Corollaries.lean) | Section 3 (Corollary 3.1 (i)–(vi)) | `incUniNullnorm`, `incUniNullnorm_isUniNullnorm`, `decUniNullnorm`, `decUniNullnorm_isUniNullnorm`, `IsIncNullUninormGen`, `incNullUninorm`, `incNullUninorm_isNullUninorm`, `IsDecNullUninormGen`, `decNullUninorm`, `decNullUninorm_isNullUninorm`, `IsIncNullnormGen`, `incNullnorm`, `incNullnorm_isNullnorm`, `IsDecNullnormGen`, `decNullnorm`, `decNullnorm_isNullnorm`, `Fin 3` counterexamples |
| [UninormCorollaries.lean](Papers/arxiv_2211_17105/UninormCorollaries.lean) | Section 3 (Corollary 3.1 (vii)–(viii), Eq. (3.4)) | `incUninorm`, `IsIncUninormGen`, `incUninorm_isUninorm`, `incUninorm_isLatticeTNorm`, `incUninorm_isLatticeSNorm`, `decUninorm`, `IsDecUninormGen`, `IsLiteralDecUninormGen`, `decUninorm_isUninorm`, `decUninorm_isLatticeTNorm`, `decUninorm_isLatticeSNorm`, `exists_literalDecUninorm_not_isUninorm` |
| [Remarks.lean](Papers/arxiv_2211_17105/Remarks.lean) | Section 3 (Remark 3.1 (i), (iii)) | `IsIncTwoUninormGen.of_linearOrder`, `cardinal_mk_ereal`, `not_injective_to_ereal_of_continuum_lt`, `not_injective_to_ereal_of_aleph_one_lt_of_ch`, `exists_incGen_on_unitInterval_of_aleph_one_lt_continuum`, `incTwoUninormUnit`, `IsUnitIntervalIncGen`, `incTwoUninormUnit_isTwoUninorm`, `unitInterval_canonicalGen_isTwoUninorm`, `exists_unitIntervalIncGen_a_eq_e₂_not_isTwoUninorm` |
| [AltPiecewise.lean](Papers/arxiv_2211_17105/AltPiecewise.lean) | Section 3 (Remark 3.1 (ii)) | `incTwoUninormAlt`, `incTwoUninormAlt_eq_incTwoUninorm`, `incTwoUninormAlt_isTwoUninorm`, `incTwoUninormAltLiteral`, `incTwoUninormAltLiteral_branch_overlap`, `exists_incTwoUninormAltLiteral_not_isTwoUninorm`, `decTwoUninormAlt`, `decTwoUninormAlt_eq_decTwoUninorm`, `decTwoUninormAlt_isTwoUninorm`, `decTwoUninormAltLiteral`, `exists_decTwoUninormAltLiteral_not_isTwoUninorm` |
