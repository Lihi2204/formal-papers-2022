# Formalization of `arXiv:2210.08688v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Comfort's question on powers in $\mathbb{Q}^{(2^{\mathfrak{c}})}$ and a Wallace semigroup whose cube is countably compact* (`arXiv:2210.08688v2`).

## Source & Attribution

- **Title**: *Comfort's question on powers in $\mathbb Q ^{(2^\mathfrak c)}$ and a Wallace semigroup whose cube is countably compact*
- **Author(s)**: Juan Luis Jaisuño Fuentes-Maguiña (J. L. J. Fuentes-Maguiña), Artur Hideyuki Tomita (A. H. Tomita)
- **Copyright**: Copyright © 2022 J. L. J. Fuentes-Maguiña, A. H. Tomita (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.08688 (`arXiv:2210.08688v2`); arXiv math.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, and theorems in Sections 1–5 of `main.tex` (`arXiv:2210.08688v2`). Section 6 poses two open research questions rather than theorems and is left unformalized. Several minor statement discrepancies and boundary gaps in the source preprint are documented—with compiling counterexamples and repaired statements—in [Formalization Notes](#formalization-notes).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - Section 4 (`caso_2c`, `comfort_aleph0`, `comfort_uncountable_lt`, `comfort_lt_two_pow_continuum`) takes as explicit hypotheses $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$ (`(2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) = (2 : Cardinal.{0}) ^ Cardinal.continuum`) and a family `p : ι → Ultrafilter ℕ` of `#ι = 2 ^ Cardinal.continuum` pairwise Rudin–Keisler incomparable selective ultrafilters.
  - Section 5 (`lema_w3`, `wallace_cube_countably_compact`) takes as an explicit hypothesis a family `p : ι → Ultrafilter ℕ` of `#ι = Cardinal.continuum` pairwise Rudin–Keisler incomparable selective ultrafilters.

## Main Declarations

All paper-specific declarations live strictly inside `namespace Papers.arxiv_2210_08688`.

### Reusable Foundations (`PaperLib/`)

- `PaperLib/Order/Filter/SelectiveFamily.lean`:
  - Partition characterization of selective ultrafilters (`Ultrafilter.isSelective_iff_partition`) and selective diagonalization (`Ultrafilter.IsSelective.exists_strictMono_mem`, `exists_strictMono_gt_mem`, Proposition 2.4).
  - Pairwise Rudin–Keisler incomparability (`Ultrafilter.PairwiseRKIncomparable`), distance-two separation (`exists_mem_pairwise_sep_two_of_isPPoint`), and Tomita's disjoint-intervals lemma (`Ultrafilter.exists_disjoint_Icc_of_pairwiseRKIncomparable_isSelective`, Lemma 2.6).
- `PaperLib/Topology/Compactness/PCompact.lean`: `IsPCompact`, `PCompactSpace`, Tychonoff product theorem (`pCompactSpace_pi`), free-ultrafilter convergence characterization of countable compactness (`countablyCompactSpace_iff_forall_exists_isFree_tendsto`), `Cardinal.mk_isFree_ultrafilter_nat`, universe-polymorphic nontrivial witnesses (`exists_nontrivial_pCompactSpace.{u}`, `exists_nontrivial_not_pCompactSpace.{u}`), and the Ginsburg–Saks theorem (`countablyCompactSpace_pi_iff_exists_pCompactSpace`, `countablyCompactSpace_pi_iff_exists_pCompactSpace_type`, Section 2).

### Paper Modules (`Papers/arxiv_2210_08688/`)

- `Defs.lean`: supports `suppSubmodule`, denominator clearing (`intToRatFinsupp`, `ratCommonDenom`), constant sequences `constSeq` and ultrapower germs via `Mathlib`'s `Filter.Germ`, open arcs and arc functions (`IsOpenArc`, `IsOpenArcOfLen`, `ArcFun`), arc equations (`ArcEquation`, `ArcEquation.IsNSolution`), rational stacks (`RationalStack`), and Wallace semigroups (`IsAddWallaceSemigroup`) (Section 1.2, Definitions 3.1–3.4, Section 5).
- `RationalStackBuild.lean`: selective monotone limit trichotomy, ordered-pairs diagonalization, and constant-pivot reductions.
- `ArchimedeanLayers.lean`: Archimedean valuation filtration (`archLt`, `archLe`, `exists_archimedean_layers`) and moving-pivot decompositions.
- `RationalStackExists.lean`: existence of rational stacks (`prop_exists_rationalStack`, Proposition 3.5) and the strict-constancy counterexamples `counterexample_lema3_1_strictConstCoord_of_infinite` (any `[Infinite κ]`, hence any $\kappa^\omega = \kappa$), `counterexample_lema3_1_strictConstCoord_real` (explicit $\kappa = \mathbb{R}$ with $\#\mathbb{R}^{\aleph_0} = \#\mathbb{R}$), and `counterexample_lema3_1_strictConstCoord` ($\kappa = \mathbb{N}$).
- `ArcSolver.lean`: uniform Kronecker solvability of arc equations over rational stacks (`prop_arcEquation_solve`, `prop_arcEquation_solve_scaled`, `prop_arcEquation_solve_linearIndep`, Proposition 3.6).
- `ArcReduction.lean`: centered open-arc functions, matrix reduction for arc equations (`prop_arcEquation_reduction`, `prop_arcEquation_reduction_exact`, Proposition 3.7), and the single-pivot boundary counterexample `counterexample_lema3_3_single_constPivot`.
- `ArcSequences.lean`: nested arc-equation towers (`lemma_stack_sequences`, Lemma 3.8).
- `ArcHomomorphism.lean`: countable-support partial homomorphisms (`lemma_homoenume`, Lemma 3.9).
- `TransfiniteHomomorphism.lean`: transfinite limit-preserving extensions (`transfinite_hom_nonzero`, `transfinite_hom_prescribed_lt`, `transfinite_hom_prescribed`, Theorem 3.10).
- `UltrapowerPLim.lean`: ultrapower $p$-limit closure (`prop_plim_mem_addSubgroup_closure`, `prop_plim_mem_addSubgroup_closure_of_eq`, `limUnder_mem_addSubgroup_closure`, Proposition 4.1) and initial torus topologies (`inducedTorusTopology`).
- `CardinalComfortBase.lean`: regularity of $2^{\mathfrak{c}}$ under $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$, `BoundedTupleSeq`, repeated $2^{\mathfrak{c}}$-enumerations (`exists_two_pow_c_repeated_enumeration`), and `counterexample_lemaalpha_aleph0`.
- `ComfortTwoPowC.lean` (Section 4.1):
  - `prop_2c` (Proposition 4.2).
  - `lema_2c` (Lemma 4.3).
  - `caso_2c` (Theorem 4.4 for $\alpha = 2^{\mathfrak{c}}$).
- `ComfortAlphaProp.lean`: Section 4.2 prescribed-value and ultralimit-separating embedding (`prop_alpha`, Proposition 4.5).
- `ComfortAlphaUncountable.lean`: Section 4.2 transfinite stage construction (`lema_alpha`, Lemma 4.6) and uncountable case (`comfort_uncountable_lt`).
- `ComfortAlphaThm.lean`: countable case (`comfort_aleph0`) and unified Theorem 4.7 for all infinite $\aleph_0 \le \alpha < 2^{\mathfrak{c}}$ (`comfort_lt_two_pow_continuum`).
- `ComfortErrataExamples.lean` (compiling Section 4 disproofs):
  - `counterexample_prop_div_chi_linearDependent` (refuting $\mathbb{Z}$-linear independence of $\{x_{m,\beta}\}$ in Proposition 4.2 and Proposition 4.5).
  - `not_exists_total_lambda_aleph_one`, `exists_nonempty_total_lambda_obstruction_inputs`, and `counterexample_lemaalpha_total_lambda` (refuting total stage selection $\lambda_\xi$ in Lemma 4.6 under all Section 4 hypotheses via Fodor's pressing down lemma).
- `WallaceSeq.lean` (Section 5):
  - `wallaceMonotoneFamily` ($\mathcal{H}$), repaired strong family `wallaceStronglyIndepFamily` ($\mathcal{H}^*$), and three-sequence representations `prop_wallace_three_seq` and `prop_wallace_three_seq_strong` (Proposition 5.1).
  - Literal Lemma 5.2 counterexample `counterexample_lemaW3_literal_H`.
- `WallaceCube.lean` (Section 5):
  - `lema_w3` (Lemma 5.2).
  - `wallace_cube_countably_compact` (Theorem 5.3).

## Verification

All Lean 4 modules in `Papers/arxiv_2210_08688/` and the supporting `PaperLib/` libraries compile cleanly with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line numbers below refer to the compiled source `main.tex` (`arXiv:2210.08688v2`). Every formalization repair below is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), and each false literal claim is accompanied by a compiling Lean counterexample on genuine mathematical carriers.

### 1. Definition 3.4(xi) and Proposition 3.5 (`main.tex:115, 217, 223–231`): Eventual vs. Strict Constancy

- **Source statement**: Under the standing cardinal hypothesis $\kappa^\omega = \kappa$ (`main.tex:115`), Definition 3.4(xi) (`main.tex:217`) states that for $\mu \in \kappa$, $k_0 \le i < k_1$, and $g \in \bigcup_{j < l_i} \mathcal{B}_{i,j}$, whenever $\{n \in \omega : \mu \in \mathrm{supp}\,g(n)\}$ is infinite, the sequence $\bigl(g(n)(\mu) / K_n\bigr)_{n \in A}$ is constant across all $n \in A$. (Line 217 also contains a minor typographical omission after `{n \in \omega : \mu \in \mathrm{supp}\,g(n)}`, and Proposition 3.5(d) at `main.tex:229` writes $\sum_{h \in \mathcal{C}} \mathcal{N}_{h,f} f_n$ in place of $\sum_{f \in \mathcal{A}} \mathcal{N}_{h,f} f_n$.)
- **Counterexamples (`Papers.arxiv_2210_08688.counterexample_lema3_1_strictConstCoord_of_infinite`, `counterexample_lema3_1_strictConstCoord_real`, and `counterexample_lema3_1_strictConstCoord` in `RationalStackExists.lean`)**: For every infinite index type $\kappa$ (hence every cardinal satisfying the standing hypothesis $\kappa^\omega = \kappa$, explicitly instantiated at $\kappa = \mathbb{R}$ with $\#\mathbb{R}^{\aleph_0} = \#\mathbb{R}$ in `counterexample_lema3_1_strictConstCoord_real`, and specialized to $\kappa = \mathbb{N}$ in `counterexample_lema3_1_strictConstCoord`) and any embedding $e : \mathbb{N} \hookrightarrow \kappa$, the sequence $f(n) = \sum_{k \le n} \chi_{e(k)} \in \mathbb{Q}^{(\kappa)}$ satisfies that $\{[f]_p\} \cup \{[\chi_\alpha]_p \mid \alpha \in \kappa\}$ is $\mathbb{Q}$-linearly independent in `Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)` for every free ultrafilter $p$, yet any rational stack satisfying Proposition 3.5(a), (c), and (d) has a moving-pivot sequence $g$ and coordinate $\mu_1 = e(k_1) \in \kappa$ where $g(n)(\mu_1) = 0$ on small $n \in A$ ($n < k_1$) while $g(n)(\mu_1) / K_n$ stabilizes to a nonzero constant on large $n \in A$ ($n \ge k_1$), refuting global constancy across all of $A$ (`RationalStack.HasStrictConstCoord`).
- **Repair**: Formalized with eventual constancy on a cofinite tail of $A$ (`RationalStack.prop_xi` in `Defs.lean`), which suffices for `prop_exists_rationalStack` (`RationalStackExists.lean`) and every downstream construction in Section 3.

### 2. Proposition 3.7 (`main.tex:239–241`): Support Slip and Single-Pivot Boundary Case

- **Source statement**: Proposition 3.7 (`main.tex:240`) assumes $\{\nu_i \mid i < k_0\} \subset \mathrm{supp}(\psi)$ (where $\psi$ is existentially quantified in the conclusion) and sets $\varepsilon = \delta / \sum_{f \in \mathcal{A}, h \in \mathcal{C}} |\mathcal{M}_{f,h}|$ unconditionally.
- **Counterexample (`Papers.arxiv_2210_08688.counterexample_lema3_3_single_constPivot` in `ArcReduction.lean`)**: The support hypothesis is a typographical slip for $\{\nu_i \mid i < k_0\} \subseteq \mathrm{supp}(\Gamma)$ (with conclusion $\mathrm{supp}(\psi) = \mathrm{supp}(\Gamma) \setminus \{\nu_i \mid i < k_0\}$). Furthermore, in the degenerate single-element case $|\mathcal{A}| = 1$ and $k_0 = 1$ (which does not arise in Section 3 applications where $\mathcal{F} \neq \emptyset$), the exact choice $\varepsilon = \delta / \sum_{f,h} |\mathcal{M}_{f,h}|$ allows subarcs touching an endpoint of $W_h$ whose closures touch an endpoint of $\Gamma(\nu_0)$, failing $\overline{\varphi(\nu_0)} \subseteq \Gamma(\nu_0)$.
- **Repair**: `prop_arcEquation_reduction_exact` (`ArcReduction.lean`) proves the exact formula under $k_0 = 0 \vee 2 \le |\mathcal{A}|$, and `prop_arcEquation_reduction` proves the general reduction for any $\varepsilon$ with strict row-sum margin when $k_0 > 0$.

### 3. Proposition 4.2 and Proposition 4.5 (`main.tex:413, 434, 495, 519`): Linear Independence of $\{x_{m,\beta}\}$ in $\mathbb{T}^{2^{\mathfrak{c}}}$

- **Source statement**: Proposition 4.2 (`main.tex:413, 434`) and Proposition 4.5 (`main.tex:495, 519`) assert the existence of a linearly independent subset $\{x_{m,\beta} \mid m \in \mathbb{N}, \beta \in 2^{\mathfrak{c}}\}$ of $\mathbb{T}^{2^{\mathfrak{c}}}$, setting $x_{m,\beta} = \Phi(\frac{1}{m}\chi_\beta)$ for an injective homomorphism $\Phi : \mathbb{Q}^{(2^{\mathfrak{c}})} \to \mathbb{T}^{2^{\mathfrak{c}}}$.
- **Counterexample (`Papers.arxiv_2210_08688.counterexample_prop_div_chi_linearDependent` in `ComfortErrataExamples.lean`)**: For every nonempty index type $\iota$ and every additive group homomorphism $\Phi : (\iota \to_0 \mathbb{Q}) \to^+ (\iota \to \mathbb{T})$, every $\beta \in \iota$ satisfies $2 \cdot \Phi(2^{-1}\chi_\beta) + (-1) \cdot \Phi(\chi_\beta) = \Phi(0) = 0$. Consequently, neither the indexed family $(m, \beta) \mapsto \Phi(m^{-1}\chi_\beta)$ nor its range in $\mathbb{T}^\iota$ is $\mathbb{Z}$-linearly independent (`¬ LinearIndependent ℤ ...` and `¬ LinearIndepOn ℤ id ...`).
- **Repair**: Both `prop_2c` (`ComfortTwoPowC.lean`) and `prop_alpha` (`ComfortAlphaProp.lean`) state `Function.Injective Φ` directly (so $\Phi(\mathbb{Q}^{(2^{\mathfrak{c}})})$ is isomorphic to the torsion-free $\mathbb{Q}$-vector space $\mathbb{Q}^{(2^{\mathfrak{c}})}$ and embeds cleanly into every group constructed in Section 4). In addition, `prop_2c`(i) matches the strict supremum bound $\sup_{\eta < \xi} A_\eta < \delta_\xi$ via `∃ b < δ ξ, ∀ a ∈ A η, a ≤ b`.

### 4. Proposition 4.5 and Lemma 4.6 (`main.tex:492–585`): $\alpha = \aleph_0$ Boundary, Overlap/Sign in Separation, and Stage Saturation

- **Empty range and missing limit-ordinal pairs at $\alpha = \aleph_0$ (`main.tex:495, 532, 540, 551, 557`)**: Both Proposition 4.5 and Lemma 4.6 restrict tuple lengths to $\gamma \in [\omega, \alpha)$ and define $P_\xi$ via pairs of limit ordinals $\beta_1 < \beta_2 < \alpha$. When $\alpha = \aleph_0$ ($\alpha.\mathrm{ord} = \omega$), $[\omega, \omega)$ is empty and no pairs of limit (or even prelimit) ordinals exist below $\omega$ (`Papers.arxiv_2210_08688.counterexample_lemaalpha_aleph0` in `CardinalComfortBase.lean`).
  - **Repair**: `prop_alpha` (`ComfortAlphaProp.lean`) allows positive tuple lengths $\gamma \in [1, \alpha.\mathrm{ord})$, and `comfort_aleph0` (`ComfortAlphaThm.lean`) handles $\alpha = \aleph_0$ directly via Cantor-paired sequences (`Nat.pairEquiv`) in $\omega$, nonzero integer combinations $m : \mathbb{N} \to_0 \mathbb{Z}$, and finite-rank $\mathbb{Q}$-linear dependence on $A_\nu \setminus K_\eta$.
- **Interval overlap and sign discrepancy (`main.tex:501, 525, 540`)**: The proof of Proposition 4.5(iii) (`main.tex:525`) uses $[0, \beta_0) \cup [\gamma_0 + \omega, \alpha) \cup [\beta_1, \gamma_1)$ without ensuring disjointness from $[\beta_0, \beta_0 + \omega)$ or $[\gamma_0, \gamma_0 + \omega)$ when $\{\beta_1, \gamma_1\}$ overlaps $[\beta_0, \gamma_0 + \omega)$, and writes $+$ whereas Lemma 4.6(i) (`main.tex:540`) uses $-$.
  - **Repair**: `prop_alpha` (`ComfortAlphaProp.lean`) separates directly by splitting on equality of pairs $\{\beta_0, \gamma_0\}$ and $\{\beta_1, \gamma_1\}$ and establishes the separation conclusion for both sums ($+$) and differences ($-$).
- **Unused-sequence exhaustion in Lemma 4.6 (`main.tex:537, 542, 544, 555, 563, 565`)**: The recursive choice of $\delta_\xi$ assumes that at every stage $\xi < 2^{\mathfrak{c}}$ there remains an unused sequence supported in $K_\xi$.
  - **Counterexample (`Papers.arxiv_2210_08688.not_exists_total_lambda_aleph_one` and `Papers.arxiv_2210_08688.counterexample_lemaalpha_total_lambda` in `ComfortErrataExamples.lean`)**: At $\alpha = \aleph_1$ (for **any** enumeration `g_seq` over $[\omega, \aleph_1.\mathrm{ord})$, and hence in particular under all hypotheses of Section 4 and Lemma 4.6—$2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$, $2^{\mathfrak{c}}$ pairwise Rudin–Keisler incomparable selective ultrafilters `hp_sel`/`hp_inc`, repeated enumeration `hg_supp`/`hg_rep` over $[\omega, \alpha.\mathrm{ord})$, and `prop_alpha`'s `A`, `Φ` satisfying `hA_disj`, `hA_alpha`, `hA_card`, `hΦ_inj`, `hΦ_plim`, `hΦ_pres`, and both bullets of item (iii) `hΦ_sep_pair` and `hΦ_sep_single`), every sequence supported in $K_\xi$ has countable support; restricting to the stationary set of points of cofinality $\aleph_1$ below $\mathfrak{c}^+ \le 2^{\mathfrak{c}}$ and applying Fodor's pressing down lemma yields $\mathfrak{c}^+$ distinct sequences supported in a single stage $K^*$ of cardinality $\le \mathfrak{c}$, contradicting $\mathfrak{c}^{\aleph_0} = \mathfrak{c} < \mathfrak{c}^+$. Thus no total map $\lambda : (2^{\mathfrak{c}}).\mathrm{ord} \to [\omega, (2^{\mathfrak{c}}).\mathrm{ord})$ and monotone, limit-continuous chain $(K_\xi)$ (`main.tex:563, 565`) satisfying $|K_\xi| \le |\xi| + \mathrm{lift}\,\alpha$ (`main.tex:544`)—covering in particular the paper's construction $K_\xi = \alpha \cup \bigcup_{\eta < \xi} A_{\lambda_\eta}$—can select a distinct sequence supported in $K_\xi$ at every stage $\xi < (2^{\mathfrak{c}}).\mathrm{ord}$ (without limit continuity of $K_\xi$, conditions (i)–(vii) alone could hold vacuously if $\mathcal{P} = \emptyset$).
  - **Repair**: `lema_alpha` (`ComfortAlphaUncountable.lean`) represents stage selection via `Option` (`some ν` vs. `none` once every sequence supported in $K_\xi$ has already appeared), and `comfort_aleph0` (`ComfortAlphaThm.lean`) uses the analogous `Option`-valued stage selection for $\alpha = \aleph_0$, preserving Theorem 4.7 (`comfort_lt_two_pow_continuum`) intact.

### 5. Lemma 5.2 (`main.tex:590, 617–634`): Pointwise vs. Cofinite Linear Independence in $\mathcal{H}$

- **Source statement**: Section 5 (`main.tex:590`) defines $\mathcal{H}$ (`wallaceMonotoneFamily`) by requiring $F \cup \{\vec{1}\}$ to be $\mathbb{Q}$-linearly independent in $\mathbb{Q}^\omega$, and Lemma 5.2 (`main.tex:617–634`) asserts that for every $F_\xi \in \mathcal{H}$ and selective ultrafilter $p_\xi$, the topology defined via Theorem 3.10 yields $p_\xi\text{-}\lim_{n \to \infty} \frac{1}{N} f(n) \chi_0 \in \mathbb{Q}^{(\mathfrak{c} \setminus \{0\})}$ for all $f \in F_\xi$ and $N \in \mathbb{N}$ (using $\mathbb{Q}$-linear independence of $\{[f \cdot \chi_0]_{p_\xi} \mid f \in F_\xi\} \cup \{[\chi_\mu]_{p_\xi} \mid \mu \in \mathfrak{c}\}$ in `Filter.Germ (p_ξ : Filter ℕ) (κ →₀ ℚ)`).
- **Counterexample (`Papers.arxiv_2210_08688.counterexample_lemaW3_literal_H` in `WallaceSeq.lean`)**: Pointwise linear independence in $\mathbb{Q}^\omega$ allows cofinite linear dependence. The sequences $f_1(n) = n$ and $f_2(0) = 0$, $f_2(n) = n + 1$ ($n \ge 1$) satisfy $\{f_1, f_2\} \in \mathcal{H}$, yet $f_2(n)\chi_{a_0} - f_1(n)\chi_{a_0} = \chi_{a_0}$ for all $n \ge 1$, making simultaneous $p$-convergence of $(f_1(n)\chi_{a_0})_n$ and $(f_2(n)\chi_{a_0})_n$ into $\mathbb{Q}^{(\kappa \setminus \{a_0\})}$ impossible along any free ultrafilter $p$ in any Hausdorff topological group.
- **Repair**: Restricting to the strong subfamily $\mathcal{H}^* \subseteq \mathcal{H}$ (`wallaceStronglyIndepFamily` in `WallaceSeq.lean`), where every nonzero $\mathbb{Q}$-linear combination of $F \cup \{\vec{1}\}$ has finite zero set, preserves $|\mathcal{H}^*| = \mathfrak{c}$ (`mk_wallaceStronglyIndepFamily`), Proposition 5.1 (`prop_wallace_three_seq_strong`), Lemma 5.2 (`lema_w3` in `WallaceCube.lean`), and Theorem 5.3 (`wallace_cube_countably_compact`).
