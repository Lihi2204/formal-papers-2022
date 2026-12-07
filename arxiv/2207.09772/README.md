# On Radical of Intuitionistic Fuzzy Primary Submodule

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source of `arXiv:2207.09772v1` (`ON_RADICAL_OF_INTUITIONISTIC_FUZZY_PRIMARY_SUBMODULE.tex`, lines 1–926). Compiling Lean 4 counterexamples on `ℤ`-modules are provided in [`ErrataCounterexamples.lean`](Papers/arxiv_2207_09772/ErrataCounterexamples.lean), and the corresponding amended statements are proved in [`RadicalAndColon.lean`](Papers/arxiv_2207_09772/RadicalAndColon.lean) and [`PrimarySubmodules.lean`](Papers/arxiv_2207_09772/PrimarySubmodules.lean).

### 1. Strict Level-Cut Radical Equality Without the `sup` Property

- **Source location**: `arXiv:2207.09772v1`, Section 2, remark immediately following Proposition 2.11, line 343.
- **Note**: The remark asserts that the level-cut radical identity $(\sqrt{M_A})^{(\alpha, \beta)} = \sqrt{M_A^{(\alpha, \beta)}}$ also holds for strict level cuts without assuming the `sup` property. While the forward inclusion $(\sqrt{M_A})^{>(\alpha, \beta)} \subseteq \sqrt{M_A^{>(\alpha, \beta)}}$ holds unconditionally, the reverse inclusion can fail on an infinite module when the `sup` property is absent: having $r^n m \in M_A^{>(\alpha, \beta)}$ for every $m \in M$ gives $\mu_A(r^n m) > \alpha$ pointwise, yet $\inf_{m \in M} \mu_A(r^n m)$ may still equal $\alpha$ (and dually $\sup_{m \in M} \nu_A(r^n m)$ may equal $\beta$).
- **Counterexample**: `Papers.arxiv_2207_09772.counterexample_strictLevelCut_radical` (`ErrataCounterexamples.lean`) constructs an intuitionistic fuzzy `ℤ`-submodule `counterexampleStrictCutAIFS` on `ZMod 2 × (ℕ →₀ ℤ)` such that at `(α, β) = (1 / 2, 1 / 2)` and `r = 2`, we have `2 ∈ ((strictLevelCutSubmodule ...).colon Set.univ).radical` while `2 ∉ strictLevelCutSet (ifRadical ℤ counterexampleStrictCutAIFS) (1 / 2) (1 / 2)`.
- **Amended statements**: `strictLevelCutSet_ifRadical_subset` (`RadicalAndColon.lean`) establishes the unconditional forward inclusion (which suffices for the strict-cut primarity result `isPrimary_strictLevelCutSubmodule`), and `levelCutSet_ifRadical` / `levelCutSet_ifRadical_of_isFiniteValued` establish the equality for closed level cuts under `HasSupProperty` or `IsFiniteValued`.

### 2. Properness Condition for Characteristic Primary Submodules

- **Source location**: `arXiv:2207.09772v1`, Section 3, Proposition 3.10, lines 551–553.
- **Note**: Proposition 3.10 states that for any submodule $A$ of $M$, $\chi_A$ is an intuitionistic fuzzy primary submodule if and only if $A$ is a primary submodule of $M$. Under the standard convention that primary submodules are proper (consistent with Section 1, line 109, and Mathlib's `Submodule.IsPrimary`), taking $A = M$ gives the constant intuitionistic fuzzy submodule $\chi_M = \top$, which satisfies Definition 3.8 (`IsIFPrimarySubmodule`), whereas $M$ itself is not a primary submodule of $M$.
- **Counterexample**: `Papers.arxiv_2207_09772.counterexample_charAIFS_top_not_isPrimary` (`ErrataCounterexamples.lean`) verifies on `ZMod 4` over `ℤ` that `IsIFPrimarySubmodule ℤ (charAIFS (⊤ : Submodule ℤ (ZMod 4)))` holds while `¬ (⊤ : Submodule ℤ (ZMod 4)).IsPrimary`.
- **Amended statements**: `isIFPrimarySubmodule_charAIFS_iff_eq_top_or_isPrimary` (`IsIFPrimarySubmodule R (charAIFS N) ↔ N = ⊤ ∨ N.IsPrimary`) and `isIFPrimarySubmodule_charAIFS_iff` (for `N ≠ ⊤`) in `PrimarySubmodules.lean`.

### 3. Properness Condition for Level Cuts of Intuitionistic Fuzzy Primary Submodules

- **Source location**: `arXiv:2207.09772v1`, Section 3, Proposition 3.11 (lines 591–593) and Proposition 3.12 (lines 605–607).
- **Note**: Proposition 3.11 states that for an intuitionistic fuzzy primary submodule $A$ of $M$ with the `sup` property, every level cut $M_A^{(\alpha, \beta)}$ (with $(\alpha, \beta) \in \operatorname{Im}(\mu_A) \times \operatorname{Im}(\nu_A)$, $\alpha + \beta \le 1$) is a primary submodule of $M$. However, even for a non-constant intuitionistic fuzzy primary submodule with the `sup` property — such as the paper's own Example 3.9 on `ℤ / 4ℤ` — the pair $(\alpha, \beta) = (0, 1)$ lies in $\operatorname{Im}(\mu_A) \times \operatorname{Im}(\nu_A)$ and produces the improper level cut $M_A^{(0, 1)} = M$, which is not primary. Correspondingly, in Proposition 3.12, assuming primarity of *every* level cut including improper ones would be vacuous; restricting to *proper* level cuts gives the sharp non-vacuous converse.
- **Counterexample**: `Papers.arxiv_2207_09772.counterexample_levelCut_zero_one_not_isPrimary` (`ErrataCounterexamples.lean`) shows that `exampleZMod4` satisfies `IsIFPrimarySubmodule ℤ` and `HasSupProperty` with `(0, 1) ∈ Set.range mem × Set.range nonMem`, while its `(0, 1)`-level cut equals `⊤` and is not `IsPrimary`.
- **Amended statements**: `levelCutSubmodule_primary_divisibility` and `levelCutSubmodule_primary_divisibility_of_isFiniteValued` prove the primary divisibility property for all cuts; `isPrimary_levelCutSubmodule`, `isPrimary_levelCutSubmodule_of_isFiniteValued`, and `isPrimary_strictLevelCutSubmodule` establish `Submodule.IsPrimary` for proper cuts (`≠ ⊤`); and `isIFPrimarySubmodule_of_isPrimary_levelCutSubmodule` proves the converse assuming primarity of all proper level cuts (witnessed non-vacuously by `exampleZMod4_proper_levelCut_isPrimary` in `Examples.lean`).

### 4. Properness Condition for the Support Submodule

- **Source location**: `arXiv:2207.09772v1`, Section 3, Proposition 3.14, lines 628–630.
- **Note**: Proposition 3.14 states that the support $A^* = \{x \in M \mid \mu_A(x) > 0,\ \nu_A(x) < 1\}$ of any intuitionistic fuzzy primary submodule $A$ of $M$ is a primary submodule of $M$. Even when $A \ne \top$ is non-constant, if $\mu_A(x) > 0$ and $\nu_A(x) < 1$ for all $x \in M$, then $A^* = M$ is improper and hence not a primary submodule.
- **Counterexample**: `Papers.arxiv_2207_09772.counterexample_support_top_not_isPrimary` (`ErrataCounterexamples.lean`) exhibits the non-constant intuitionistic fuzzy primary `ℤ`-submodule `exampleZMod4Pos` of `ZMod 4` (taking `(1, 0)` at `0`, `(1 / 2, 1 / 2)` at `2`, and `(1 / 4, 3 / 4)` at `1, 3`) whose support submodule equals `⊤` and is not `IsPrimary`.
- **Amended statements**: `ifSupportSubmodule_primary_divisibility` (unconditional divisibility) and `isPrimary_ifSupportSubmodule` (assuming `ifSupportSubmodule R A hA ≠ ⊤`) in `PrimarySubmodules.lean`.

### 5. Boundary Condition at `0` Between Intuitionistic Fuzzy Ideals and Submodules

- **Source location**: `arXiv:2207.09772v1`, Section 3, Theorem 3.18, lines 703–705.
- **Note**: Theorem 3.18 states that any $A \in \mathrm{IFI}(R)$ with the `sup` property is an intuitionistic fuzzy primary submodule of $R$ if and only if $A$ is an intuitionistic fuzzy weakly primary ideal of $R$. However, as noted in Section 2 (line 157), an element $A \in \mathrm{IFI}(R)$ belongs to $\mathrm{IFM}(R)$ if and only if $\mu_A(0) = 1$ and $\nu_A(0) = 0$. Without this normalization at $0$, an intuitionistic fuzzy weakly primary ideal with the `sup` property need not be an intuitionistic fuzzy submodule of $R$.
- **Counterexample**: `Papers.arxiv_2207_09772.counterexample_ifi_half_not_ifSubmodule` (`ErrataCounterexamples.lean`) verifies that the constant AIFS `constHalfInt` on `ℤ` with value `(1 / 2, 1 / 2)` everywhere satisfies `IsIFIdeal`, `HasSupProperty`, and `IsIFWeaklyPrimaryIdeal`, yet `¬ IsIFPrimarySubmodule ℤ constHalfInt`.
- **Amended statements**: `isIFWeaklyPrimaryIdeal_iff_radical_cond` proves the equivalence between `IsIFWeaklyPrimaryIdeal` and the radical primary condition for any `IsIFIdeal` with `HasSupProperty`, and `isIFPrimarySubmodule_iff_isIFWeaklyPrimaryIdeal` proves the full equivalence `IsIFPrimarySubmodule R A ↔ IsIFWeaklyPrimaryIdeal A` for any `IsIFSubmodule R A` (i.e., `IsIFIdeal A` with `A.mem 0 = 1` and `A.nonMem 0 = 0`) with `HasSupProperty` (`PrimarySubmodules.lean`).

## Source & Attribution

- **Title**: *On Radical of Intuitionistic Fuzzy Primary Submodule*
- **Author(s)**: Abbas Taherpour, Shaban Ghalandarzadeh, Parastoo Malakooti Rad, Parvin Safari
- **Copyright**: Copyright © 2022 Abbas Taherpour, Shaban Ghalandarzadeh, Parastoo Malakooti Rad, Parvin Safari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09772 (`arXiv:2207.09772v1`); DOI: https://doi.org/10.1155/2022/1332239; arXiv math.AC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a complete Lean 4 formalization of `arXiv:2207.09772v1` (*On Radical of Intuitionistic Fuzzy Primary Submodule*), covering every definition, proposition, theorem, remark, and concrete example in Sections 2 and 3. All declarations live inside `namespace Papers.arxiv_2207_09772` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

The formalization states all results on canonical shared carriers:

- Atanassov intuitionistic fuzzy sets `IntuitionisticFuzzy.AIFS` (including its `CompleteLattice` order `≤`, `⊔`, `⊓`, `⊤`, `⊥`),
- `Submodule R M`, `Ideal R`, `Submodule.colon`, `Ideal.radical`, `Submodule.IsPrimary`, and `Ideal.IsPrime` from Mathlib.

Five minor boundary and properness discrepancies in `arXiv:2207.09772v1` (in the remark after Proposition 2.11, Propositions 3.10, 3.11, and 3.14, and Theorem 3.18) are documented in `## Formalization Notes`, accompanied by compiling counterexamples in `ErrataCounterexamples.lean` and sharp amended theorems in `RadicalAndColon.lean` and `PrimarySubmodules.lean`.

## Module Structure

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2207_09772.lean`](Papers/arxiv_2207_09772/) | Public umbrella re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2207_09772/Defs.lean) | `IsIFIdeal`, `IsIFSubmodule`, `ifAdd`, `ifRadical`, `charAIFS`, `ifColon`, `IsIFPrimarySubmodule`, `IsIFWeaklyPrimaryIdeal`, `IsIFPrimeIdeal` |
| [`LevelCutsAndMaps.lean`](Papers/arxiv_2207_09772/LevelCutsAndMaps.lean) | `HasSupProperty`, `IsFiniteValued`, `levelCutSubmodule`, `strictLevelCutSubmodule`, `ifSupportSubmodule`, `ifImage`, `ifPreimage`, `IsConstOnKer` |
| [`RadicalAndColon.lean`](Papers/arxiv_2207_09772/RadicalAndColon.lean) | Algebraic, lattice, level-cut, and homomorphic properties of `ifRadical` and `ifColon` |
| [`PrimarySubmodules.lean`](Papers/arxiv_2207_09772/PrimarySubmodules.lean) | Characterizations of `IsIFPrimarySubmodule` via characteristic functions, level cuts, supports, weakly primary colon ideals, prime radicals, and module homomorphisms |
| [`Examples.lean`](Papers/arxiv_2207_09772/Examples.lean) | Concrete `ℤ`-module examples on `ZMod 4`, `ℤ`, and `ZMod 12`, plus the canonical surjection `ZMod 12 →ₗ[ℤ] ZMod 4` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2207_09772/ErrataCounterexamples.lean) | Compiling counterexamples on `ℤ`-modules for each item in `## Formalization Notes` |

## Source-to-Formalization Map

All numbering corresponds to the compiled `arXiv:2207.09772v1` source (`ON_RADICAL_OF_INTUITIONISTIC_FUZZY_PRIMARY_SUBMODULE.tex`):

### Section 2: Definitions and Preliminary Results

- **Definition 2.1**: Reused directly from `IntuitionisticFuzzy.AIFS.instCompleteLattice` (`≤`, `⊔`, `⊓`).
- **Definition 2.2**: `IsIFIdeal` (`Defs.lean`).
- **Definition 2.3 & remark**: `IsIFSubmodule`, `isIFSubmodule_self_iff` (`Defs.lean`).
- **Definition 2.4 & remark**: `ifRadical`, `ifRadical_self_mem_of_isIFIdeal`, `ifRadical_self_nonMem_of_isIFIdeal` (`Defs.lean`).
- **Proposition 2.5**: `isIFIdeal_ifRadical`, `isIFSubmodule_ifRadical` (`RadicalAndColon.lean`).
- **Proposition 2.6**: `ifRadical_ifRadical`, `ifRadical_mono`, `ifRadical_inf`, `ifRadical_ifAdd_ifRadical_le`, with `ifAdd` and `isIFSubmodule_ifAdd` in `Defs.lean` (`RadicalAndColon.lean`).
- **Definition 2.7**: `charAIFS`, `isIFSubmodule_charAIFS` (`Defs.lean`).
- **Proposition 2.8**: `ifRadical_charAIFS` (`RadicalAndColon.lean`).
- **Definition 2.9**: `HasSupProperty` (`LevelCutsAndMaps.lean`).
- **Definition 2.10**: `levelCutSet`, `levelCutSubmodule`, `strictLevelCutSet`, `strictLevelCutSubmodule` (`LevelCutsAndMaps.lean`).
- **Proposition 2.11 & remark**: `levelCutSet_ifRadical`, `levelCutSet_ifRadical_of_isFiniteValued`, `strictLevelCutSet_ifRadical_subset` (`RadicalAndColon.lean`); counterexample to reverse strict-cut inclusion in `counterexample_strictLevelCut_radical` (`ErrataCounterexamples.lean`).

### Section 3: Intuitionistic Fuzzy Primary Submodules

- **Definition 3.1**: `ifColon`, `ifColon_self_eq_of_isIFIdeal` (`Defs.lean`).
- **Proposition 3.2**: `isIFIdeal_ifColon`, `isIFSubmodule_ifColon` (`RadicalAndColon.lean`).
- **Remark 1**: `ifRadical_ifColon` (`RadicalAndColon.lean`).
- **Proposition 3.3**: `levelCutSet_ifColon` (`RadicalAndColon.lean`).
- **Definition 3.4**: `ifImage`, `ifPreimage` (`LevelCutsAndMaps.lean`).
- **Theorem 3.5**: `isIFSubmodule_ifImage` (`LevelCutsAndMaps.lean`), `ifColon_le_ifColon_ifImage`, `ifColon_ifImage_of_isConstOnKer` (`RadicalAndColon.lean`).
- **Theorem 3.6**: `isIFSubmodule_ifPreimage` (`LevelCutsAndMaps.lean`), `ifColon_le_ifColon_ifPreimage`, `ifColon_ifPreimage_of_surjective` (`RadicalAndColon.lean`).
- **Proposition 3.7**: `ifColon_ifColon`, `ifColon_mono`, `ifColon_inf`, `ifAdd_ifColon_le` (`RadicalAndColon.lean`).
- **Definition 3.8**: `IsIFPrimarySubmodule` (`Defs.lean`).
- **Example 3.9**: `exampleZMod4`, `isIFSubmodule_exampleZMod4`, `hasSupProperty_exampleZMod4`, `ifRadical_exampleZMod4_mem`, `ifRadical_exampleZMod4_nonMem`, `isIFPrimarySubmodule_exampleZMod4`, `exampleZMod4_proper_levelCut_isPrimary` (`Examples.lean`).
- **Proposition 3.10**: `isIFPrimarySubmodule_charAIFS_iff_eq_top_or_isPrimary`, `isIFPrimarySubmodule_charAIFS_iff` (`PrimarySubmodules.lean`); counterexample at `⊤` in `counterexample_charAIFS_top_not_isPrimary` (`ErrataCounterexamples.lean`).
- **Proposition 3.11 & remark**: `levelCutSubmodule_primary_divisibility`, `isPrimary_levelCutSubmodule`, `levelCutSubmodule_primary_divisibility_of_isFiniteValued`, `isPrimary_levelCutSubmodule_of_isFiniteValued`, `strictLevelCutSubmodule_primary_divisibility`, `isPrimary_strictLevelCutSubmodule` (`PrimarySubmodules.lean`); improper cut counterexample in `counterexample_levelCut_zero_one_not_isPrimary` (`ErrataCounterexamples.lean`).
- **Proposition 3.12**: `isIFPrimarySubmodule_of_isPrimary_levelCutSubmodule` (`PrimarySubmodules.lean`).
- **Definition 3.13**: `ifSupportSet`, `ifSupportSubmodule` (`LevelCutsAndMaps.lean`).
- **Proposition 3.14**: `ifSupportSubmodule_primary_divisibility`, `isPrimary_ifSupportSubmodule` (`PrimarySubmodules.lean`); improper support counterexample in `counterexample_support_top_not_isPrimary` (`ErrataCounterexamples.lean`).
- **Remark 2 & Example 3.15**: `exampleInt6`, `isIFSubmodule_exampleInt6`, `ifSupportSubmodule_exampleInt6`, `isPrimary_ifSupportSubmodule_exampleInt6`, `ifRadical_exampleInt6_two`, `not_isIFPrimarySubmodule_exampleInt6` (`Examples.lean`).
- **Definition 3.16**: `IsIFWeaklyPrimaryIdeal`, `IsIFPrimeIdeal` (`Defs.lean`).
- **Proposition 3.17**: `isIFWeaklyPrimaryIdeal_ifColon`, `isIFPrimeIdeal_ifRadical_of_isIFWeaklyPrimaryIdeal`, `isIFPrimeIdeal_ifRadical`, `isPrime_levelCutSubmodule_of_isIFPrimeIdeal`, `ifRadical_ne_top_of_ne_top` (`PrimarySubmodules.lean`).
- **Theorem 3.18**: `isIFWeaklyPrimaryIdeal_iff_radical_cond`, `isIFPrimarySubmodule_iff_isIFWeaklyPrimaryIdeal` (`PrimarySubmodules.lean`); non-normalized ideal counterexample in `counterexample_ifi_half_not_ifSubmodule` (`ErrataCounterexamples.lean`).
- **Example 3.19**: `exampleZMod12`, `isIFSubmodule_exampleZMod12`, `ifColon_exampleZMod12_of_four_dvd`, `ifColon_exampleZMod12_of_two_dvd_not_four_dvd`, `ifColon_exampleZMod12_of_not_two_dvd`, `ifRadical_exampleZMod12_mem`, `ifRadical_exampleZMod12_nonMem`, `isIFPrimarySubmodule_exampleZMod12`, and the canonical surjection `zmod12ToZMod4` (`Examples.lean`).
- **Proposition 3.20**: `ifRadical_le_ifRadical_ifImage`, `ifRadical_ifImage_of_isConstOnKer` (`RadicalAndColon.lean`).
- **Proposition 3.21**: `ifRadical_le_ifRadical_ifPreimage`, `ifRadical_ifPreimage_of_surjective` (`RadicalAndColon.lean`).
- **Theorem 3.22**: `isIFPrimarySubmodule_ifImage` (`PrimarySubmodules.lean`).
- **Theorem 3.23**: `isIFPrimarySubmodule_ifPreimage` (`PrimarySubmodules.lean`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2207_09772'
```
