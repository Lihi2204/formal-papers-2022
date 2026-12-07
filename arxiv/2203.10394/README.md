# Abstract Entropy and Expansiveness (`arXiv:2203.10394`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of Mauricio Achigar, *Abstract entropy and expansiveness* (`arXiv:2203.10394`). Every discrepancy recorded below is accompanied by a compiling Lean 4 counterexample on genuine carriers satisfying all stated assumptions of the paper, together with the amended theorem proved under standard Lean axioms.

### 1. Zeroing $h$ at the unit on non-antisymmetric preorders (Section 2.1, Remark 1.10)

- **Source statement**: For a unital entropy space $(\mathscr{C}, h)$ with unit $\mathbf{1}$, "redefining $h(\mathbf{1}) = 0$ we also get an entropy space."
- **Note**: On a general preorder (where $\prec$ is not assumed antisymmetric), there may exist $\alpha \neq \mathbf{1}$ with $\alpha \sim \mathbf{1}$ (i.e., $\mathbf{1} \prec \alpha \prec \mathbf{1}$). Changing $h$ solely at the single point $\mathbf{1}$ to $0$ while leaving $h(\alpha) > 0$ violates antitonicity `[h1]` for $\mathbf{1} \prec \alpha$.
- **Lean counterexample**: `Papers.arxiv_2203_10394.not_isEntropyFn_update_coverOne_of_preorder` (`CoverSpaces.lean`), on `Bool` with the indiscrete preorder, unit `true`, and constant $h \equiv 1$.
- **Formalized statement**: Zeroing $h$ on the entire equivalence class $\{\alpha \in \mathscr{C} \mid \mathbf{1} \prec \alpha\}$ (`zeroAtOne`) yields a unital entropy function (`IsEntropyFn.zeroAtOne`) and coincides with single-point updating at $\mathbf{1}$ whenever $\prec$ is a partial order (`zeroAtOne_eq_update`).

### 2. Exponent $m = 0$ in the logarithmic laws (Section 2.4, Proposition 4.2 and Proposition 4.4; Section 4.2, Proposition 2.4(2); Section 4.4, Theorem 4.6(1))

- **Source statement**: Under the paper's arithmetic convention $0 \cdot \infty = \infty$ (Section 1.2), Proposition 4.2 asserts $h(\lambda^m) = m h(\lambda)$ for all $m \in \mathbb{N}$ and every lower map $\lambda$, and Proposition 4.4 asserts $h(\lambda^m) = |m| h(\lambda)$ for all $m \in \mathbb{Z}$ and every isomorphism $\lambda$ on a commutative entropy space (with topological/mean-dimension/forward-entropy instances at Section 4.2, Proposition 2.4(2) and Section 4.4, Theorem 4.6(1)).
- **Note**: At $m = 0$, $\lambda^0 = \mathrm{id}_{\mathscr{C}}$, and $h(\mathrm{id}_{\mathscr{C}}) \in \{0, \infty\}$ need not match $0 \cdot h(\lambda)$ in two distinct ways:
  1. On a finite meet entropy space, $h(\mathrm{id}_{\mathscr{C}}) = 0$, while a lower map or isomorphism $\lambda$ may have $h(\lambda) = \infty$; under the paper's convention $0 \cdot \infty = \infty$, $h(\lambda^0) = 0 \neq \infty = 0 \cdot h(\lambda)$.
  2. On a non-meet finite commutative entropy space, one can have $h(\mathrm{id}_{\mathscr{C}}) = \infty$ while $h(\lambda) = 0$, giving $h(\lambda^0) = \infty \neq 0 = 0 \cdot 0$ under both $0 \cdot \infty = \infty$ and $0 \cdot \infty = 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2203_10394.exists_isMeetCoverSpace_isEntropyIso_zero_extMul_ne` (`AbstractEntropy.lean`), on finite subsets of $\mathbb{N} \times \mathbb{Z}$ with unit horizontal shift ($h(\mathrm{id}) = 0$, $h(e) = \infty$);
  - `Papers.arxiv_2203_10394.exists_compact_homeomorph_iterate_zero_extMul_ne` (`ForwardEntropy.lean`), on the compact Hausdorff two-sided shift $\sigma_{\mathbb{Z}}$ on $[0, 1]^{\mathbb{Z}}$ ($h_{\mathrm{top}}(\mathrm{id}) = 0$, $h_{\mathrm{top}}(\sigma_{\mathbb{Z}}) = \infty$);
  - `Papers.arxiv_2203_10394.exists_isCommCoverSpace_isLowerMorphism_id_top_entropy_zero` (`AbstractEntropy.lean`), on $(\mathbb{N}, \ge, +, \mathrm{id})$ with $\lambda \equiv 0$ ($h(\mathrm{id}) = \infty$, $h(\lambda) = 0$).
- **Amended statements**: For $m \ge 1$ (and $m \in \mathbb{Z} \setminus \{0\}$ for isomorphisms), the logarithmic law holds unconditionally (`abstractEntropy_iterate_of_pos`, `abstractEntropy_zpow_of_ne_zero`, `topEntropy_iterate_of_pos`, `fwdTopEntropy_iterate_of_pos`). At $m = 0$, $h(\lambda^0) = 0 \cdot h(\lambda)$ holds under `extMul` (`0 · ∞ = ∞`) when $h$ is non-finite (`abstractEntropy_iterate_zero_of_not_isFinite`) or when $\mathscr{C}$ is a meet cover space with $h(\lambda) < \infty$ (`abstractEntropy_iterate_of_isLowerMap_of_finite_entropy`, `abstractEntropy_zpow_eq_extMul_of_lt_top`), and holds for all $m \in \mathbb{N}$ (or $\mathbb{Z}$) under standard `ℝ≥0∞` multiplication (`0 * ∞ = 0`) on every finite meet entropy space (`abstractEntropy_iterate_of_isMeet_of_isFinite`, `abstractEntropy_zpow_of_isMeet_of_isFinite`, `topEntropy_iterate_of_compact`, `meanDim_homeomorph_zpow`, `fwdTopEntropy_iterate_of_compact`).

### 3. Well-definedness of the meet on equality-quotient direct limits (Section 2.6, Construction 6.3)

- **Source statement**: Given a coherent family of homomorphisms $\varphi_{ij} : \mathscr{C}_i \to \mathscr{C}_j$, the direct limit is formed as the quotient of $\bigsqcup_i \mathscr{C}_i$ by $\alpha_i \approx \beta_j \iff \exists k \ge i, j,\; \varphi_{ik}\alpha_i = \varphi_{jk}\beta_j$, with meet $[\alpha_i] \wedge [\beta_j] = [\varphi_{ik}\alpha_i \wedge \varphi_{jk}\beta_j]$ for any $k \ge i, j$.
- **Note**: Because a homomorphism satisfies `[m1]` only up to cover equivalence ($\varphi_{ij}(\alpha \wedge \beta) \sim \varphi_{ij}\alpha \wedge \varphi_{ij}\beta$), two choices $k_1, k_2 \ge i, j$ can produce inequivalent classes under the literal equality relation $\approx$ when $\prec$ is not antisymmetric.
- **Lean counterexample**: `Papers.arxiv_2203_10394.exists_directLimit_eqQuot_meet_illDefined` (`Constructions.lean`), on $I = \{0 \le 1\}$ with indiscrete `Bool` cover spaces and $\varphi_{01} \equiv \mathrm{true}$.
- **Amended statements**: We formalize both the cover-equivalence quotient `DirectLimit` (well-defined for arbitrary coherent homomorphism families, yielding Proposition 6.4 in full generality as `abstractEntropy_directLimit_map` and `tendsto_abstractEntropy_directLimit`) and the literal equality quotient `StrictDirectLimit` under strict meet preservation `IsStrictMeetFamily` (automatic on partial orders and in all concrete applications, proving `abstractEntropy_strictDirectLimit_map`).

### 4. Closure of infinite coproducts under pointwise meet (Section 2.6, Construction 6.5)

- **Source statement**: For a family $(\mathscr{C}_i)_{i \in I}$ of unital entropy spaces, $\bigoplus_{i \in I} \mathscr{C}_i = \{(\alpha_i) \in \prod_{i \in I} \mathscr{C}_i \mid \alpha_i \neq \mathbf{1} \text{ for finitely many } i\}$ is equipped with the pointwise meet $(\alpha_i) \wedge (\beta_i) = (\alpha_i \wedge \beta_i)$.
- **Note**: Remark 1.5 (Section 2.1) defines a unit by $\alpha \wedge \mathbf{1} \sim \mathbf{1} \wedge \alpha \sim \alpha$ rather than strict equality. If $\mathbf{1} \wedge \mathbf{1} \neq \mathbf{1}$ on infinitely many indices $i \in I$, then $(\mathbf{1})_i \wedge (\mathbf{1})_i$ differs from $\mathbf{1}$ at infinitely many coordinates and fails to lie in $\bigoplus_{i \in I} \mathscr{C}_i$.
- **Lean counterexample**: `Papers.arxiv_2203_10394.exists_coprodCover_not_closed_under_meet_without_idem` (`Constructions.lean`), on $I = \mathbb{N}$ with indiscrete `Bool` spaces, unit `true`, and constant meet `false`.
- **Formalized statement**: Adding `HasIdemCoverOne (C i)` ($\mathbf{1} \wedge \mathbf{1} = \mathbf{1}$, automatic on every partial order via `HasIdemCoverOne.of_partialOrder`) ensures closure under pointwise meet and yields `CoprodCover` and Corollary 6.6 (`abstractEntropy_coprodCover_map_le`, `abstractEntropy_coprodCover_map_eq`).

### 5. Nonzero exponent in two-sided power expansiveness (Section 3.1, Proposition 1.2, item 4)

- **Source statement**: Item 4 states the power invariance of positive expansiveness for $n \in \mathbb{N}$, $n > 0$, and then notes for expansive isomorphisms of commutative cover spaces that "(in 4. we can take $n \in \mathbb{Z}$)".
- **Note**: At $n = 0$, $\lambda^0 = \mathrm{id}_{\mathscr{C}}$ need not be expansive when $\lambda$ is expansive.
- **Lean counterexample**: `Papers.arxiv_2203_10394.exists_isExpansive_not_isExpansive_zpow_zero` (`AbstractExpansiveness.lean`), on finite subsets of $\mathbb{Z}$ with unit shift (expansive with generator $\{0\}$, while $\mathrm{id}$ is not expansive).
- **Formalized statement**: `isExpansive_zpow_iff` (`AbstractExpansiveness.lean`) establishes the equivalence for all $n \in \mathbb{Z}$ with $n \neq 0$.

### 6. Finiteness hypothesis for zero entropy of positively expansive cofinal lower morphisms (Section 3.1, Corollary 1.8)

- **Source statement**: "If $\mathscr{C}$ is a meet entropy space and $\lambda : \mathscr{C} \to \mathscr{C}$ is a positively expansive cofinal lower morphism, then $h(\lambda) = 0$."
- **Note**: The proof evaluates $\limsup_n \frac{1}{n} h(\beta) = 0$, which requires $h(\beta) < \infty$. On any non-finite entropy space, $h(\lambda) = \infty$ by Remark 3.3 (Section 2.3).
- **Lean counterexamples**:
  - `Papers.arxiv_2203_10394.exists_isPosExpansive_cofinal_lowerMorphism_entropy_top` (`AbstractExpansiveness.lean`), on a two-element unital meet entropy space with $h(\mathrm{false}) = \infty$ and $\lambda = \mathrm{id}$;
  - `Papers.arxiv_2203_10394.topEntropy_id_nat_discrete_eq_top` (`TopologicalEntropy.lean`), on the discrete space $\mathbb{N}$ with $T = \mathrm{id}$ ($\lambda_{\mathrm{id}}$ is a positively expansive cofinal lower morphism, yet $h_{\mathrm{top}}(\mathrm{id}) = \infty$).
- **Formalized statement**: Adding `IsFiniteEntropy h` yields `abstractEntropy_eq_zero_of_isPosExpansive_cofinal_of_isFiniteEntropy` (`AbstractExpansiveness.lean`).

### 7. Space entropy $h(\mathscr{C})$ versus $h(\mathrm{id}_{\mathscr{C}})$ (Section 3.2)

- **Source statement**: "For a meet entropy space $\mathscr{C}$ we denote $h(\mathscr{C}) = \sup_{\alpha \in \mathscr{C}} h(\alpha) = h(\mathrm{id}_{\mathscr{C}})$."
- **Note**: On any finite meet entropy space, $\alpha_0^{n-1}[\mathrm{id}] \sim \alpha$, so $h(\mathrm{id}_{\mathscr{C}}, \alpha) = \lim_n \frac{1}{n} h(\alpha) = 0$ and $h(\mathrm{id}_{\mathscr{C}}) = 0$, whereas $\sup_{\alpha \in \mathscr{C}} h(\alpha)$ can be strictly positive (and is the quantity actually used in the proof of Proposition 2.3).
- **Lean counterexample**: `Papers.arxiv_2203_10394.exists_isMeetCoverSpace_spaceEntropy_ne_abstractEntropy_id` (`AbstractShifts.lean`), with `spaceEntropy h = 1 ≠ 0 = abstractEntropy h id`.
- **Formalized statement**: Defining `spaceEntropy h := ⨆ α, h α`, all conclusions of Proposition 2.3 (Section 3.2) hold as `abstractEntropy_natTwistedShift_le`, `abstractEntropy_natTwistedShift_eq_of_isEntropyHom`, `abstractEntropy_intTwistedShift_eq`, `abstractEntropy_natForwardShift_eq`, and `abstractEntropy_intForwardShift_eq` (`AbstractShifts.lean`).

### 8. Hausdorff separation in the topological entropy of inverse limits (Section 4.1, Proposition 1.9)

- **Source statement**: For a directed inverse system of compact spaces $(X_i)_{i \in I}$ with surjective continuous bonding maps $S_{ij}$ and compatible continuous maps $T_i$, $h_{\mathrm{top}}(T) = \sup_i h_{\mathrm{top}}(T_i) = \lim_i h_{\mathrm{top}}(T_i)$.
- **Note**: Without the Hausdorff ($T_2$) hypothesis (standing in Goodwyn's theorem `[Goo71, Theorem 1]`), a directed inverse system of nonempty compact spaces with continuous surjective functorial bonding maps can have empty inverse limit (Waterhouse 1972). Crossing Waterhouse's system with a compact Hausdorff full shift yields an empty inverse limit with $h_{\mathrm{top}}(T) = 0$ while every stage has $h_{\mathrm{top}}(T_i) \ge \log 2 > 0$. (Nonemptiness of $I$ is also required for $\sup_i$ and $\lim_i$.)
- **Lean counterexample**: `Papers.arxiv_2203_10394.exists_compact_non_t2_invLim_topEntropy_ne` (`TopologicalEntropy.lean`, built on `Topology.DirectedInverseLimit.exists_not_surjective_proj_non_t2` in `PaperLib/Topology/Category/InverseLimitCover.lean`).
- **Formalized statement**: Assuming `[Nonempty I]` and `[∀ i, T2Space (P i)]` (alongside `[∀ i, CompactSpace (P i)]`), `topEntropy_invLim_eq` and `tendsto_topEntropy_invLim` (`TopologicalEntropy.lean`) recover the full theorem via Goodwyn's Lemma 3 (`InverseLimitCover.exists_openCover_preimage_refinement_of_surjective`).

### 9. Separation hypotheses for subadditivity of cover dimension in mean dimension (Section 4.2, Proposition 2.3)

- **Source statement**: For an arbitrary topological space $X$, $(\mathscr{C}_X, \prec, \wedge, D)$ is a meet entropy space (citing `[LiW00, Corollary 2.5]` for $D(\alpha \wedge \beta) \le D(\alpha) + D(\beta)$).
- **Note**: Subadditivity $D(\alpha \wedge \beta) \le D(\alpha) + D(\beta)$ relies on partitions of unity (available on compact Hausdorff spaces, the standing setting of `[LiW00]`) and fails on general compact non-$T_1$ spaces.
- **Lean counterexample**: `Papers.arxiv_2203_10394.not_isEntropyFn_mdimCoverH_finThreeWedge_prod` (`MeanDimensionAndExpansiveness.lean`, using `Dynamics.finThreeWedge_prod_coverJoin_sharpness` in `PaperLib/Dynamics/Amenable/CoverJoin.lean`), exhibiting open covers $\alpha, \beta$ of the 9-point compact non-$T_1$ space `FinThreeWedge × FinThreeWedge` with $D(\alpha) \le 1$, $D(\beta) \le 1$, and $D(\alpha \wedge \beta) = 3 > 1 + 1$.
- **Formalized statement**: Under `[CompactSpace X] [T2Space X]`, `isUnitalEntropyFn_mdimCoverH`, `isLowerMorphism_topPullback_mdim`, and `abstractEntropy_topPullback_mdim_eq` (`MeanDimensionAndExpansiveness.lean`) establish Proposition 2.3 (while finiteness `isFiniteEntropy_mdimCoverH_of_compact` holds for every compact space without $T_2$).

### 10. Finiteness of strong generators in Keynes–Robertson Lemma 2.5 (Section 4.3.1)

- **Source statement**: "If $X$ is compact, every strong generator is a generator, as shown in `[KeR69, Lemma 2.5]`."
- **Note**: In `[KeR69]`, open covers are finite by definition, whereas $\mathscr{C}_X$ here consists of all open covers. An infinite open cover $\alpha \in \mathscr{C}_X$ can satisfy the strong-generator singleton-intersection condition without admitting any finite $n$ such that $\bigwedge_{|k| \le n} T^k \alpha$ refines a given open cover $\beta$.
- **Lean counterexample**: `Papers.arxiv_2203_10394.exists_isStrongGenerator_not_isTopGenerator` (`MeanDimensionAndExpansiveness.lean`), constructing an explicit infinite clopen strong generator for the two-sided shift on `ℤ → Bool` that is not a topological generator.
- **Amended statements**: Adding finiteness `α.sets.Finite` (and `[Nonempty X]`) yields `IsStrongGenerator.isTopGenerator` and `IsPosStrongGenerator.isTopPosGenerator`, while the existence of an arbitrary (possibly infinite) strong generator still implies refinement expansiveness by passing to a finite subcover (`isRefinementExpansive_of_exists_isStrongGenerator`, `isPosRefinementExpansive_of_exists_isPosStrongGenerator`).

### 11. Forward invariance $T(X_i) \subseteq X_i$ in the union theorem for forward topological entropy (Section 4.4, Theorem 4.6(4))

- **Source statement**: Theorem 4.6 assumes $X = X_1 \cup X_2$ with $X_1, X_2$ extension closed and $T^{-1}(X_i) \subseteq X_i$ for $i = 1, 2$, and asserts $h^*_{\mathrm{top}}(T) = \max\{h^*_{\mathrm{top}}(T|_{X_1}), h^*_{\mathrm{top}}(T|_{X_2})\}$.
- **Note**: The condition $T^{-1}(X_i) \subseteq X_i$ alone does not imply $T(X_i) \subseteq X_i$, so $T|_{X_i}$ need not map $X_i$ into $X_i$ (nor satisfy $T(U \cap X_i) = T(U) \cap X_i$).
- **Lean counterexample**: `Papers.arxiv_2203_10394.exists_open_surjective_preimage_subset_not_mapsTo` (`ForwardEntropy.lean`), on discrete $\mathbb{Z}$ with $T(n) = n + 1$, $X_1 = \{n \in \mathbb{Z} \mid n \le 0\}$, and $X_2 = \mathbb{Z}$.
- **Formalized statement**: Assuming complete invariance $T^{-1}(X_i) = X_i$ (equivalently $T(X_i) \subseteq X_i$ and $T^{-1}(X_i) \subseteq X_i$) ensures each $T|_{X_i} : X_i \to X_i$ is open and surjective with $\mu_i \lambda_T = \lambda_{T_i} \mu_i$ and proves `fwdTopEntropy_union_eq` (`ForwardEntropy.lean`).

### Minor Typographical Notes

- In Construction 6.7 (Section 2.6), $h_f(\alpha_1, \alpha_2) = f(h_1(\alpha_1), h_1(\alpha_2))$ is a typographical slip for $f(h_1(\alpha_1), h_2(\alpha_2))$; formalized as `fProdEntropy f h₁ h₂ p = f (h₁ p.fst) (h₂ p.snd)`.
- In Example 4.7 (Section 4.4), $\sigma_{\mathbb{N}}^k \alpha$ may also contain $\emptyset$ if $\emptyset \in \alpha$, so $\sigma_{\mathbb{N}}^k \alpha \sim \{X^{\mathbb{N}}\}$ (cover-equivalence rather than set equality) suffices and is used in `fwdTopEntropy_oneSidedShift_eq_zero`.

## Source & Attribution

- **Title**: *Abstract entropy and expansiveness*
- **Author(s)**: Mauricio Achigar
- **Copyright**: Copyright © 2022–2023 Mauricio Achigar (preprint; journal version 2026; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10394 (`arXiv:2203.10394v2`); DOI: https://doi.org/10.1016/j.bulsci.2026.103933; Bulletin des Sciences Mathématiques
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Mauricio Achigar's *Abstract entropy and expansiveness* (`arXiv:2203.10394`, compiled source `main.tex`). All declarations in `Papers/arxiv_2203_10394/` live inside `namespace Papers.arxiv_2203_10394` and are proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

The formalization covers all definitions, constructions, lemmas, propositions, theorems, corollaries, and concrete examples in Sections 1.2, 2, 3, and 4 of the paper, stated on canonical shared topological, dynamical, and algebraic carriers (`Mathlib`, `TauCeti`, and `PaperLib`, including `Dynamics.IsOpenCover`, `Dynamics.subcoverMincard`, `Dynamics.akmEntropy`, `Dynamics.setCoverDim`, `Topology.DirectedInverseLimit`, `coveringDim`, `Dynamics.IsPositivelyExpansive`, `Dynamics.IsTwoSidedExpansive`, `Dynamics.oneSidedShift`, `Dynamics.twoSidedShift`, `Circle`, and `AddSubgroup`). Where literal preprint statements omit separation, finiteness, idempotence, or invariance hypotheses needed for mathematical soundness, we provide compiling counterexamples on genuine carriers alongside the sharp amended statements; see `## Formalization Notes`.

## Section-to-Module Map

| Paper section | Module | Main contents |
|:--- |:--- |:--- |
| §1.2 Notation & conventions | [`ExtRealArithmetic.lean`](Papers/arxiv_2203_10394/ExtRealArithmetic.lean) | Extended nonnegative arithmetic (`0 · ∞ = ∞`, `extLog`, `extLogSumExp`) and Fekete subadditive convergence |
| §2.1–2.2 Cover/entropy spaces & morphisms | [`CoverSpaces.lean`](Papers/arxiv_2203_10394/CoverSpaces.lean) | Cover spaces, meet/unital spaces, unit adjunction, partial-order quotients, lattice covers, entropy functions, morphisms, cofinality, and connections |
| §2.3–2.5 Abstract entropy, log law & comparison | [`AbstractEntropy.lean`](Papers/arxiv_2203_10394/AbstractEntropy.lean) | Dynamical covers, relative/abstract entropy, cofinal limits, Fekete limit, subadditivity of $h^\lambda$, logarithmic laws, and comparison theorems |
| §2.6 Products, direct limits & coproducts | [`Constructions.lean`](Papers/arxiv_2203_10394/Constructions.lean) | Finite products, direct limits (equivalence-quotient and strict-meet forms), coproducts, and $f$-products (including log-sum-exp max law) |
| §3.1 Generators & expansiveness | [`AbstractExpansiveness.lean`](Papers/arxiv_2203_10394/AbstractExpansiveness.lean) | Positive/two-sided generators, expansiveness invariance properties, generator systems, entropy of expansive maps, and positively expansive cofinal morphisms |
| §3.2 Shifts | [`AbstractShifts.lean`](Papers/arxiv_2203_10394/AbstractShifts.lean) | Binary coproduct expansiveness, forward and twisted shifts on $\mathbb{N}$ and $\mathbb{Z}$, generator systems, and shift entropy formulas |
| §4.1 Topological entropy | [`TopologicalEntropy.lean`](Papers/arxiv_2203_10394/TopologicalEntropy.lean) | Open-cover topological entropy, bridge to canonical `akmEntropy`/`coverEntropy`, products (binary and arbitrary), quotients, extension-closed unions, and directed inverse limits |
| §4.2–4.3 Mean dimension & topological expansiveness | [`MeanDimensionAndExpansiveness.lean`](Papers/arxiv_2203_10394/MeanDimensionAndExpansiveness.lean) | Topological mean dimension, two-sided logarithmic law, strong vs. refinement generators and metric expansiveness, finiteness of compact $T_1$ spaces with positively refinement expansive embeddings (and Coven–Keane corollary), generator systems, and mean dimension of shifts |
| §4.4 Forward topological entropy | [`ForwardEntropy.lean`](Papers/arxiv_2203_10394/ForwardEntropy.lean) | Forward topological entropy for open surjective maps, logarithmic law, products, semiconjugacies, finite unions, and worked examples on shifts, circle winding maps $z^n$, and distinguishing disjoint unions |
| §4.5 Algebraic entropies & expansiveness | [`AlgebraicEntropy.lean`](Papers/arxiv_2203_10394/AlgebraicEntropy.lean) | Weiss, Peters, adjoint, and backward Weiss algebraic entropies on abelian group endomorphisms, algebraic expansivity, torsion characterization, and right Bernoulli shifts |
| Umbrella export | [`../arxiv_2203_10394.lean`](Papers/arxiv_2203_10394/) | Re-exports all ten modules |
