# Bijective Proof of a Conjecture on Unit Interval Posets (`arXiv:2212.13040`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wenjie Fang, *Bijective proof of a conjecture on unit interval posets* (`arXiv:2212.13040`, published in *Discrete Mathematics & Theoretical Computer Science*, vol. 26:2, Combinatorics, 2024, DOI `10.46298/dmtcs.10837`).

## Formalization Notes

Source examined: `unit-interval-order.tex` (`arXiv:2212.13040`; *Discrete Mathematics & Theoretical Computer Science*, vol. 26:2, Combinatorics, 2024, DOI `10.46298/dmtcs.10837`).

The main results of the paper (Propositions 3.4, 4.2, 4.4, and 4.5, and Theorem 4.6) hold as stated. Below we record three local typographical discrepancies in intermediate bounds and proof text encountered during formalization, together with their amended Lean formulations and counterexamples on the paper's carriers.

### 1. Parent Characterization Inequality Direction in Lemma 3.3

- **Location**: `unit-interval-order.tex`, lines 120–122 (Lemma 3.3) and line 124 (proof).
- **Source phrasing**: For $T \in \mathcal{T}_n$ and $S = \{x_w\}$ constructed in Construction 3.2, Lemma 3.3 writes that for non-root nodes $u, v$, the parent of $u$ in $T$ is $v$ if and only if $x_v$ is the largest element in $S$ "smaller than $1 + x_u$".
- **Observation**: Since $x_u < 1 + x_u$ for every real number $x_u$, the element $x_u \in S$ itself (and any node of greater depth) is strictly smaller than $1 + x_u$ while strictly exceeding $x_v$. In the unit interval order $\preceq_S$, strict precedence $v \prec_S u$ is defined by $x_v + 1 < x_u$, i.e. $x_v < x_u - 1$ (matching Construction 3.1).
- **Lean witness & repair**:
  - Disproof of literal `< 1 + x_u` on the 2-edge path tree in `PlaneTree 2`: `Papers.arxiv_2212_13040.not_parentPath_iff_largest_lt_one_add` (`LacToPoset.lean`).
  - Repaired characterization (`nodeCoord t v + 1 < nodeCoord t u`): `Papers.arxiv_2212_13040.parentPath_iff_largest_lt_sub_one` (`LacToPoset.lean`).

### 2. Exponent Sign in the Proof of Lemma 3.3

- **Location**: `unit-interval-order.tex`, lines 124–125 (proof of Lemma 3.3).
- **Source phrasing**: With $m$ the maximal arity of $T$ and $\ell$ the distance from the non-root parent $v'$ of $u$ to the root, the proof writes $1 < x_u - x_{v'} < 1 + (m+2)^{-\ell+1}$ and asserts that for distinct nodes $v \neq v'$ at distance $\ell$ from the root, $|x_v - x_{v'}|$ cannot be smaller than $(m+2)^{-\ell+1}$.
- **Observation**: In base $m + 2$, the child digit $c(u) \in \{1, \ldots, m\}$ sits at position $\ell + 1$, so
  $$x_u - x_{v'} = 1 + c(u)(m+2)^{-(\ell+1)} \le 1 + m(m+2)^{-(\ell+1)} < 1 + (m+2)^{-\ell},$$
  and distinct nodes at depth $\ell$ differ in at least one digit at depth $\le \ell$, giving the sharp lower bound $|x_v - x_{v'}| \ge (m+2)^{-\ell}$ rather than $(m+2)^{-\ell+1}$. For instance, when $m = 2$ and $\ell = 1$ on the 3-vertex tree whose root has two leaf children, $|x_w - x_v| = \frac{1}{4} < 1 = (2 + 2)^{-1 + 1}$.
- **Lean witness & repair**:
  - Counterexample to $(m+2)^{-(\ell-1)} \le |x_w - x_v|$ at $\ell = 1, m = 2$: `Papers.arxiv_2212_13040.not_inv_pow_sub_one_le_abs_nodeCoord_sub` (`LacToPoset.lean`).
  - Sharp upper and lower bounds with exponent $-\ell$: `Papers.arxiv_2212_13040.nodeCoord_sub_lt_of_parentPath` and `Papers.arxiv_2212_13040.inv_pow_le_abs_nodeCoord_sub` (`LacToPoset.lean`).

### 3. East-Step Index Shift in the Proof of Proposition 4.2

- **Location**: `unit-interval-order.tex`, line 192 (proof of Proposition 4.2).
- **Source phrasing**: With 1-indexed $S = \{x_1 < \cdots < x_n\}$, for $1 \le k \le n - 1$ the proof states that the number of north steps on the line $x = k$ in $\varphi(P)$ is the number of elements $x_i$ satisfying $x_{k-1} + 1 < x_i < x_k + 1$, "as $x_k + 1$ corresponds to the $k$-th east step in $D$".
- **Observation**: Because the walk starts at $x = 0$ and each east step increments the $x$-coordinate by $1$, the vertical line $x = k$ ($1 \le k \le n - 1$) is traversed *after* the $k$-th east step (at $x_k + 1$) and *before* the $(k+1)$-st east step (at $x_{k+1} + 1$). Consequently, the north steps on $x = k$ correspond to $x_k + 1 < x_i < x_{k+1} + 1$ (which are precisely the children of $u_k$ by Lemma 3.3, matching the rest of line 192; moreover for $k = 1$, $x_0 \notin S$).
- **Lean witness & repair**:
  - Witness directly on `t = posettolac 3 unitIntervalPosetThreeOneEdge` and its Construction 3.2 starting set `x i = nodeCoord t (bfsEquiv t i)` (as well as the explicit realization $x = (0, \tfrac{3}{4}, \tfrac{3}{2})$, $\varphi(P) = \mathrm{UUDUDD}$) at $k = 2$: `Papers.arxiv_2212_13040.not_shifted_nodeCoord_interval_count_eq_bounceChildCounts` and `Papers.arxiv_2212_13040.not_shifted_interval_count_eq_bounceChildCounts` (`PointDyck.lean`).
  - Complete proof of Proposition 4.2 via `x_k + 1 < x_i < x_{k+1} + 1` (0-indexed `x ⟨k - 1, _⟩ + 1 < x i ∧ x i < x k + 1`): `Papers.arxiv_2212_13040.realization_sort_union_eq_flatMap`, `Papers.arxiv_2212_13040.pointdyck_comp_lactoposet`, `Papers.arxiv_2212_13040.pointdyck_eq_comp_lactoposet`, and `Papers.arxiv_2212_13040.pointdyckEquiv` (`PointDyck.lean`).

## Source & Attribution

- **Title**: *Bijective proof of a conjecture on unit interval posets*
- **Author(s)**: Wenjie Fang
- **Copyright**: Copyright © 2022–2024 Wenjie Fang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13040 (`arXiv:2212.13040v3`); DOI: https://doi.org/10.46298/dmtcs.10837; Discrete Mathematics & Theoretical Computer Science, vol. 26:2, Combinatorics (February 23, 2024) dmtcs:10837
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the published source article (`arXiv:2212.13040`, *Discrete Mathematics & Theoretical Computer Science*, vol. 26:2, 2024, DOI `10.46298/dmtcs.10837`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, and theorems in `unit-interval-order.tex` — including the cited preliminary characterizations of Scott–Suppes (Theorem 2.1), Wine–Freund (Proposition 2.2), Ceballos–Fang–Mühle (Proposition 3.7), and Matherne–Morales–Selover (Proposition 4.4) — are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2212_13040`, with no external megatheorem axioms or unproved hypotheses. Minor typographical discrepancies in Lemma 3.3 and the proof of Proposition 4.2 are documented with counterexamples in `## Formalization Notes`.

## Shared Upstream Carriers

- **Dyck paths and Catalan numbers**: `DyckStep`, `DyckWord`, `DyckWord.semilength`, and `catalan` from Mathlib (`Mathlib.Combinatorics.Enumerative.DyckWord`, `Mathlib.Combinatorics.Enumerative.Catalan.Basic`).
- **Dyck area vectors**: `DyckAreaVec n` and `DyckWord.equivDyckAreaVec n` (`PaperLib.Combinatorics.TiltingTheoreticQuasi.Kupisch`).
- **Rooted ordered trees**: `OrderedTree Unit` (`PaperLib.Combinatorics.RecursiveTree.OrderedTree`), wrapped in `PlaneTree n` for unlabeled plane trees with `n` non-root vertices.
- **Poset pattern avoidance**: `IsPosetPatternFree (Fin 3 ⊕ Fin 1) α` and `IsPosetPatternFree (Fin 2 ⊕ Fin 2) α` (`PaperLib.Order.Hom.PatternAvoidance`).

## Source-to-Lean Correspondence

| Source item (`unit-interval-order.tex`) | Module | Primary Lean declaration(s) |
|:--- |:--- |:--- |
| Section 2 starting sets & unit interval orders | `UnitIntervalPoset.lean` | `StartingPoset`, `exists_disjoint_shifted_realization`, `UnitIntervalPoset`, `UnitIntervalPoset.orderIso_iff_eq`, `IsUnitIntervalOrder` |
| Theorem 2.1 (Scott–Suppes) | `ScottSuppes.lean`, `TreePosetBijection.lean` | `IsUnitIntervalOrder.isPosetPatternFree_three_add_one`, `IsUnitIntervalOrder.isPosetPatternFree_two_add_two`, `isUnitIntervalOrder_iff_patternFree` |
| Proposition 2.2 (Wine–Freund) | `TreePosetBijection.lean` | `card_unitIntervalPoset`, `card_unitIntervalPoset_eq_choose_div`, `two_mul_add_one_mul_card_unitIntervalPoset` |
| Construction 3.1 ($\Lambda_{\mathrm{poset}}$) | `PosetToLac.lean` | `treeFromParent`, `treeFromDownCount`, `posettolac`, `posettolac_parent_spec` |
| Construction 3.2 ($\Xi_{\mathrm{poset}}$, Equation (1)) | `LacToPoset.lean` | `nodeCoord`, `nodeCoord_strictMono_bfs`, `lactoposet`, `lactoposet_realization_spec` |
| Lemma 3.3 | `LacToPoset.lean` | `parentPath_iff_largest_lt_sub_one`, `nodeCoord_sub_lt_of_parentPath`, `inv_pow_le_abs_nodeCoord_sub`, `lactoposet_rel_iff_le_parent` |
| Proposition 3.4 | `TreePosetBijection.lean` | `posettolac_lactoposet`, `lactoposet_posettolac`, `posetEquivPlaneTree` |
| Construction 3.5 ($\Xi_{\mathrm{steep}}, \Lambda_{\mathrm{steep}}$) | `SteepBijection.lean` | `toSteepDyck`, `dyckToOrderedTree`, `lactosteep`, `steeptolac`, `card_planeTree`, `depth_dfsEquiv_steeptolac` |
| Construction 3.6 ($\Xi_{\mathrm{bounce}}, \Lambda_{\mathrm{bounce}}$) | `BounceZeta.lean` | `bounceChildCounts`, `lactobounce`, `bouncetolac`, `lactobounce_apply_toList` |
| Proposition 3.7 (Ceballos–Fang–Mühle) | `BounceZeta.lean` | `zetaStepList`, `zetaMap`, `zetaMap_eq_lactobounce_comp_steeptolac`, `zetaMap_eq_comp_lactobounce_steeptolac`, `zetaMap_bijective` |
| Construction 4.1 ($\varphi$) | `PointDyck.lean` | `pointdyckOfRealization`, `pointdyck`, `pointdyck_eq_ofRealization` |
| Proposition 4.2 | `PointDyck.lean` | `pointdyck_comp_lactoposet`, `pointdyck_eq_comp_lactoposet`, `pointdyckEquiv`, `pointdyck_bijective` |
| Construction 4.3 ($\psi$) | `LatDyckZeta.lean` | `LatDyckPoset`, `latdyck`, `latdyck_eq_iff_orderIso` |
| Proposition 4.4 | `LatDyckZeta.lean` | `isUnitIntervalOrder_latDyckPoset`, `latdyckEquiv`, `latdyck_bijective` |
| Proposition 4.5 | `LatDyckZeta.lean` | `latdyckPosetOrderIsoLactoposetSteep`, `latdyck_eq_lactoposet_steeptolac`, `latdyck_eq_lactoposet_comp_steeptolac` |
| Theorem 4.6 (Matherne–Morales–Selover conjecture) | `LatDyckZeta.lean` | `pointdyck_latdyck`, `pointdyck_comp_latdyck` |
