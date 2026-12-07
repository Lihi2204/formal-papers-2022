# Thin Sidon Sets and the Nonlinearity of Vectorial Boolean Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gábor Péter Nagy, *Thin Sidon sets and the nonlinearity of vectorial
Boolean functions* (`arXiv:2212.05887v2`).

## Overview & Scope

All compiled definitions, lemmas, propositions, theorems, and remarks from
`apn_sidon_dist5.tex` (`arXiv:2212.05887v2`) are formalized in
`namespace Papers.arxiv_2212_05887` across the modules under `Papers/arxiv_2212_05887/`. Every
theorem is proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Minor source clarifications and totalization/non-degeneracy guards relative to the
compiled TeX are documented collegially under `## Formalization Notes` below, with compiling
counterexample, guard, and sharpened repair theorems.

## Module Map

| Module | Source sections | Main formalized content |
| :--- | :--- | :--- |
| `Papers/arxiv_2212_05887/SidonNonlinearity.lean` | §§1, 2, 4 | Sidon and $t$-thin Sidon sets, differential uniformity, APN functions, component and vectorial nonlinearity, Lindström's cubic Sidon set, Carlet's graph completeness equivalence, Lemmas 4–6, Lemmas `lm:deltafthin` and `lm:samedelta`, Theorem `thm:nonlinearity`, Proposition `pr:APNstrong`, and an explicit APN witness over $\mathbb{F}_8$. |
| `Papers/arxiv_2212_05887/SidonCodes.lean` | §3 | Parity-check matrices $H_T$ and binary linear codes $C_T$, permutation-equivalence invariance across column orderings, Lemma `lm:sidon_dist5` (both directions and dimension formula), `[5, 1, 5]_2` witness, and Remark `rem:goppa`. |
| `Papers/arxiv_2212_05887/ConicsSidon.lean` | §5 | Standard affine conics ($H$, $P$, $E_\gamma$) over $\mathbb{F}_{2^m}$, exact point counts ($q - 1$, $q$, $q + 1$) and ellipse parametrization, cyclic linear groups $G_H$ and $G_E$, Lemma `lm:groups`, Proposition `pr:conicsidon`, Remark `rem:hyperbola` (AES inverse APN graph), and Remark `rem:ellipse` (a) (Carlet–Mesnager norm-$1$ subgroup in $\mathbb{F}_{q^2}^*$). |
| `Papers/arxiv_2212_05887/CurveLemmas.lean` | §6 | Smooth plane cubic and singular quartic curve analysis over $\mathbb{F}_{2^m}$ ($q \ge 16$): absolute irreducibility, ordinary double points and tangent cones, function-field genus $1$, and Hasse–Weil rational-point bounds proving Lemma `lm:hyperbolacomplete` and Lemma `lm:ellipsecomplete` (i)–(iv). |
| `Papers/arxiv_2212_05887/Completeness.lean` | §§6, 7 | Proposition `pr:completeness`, Theorem `thm:conics` (complete Sidon sets from hyperbolas and ellipses with or without nucleus for $m \ge 4$), small-field Remark 19(a)–(b) for $m \in \{1, 2, 3\}$, and a concrete $q = 16$ complete Sidon set witness of size $18$. |
| `Papers/arxiv_2212_05887/AffineConics.lean` | §§1, 5 | Coordinate-free intrinsic conic theory in $AG(2, F)$: total-degree-$2$ absolutely irreducible polynomials, Dickson–Pfaffian discriminant criterion, projective-infinity trichotomy (hyperbola, parabola, ellipse), unique nucleus, and tangent concurrency at the nucleus. |
| `Papers/arxiv_2212_05887/AffineConicNormalForms.lean` | §§1, 5–7 | Full $AG(2, F)$ affine normal-form reductions to $H$, $P$, and $E_\gamma$, non-equivalence across conic types under affine or additive maps, coordinate-free Lemma `lm:groups`, Remark `rem:ellipse` (b) (binary Goppa conic identified as an affine ellipse), and frame-invariant versions of Propositions `pr:conicsidon`, `pr:completeness`, and Theorem `thm:conics`. |
| `Papers/arxiv_2212_05887/ConicApplications.lean` | §§3, 5–7 | Carlet–Mesnager cyclic norm-$1$ subgroup (`rem:ellipse`(a)), standard conic polynomial classifications and $AG(2, 16)$ joint non-vacuity witnesses, non-collineation Frobenius counterexample, parabola projective-tangent clarification, unconditional `[2^m, 2^m - 2m, ≥ 5]_2` binary Goppa code dimension (`(C4)`, `rem:goppa`), and Goppa Sidon extensions for $m \in \{4, 5, 6\}$ (`rem:ellipse`(c)). |

## Key Theorem Mapping

- **Theorem 1 (`thm:nonlinearity`)**:
  `Papers.arxiv_2212_05887.vectorialNonlinearity_ge_of_differentialUniformity`,
  `Papers.arxiv_2212_05887.vectorialNonlinearity_ge_of_isAPN`.
- **Theorem 2 (`thm:conics`)**:
  `Papers.arxiv_2212_05887.isCompleteSidonSet_conicZeroSet`,
  `Papers.arxiv_2212_05887.isCompleteSidonSet_insert_conicNucleus`
  (normal-form versions in `Completeness.lean`:
  `isCompleteSidonSet_hyperbolaSet_of_even`,
  `isCompleteSidonSet_insert_zero_hyperbolaSet_of_odd`,
  `isCompleteSidonSet_ellipseSet_of_odd`,
  `isCompleteSidonSet_insert_zero_ellipseSet_of_even`).
- **Lemma 4, Lemma 5 (`lm:tSidon`), Lemma 6**:
  `card_sub_eq_le_of_isThinSidonSet`, `card_le_sqrt_add_half_of_isThinSidonSet`,
  `IsSidonSet.isThinSidonSet_two`, `isSidonSet_iff_isThinSidonSet_one_of_odd_card`,
  `isSidonSet_iff_isThinSidonSet_two_of_add_self_eq_zero`,
  `isAPN_iff_isSidonSet_functionGraph`.
- **Lemma `lm:sidon_dist5`, `(C4)`, & Remark `rem:goppa`**:
  `sidonCode_params_of_isSidonSet`, `five_le_hammingMinDist_sidonCode`,
  `finrank_sidonCode_eq_of_span_eq_top`, `isSidonSet_insert_zero_of_isParityCheckMatrix`,
  `exists_isSidonSet_of_five_le_hammingMinDist`, `goppaPoint_mem_conic_char_two`,
  `mem_sidonCode_goppaPoint_eval_iff`, `goppaSidonCode_params`,
  `exists_affineEquiv_ellipseSet_goppa`.
- **Lemmas `lm:deltafthin`, `lm:samedelta` & Proposition `pr:APNstrong`**:
  `isThinSidonSet_preimage_singleton`, `differentialUniformity_add_of_isBooleanAffine`,
  `vectorialNonlinearity_ge_of_sidon_card_le`.
- **Lemma `lm:groups` & Proposition `pr:conicsidon`**:
  `exists_cyclic_stabilizer_of_centralConic`, `isSidonSet_conicZeroSet`,
  `isSidonSet_insert_conicNucleus_iff`, `carletMesnagerSet_eq_coe_cyclicSubgroup`,
  `not_affineEquiv_across_conic_types`, `not_addEquiv_across_conic_types`,
  `not_affineCollineation_frobeniusSecondAddEquiv`.
- **Lemmas `lm:hyperbolacomplete`, `lm:ellipsecomplete` & Proposition `pr:completeness`**:
  `exists_hyperbola_completeness_sol`, `exists_ellipse_completeness_sol`,
  `conicZeroSet_not_isSidonSet_insert`.

## Formalization Notes

1. **Definition 3(ii) (`apn_sidon_dist5.tex:178`, `arXiv:2212.05887v2`) — nonzero shift restriction in $t$-thin Sidon sets:**
   The compiled text states $|T \cap (T + a)| \le t$ for "any $a \in A$" without excluding $a = 0$, whereas Lemma 4(i) (`apn_sidon_dist5.tex:187`) and the proof of Lemma 5 (`apn_sidon_dist5.tex:206`) restrict to $a \in A \setminus \{0\}$. Allowing $a = 0$ gives $|T \cap (T + 0)| = |T| \le t$, which fails for Sidon sets of cardinality $> t$ such as $\{(0, 0), (1, 0), (0, 1)\} \subseteq \mathbb{F}_2^2$ or $\{0, 1\} \subseteq \mathbb{Z}/3\mathbb{Z}$ (counterexample: `Papers.arxiv_2212_05887.exists_isSidonSet_not_unrestricted_two_thin`). Quantifying `Papers.arxiv_2212_05887.IsThinSidonSet` over `a ≠ 0` restores Lemma 4, Lemma 5 (`lm:tSidon`), Lemma `lm:deltafthin`, and Theorem `thm:nonlinearity` verbatim.

2. **Lemma `lm:groups`(i) (`apn_sidon_dist5.tex:355-360`, `arXiv:2212.05887v2`) — unique fixed point over $\mathbb{F}_2$:**
   The statement asserts without excluding $q = 2$ that the nucleus $N$ is the unique fixed point of $G$. For a hyperbola $H : XY = 1$ over $\mathbb{F}_2$, we have $|H| = 1$ and $\mathbb{F}_2^* = \{1\}$, so $G_H = \{I_2\}$ (indeed any subgroup $G \le \mathrm{AGL}_2(\mathbb{F}_2)$ preserving $H$) fixes $(1, 1) \neq N = (0, 0)$ (counterexamples: `Papers.arxiv_2212_05887.exists_counterexample_lm_groups_q2_hyperbola_fixedPoint` and `Papers.arxiv_2212_05887.not_exists_subgroup_unique_fixedPoint_stdHyperbola_zmod2`). The unique-fixed-point conclusion holds unconditionally for every ellipse (`Papers.arxiv_2212_05887.ellipseGroup_unique_fixed_point`) and for every hyperbola with $q \ge 4$ (`3 ≤ Nat.card F`; `Papers.arxiv_2212_05887.hyperbolaGroup_unique_fixed_point` and `Papers.arxiv_2212_05887.exists_cyclic_stabilizer_of_centralConic`).

3. **Lemma `lm:groups`(ii)–(iv) (`apn_sidon_dist5.tex:356-364`, `arXiv:2212.05887v2`) — level-set constant shift:**
   Under $C : Q(X, Y) = 0$ and $\mathcal{D}_s = \{(x, y) \mid Q(x, y) = s\}$, the level set $\mathcal{D}_0$ equals $C$ itself (of size $q \pm 1$) rather than $\{N\}$ or the asymptote union (counterexample: `Papers.arxiv_2212_05887.exists_conicLevelSet_zero_ne_singleton_nucleus`), matching homogeneous-form coordinates $Q_0(X, Y) = 1$ as used at `apn_sidon_dist5.tex:478`. Shifting by the nucleus value $Q(N)$ gives the stated $G$-orbit decomposition for `conicLevelSet Q (aeval ![N.1, N.2] Q + s)` (`s ≠ 0`) and `conicLevelSet Q (aeval ![N.1, N.2] Q)` in `Papers.arxiv_2212_05887.exists_cyclic_stabilizer_of_centralConic`.

4. **Remark `rem:ellipse`(c) (`apn_sidon_dist5.tex:403`, `arXiv:2212.05887v2`) — Goppa extension parity at $m = 5$:**
   The remark states that for $m \in \{4, 5, 6\}$, the binary Goppa Sidon set `(C4)` can be uniquely extended by one point as a particular case of Proposition `pr:conicsidon`. While this holds for even $m \in \{4, 6\}$ (`Papers.arxiv_2212_05887.goppaSidon_unique_extension_of_even`, `Papers.arxiv_2212_05887.exists_goppaSidon_unique_extension_fin16`, `Papers.arxiv_2212_05887.exists_goppaSidon_unique_extension_fin64`), for odd $m = 5$ ($q = 32$) we have $3 \mid q + 1 = 33$, so by Proposition `pr:conicsidon`(ii) and completeness (`Papers.arxiv_2212_05887.isCompleteSidonSet_goppaSidon_of_odd`, `Papers.arxiv_2212_05887.exists_complete_goppaSidon_fin32`) the Sidon set `(C4)` over $\mathbb{F}_{32}$ is already complete and admits no one-point Sidon extension.

5. **Section 7 Remark 19(a) (`apn_sidon_dist5.tex:543`, `arXiv:2212.05887v2`) — parity of small ellipses:**
   The remark states that for an ellipse $C$ with $m \le 3$, "$|C|$ (if $m = 2$) or $|C \cup \{N\}|$ (if $m = 1, 3$) is $3$, $6$ or $9$". The parities of $m$ are swapped relative to Proposition `pr:conicsidon`(ii) and Theorem `thm:conics`: since $|C| = 2^m + 1$, $3 \mid |C|$ holds for odd $m \in \{1, 3\}$ (so $C$ of size $3$ or $9$ is a complete Sidon set while $C \cup \{N\}$ of size $4$ or $10$ is not Sidon), and $3 \nmid |C|$ holds for even $m = 2$ (so $C$ of size $5$ is incomplete while $C \cup \{N\}$ of size $6$ is complete); see `Papers.arxiv_2212_05887.exists_completeSidonSet_ellipse_fin2`, `Papers.arxiv_2212_05887.exists_completeSidonSet_ellipse_fin4`, and `Papers.arxiv_2212_05887.exists_completeSidonSet_ellipse_fin8`.

6. **Section 5 parabola tangents at infinity (`apn_sidon_dist5.tex:351`, `arXiv:2212.05887v2`):**
   For the parabola $P : Y = X^2$, all affine tangents $Y = a^2$ have gradient $(0, 1)$ and meet the line at infinity $X_2 = 0$ at $(1 : 0 : 0)$ (the point at infinity of the $x$-axis), whereas $(0 : 1 : 0)$ is the point at infinity of $P$ itself (`Papers.arxiv_2212_05887.stdParabola_tangent_at_point_and_infinity`).

7. **Implicit non-degeneracy, totalization, and notational guards:**
   - **Remark `rem:hyperbola` (`apn_sidon_dist5.tex:394-396`):** `Papers.arxiv_2212_05887.insert_zero_hyperbolaSet_eq_functionGraph_aesInv` requires `3 ≤ Fintype.card F`, because over $\mathbb{F}_2$ ($q = 2$) Lean's totalized $\mathbb{N}$-exponent gives $0^{2 - 2} = 0^0 = 1 \neq 0 = 0^{-1}$ (witnessed by `Papers.arxiv_2212_05887.exists_counterexample_rem_hyperbola_q2`). Meanwhile `Papers.arxiv_2212_05887.isAPN_aesInv_iff_odd` holds unconditionally for all $m \ge 1$ (`Fintype.card F = 2` is handled directly since every function $\mathbb{F}_2 \to \mathbb{F}_2$ is APN).
   - **Theorem `thm:nonlinearity` & Lemma `lm:deltafthin` (`apn_sidon_dist5.tex:107, 129-134, 292-294`):** `Papers.arxiv_2212_05887.vectorialNonlinearity_ge_of_differentialUniformity` and `Papers.arxiv_2212_05887.isThinSidonSet_preimage_singleton` explicitly require `[Nontrivial V]` ($n \ge 1$), matching the paper's standing remark $\delta_f \ge 2$ (`apn_sidon_dist5.tex:107`). At $n = 0$ ($|V| = 1$), there are no nonzero shifts $a \in V \setminus \{0\}$, so `Function.differentialUniformity f = 0` and `vectorialNonlinearity f = 0`, making $2^0 - \sqrt{0} \cdot 2^0 - 1/2 = 1/2 \le 0$ fail (`Papers.arxiv_2212_05887.not_vectorialNonlinearity_ge_of_differentialUniformity_fin0`), whereas `Papers.arxiv_2212_05887.vectorialNonlinearity_ge_of_isAPN` needs no extra `[Nontrivial V]` binder because `Function.IsAPN f` already enforces `Nontrivial`.
   - **Lemma `lm:sidon_dist5` (`apn_sidon_dist5.tex:236-243`):** `Papers.arxiv_2212_05887.sidonCode_params_of_isSidonSet` explicitly records the standing spanning reduction `Submodule.span (ZMod 2) S = ⊤` (`apn_sidon_dist5.tex:236`, needed for exact equality `finrank = |S| - 1 - n`; without it, `finrank_sidonCode` gives `|S| - 1 - finrank (span T)`) and code nontriviality `sidonCode b e ≠ ⊥` (needed because Mathlib/TauCeti totalizes `hammingMinDist ⊥ = 0` when $|S| = n + 1$, witnessed by `Papers.arxiv_2212_05887.exists_spanning_sidonSet_code_eq_bot`; unconditionally, `five_le_hammingNorm_of_mem_sidonCode` proves every nonzero codeword has weight $\ge 5$).
   - **Minor notational slips in the compiled text:** Definition (iii) (`apn_sidon_dist5.tex:100`) writes $\alpha \in \mathrm{Aff}(V, V')$ where component Boolean functions take $\alpha \in \mathrm{Aff}(V, \mathbb{F}_2)$ (`componentNonlinearity`); Section 3 (`apn_sidon_dist5.tex:228`) writes $(n \times (s - 1))$ where $T$ has $|T|$ columns (`sidonParityCheckMatrix`); and Section 3 (`apn_sidon_dist5.tex:277`) writes "dimension $\le 2^m - 2m$" in `(C4)` before stating exact equality $= 2^m - 2m$ via van der Vlugt (`goppaSidonCode_params`).

## Source & Attribution

- **Title**: *Thin Sidon sets and the nonlinearity of vectorial Boolean functions*
- **Author(s)**: Gábor Péter Nagy
- **Copyright**: Copyright © 2022 Gábor Péter Nagy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05887 (`arXiv:2212.05887v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
