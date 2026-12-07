# Formalization of `arXiv:2202.04443`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter M. Hines, *"From a conjecture of Collatz to Thompson's group
$\mathcal{F}$, via a conjunction of Girard"* (`arXiv:2202.04443`), proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

## Source & Attribution

- **Title**: *From a conjecture of Collatz to Thompson's group F, via a conjunction of Girard*
- **Author(s)**: Peter Hines
- **Copyright**: Copyright © 2022 Peter Hines (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.04443 (`arXiv:2202.04443v1`); arXiv math.CT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled definition, lemma, proposition, theorem, corollary, remark, and commuting diagram in
`arXiv_version.tex` is formalized in Lean 4 inside
`namespace Papers.arxiv_2202_04443`, including a self-contained proof of the Cannon–Floyd–Parry
proper-quotient theorem on `ThompsonFPresented` (used for both the congruential realization of
Thompson's group $\mathcal{F}$ and the semi-monoidal monoid dichotomy).

Two local statement discrepancies in the preprint (Lemma `assocOrbits-lem` at
`arXiv_version.tex:236` and the `< K` coefficient bound in Definition `cf-def` at
`arXiv_version.tex:304`) are accompanied by formal counterexamples, sharp repaired statements, and
full downstream proofs; see [Formalization Notes](#formalization-notes). The Original Collatz Conjecture (1932) is
formalized as a named `Prop` definition (`Papers.arxiv_2202_04443.OriginalCollatzConjecture`)
and shown equivalent to both the reduced Collatz formulation (`originalCollatzConjecture_iff_lambda`)
and the two-sided $\mathbb{Z}$-orbit formulation (`originalCollatzConjecture_iff_zpow`).

## Module Map

- **`Papers.arxiv_2202_04443.Basic`** (`Papers/arxiv_2202_04443/Basic.lean`):
  Original Collatz bijection `rho` (Def. 1), fixed points `{0, 1}` and finite orbits on
  `{0, ..., 9} \ {8}` (Lem. 2), `OriginalCollatzConjecture`, Girard's conjunction `girardStar` /
  `girardStarHom` (Def. 4), reduced Collatz bijection `lambda` and iterates (Def. `rcb-def`),
  no-coincidence lemma (`lambda_ne_rho`, `lambda_eq_rho_iff`), associator `alpha = lambda * rho⁻¹`
  (Def. `assoc-def`), naturality `alpha_nat` (Lem. `nat-lemma`), MacLane's pentagon identity
  `alpha_pentagon`, and ternary conjunction `starThree` / `starThreeHom` (Def. `star3-def`).
- **`Papers.arxiv_2202_04443.Orbits`** (`Papers/arxiv_2202_04443/Orbits.lean`):
  Orbit analysis of `alpha` and `alpha⁻¹` (Lem. `assocOrbits-lem`): unique fixed point `0`,
  disproofs of the literal forward-`alpha` local-minimum equivalence (`n = 2` and `n = 1`), sharp
  forward `alpha`-orbit characterization (`n % 4 = 3`), faithful forward `alpha⁻¹`-orbit theorem
  (`Even n`), two-sided `ℤ`-orbit characterization, and `originalCollatzConjecture_iff_zpow`; plus
  Section 2.1 (`cf-def`): disproof of the `< K` coefficient bound for all injective maps, repaired
  Conway congruentiality `IsCongruential`, closure under composition, permutation inverses, `⋆`,
  and `starThree`, and the subgroup `congruentialPermSubgroup`.
- **`Papers.arxiv_2202_04443.Coherence`** (`Papers/arxiv_2202_04443/Coherence.lean`):
  Semi-monoidal categories and monoids (`SemiMonoidalCategory`, `SemiMonoidalMonoid`), direct proof
  of the Cannon–Floyd–Parry abelian-quotient theorem (`abelian_quotient_of_ker_ne_bot`),
  semi-monoidal monoid dichotomy (`noSS_part_one`, `noSS_part_two`, `noSS_thm`), uniqueness of
  Girard's associator (`girardStar_unique_assoc`), categorical proof of `lambda ≠ rho`
  (`lambda_ne_rho_of_noSS`), natural isomorphisms `starThreeLeftNatIso` (`lambda`) and
  `starThreeRightNatIso` (`rho`) yielding `alpha = lambda * rho⁻¹`, and Figure 1's commuting
  pentagram (all 10 four-ary functors, all 20 red/olive/blue natural isomorphisms, and all 12 face
  commutativity theorems).
- **`Papers.arxiv_2202_04443.Thompson`** (`Papers/arxiv_2202_04443/Thompson.lean`):
  Infinite presentation `ThompsonFInfPresented` and isomorphism `ThompsonFInfPresented ≃*
  ThompsonFPresented` (Def. `F-def`), congruential realization `congruentialFSubgroup` and
  isomorphism `congruentialFMulEquivPresented : congruentialFSubgroup ≃* ThompsonFPresented`,
  explicit bijection `dyadicNatEquiv : ℕ+ ≃ UnitDyadicRational` intertwining `alpha` and
  `1 ⋆ alpha` with `thompsonSigmaUnit` and `thompsonTauUnit`, piecewise and `rho`-forms of
  `1 ⋆ alpha`, Brown's injective homomorphism `brownHom` and closure under `⋆`, congruentiality of
  `congruentialFSubgroup`, and the Collatz–Girard subgroup `collatzConjunctionSubgroup`.
- **`Papers.arxiv_2202_04443.OperadCollatz`** (`Papers/arxiv_2202_04443/OperadCollatz.lean`):
  Endomorphism operad `permEndoOperad` of `Equiv.Perm ℕ`, freeness of the planar sub-operad
  generated by `⋆` and `starThree` across all arities (`evalStarTree_injective`, Lem.
  `freeOperad-lem`), symmetric injectivity for arities `< 6` (`starOperadHom_injective_of_lt_six`)
  and exact arity-6 symmetric interchange identity (`girardStar_starThree_eq_starThree_girardStar`),
  the symmetric inverse monoid `SymmInvNat` ($\mathcal{I}(\mathbb{N})$) with the successor natural
  transformation `czSuccNatTrans : czLeftFunctor ⟶ czRightFunctor` (§3.2), and generalized $k$-ary
  conjunctions `muK` / `muKHom` specializing to `id`, `⋆`, and `starThree` at `k = 1, 2, 3` (§3.3).
- **`Papers.arxiv_2202_04443`** (`Papers/arxiv_2202_04443.lean`):
  Top-level import module re-exporting all five submodules.

## Formalization Notes

Source: Peter M. Hines, *"From a conjecture of Collatz to Thompson's group $\mathcal{F}$, via a
conjunction of Girard"* (`arXiv:2202.04443`, `arXiv_version.tex`).
All counterexamples, repairs, and downstream proofs below hold under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### Statement Discrepancies

### 1. Forward vs. inverse local-minimum condition in Lemma `assocOrbits-lem` (`arXiv_version.tex:236`)

- **Compiled statement**: Lemma `assocOrbits-lem` (`arXiv_version.tex:235-237`) states: *"The
  associator has a unique fixed point, $\alpha(0) = 0$. The orbit of every $n > 0 \in \mathbb{N}$
  has a single local minimum iff $n > 0$ is even; no orbit has a local maximum, and thus the orbit
  of every $n > 0$ is infinite."*
- **Discrepancy**: The proof (`arXiv_version.tex:238-244`) analyzes the forward trajectory
  $k \mapsto \alpha^{-k}(n)$ of the inverse $\alpha^{-1}$, where the local-minimum equivalence
  "iff $n > 0$ is even" holds verbatim. For the forward trajectory $k \mapsto \alpha^k(n)$ of
  $\alpha$ itself, however, the equivalence with `Even n` does not hold: for even $n = 2$,
  $\alpha^k(2) = 2^{k+1}$ is strictly increasing and has no interior local minimum, while for odd
  $n = 3$, the trajectory begins $3 > 1 < 2 < 4 < \cdots$ and has a unique interior local minimum
  at $k = 1$. Likewise, under a boundary-inclusive reading ($k \ge 0$), odd $n = 1$ yields the
  strictly increasing sequence $1 < 2 < 4 < \cdots$ with a unique local minimum at $k = 0$.
- **Formal counterexamples and sharp repairs** (`Papers/arxiv_2202_04443/Orbits.lean`):
  - `Papers.arxiv_2202_04443.assocOrbits_forward_literal_disproof` (counterexample $n = 2$,
    interior local minimum on $k \mapsto \alpha^k(n)$).
  - `Papers.arxiv_2202_04443.assocOrbits_forward_nonneg_min_disproof` (counterexample $n = 1$,
    boundary-inclusive reading on $k \mapsto \alpha^k(n)$).
  - `Papers.arxiv_2202_04443.alpha_forward_localMin_iff`: sharp forward $\alpha$-orbit
    characterization — for $n > 0$, $k \mapsto \alpha^k(n)$ has a unique interior local minimum iff
    $n \equiv 3 \pmod 4$.
  - `Papers.arxiv_2202_04443.alphaInv_forward_localMin_iff`: faithful forward $\alpha^{-1}$-orbit
    characterization matching the paper's proof — for $n > 0$, $k \mapsto \alpha^{-k}(n)$ has a
    unique interior local minimum iff $n$ is even.
  - `Papers.arxiv_2202_04443.alpha_zpow_unique_localMin`, `alpha_forward_no_localMax`,
    `alphaInv_forward_no_localMax`, `alpha_zpow_no_localMax`, and the corresponding orbit-infinitude
    theorems prove the full two-sided $\mathbb{Z}$-orbit structure (every $n > 0$ has a unique
    local minimum on $\mathbb{Z}$, at the unique $k \in \mathbb{Z}$ with
    $\alpha^k(n) \equiv 1 \pmod 4$, no local maximum, and infinite orbit).

### 2. Coefficient bound `x_j, y_j < K` in Definition `cf-def` (`arXiv_version.tex:304`)

- **Compiled statement**: Definition `cf-def` (`arXiv_version.tex:303-307`) defines a function
  $f : \mathbb{N} \to \mathbb{N}$ to be congruential when there exists an indexed set
  $\{(x_j, y_j) : x_j, y_j < K\}_{j = 0, \ldots, K - 1}$ such that $f(Km + i) = x_j m + y_j$
  (with $i = j$), and `arXiv_version.tex:310` asserts that $\rho, \lambda, \alpha$ are congruential
  and that congruentiality is preserved under composition, inverses, and Girard's conjunction.
- **Discrepancy**: Under the side condition $x_j, y_j < K$ (with $K > 0$), for every
  $n \in \{0, \dots, 2K - 1\}$ one has $n / K \le 1$ and hence
  $f(n) = x_{n \bmod K}(n / K) + y_{n \bmod K} \le 2K - 2 < 2K - 1$. By the pigeonhole principle,
  no injective function $f : \mathbb{N} \to \mathbb{N}$ (and in particular none of $\rho, \lambda,
  \alpha$) satisfies this literal bound.
- **Formal counterexamples and repair** (`Papers/arxiv_2202_04443/Orbits.lean`):
  - `Papers.arxiv_2202_04443.not_isCongruentialLiteral_of_injective`, together with
    `not_isCongruentialLiteral_rho`, `not_isCongruentialLiteral_lambda`, and
    `not_isCongruentialLiteral_alpha`.
  - Dropping the `< K` upper bound on $x_j, y_j$ recovers Conway's standard congruentiality
    definition (`Papers.arxiv_2202_04443.IsCongruential`), under which $\rho, \lambda, \alpha$
    and their inverses are congruential and the class is closed under composition
    (`IsCongruential.comp`), permutation inverses (`IsCongruential.perm_inv`), Girard's
    conjunction (`IsCongruential.girardStar`), and ternary conjunction
    (`IsCongruential.starThree`), yielding `congruentialFSubgroup_le_congruentialPermSubgroup` in
    `Papers/arxiv_2202_04443/Thompson.lean`.

### Formalization Notes

- **Proof display in Lemma `nat-lemma` (`arXiv_version.tex:254`)**: The third branch prints
  $2h((n - 3)/4) - 1$ instead of $2h((n - 3)/4) + 1$. The lemma statement itself
  (`alpha_nat`, `alpha_nat_apply` in `Basic.lean`) holds verbatim with $+ 1$.
- **Proof displays in Proposition at `arXiv_version.tex:383, 393`**: The middle expressions print
  $(f \star (g \star h))\rho^{-1}(n)$ and $((f \star g) \star h)\lambda^{-1}(n)$ where the
  right-hand piecewise formulas equal $(f \star (g \star h))\rho(n)$ and
  $((f \star g) \star h)\lambda(n)$. The proposition statement itself (`rho_starThree_nat`,
  `lambda_starThree_nat`, `starThreeLeftNatIso`, `starThreeRightNatIso` in `Coherence.lean`) holds
  verbatim.
- **Planar vs. symmetric operad scope in Lemma `freeOperad-lem` (`arXiv_version.tex:408-412`)**:
  In the non-symmetric (planar) endomorphism operad of $\mathcal{S}(\mathbb{N})$ (rooted planar
  trees built from $\star$ and $\star_3$ without permuting inputs), evaluation is injective across
  all arities (`Papers.arxiv_2202_04443.evalStarTree_injective` in `OperadCollatz.lean`). In the
  symmetric endomorphism operad (allowing slot permutations), the canonical lift is injective for
  all arities $< 6$ (`starOperadHom_injective_of_lt_six`), while at arity $6$ the exact interchange
  identity $(f_0 \star_3 f_1 \star_3 f_2) \star (f_3 \star_3 f_4 \star_3 f_5) =
  (f_0 \star f_4) \star_3 (f_3 \star f_2) \star_3 (f_1 \star f_5)$ holds
  (`girardStar_starThree_eq_starThree_girardStar`, `starOperadHom_not_injective_six`).
- **Proof display in Proposition at `arXiv_version.tex:511`**: The display prints
  $\mathrm{succ} \cdot \mathcal{C}\mathfrak{z}_R(k) = \mathcal{C}\mathfrak{z}_L(k) \cdot
  \mathrm{succ}$, reversing $\mathcal{C}\mathfrak{z}_L$ and $\mathcal{C}\mathfrak{z}_R$ relative
  to the proposition statement $\mathcal{C}\mathfrak{z}_L \Rightarrow \mathcal{C}\mathfrak{z}_R$
  (`arXiv_version.tex:505`) and the preceding identity $1 + \lambda^K(n) = \rho^K(n + 1)$
  (`arXiv_version.tex:508-509`). Under functional composition the identity is
  $\mathrm{succ} \circ \mathcal{C}\mathfrak{z}_L(k) = \mathcal{C}\mathfrak{z}_R(k) \circ
  \mathrm{succ}$, which yields the exact natural transformation `czSuccNatTrans : czLeftFunctor ⟶
  czRightFunctor` in `OperadCollatz.lean`.
