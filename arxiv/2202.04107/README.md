# The Lamplighter Group (`arXiv:2202.04107v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Lamplighter Group* by Jānis Buls (`arXiv:2202.04107v1`).

## Formalization Notes

All mathematical results in Jānis Buls, *The Lamplighter Group* (`arXiv:2202.04107v1`,
`Lakturi_21.tex`) hold and are formalized in Lean 4 with standard
axioms, subject to two localized statement clarifications documented below along with machine-checked
counterexamples to the literal unadjusted phrasings.

### 1. Composition Order in Proposition 3.10 (`Lakturi_21.tex`, lines 250–256, `arXiv:2202.04107v1`)

- **Source text**: For sequential functions $f : A^* \to B^*$ and $g : B^* \to C^*$, Proposition
  3.10 states
  $$\forall u \in A^* \quad (g \circ f)_u = g_{f(u)} \circ f_u,$$
  followed on line 255 by `"Here (g \circ f)(x) = f(g(x))."`
- **Note**: For distinct alphabets $A, B, C$, the expression $f(g(x))$ does not match the
  domain/codomain typing $f : A^* \to B^*$ and $g : B^* \to C^*$ (unlike Section 4, Proposition 4.2,
  line 300, where $\xi \circ \zeta : A^\omega \to C^\omega$ denotes standard left-to-right
  functional application $x \mapsto \xi(\zeta(x))$). Even when $A = B = C$ is a finite nonempty
  alphabet such as $\mathrm{Fin}\,2$, defining $(g \bullet f)(x) := f(g(x))$ yields
  $(g \bullet f)_u = f_{g(u)} \circ g_u$ rather than $g_{f(u)} \circ f_u$ (or $f_u \circ g_{f(u)}$).
- **Lean counterexample**: `TreeAut.exists_counterexample_sequentialRemainder_rev_comp` in
  `Papers/arxiv_2202_04107/SequentialMachine.lean` exhibits sequential functions
  $f, g : \mathrm{List}\,(\mathrm{Fin}\,2) \to \mathrm{List}\,(\mathrm{Fin}\,2)$ and a prefix
  $u \in \mathrm{List}\,(\mathrm{Fin}\,2)$ for which the remainder of $x \mapsto f(g(x))$ at $u$
  differs from both $g_{f(u)} \circ f_u$ and $f_u \circ g_{f(u)}$.
- **Formalized statement**: Under standard function composition $(g \circ f)(x) = g(f(x))$, the
  identity $(g \circ f)_u = g_{f(u)} \circ f_u$ holds for arbitrary alphabets $A, B, C$, proved in
  `TreeAut.IsSequential.sequentialRemainder_comp`.

### 2. Strict Ordering of Exponent Tuples in Corollary 8.8 (labeled `cor8.6` in `Lakturi_21.tex`, lines 1020–1025, `arXiv:2202.04107v1`)

- **Source text**: Over $R = \mathrm{GF}(2)$ with $f = (1 - X)^{-1} \in \mathrm{GF}(2)[[X]]$,
  Corollary 8.8 (labeled `cor8.6` in the source) states:
  $$\text{If } (m_1, m_2, \ldots, m_j) \ne (n_1, n_2, \ldots, n_i) \text{ then }
    \alpha[f^{m_1}]\alpha[f^{m_2}]\cdots\alpha[f^{m_j}] \ne
    \alpha[f^{n_1}]\alpha[f^{n_2}]\cdots\alpha[f^{n_i}].$$
- **Note**: Addition in $\mathrm{GF}(2)[[X]]$ is commutative and has characteristic $2$, so
  the translations $\alpha[f^m]$ commute pairwise (as noted in Proposition 8.9, line 1038) and satisfy
  $\alpha[f^m]^2 = 1$. Consequently, distinct unsorted tuples or tuples containing repeated entries
  can define the same operator; Corollary 8.8 omits the strict-increase condition
  $m_1 < m_2 < \cdots < m_j$ and $n_1 < n_2 < \cdots < n_i$ that is stated explicitly when Corollary
  8.8 is invoked in Proposition 8.9 (labeled `prop8.9` in the source, lines 1041–1043).
- **Lean counterexamples**: In `Papers/arxiv_2202_04107/PowerSeriesBijection.lean`,
  `PowerSeries.alphaGeomProd_counterexample_swap` verifies $[0, 1] \ne [1, 0]$ with
  $\alpha[f^0]\alpha[f^1] = \alpha[f^1]\alpha[f^0]$, and
  `PowerSeries.alphaGeomProd_counterexample_dup` verifies $[0, 0, 1] \ne [1]$ with
  $\alpha[f^0]\alpha[f^0]\alpha[f^1] = \alpha[f^1]$.
- **Formalized statement**: Restricting to strictly increasing integer lists (`List.Pairwise (· < ·)`),
  distinct exponent tuples yield distinct operators in $(\mathrm{Perm}\,(\mathrm{GF}(2)[[X]]))^{\mathrm{op}}$,
  proved in `PowerSeries.alphaGeomProd_ne_of_pairwise_lt`.

## Source & Attribution

- **Title**: *The Lamplighter Group*
- **Author**: Jānis Buls (Department of Mathematics, University of Latvia)
- **Source**: https://arxiv.org/abs/2202.04107 (formalized version: `arXiv:2202.04107v1`, submitted 2022-02-05)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the author under the CC0 1.0 Universal Public Domain Dedication (`SOURCE_LICENSE.txt`).
- **Source Paper License**: CC0 1.0 Universal (`CC0 1.0`), https://creativecommons.org/publicdomain/zero/1.0/ (full legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 4(b) of CC0 1.0, the original work is provided "as-is", without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2202_04107/`, `Papers/arxiv_2202_04107.lean`, and `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2202.04107v1`. No endorsement by or affiliation with the original author is implied.

## Scope & Foundations

All ten sections of `arXiv:2202.04107v1` (`Lakturi_21.tex`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no unproved hypotheses:

1. **Mealy machines, prefix ultrametric, and sequential functions (Sections 1–3)**:
   Finite-state Mealy machines $\mathcal{M} = \langle Q, A, \circ, * \rangle$, invertibility and arrow-reversed inverse machines $\mathcal{M}^{-1}$, word-level and infinite-word transductions, the prefix metric $d(x, y) = 2^{-n}$ on $A^\infty = A^* \cup A^\omega$ proved to satisfy the ultrametric inequality (`MetricSpace` and `IsUltrametricDist`), sequential functions and their remainders $f_u$, and the characterization of restricted sequential functions $f : A^* \to A^*$ via initial Mealy machines (`TreeAut.isRestrictedSequential_iff_exists_initialMealyMachine`).
2. **$\omega$-sequential functions and rooted tree endomorphisms (Sections 4–5)**:
   $\omega$-sequential mappings $\zeta : A^\omega \to B^\omega$, remainders $\zeta_u$, bijectivity of fixed-length prefix maps and remainders over finite alphabets, closure of bijective $\omega$-sequential maps under inversion, rooted regular trees $\mathcal{T}_A$ with $\mathrm{End}(\mathcal{T}_A)$ and $\mathrm{Aut}(\mathcal{T}_A)$, and the mutual inverse correspondence $f \mapsto \hat f$ / $\zeta \mapsto \breve\zeta$ between sequential and $\omega$-sequential maps.
3. **Formal power series and the $2$-state Mealy machine $\mathcal{M}_2$ (Sections 6–8)**:
   Identification of $R[[X]]$ (`PowerSeries R`) with $R^\omega$, unit characterization at the constant coefficient, $\omega$-sequentiality of translation $\alpha[f]$ and multiplication $\mu[f]$, shift $\sigma$ and geometric series $f = (1 - X)^{-1}$, finite-state characterization $Q_{\mu[f]} = \{\mu[f] \circ \alpha[\mathrm{C}\,s] \mid s \in R\}$, construction of the invertible Mealy machine $\mathcal{M}_f$ on $Q_f$ and its binary specialization $\mathcal{M}_2$ over $\mathrm{GF}(2)$ (`ZMod 2`) with $|Q_f| = 2$, equality of the generated subgroups $K = L = \Gamma(\mathcal{M}_2)$, $\mathrm{GF}(2)$-linear independence of $\{(1 - X)^{-m} \mid m \in \mathbb{Z}\}$, $\langle \mu[f] \rangle \cong \mathbb{Z}$, and $N \cong \bigoplus_{\mathbb{Z}} \mathrm{GF}^+(2)$ with $N \trianglelefteq \Gamma(\mathcal{M}_2)$.
4. **Semidirect decompositions and lamplighter group models (Sections 9–10)**:
   Internal and external semidirect products, non-normality of $\langle \mu[f] \rangle$ in $\Gamma(\mathcal{M}_2)$, $\Gamma(\mathcal{M}_2) \cong \bigoplus_{\mathbb{Z}} \mathrm{GF}^+(2) \rtimes \mathbb{Z}$, the symmetric-difference group $\langle \mathfrak{P}(X), \triangle \rangle$, the lamplighter models $L_2, L_{\bar 2}, L'_2$ and opposite groups $L_2^a, L_{\bar 2}^a, L''_2$, the main theorem $\Gamma(\mathcal{M}_2) \cong L_2^a$ (`PowerSeries.lamplighterAutomatonGroupMulEquivLamplighterL2A`), and canonical group isomorphisms with `TreeAut.MealyAutomaton.automatonGroup` and `StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)`.

Two minor statement clarifications in Proposition 3.10 and Corollary 8.8 are recorded with counterexamples in the [Formalization Notes](#formalization-notes) section above.

## Section-to-Module Mapping

| Paper sections (`Lakturi_21.tex`) | Lean module | Key results |
|:--- |:--- |:--- |
| Sections 1–3 (`Preliminaries`, `An Ultrametric`, `Sequential functions`) | `Papers/arxiv_2202_04107/SequentialMachine.lean` | `WordInf.instMetricSpace`, `WordInf.instIsUltrametricDist`, `TreeAut.MealyMachine`, `TreeAut.MealyMachine.invMachine`, `TreeAut.MealyMachine.tendsto_finite_evalWord_evalInf`, `TreeAut.isRestrictedSequential_iff_exists_initialMealyMachine` |
| Sections 4–5 (`\omega--sequential functions`, `Endomorphisms`) & Def. 7.12, Lem. 7.13 | `Papers/arxiv_2202_04107/OmegaSequential.lean` | `TreeAut.IsOmegaSequential.symm_of_bijective`, `TreeAut.isSequential_iff_isTreeEnd`, `TreeAut.IsSequential.inducedOmegaSeq`, `TreeAut.permListToOmegaSubgroupMulEquiv`, `TreeAut.eq_omegaStateSet_of_mem_of_forall_singleton` |
| Sections 6–8 (power-series algebra & subgroups), Prop. 9.6, Lems. 10.20–10.21 | `Papers/arxiv_2202_04107/PowerSeriesBijection.lean` | `PowerSeries.isUnit_iff_coeff_zero`, `PowerSeries.muPerm_inv_mul_alphaPerm_mul_muPerm`, `PowerSeries.geomGroupK_eq_geomGroupL`, `PowerSeries.linearIndependent_geomUnit_zpow`, `PowerSeries.geomNormalSubgroupMulEquiv`, `PowerSeries.not_normal_zpowers_muPerm_subgroupOf` |
| Sections 9.1–9.5 (`A Semidirect product`) & Sections 10.1–10.19 (`The Lamplighter group`) | `Papers/arxiv_2202_04107/LamplighterModels.lean` | `Subgroup.IsInternalSemidirectProduct.semidirectProductMulEquiv`, `LamplighterL2`, `LamplighterL2Bar`, `LamplighterL2Prime`, `LamplighterL2A`, `lamplighterL2PrimeMulEquivL2`, `lamplighterL2AMulEquivStandardWreath` |
| Sections 7–10 (finite-state theorem, $\mathcal{M}_2$, Theorem 9.7, Main Theorem 10.22) | `Papers/arxiv_2202_04107/MealyLamplighter.lean` | `PowerSeries.seriesStateSet_muSeries_geomSeries`, `PowerSeries.isFiniteStateSeries_muSeries_geomSeries`, `PowerSeries.lamplighterMealyMachine`, `PowerSeries.lamplighterAutomatonGroupMulEquivSemidirect`, `PowerSeries.lamplighterAutomatonGroupMulEquivLamplighterL2A` |
| Paper umbrella | `Papers/arxiv_2202_04107.lean` | Re-exports all modules of `Papers.arxiv_2202_04107` |
