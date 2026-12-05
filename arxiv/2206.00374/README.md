# A Note on Forward Iteration of Inner Functions (`arXiv:2206.00374v1`)

Lean 4 formalization of **Gustavo R. Ferreira**, *A note on forward iteration of inner functions*, Bulletin of the London Mathematical Society (`arXiv:2206.00374v1`, DOI `10.1112/blms.12779`).

> **Formalization & Refuted Claim Notice:** All sound results of `arXiv:2206.00374v1` (Lemma 2.1, Theorem 1.1, Lemma 3.1, Theorem 1.2, Lemma 3.2, the remark after Theorem 1.3, and the interior infinite-Blaschke convergence half of Theorem 1.4) are proved directly under standard Lean axioms. Minor missing hypotheses in cited Theorem A (`main.tex:94-99`) and Theorem 1.3 (`main.tex:119-125`) are documented with compiling counterexamples and proved in sharp repaired form. The everywhere boundary-divergence claim for forward iteration in Theorem 1.4 (`main.tex:131-139`) is **refuted** as stated by a compiling standard-Lean-axioms counterexample (see [Refuted Key Results](#refuted-key-results) below and [Formalization Notes](#formalization-notes)), alongside a proof of Linden's 1976 monotone multiplicative everywhere-divergence theorem.

## Source & Attribution

- **Title**: *A note on forward iteration of inner functions*
- **Author(s)**: Gustavo R. Ferreira
- **Copyright**: Copyright © 2022 Gustavo R. Ferreira (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2206.00374](https://arxiv.org/abs/2206.00374) (`arXiv:2206.00374v1`); DOI: [https://doi.org/10.1112/blms.12779](https://doi.org/10.1112/blms.12779); *Bulletin of the London Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 1.4 (`main.tex:131-139`, `arXiv:2206.00374v1`) — everywhere boundary-divergence conclusion:** Disproved under all stated hypotheses by `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex_infinite_blaschke` (and `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex`), which construct a sequence $(r_n)$ in $(0, 1)$ with $\sum (1 - r_n) < +\infty$ and $\sum (1 - r_n) \log\frac{1}{1 - r_n} = +\infty$ whose forward iterates $B_n = b_n \circ \cdots \circ b_0$ converge locally uniformly on $\mathbb{D}$ to an infinite Blaschke product $B$ while $\hat{B}_n(1) = B_n(1) \to L = \hat{B}(1)$ at $1 \in \mathbb{T}$. See [Formalization Notes](#formalization-notes) (Section 3) for full details.
- **Downstream results not formalized (depend on refuted Theorem 1.4):** None (Theorem 1.4 is a terminal result in the paper; its valid interior infinite-Blaschke convergence half is formalized in `Papers.arxiv_2206_00374.tendstoLocallyUniformlyOn_ferreira_infinite_blaschke`, and the related monotone multiplicative everywhere-divergence theorem of Linden (1976) is formalized in `Papers.arxiv_2206_00374.linden_blaschkeProduct_diverges_everywhere`).

## Mathematical Scope

All definitions, theorems, repaired statements, witnesses, and counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions.

1. **Inner-Function Subordination & Finite Blaschke Analysis (`PaperLib.Analysis.Complex.InnerSubordination`, `PaperLib.Analysis.Complex.BlaschkeRybkin`)**:
   - Quantitative Schwarz--Pick upper and lower distortion bounds for origin-fixing holomorphic self-maps of $\mathbb{D}$, Doering--Mañé's Haar measure-preservation theorem for radial boundary values of origin-fixing inner functions, Littlewood's $H^2$ subordination inequality on `Complex.HInftyBanachAlg`, Ryff's theorem on closure of inner functions under composition with origin-fixing inner functions, and Radon--Riesz strong $L^2$/$L^1$ boundary convergence for locally uniformly convergent sequences of inner functions.
   - Canonical normalized factorization for origin-fixing finite Blaschke products with $b'(0) > 0$, the exact boundary argument formula in terms of `Real.arctan` and `Real.tan`, Rybkin's $L^1$ integral bound with its globally monotone Frostman envelope, and Fatou's finite Blaschke characterization together with closure under composition and degree multiplicativity.
2. **Forward Iteration of Inner Functions ([`InnerIteration.lean`](Papers/arxiv_2206_00374/InnerIteration.lean))**:
   - Recalls Lemma 2.1 inside the paper namespace as `Papers.arxiv_2206_00374.schwarzPick_lower_estimate`.
   - Proves Theorem 1.1 on `Complex.HInftyBanachAlg (ball 0 1)` and on raw holomorphic maps $\mathbb{D} \to \mathbb{D}$: any locally uniform limit of forward compositions of origin-fixing inner functions is either identically $0$ or an inner function, characterized by $\sum_{n \ge 1} (1 - |f_n'(0)|) < +\infty$.
   - Proves Lemma 3.2 via the exact $L^2(\mathbb{T})$ identity $\|\hat{\psi}_n - 1\|_{L^2}^2 = 2(1 - f_n'(0))$ and Tonelli's theorem.
   - Documents and repairs the zero-step-map edge case in cited Theorem A.
3. **Forward Iteration of Finite Blaschke Products & Frostman Boundary Convergence ([`BlaschkeIteration.lean`](Papers/arxiv_2206_00374/BlaschkeIteration.lean), [`InfiniteBlaschkeLimit.lean`](Papers/arxiv_2206_00374/InfiniteBlaschkeLimit.lean))**:
   - Proves Lemma 3.1 including zero-set monotonicity, analytic-order monotonicity and eventual stabilization via Hurwitz's theorem, exact zero-set union, and the Blaschke zero condition (Equation (5)).
   - Proves Theorem 1.2: any locally uniform limit of forward iterates of origin-fixing finite Blaschke products is either constant $0$ or a Blaschke product (`Complex.IsBlaschkeElement`).
   - Exhibits a counterexample to the literal hypothesis list of Theorem 1.3 when $b_n'(0) = 2^{-(n+1)} \to 0$ (where $(1 - b_n'(0))\log(1/(1 - b_n'(0)))$ is summable yet $B_n \to 0$), proves the sharp repaired $L^1(\mathbb{T})$ convergence theorems and the remark without $b_n'(0) > 0$ under assumed locally uniform convergence, and provides non-degenerate joint-hypothesis witnesses for both the non-constant and constant-zero regimes.
4. **Boundary-Divergence Counterexample, Infinite Blaschke Limit & Linden's Theorem ([`LindenDivergence.lean`](Papers/arxiv_2206_00374/LindenDivergence.lean), [`BoundaryCounterexample.lean`](Papers/arxiv_2206_00374/BoundaryCounterexample.lean), [`InfiniteBlaschkeLimit.lean`](Papers/arxiv_2206_00374/InfiniteBlaschkeLimit.lean))**:
   - Proves the interior half of Theorem 1.4: for every sequence $(r_n)$ in $(0, 1)$ with $\sum (1 - r_n) < +\infty$, Ferreira's forward iteration converges locally uniformly on $\mathbb{D}$ to an infinite Blaschke product fixing $0$.
   - Constructs a three-phase lap counterexample disproving everywhere boundary divergence in Theorem 1.4 without monotonicity on $(r_n)$ (showing $\hat{B}_n(1) \to \hat{B}(1)$ despite failure of the Frostman condition), alongside a proof of Linden's 1976 everywhere-divergent multiplicative Blaschke product theorem for monotone $(r_n)$ and its concrete witness $r_n = 1 - \frac{1}{(n + 4)(\log(n + 4))^2}$.

Statement discrepancies noted during formalization of `arXiv:2206.00374v1` are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Item (`arXiv:2206.00374v1`) | Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Thm. A (`main.tex:94-99`) | [`InnerIteration.lean`](Papers/arxiv_2206_00374/InnerIteration.lean) | `Papers.arxiv_2206_00374.exists_counterexample_thmout_class`, `Papers.arxiv_2206_00374.summable_one_sub_norm_deriv_zero_of_not_const`, `Papers.arxiv_2206_00374.not_const_iff_summable_one_sub_norm_deriv_zero` |
| Thm. 1.1 (`main.tex:106-109`, `main.tex:151-185`) | [`InnerIteration.lean`](Papers/arxiv_2206_00374/InnerIteration.lean), [`InfiniteBlaschkeLimit.lean`](Papers/arxiv_2206_00374/InfiniteBlaschkeLimit.lean) | `Papers.arxiv_2206_00374.forwardComp_inner_dichotomy`, `Papers.arxiv_2206_00374.isInnerElement_of_tendstoLocallyUniformlyOn_forwardCompHInfty`, `Papers.arxiv_2206_00374.exists_forwardComp_inner_dichotomy_nonconst_witness`, `Papers.arxiv_2206_00374.exists_forwardComp_inner_dichotomy_const_witness` |
| Thm. 1.2 (`main.tex:112-114`, `main.tex:213-221`) | [`BlaschkeIteration.lean`](Papers/arxiv_2206_00374/BlaschkeIteration.lean) | `Papers.arxiv_2206_00374.blaschkeForwardIter_const_or_isBlaschkeElement` |
| Thm. 1.3, Eq. (1) & Remark (`main.tex:119-128`, `main.tex:244-276`) | [`BlaschkeIteration.lean`](Papers/arxiv_2206_00374/BlaschkeIteration.lean), [`InfiniteBlaschkeLimit.lean`](Papers/arxiv_2206_00374/InfiniteBlaschkeLimit.lean) | `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_boundary`, `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman`, `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman_of_pos_inf`, `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_tendstoLocallyUniformlyOn`, `Papers.arxiv_2206_00374.exists_blaschkeForwardIter_tendsto_L1_of_frostman_witness` |
| Thm. 1.4 (`main.tex:131-139`, `main.tex:282-288`) | [`LindenDivergence.lean`](Papers/arxiv_2206_00374/LindenDivergence.lean), [`BoundaryCounterexample.lean`](Papers/arxiv_2206_00374/BoundaryCounterexample.lean), [`InfiniteBlaschkeLimit.lean`](Papers/arxiv_2206_00374/InfiniteBlaschkeLimit.lean) | `Papers.arxiv_2206_00374.tendstoLocallyUniformlyOn_ferreira_forwardComp`, `Papers.arxiv_2206_00374.tendstoLocallyUniformlyOn_ferreira_infinite_blaschke`, `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex`, `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex_infinite_blaschke`, `Papers.arxiv_2206_00374.linden_blaschkeProduct_diverges_everywhere`, `Papers.arxiv_2206_00374.exists_linden_divergent_blaschkeProduct` |
| Lem. 2.1 (`main.tex:146-150`) | [`InnerIteration.lean`](Papers/arxiv_2206_00374/InnerIteration.lean) (`PaperLib/Analysis/Complex/InnerSubordination.lean`) | `Papers.arxiv_2206_00374.schwarzPick_lower_estimate`, `Complex.norm_ge_mul_one_sub_of_mapsTo_ball_zero`, `Complex.norm_deriv_zero_le_norm_of_apply_eq_zero` |
| Lem. 3.1 & Eq. (5) (`main.tex:191-210`) | [`BlaschkeIteration.lean`](Papers/arxiv_2206_00374/BlaschkeIteration.lean) | `Papers.arxiv_2206_00374.zeroSet_blaschkeForwardIter_mono`, `Papers.arxiv_2206_00374.zeroSet_eq_iUnion_blaschkeForwardIter`, `Papers.arxiv_2206_00374.eventually_analyticOrderNatAt_blaschkeForwardIter_eq`, `Papers.arxiv_2206_00374.summable_one_sub_norm_zeroSet_blaschkeForwardIter` |
| Lem. 3.2 (`main.tex:228-241`) | [`InnerIteration.lean`](Papers/arxiv_2206_00374/InnerIteration.lean) | `Papers.arxiv_2206_00374.ae_tendsto_radialBoundaryValue_div_toCircle_one` |
| Root re-export umbrella | [`../arxiv_2206_00374.lean`](Papers/arxiv_2206_00374/) | Re-exports all five paper modules above |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2206_00374
```

## Formalization Notes

This section records the statement discrepancies and implicit hypotheses identified during the Lean 4 formalization of Gustavo R. Ferreira, *A note on forward iteration of inner functions* (`main.tex`, `arXiv:2206.00374v1`, *Bulletin of the London Mathematical Society*, 2022). Each entry cites the compiled source location, describes a counterexample satisfying the literal hypotheses on genuine unit-disc holomorphic maps, gives the compiling Lean counterexample, and points to the repaired formal statement.

---

### 1. Constant-Zero Step Map in Cited Theorem A

- **Source location**: `main.tex:94-99` (Section 1, Theorem A).
- **Discrepancy**: Theorem A states that if $f_n : \mathbb{D} \to \mathbb{D}$ are holomorphic with $f_n(0) = 0$ for all $n \in \mathbb{N}$ and the forward iterates $F_n = f_n \circ \cdots \circ f_1$ converge locally uniformly on $\mathbb{D}$ to $F : \mathbb{D} \to \mathbb{D}$, then $F$ is non-constant if and only if $\sum_{n \ge 1} (1 - |f_n'(0)|) < +\infty$. The reverse implication omits the standing hypothesis from Benini et al. (`[BEFRS19]`) that each step map $f_n$ is non-constant (equivalently, not identically $0$): taking $f_1(z) = 0$ and $f_n(z) = z$ for all $n \ge 2$ gives holomorphic self-maps of $\mathbb{D}$ fixing $0$ whose forward iterates $F_n \equiv 0$ converge locally uniformly to $F \equiv 0$, while $\sum_{n \ge 1} (1 - |f_n'(0)|) = 1 < +\infty$. (Theorem 1.1 is unaffected because inner functions have radial boundary modulus $1$ almost everywhere and cannot vanish identically.)
- **Lean counterexample**: `Papers.arxiv_2206_00374.exists_counterexample_thmout_class` ([`InnerIteration.lean`](Papers/arxiv_2206_00374/InnerIteration.lean)).
- **Repaired statements** ([`InnerIteration.lean`](Papers/arxiv_2206_00374/InnerIteration.lean)):
  - `Papers.arxiv_2206_00374.summable_one_sub_norm_deriv_zero_of_not_const`: the forward implication ($F$ non-constant $\implies \sum (1 - |f_n'(0)|) < +\infty$) holds unconditionally for all origin-fixing holomorphic disc self-maps.
  - `Papers.arxiv_2206_00374.not_const_iff_summable_one_sub_norm_deriv_zero`: adding the hypothesis that no $f_n$ vanishes identically on $\mathbb{D}$ (`∀ n, ¬ ∀ z ∈ ball 0 1, f n z = 0`) restores the full equivalence.

---

### 2. Rapidly Vanishing Derivatives $b_n'(0) \to 0$ in Theorem 1.3

- **Source location**: `main.tex:119-125` (Section 1, Theorem 1.3 and Equation (1)); proof in Section 3.2 (`main.tex:273-275`).
- **Discrepancy**: Theorem 1.3 assumes that $b_n : \mathbb{D} \to \mathbb{D}$ are finite Blaschke products with $b_n(0) = 0$, $b_n'(0) > 0$, $\deg b_n - 1 < M < +\infty$, and the Frostman series condition $\sum_{n \ge 1} (1 - b_n'(0)) \log \frac{1}{1 - b_n'(0)} < +\infty$, concluding that $B_n = b_n \circ \cdots \circ b_1$ converges locally uniformly on $\mathbb{D}$ to a Blaschke product $B$ and that $\hat{B}_n \to \hat{B}$ in $L^1(\mathbb{T})$. Because $x \mapsto x \log(1 / x)$ vanishes both as $x \to 0^+$ ($b_n'(0) \to 1$) and as $x \to 1^-$ ($b_n'(0) \to 0^+$), setting $b_n(z) = z \cdot \frac{2^{-(n+1)} - z}{1 - 2^{-(n+1)} z}$ gives degree-$2$ finite Blaschke products with $b_n(0) = 0$, $b_n'(0) = 2^{-(n+1)} > 0$, and $\sum (1 - b_n'(0))\log(1/(1 - b_n'(0))) < +\infty$, while $\sum (1 - b_n'(0)) = +\infty$, so $B_n \to 0$ locally uniformly on $\mathbb{D}$ (not a Blaschke product) and $\|\hat{B}_n - 0\|_{L^1(\mathbb{T})} = 1 \not\to 0$.
- **Lean counterexamples**:
  - `Complex.exists_summable_frostman_not_summable_one_sub` (`PaperLib/Analysis/Complex/BlaschkeRybkin.lean`)
  - `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_boundary` ([`BlaschkeIteration.lean`](Papers/arxiv_2206_00374/BlaschkeIteration.lean))
- **Repaired statements**:
  - `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman` ([`BlaschkeIteration.lean`](Papers/arxiv_2206_00374/BlaschkeIteration.lean)): including the Blaschke non-constancy condition $\sum (1 - b_n'(0)) < +\infty$ yields summable $L^1$ step differences, locally uniform convergence of $B_n$ to a Blaschke product $B$, and $\|\hat{B}_n - \hat{B}\|_{L^1(\mathbb{T})} \to 0$.
  - `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman_of_pos_inf` ([`BlaschkeIteration.lean`](Papers/arxiv_2206_00374/BlaschkeIteration.lean)): equivalent repaired statement under a uniform positive lower bound $b_n'(0) \ge c > 0$.
  - `Papers.arxiv_2206_00374.exists_blaschkeForwardIter_tendsto_L1_of_frostman_witness` ([`InfiniteBlaschkeLimit.lean`](Papers/arxiv_2206_00374/InfiniteBlaschkeLimit.lean)): explicit nontrivial witness ($r_n = 1 - 2^{-(n+2)} \ge \frac{3}{4}$) satisfying all hypotheses of both repaired theorems.

---

### 3. Non-Monotone Radii $(r_n)$ and Forward vs Multiplicative Products in Theorem 1.4

- **Source location**: `main.tex:131-139` (Section 1, Theorem 1.4); proof outline in Section 3.2 (`main.tex:282-288`).
- **Discrepancy**: For a sequence $(r_n)$ in $(0, 1)$ satisfying $\sum (1 - r_n) < +\infty$ and $\sum (1 - r_n) \log \frac{1}{1 - r_n} = +\infty$, with $\theta_n := \sum_{i=1}^n (1 - r_i) \log \frac{1}{1 - r_i}$, $z_n := r_n e^{i\theta_n}$, and $b_n(z) := z \frac{|z_n|}{z_n} \frac{z_n - z}{1 - \overline{z_n} z}$, Theorem 1.4 asserts both that $B_n := b_n \circ \cdots \circ b_1$ converges locally uniformly on $\mathbb{D}$ to an infinite Blaschke product $B$ and that the boundary extensions $\hat{B}_n$ fail to converge to $\hat{B}$ at every point of $\mathbb{T}$ (citing Linden's 1976 multiplicative Blaschke construction without Linden's monotonicity condition on $(r_n)$, and identifying the preimage zeros $B_{n-1}^{-1}(z_n)$ of $B_n$ with $z_n$). Without monotonicity/regularity of $(r_n)$, a three-phase lap sequence $(r_n)$ in $(0, 1)$ satisfies $\sum (1 - r_n) < +\infty$ and $\sum (1 - r_n) \log(1 / (1 - r_n)) = +\infty$ while both $\hat{B}_n(1) = B_n(1)$ and the radial limit $\hat{B}(1) = \lim_{\rho \to 1^-} B(\rho)$ converge to a common unimodular limit $L \in \mathbb{T}$.
- **Lean counterexamples** ([`BoundaryCounterexample.lean`](Papers/arxiv_2206_00374/BoundaryCounterexample.lean), [`InfiniteBlaschkeLimit.lean`](Papers/arxiv_2206_00374/InfiniteBlaschkeLimit.lean)):
  - `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex`
  - `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex_infinite_blaschke`
- **Valid interior statement & related monotone multiplicative everywhere-divergence theorem** ([`LindenDivergence.lean`](Papers/arxiv_2206_00374/LindenDivergence.lean), [`InfiniteBlaschkeLimit.lean`](Papers/arxiv_2206_00374/InfiniteBlaschkeLimit.lean)):
  - `Papers.arxiv_2206_00374.tendstoLocallyUniformlyOn_ferreira_forwardComp` and `Papers.arxiv_2206_00374.tendstoLocallyUniformlyOn_ferreira_infinite_blaschke`: for every sequence $(r_n)$ in $(0, 1)$ with $\sum (1 - r_n) < +\infty$, the forward iterates $B_n$ converge locally uniformly on $\mathbb{D}$ to an infinite Blaschke product $B$ fixing $0$ with $B'(0) \ne 0$.
  - `Papers.arxiv_2206_00374.linden_blaschkeProduct_diverges_everywhere` and `Papers.arxiv_2206_00374.exists_linden_divergent_blaschkeProduct`: when $(r_n)$ in $(0, 1)$ is monotone (`Monotone r`) with $\sum (1 - r_n) < +\infty$ and $\sum (1 - r_n) \log(1 / (1 - r_n)) = +\infty$ (realized concretely by $r_n = 1 - \frac{1}{(n + 4)(\log(n + 4))^2}$), the multiplicative partial Blaschke products $P_n(z) = z \prod_{i=0}^n b_{z_i}^{\mathrm{norm}}(z)$ converge locally uniformly on $\mathbb{D}$ to an infinite Blaschke product while $(P_n(z))_{n \in \mathbb{N}}$ diverges at every point $z \in \mathbb{T}$.
- **Downstream results affected**: None (Theorem 1.4 is a terminal result in `main.tex`).
