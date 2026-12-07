# Formalization of `arXiv:2212.13493`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. A. Kon'kov, *On Blow-up Conditions for Solutions of Differential
Inequalities with $\varphi$-Laplacian* (`arXiv:2212.13493`).

All definitions, lemmas, theorems, examples, sharpness constructions, and formalization notes counterexamples
live strictly inside `namespace Papers.arxiv_2212_13493`, are exported by
`Papers/arxiv-2212.13493.lean`, and are proved with zero `sorry`s strictly under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`; zero megatheorems).

## Formalization Notes

This document records source discrepancies identified while formalizing A. A. Kon'kov,
*On Blow-up Conditions for Solutions of Differential Inequalities with $\varphi$-Laplacian*
(`arXiv:2212.13493`, `main.tex`). Each item is paired with a
Lean 4 counterexample theorem proved strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2212_13493`, together
with its sharp amended formulation.

1. **Section 1 narrative definitions of semi-additivity and almost semi-additivity
   (`main.tex:457, 468`)**

   * **Source statement**: After identifying $G(t) = \ln g(e^t)$ via $t \mapsto e^t$, the text
     writes $G(t_1) + G(t_2) \ge G(t_1 t_2)$ (`main.tex:457`) and
     $G(t_1) + G(t_2) \ge G(t_1 t_2) - C$ (`main.tex:468`) with a product $t_1 t_2$ instead of the
     sum $t_1 + t_2$ on the right-hand side.
   * **Counterexample**: `Papers.arxiv_2212_13493.not_isAlmostSemiAdditive_mul_erratum`
     (`Papers/arxiv-2212.13493/Defs.lean`) shows that for the multiplicative function $g(t) = t$
     on $(0, \infty)$, $G(t) = \ln g(e^t) = t$ satisfies both standard additive inequalities yet
     violates both literal $G(t_1 t_2)$ inequalities.
   * **Formalization**: `PaperLib.Analysis.Subadditive.SemiMultiplicative` defines
     `Subadditive.IsAlmostSemiAdditive` with additive argument $t_1 + t_2$ and proves its
     equivalence with `Subadditive.IsAlmostSemiMultiplicative`.

2. **Section 2, Example 2 small-$t$ exponent in `(e2.2.2)` (`main.tex:752-758`)**

   * **Source statement**: Condition `(e2.2.2)` specifies
     $\varphi(t) \sim t^{p-1} \log^\nu t$ as $t \to \infty$ and
     $\varphi(t) \sim t^{p-1} \log^{-\nu}(1/t)$ as $t \to +0$, in a setting requiring $\nu < -p < 0$
     and standing hypothesis `(1.7)` (almost semi-multiplicativity of $\varphi^{-1}$).
   * **Counterexample**: `Papers.arxiv_2212_13493.not_isAlmostSemiMultiplicative_phiInv_example2Phi`
     (`Papers/arxiv-2212.13493/Example2Sharpness.lean`) proves that for every $p > 1$ and $\nu < 0$,
     the explicit profile `example2Phi p ν` satisfying literal `(e2.2.2)` violates `(1.7)` for
     $\varphi^{-1}$: choosing small $t \to +0$, the $\log^{\nu/(p-1)}(1/t)$ factor decays faster
     under squaring than allowed by $\varphi^{-1}(t_1)\varphi^{-1}(t_2) \ge c \varphi^{-1}(t_1 t_2)$.
   * **Formalization**: Changing the small-$t$ factor to $\log^\nu(1/t)$ yields the repaired profile
     `example2PhiRepaired p ν` (`Example2Profile.lean`), for which
     `isAlmostSemiMultiplicative_phiInv_example2PhiRepaired` (`Example2Inv.lean`) establishes
     `(1.7)` and `example_2` / `example_2_of_asymp` (`Example2.lean`) establish blow-up. Note that
     for $\nu = 0$ both formulas coincide, and at infinity (`e2.2.4`) both profiles satisfy the
     same derivative asymptotics (`example2Phi_deriv_asymp_top`,
     `example2PhiRepaired_deriv_asymp_top`).

3. **Section 2, Example 2 boundary exponent $s = -p$ in `(e2.2.3)` (`main.tex:820`)**

   * **Source statement**: Condition `(e2.2.3)` states that if $\nu < -p$ and $s \ge -p$, then
     every nonnegative weak solution of $\mathcal{L}_\varphi u \ge c(x)|u|^{p-1}$ in
     $\mathbb{R}^n$ with $c(x) \sim |x|^s$ as $x \to \infty$ vanishes identically.
   * **Counterexample**: `Papers.arxiv_2212_13493.not_example2_literal_e223_at_neg_p` (together
     with `not_example2_literal_e223_at_neg_p_repaired` and
     `not_example2_literal_e223_at_neg_p_example2Phi` in `Papers/arxiv-2212.13493/Example2Sharpness.lean`)
     proves that at $s = -p$, for every $n \ge 2$, $p > 1$, and every `IsPhiProfile n φ`
     (including both `example2Phi p ν` and `example2PhiRepaired p ν`), the radial function
     $u(x) = \max(|x| - 1, 0)$ is a nontrivial nonnegative weak supersolution with
     $c \in L_{\infty,\mathrm{loc}}(\mathbb{R}^n)$ satisfying $c(x) \sim |x|^{-p}$. Mathematically,
     at $s = -p$ the integral in `(t2.2.2)` behaves like
     $\int_{r_0}^\infty r^{-1} (\log r)^{\nu / p} \, dr$, which converges whenever $\nu < -p$.
   * **Formalization**: Strengthening $s \ge -p$ to the strict inequality $s > -p$ restores blow-up in
     `example_2_of_asymp` and `example_2` (`Papers/arxiv-2212.13493/Example2.lean`).

4. **Section 3, Lemma 3.4 lower radius endpoint (`main.tex:1854`)**

   * **Source statement**: Assuming $r_* \le r_1 < r_2 \le \sigma r_1$ (with $r_* > r_0$) and
     $M(r_2) \le 2 M(r_1)$, Lemma 3.4 states inequality `(l3.4.1)` for all
     $r \in [r_2/\sigma, \sigma r_1]$. However, the proof (`(pl3.4.1)`, `main.tex:1859`)
     invokes `(1.5)`, which is only assumed for $r \ge r_0$; when $r_2 / \sigma < r_0$,
     values $r \in [r_2/\sigma, r_0)$ need not satisfy `(1.5)`.
   * **Counterexample**: `Papers.arxiv_2212_13493.not_lemma_3_4_without_r0_lower_bound`
     (`Papers/arxiv-2212.13493/Section3Errata.lean`) gives an explicit instance satisfying all
     standing and Lemma 3.4 hypotheses ($n = 2$, $\varphi = \mathrm{id}$, $r_0 = \sigma = 2$,
     $r_* = r_1 = 3$, $r_2 = 7/2$) for which $f(r) = (2 - r)^{-1}$ on $(r_2/\sigma, r_0)$ causes
     `(l3.4.1)` to fail for every $C_0 > 0$.
   * **Formalization**: Restricting to $r \in [\max(r_0, r_2/\sigma), \sigma r_1]$ restores Lemma 3.4
     (`Papers.arxiv_2212_13493.lemma_3_4` in `RadialBarrier.lean`). Downstream Lemma 3.6 only
     evaluates `lemma_3_4` on $[r_1, r_2] \subset [r_*, r_2] \subset [r_0, \infty)$.

5. **Section 3, Lemma 3.8 lower radius constraint (`main.tex:2368-2370`)**

   * **Source statement**: Lemma 3.8 assumes only $r_* \le r_1 < r_2 = \sigma^{1/2} r_1$ (with
     $r_* > r_0$) and $M(r_2) \ge 2 M(r_1)$, with $C > 0$ depending only on
     $\sigma, g, \varphi, n, M(r_*)$ (`main.tex:1325`). Because `(l3.8.2)` defines
     $\Phi(r) = \sup_{s \in (\sigma^{-1/2} r, r \sigma^{1/2})} s / \eta^{-1}(\varphi^{-1}(1/f(s)))$,
     integrating $r$ from $r_1$ to $r_2$ samples $s$ down to $\sigma^{-1/2} r_1$, which falls below
     $r_0$ whenever $r_1 < \sigma^{1/2} r_0$.
   * **Counterexample**: `Papers.arxiv_2212_13493.not_lemma_3_8_without_sqrt_sigma_mul_r0`
     (`Papers/arxiv-2212.13493/Section3Errata.lean`) proves that for fixed $n = 2$,
     $\Omega = \mathbb{R}^2$, $\varphi = \mathrm{id}$, $r_0 = \sigma = 4$, $r_* = r_1 = 5 < 8 = \sigma^{1/2} r_0$,
     $r_2 = 10$, $F(x, t) = \max(|x|, 1)^{-2} |t|$, and $u(x) = \max(|x| - 1, 0)$, varying
     $f(r) = (16 r)^{-2}\mathbf{1}_{r \ge 4} + K\mathbf{1}_{r < 4}$ preserves all `IsKonkovSystem`
     conditions while making $\int_5^{10} \Phi(r)/r \, dr \to \infty$ as $K \to \infty$, giving a counterexample to any
     uniform constant $C > 0$.
   * **Formalization**: Requiring $\sigma^{1/2} r_0 \le r_*$ restores Lemma 3.8 (`lemma_3_8_of_barrier_bound`
     and `lemma_3_8`). Theorems 2.1 and 2.2 (`theorem_2_1`, `theorem_2_2`) remain valid without
     extra hypotheses by choosing $r_* > \sigma^{1/2} r_0$.

## Source & Attribution

- **Title**: *On blow-up conditions for solutions of differential inequalities with $\varphi$-Laplacian*
- **Author(s)**: A. A. Kon'kov
- **Copyright**: Copyright © 2022 A. A. Kon'kov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13493v1 (`arXiv:2212.13493v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Faithfulness Notes

* **Canonical carriers**: Solutions live on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) and open
  subsets `Ω : Opens (EuclideanSpace ℝ (Fin n))` using `TauCeti.W1p`, `TauCeti.W1p0`,
  `TauCeti.HasWeakFDerivOn`, and `TauCeti.PDE.essSupOnReal`, together with the reusable
  `PaperLib.Analysis.Subadditive.SemiMultiplicative`,
  `PaperLib.Analysis.Convex.LogarithmicJensen`, and
  `PaperLib.Analysis.NonlinearPotentialPDE.{LiaoSemicontinuity,PLaplacian.Variational}`
  modules.
* **Repaired source discrepancies (`## Formalization Notes`)**: Five discrepancies in `arXiv:2212.13493` are
  formally shown not to hold as stated via counterexample theorems under standard Lean axioms and repaired in the
  downstream statements:
  1. Narrative $G(t_1 t_2)$ vs. $G(t_1 + t_2)$ in Section 1
     (`not_isAlmostSemiAdditive_mul_erratum`);
  2. Small-$t$ exponent $-\nu$ vs. $\nu$ in Example 2 `(e2.2.2)`
     (`not_isAlmostSemiMultiplicative_phiInv_example2Phi`, repaired via `example2PhiRepaired`);
  3. Boundary exponent $s = -p$ in Example 2 `(e2.2.3)`
     (`not_example2_literal_e223_at_neg_p*`, repaired to $s > -p$ in `example_2` /
     `example_2_of_asymp`);
  4. Lower radius endpoint $r \ge r_0$ in Lemma 3.4 (`not_lemma_3_4_without_r0_lower_bound`,
     repaired in `lemma_3_4`);
  5. Lower radius constraint $\sigma^{1/2} r_0 \le r_*$ in Lemma 3.8
     (`not_lemma_3_8_without_sqrt_sigma_mul_r0`, repaired in `lemma_3_8`, with `theorem_2_1` and
     `theorem_2_2` unchanged in generality).
* **Omitted redundant hypotheses (`GENERALIZES`)**: `example_1`, `example_2_of_asymp`, and
  `example_2` omit the redundant local boundedness hypothesis $c \in L_{\infty,\mathrm{loc}}(\mathbb{R}^n)$
  from the blow-up conclusions (since only $c \ge 0$ and the lower bound at infinity are used to
  form an `IsKonkovSystem`, while $F(x, u) \in L_{1,\mathrm{loc}}(\mathbb{R}^n)$ is already part
  of `IsWeakPhiSuperSol`). All sharpness and counterexample constructions explicitly prove
  $c \in L_{\infty,\mathrm{loc}}(\mathbb{R}^n)$ (`MemLploc ⊤ ⊤ c`).
* **Non-vacuity**: Joint non-vacuity witnesses on non-degenerate $n \ge 2$ domains are included for
  Theorem 2.1 (`theorem_2_1_nonvacuous`), Theorem 2.2 (`theorem_2_2_nonvacuous`), and nontrivial
  (`¬ u =ᵐ 0`) Kon'kov systems (`konkovSystem_nontrivial_supersol_nonvacuous`).

## Module Map

| Module | Contents | Paper correspondence |
|:--- |:--- |:--- |
| `Papers/arxiv-2212.13493.lean` | Top-level umbrella re-exporting all 17 leaf modules | Complete paper |
| `Papers/arxiv-2212.13493/Defs.lean` | Domains, $\varphi$-Laplace flux (1.4), weak solutions (1.1), Remark 1, standing system (1.5)–(1.11), Remark 2 integrands, Lemma 3.5, Section 1 formalization note | Sec. 1, Rem. 1–2, Sec. 3 `(3.1)`, Lem. 3.5 |
| `Papers/arxiv-2212.13493/Comparison.lean` | Boundary comparison characterization `(3.1)`, weak comparison principle, radial essential supremum $M(r)$ and left-continuity | Sec. 3 `(3.1)`, Lem. 3.1, $M(r)$ |
| `Papers/arxiv-2212.13493/KatoApprox.lean` | Smooth cutoff approximation and Sobolev product/truncation infrastructure for Kato's inequality | Lem. 3.2 (setup) |
| `Papers/arxiv-2212.13493/Kato.lean` | Kato-type positive extension of weak supersolutions on $\omega$ to $\mathbb{R}^n$ | Lem. 3.2 |
| `Papers/arxiv-2212.13493/RadialBarrierProfile.lean` | One-dimensional radial barrier profile ODE and inverse flux bounds | Lem. 3.3 (1D profile) |
| `Papers/arxiv-2212.13493/RadialBarrierSol.lean` | Radial $W_1^1 \cap L_\infty$ weak solution construction on open balls | Lem. 3.3 (barrier PDE) |
| `Papers/arxiv-2212.13493/RadialBarrier.lean` | Annular oscillation and quotient lower bounds | Lem. 3.3, Lem. 3.4 |
| `Papers/arxiv-2212.13493/AnnularEstimates.lean` | Annular integral estimates and logarithmic-measure windowed-infimum Jensen inequality | Lem. 3.6–3.9 |
| `Papers/arxiv-2212.13493/MainResults.lean` | Unconditional Lemmas 3.6–3.8 and main blow-up Theorems 2.1 and 2.2 | Lem. 3.6–3.8, Thm. 2.1, Thm. 2.2 |
| `Papers/arxiv-2212.13493/Examples.lean` | Strict vector monotonicity, Example 1 ($p$-Laplacian blow-up), literal `example2Phi` profile, `theorem_2_1_nonvacuous` | Ex. 1 `(e2.1.1)`–`(e2.1.3)`, `(e2.2.2)` |
| `Papers/arxiv-2212.13493/Example2Profile.lean` | Repaired profile `example2PhiRepaired` and large-$t$ derivative asymptotics | Ex. 2 `(e2.2.2)`, `(e2.2.4)` |
| `Papers/arxiv-2212.13493/Example2Inv.lean` | Asymptotic inversion and almost semi-multiplicativity `(1.7)` for $\varphi^{-1}$ | Sec. 1 `(1.7)`, Ex. 2 `(e2.2.2)` |
| `Papers/arxiv-2212.13493/Example2.lean` | Repaired Example 2 blow-up theorems (`example_2_of_asymp`, `example_2`) and `theorem_2_2_nonvacuous` | Ex. 2 `(e2.2.1)`–`(e2.2.3)` |
| `Papers/arxiv-2212.13493/RadialCutoffW11.lean` | Radial $W^{1,1}_{\mathrm{loc}}(\mathbb{R}^n)$ differentiability and trace cutoff lemmas | Ex. 2 sharpness (Sobolev) |
| `Papers/arxiv-2212.13493/RadialCutoffSol.lean` | General nontrivial nonnegative radial weak supersolution builder `isWeakPhiSuperSol_radial_of_cutoff` | Ex. 2 sharpness (PDE) |
| `Papers/arxiv-2212.13493/Example2Sharpness.lean` | Refutation of literal `(e2.2.2)` & `(e2.2.3)` ($s = -p$), both sharpness constructions, nontrivial non-vacuity | Ex. 2 `(e2.2.2)`–`(e2.2.4)` |
| `Papers/arxiv-2212.13493/Section3Errata.lean` | Standard-Lean-axioms counterexamples for literal Lemmas 3.4 and 3.8 | Lem. 3.4, Lem. 3.8 formalization notes |

### Reusable `PaperLib` Modules

* `PaperLib/Analysis/Subadditive/SemiMultiplicative.lean`: semi-multiplicative / almost
  semi-multiplicative functions, dilation bounds, conjugate scale transform $\eta(t)$ and
  $\eta^{-1}(y)$ (with 1-to-1 `.tex` companion).
* `PaperLib/Analysis/Convex/LogarithmicJensen.lean`: Kon'kov's logarithmic-measure
  windowed-infimum Jensen inequality and convexity sum bounds (with 1-to-1 `.tex` companion).
