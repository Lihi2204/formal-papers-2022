# Formalization of `arXiv:2206.12743` — *On the distribution of polynomials having a given number of irreducible factors over finite fields*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Arghya Datta, *On the distribution of polynomials having a given number of irreducible factors over finite fields*, `arXiv:2206.12743v2` (`main-6.tex`, submitted `2022-06-25`, updated `2022-09-08`; published in *Research in Number Theory*, `2023-01-04`, DOI `10.1007/s40993-022-00423-9`).

The main theorems (Theorems 1.1 and 1.2) and moment asymptotics (Propositions 1.3 and 1.4) hold as stated in `main-6.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In Section 4, five auxiliary propositions and restatable lemmas used in the proof of Theorem 1.2 omit ambient regime assumptions from Theorem 1.2 (`q > 2`, `B ≥ 2`, `ξ(n) → ∞`, and `ξ(n) log n ≤ k ≤ n / B`) when read as standalone statements, while invoking those assumptions inside their proofs. Each omitted hypothesis is made explicit in the corresponding Lean signature and accompanied by compiling counterexamples on `ZMod 2` and `ZMod 3`.

---

### 1. Implicit Upper Regime Condition $k \le n / B$ ($B \ge 2$) in Proposition 4.3

- **Source location**: `main-6.tex` (`arXiv:2206.12743v2`), Section 4.1, Proposition 4.3 (lines 478–481) and its proof (lines 482–494).
- **Note**: Proposition 4.3 states that for $q > 2$ and $Y = \log(n - k)$,
  $$T_2 = \sum_{e q Y < j \le k} \binom{q - 1 + k - j}{q - 1} N'(n + j - k, j) \ll_B q^{n - k} (n - k)^{q - 2},$$
  referencing the constant $B$ in $\ll_B$ without stating $B \ge 2$ and $k \le n / B$ from Theorem 1.2 (line 169). Line 492 of the proof explicitly uses both $k \le n / B$ (to bound $\frac{k}{n - k} \le \frac{1}{B - 1}$) and $2 k \le n$. Without a bound of the form $k \le n / B$, fixing $n - k = 64$ over $\mathbb{F}_3$ (`ZMod 3`, $q = 3 > 2$) while letting $k \to \infty$ keeps the right-hand side $C \cdot 3^{64} \cdot 64$ bounded, whereas the $j = 64 > 3 e \log 64$ term of $T_2$ contributes $\binom{k - 62}{2} N'(128, 64) \ge \binom{k - 62}{2} \to \infty$.
- **Compiling counterexample** (`Papers/arxiv_2206_12743/ErrataCounterexamples.lean`):
  - `Papers.arxiv_2206_12743.not_exists_tailRootFreeSum_le_without_upper_bound`
- **Amended statement** (`Papers/arxiv_2206_12743/RootFreeEstimates.lean`):
  - `Papers.arxiv_2206_12743.exists_tailRootFreeSum_le` (adds `{B : ℝ} (hB : 2 ≤ B)` and `(k : ℝ) ≤ (n : ℝ) / B`).

---

### 2. Implicit Field-Size Condition $q > 2$ in Standalone Restatable Lemmas 4.4–4.6

- **Source location**: `main-6.tex` (`arXiv:2206.12743v2`), Section 4.1, Lemma 4.4 (lines 496–501), Lemma 4.5 (lines 503–506), and Lemma 4.6 (lines 507–512), compared with the global convention $q \ge 2$ (Abstract line 118, Section 1 line 146), Theorem 1.2 (line 169), Remark 4.8 (lines 574–576), and the proofs in Appendix B (Appendix B.3, line 739, and Appendix B.4, line 761).
- **Note**: Although the global standing convention of the paper is $q \ge 2$ (and Proposition 1.4 and Lemma 4.2 hold for all $q \ge 2$), the standalone restatable lemma statements of Lemmas 4.4–4.6 omit the hypothesis $q > 2$ (`2 < Nat.card F`). Their proofs in Appendix B explicitly invoke $q \ge 3$ (`e q < q^2` on line 739 and `2.9 q < q^2` on line 761), as explained in Remark 4.8. Over $\mathbb{F}_2$ (`ZMod 2`, $q = 2$), the unique monic quadratic irreducible $X^2 + X + 1$ gives $h(z) = (1 - z / 4)^{-1} h_{\ge 3}(z)$ with $h_{\ge 3}(4) > 0$, creating a simple pole at $z = 4$ strictly inside both $|z| \le 2.9 q = 5.8$ and the saddle-point radius $r = j / \log n \le 2 e \approx 5.436$:
  1. In Lemma 4.6, $\|h^{(m)}(0) / m!\| \sim h_{\ge 3}(4) \cdot 4^{-m}$ is not $O(5.8^{-m})$, and at $j = \lfloor 2 e X \rfloor$ both $|Q_j(X)| / (X^{j - 1} / (j - 1)!)$ and $|Q_j'(X)| / (X^{j - 2} / (j - 2)!)$ grow exponentially as $X \to \infty$.
  2. Combining the exact $\mathbb{F}_2$ identity $N'(n, j) - N'(n - 2, j - 1) = N_{\ge 3}(n, j)$ with the degree-$\ge 3$ saddle-point estimate (`2 e < 2^3 = 8`) shows that both the unshifted approximation in Lemma 4.5 on $j \le 2 e \log n$ and the shifted approximation in Lemma 4.4 on $j \le 2 e \log(n - k)$ fail over `ZMod 2`.
- **Compiling counterexamples** (`Papers/arxiv_2206_12743/CharacteristicTwoSharpness.lean`):
  - `Papers.arxiv_2206_12743.not_exists_norm_iteratedDeriv_rootFreeEulerH_le_zmod_two`
  - `Papers.arxiv_2206_12743.not_exists_abs_polyQ_le_zmod_two`
  - `Papers.arxiv_2206_12743.not_exists_abs_deriv_polyQ_le_zmod_two`
  - `Papers.arxiv_2206_12743.not_exists_rootFreeMonicOmegaCount_sub_polyQ_le_zmod_two`
  - `Papers.arxiv_2206_12743.not_exists_rootFreeMonicOmegaCount_shift_sub_le_zmod_two`
- **Amended statements** (`Papers/arxiv_2206_12743/RootFreeEstimates.lean`):
  - `Papers.arxiv_2206_12743.exists_rootFreeMonicOmegaCount_sub_polyQ_le` and `Papers.arxiv_2206_12743.exists_eventually_rootFreeMonicOmegaCount_sub_polyQ_le` (Lemma 4.5, with `(hq : 2 < Nat.card F)`)
  - `Papers.arxiv_2206_12743.exists_norm_iteratedDeriv_rootFreeEulerH_le`, `Papers.arxiv_2206_12743.exists_abs_polyQ_le`, and `Papers.arxiv_2206_12743.exists_abs_deriv_polyQ_le` (Lemma 4.6, with `(hq : 2 < Nat.card F)`)
  - `Papers.arxiv_2206_12743.exists_rootFreeMonicOmegaCount_shift_sub_le` (Lemma 4.4, with `(hq : 2 < Nat.card F)` and `k < n`).

---

### 3. Implicit Large-Factor Regime $\xi(n) \log n \le k \le n / B$ ($B \ge 2$, $\xi(n) \to \infty$) in Proposition 4.7

- **Source location**: `main-6.tex` (`arXiv:2206.12743v2`), Section 4.1, Proposition 4.7 (lines 514–517) and its proof (lines 518–573).
- **Note**: Proposition 4.7 writes only *“Let $Y = \log(n - k)$. We have the following estimate $\sum_{j \le e q Y} \binom{q - 1 + k - j}{q - 1} q^j Q_j(Y) = \frac{k^{q - 1} q e^{q Y}}{(q - 1)!} h(q) \{1 + o(1)\}$”*, without repeating $B \ge 2$, $\xi(n) \to \infty$, and $\xi(n) \log n \le k \le n / B$ from Theorem 1.2, whereas line 519 immediately invokes *“By the hypothesis of Theorem 1.2 we have $k > \xi(n) \log n$”* (so $j / k \to 0$ across $j \le e q Y$) and lines 536–572 take $Y = \log(n - k) \to \infty$:
  1. Without $\xi(n) \to \infty$, over $\mathbb{F}_3$ (`ZMod 3`, $q = 3 > 2$) along $k = \lceil 9 \log n \rceil \le n / 2$, the mass of $3^j Q_j(Y)$ concentrates near $j \approx 3 Y \approx \frac{1}{3} k$, where $\binom{k - j + 2}{2} / (k^2 / 2) \approx (2 / 3)^2 = 4 / 9 < 1$; rigorously splitting at $L = \lfloor 2 Y \rfloor$ bounds the ratio above by $0.64 + o(1) < 1$.
  2. Without an upper bound $k \le n / B$ keeping $n - k \to \infty$, taking $k = n - 1$ satisfies $\sqrt{\log n} \log n \le k < n$ for large $n$ while $Y = \log 1 = 0$, making the left-hand sum over $1 \le j \le \lfloor e q Y \rfloor = 0$ vanish whereas the right-hand main term is strictly positive.
- **Compiling counterexamples** (`Papers/arxiv_2206_12743/ErrataCounterexamples.lean`):
  - `Papers.arxiv_2206_12743.not_twisted_polyQ_sum_asymptotic_without_xi_tendsto`
  - `Papers.arxiv_2206_12743.not_twisted_polyQ_sum_asymptotic_without_upper_bound`
- **Amended statements** (`Papers/arxiv_2206_12743/LargeFactors.lean`):
  - `Papers.arxiv_2206_12743.sum_pow_mul_polyQ_asymptotic` (untwisted sum as $Y \to +\infty$, valid over any finite field)
  - `Papers.arxiv_2206_12743.twisted_polyQ_sum_asymptotic` (twisted sum uniformly on $\xi(n) \log n \le k \le n / B$ for $B \ge 2$ and $\xi(n) \to +\infty$, valid over any finite field).

## Source & Attribution

- **Title**: *On the distribution of polynomials having a given number of irreducible factors over finite fields*
- **Author(s)**: Arghya Datta
- **Copyright**: Copyright © 2023 Arghya Datta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12743 (`arXiv:2206.12743v2`, `main-6.tex`, submitted `2022-06-25`, updated `2022-09-08`); published in *Research in Number Theory* (`2023-01-04`), DOI: https://doi.org/10.1007/s40993-022-00423-9
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the definitions, intermediate lemmas, propositions, contour-integral arguments, and main asymptotic theorems of `arXiv:2206.12743v2` (`main-6.tex`) inside `namespace Papers.arxiv_2206_12743` (exported via `Papers/arxiv_2206_12743.lean`).

- **Canonical carriers**: Finite fields are represented by `(F : Type*) [Field F] [Finite F]` with cardinality $q = \mathrm{Nat.card}\,F$; polynomials, monic degree slices, irreducible counts, factor multiplicities, Gamma functions, circle/interval integrals, and iterated complex derivatives use `Mathlib`, `TauCeti`, and `PaperLib` carriers directly (`Polynomial F`, `UniqueFactorizationMonoid.factors`, `Polynomial.monicPolysOfNatDegree`, `Polynomial.monicIrreducibleCount`, `Ring.multichoose`, `Complex.Gamma`, `circleIntegral`, `intervalIntegral`, `iteratedDeriv`).
- **Statement discrepancies (`## Formalization Notes`)**: Five standalone auxiliary statements in Section 4 (Proposition 4.3, Lemmas 4.4–4.6, and Proposition 4.7) omit ambient regime conditions from Theorem 1.2 (`q > 2`, `B ≥ 2`, `ξ(n) → ∞`, `ξ(n) log n ≤ k ≤ n / B`) that are used explicitly in their proofs; `## Formalization Notes` documents each item alongside compiling `ZMod 2` and `ZMod 3` counterexamples and the repaired signatures.

## Source-to-Lean Correspondence

| Source Item (`main-6.tex`) | Module | Key Declarations (`Papers.arxiv_2206_12743`) |
|:--- |:--- |:--- |
| Sec. 1.1 Notation (lines 147–155) | `Defs.lean` | `monicPolys`, `rootFreeMonicPolys`, `monicIrreducibles`, `monicIrreduciblesDegGe`, `rootFreeMonicPolysOfDegree`, `degGeMonicPolysOfDegree`, `polyBigOmega`, `monicOmegaCount`, `rootFreeMonicOmegaCount`, `degGeMonicOmegaCount` |
| Thm. 1.1 (lines 157–162 & 375–403) | `EulerCofactor.lean`, `SmallFactors.lean` | `monicEulerH`, `realMonicEulerH`, `two_pi_I_inv_mul_circleIntegral_sub_mul_cpow_div_pow`, `exists_abs_monicOmegaCount_div_sub_one_le`, `monicOmegaCount_asymptotic_small`, `monicOmegaCount_asymptotic_small_zmod_three` |
| Thm. 1.2 (lines 168–172 & 577–604) | `LargeFactors.lean` | `largeFactorConst`, `largeFactorConst_eq_mul_realRootFreeEulerH`, `largeFactorConst_pos`, `monicOmegaCount_asymptotic_large`, `monicOmegaCount_asymptotic_large_zmod_three` |
| Prop. 1.3 & Eq. (2.5) (lines 175–179 & 327–362) | `GenFun.lean`, `SelbergDelange.lean` | `monicOmegaMoment`, `exists_norm_rescaledHankelMainTerm_sub_le`, `exists_norm_monicOmegaMoment_sub_le`, `monicOmegaMoment_uniform_asymptotic`, `monicOmegaMoment_asymptotic` |
| Prop. 1.4 & App. B.1 (lines 180–184 & 645–724) | `EulerCofactor.lean`, `SelbergDelange.lean` | `rootFreeOmegaMoment`, `rootFreeEulerH`, `realRootFreeEulerH`, `analyticOnNhd_rootFreeEulerH`, `exists_norm_rootFreeOmegaMoment_sub_le`, `rootFreeOmegaMoment_uniform_asymptotic`, `rootFreeOmegaMoment_asymptotic` |
| Sec. 2.1 Eqs. (2.1)–(2.3) & Lemma 2.1 (lines 193–239) | `GenFun.lean`, `EulerCofactor.lean` | `polyZeta`, `monicOmegaGenFun`, `hasSum_monicOmegaMoment`, `hasProd_monicIrreducibles_monicOmegaGenFun`, `selbergDelangeRegion`, `monicOmegaCofactor`, `tendstoUniformlyOn_monicOmegaCofactor`, `differentiableOn_monicOmegaCofactor`, `monicOmegaGenFun_eq_polyZeta_cpow_mul_cofactor` |
| Fig. 1 & Lemma 2.2 (lines 241–295) | `ContourLemmas.lean` | `clockwiseHankelPowIntegral`, `clockwiseHankelPowIntegral_eq_sin_add_circle`, `exists_norm_clockwiseHankelPowIntegral_sub_neg_inv_Gamma_le` |
| Lemmas 3.1–3.3 & App. A (lines 365–374 & 606–641) | `ContourLemmas.lean` | `cos_sub_one_le_neg_sq_div_five`, `norm_one_sub_exp_I_mul_sq_le`, `cos_sub_one_le_and_norm_one_sub_exp_I_mul_sq_le`, `exists_circleArcIntegral_norm_cpow_sub_le`, `integral_sq_mul_exp_neg_mul_sq`, `exists_integral_sq_mul_exp_neg_le` |
| Sec. 4.1 $\mathcal{S}(j)$ & Lemma 4.1 (lines 459–468) | `Defs.lean` | `splitMonicPolysOfDegree`, `card_splitMonicPolysOfDegree`, `monicOmegaCount_eq_sum_range`, `monicOmegaCount_eq_sum_rootFreeMonicOmegaCount` |
| Lemma 4.2 & App. B.2 (lines 473–476 & 725–729) | `RootFreeEstimates.lean` | `exists_rootFreeMonicOmegaCount_le_of_pos`, `exists_eventually_rootFreeMonicOmegaCount_le` |
| Prop. 4.3 (lines 478–494) | `RootFreeEstimates.lean`, `ErrataCounterexamples.lean` | `headRootFreeSum`, `tailRootFreeSum`, `monicOmegaCount_eq_headRootFreeSum_add_tailRootFreeSum`, `exists_tailRootFreeSum_le`, `not_exists_tailRootFreeSum_le_without_upper_bound` |
| Lemma 4.4 & App. B.5 (lines 496–501 & 778–832) | `RootFreeEstimates.lean`, `CharacteristicTwoSharpness.lean` | `polyQ`, `polyQ_eq_sum_antidiagonal`, `exists_rootFreeMonicOmegaCount_shift_sub_le`, `not_exists_rootFreeMonicOmegaCount_shift_sub_le_zmod_two` |
| Lemma 4.5 & App. B.3 (lines 503–506 & 730–756) | `RootFreeEstimates.lean`, `CharacteristicTwoSharpness.lean` | `exists_rootFreeMonicOmegaCount_sub_polyQ_le`, `exists_eventually_rootFreeMonicOmegaCount_sub_polyQ_le`, `not_exists_rootFreeMonicOmegaCount_sub_polyQ_le_zmod_two` |
| Lemma 4.6 & App. B.4 (lines 507–512 & 757–777) | `RootFreeEstimates.lean`, `CharacteristicTwoSharpness.lean` | `exists_norm_iteratedDeriv_rootFreeEulerH_div_factorial_le`, `exists_norm_iteratedDeriv_rootFreeEulerH_le`, `exists_abs_polyQ_le`, `exists_abs_deriv_polyQ_le`, `not_exists_norm_iteratedDeriv_rootFreeEulerH_le_zmod_two`, `not_exists_abs_polyQ_le_zmod_two`, `not_exists_abs_deriv_polyQ_le_zmod_two` |
| Prop. 4.7 & Rem. 4.8 (lines 514–576) | `LargeFactors.lean`, `CharacteristicTwoApprox.lean`, `ErrataCounterexamples.lean` | `exists_sum_pow_mul_abs_polyQ_le`, `sum_pow_mul_polyQ_asymptotic`, `twisted_polyQ_sum_asymptotic`, `degGeThreePolyQ`, `exists_degGeMonicOmegaCount_three_zmod_two_sub_le`, `not_twisted_polyQ_sum_asymptotic_without_xi_tendsto`, `not_twisted_polyQ_sum_asymptotic_without_upper_bound` |

## Module Breakdown

| Module | Purpose |
|:--- |:--- |
| `Papers/arxiv_2206_12743/Defs.lean` | Polynomial sets, `polyBigOmega`, counting functions, odd–even convolution split, and `ZMod 2` / `ZMod 3` benchmarks |
| `Papers/arxiv_2206_12743/ContourLemmas.lean` | Clockwise Hankel contour asymptotic, circular arc/chord estimates, Gaussian integral, and complex multichoose bounds |
| `Papers/arxiv_2206_12743/GenFun.lean` | Moment polynomials, Cauchy coefficient extraction, polynomial zeta, generating series, and Euler products |
| `Papers/arxiv_2206_12743/EulerCofactor.lean` | Selberg–Delange regions, holomorphic co-factors $F_z(u)$ and $\widetilde{F}_z(u)$, and limiting Euler factors $H(z)$ and $h(z)$ |
| `Papers/arxiv_2206_12743/SelbergDelange.lean` | Rescaled Hankel evaluation and uniform complex moment asymptotics for $M_z(n)$ and $\widetilde{M}_z(n)$ |
| `Papers/arxiv_2206_12743/SmallFactors.lean` | Uniform small-factor Sathe–Selberg–Warlimont asymptotic (Theorem 1.1) and `ZMod 3` witness |
| `Papers/arxiv_2206_12743/RootFreeEstimates.lean` | Root-free upper bounds, head/tail split, `polyQ`, derivative bounds, and shifted saddle-point asymptotics |
| `Papers/arxiv_2206_12743/LargeFactors.lean` | Leading constant $C(q)$, twisted `polyQ` sum asymptotic (Proposition 4.7), main large-factor asymptotic (Theorem 1.2), and `ZMod 3` witness |
| `Papers/arxiv_2206_12743/CharacteristicTwoApprox.lean` | Degree-$\ge 3$ polynomial `degGeThreePolyQ`, saddle-point estimate, and $z = 4$ pole lower bounds over `ZMod 2` |
| `Papers/arxiv_2206_12743/CharacteristicTwoSharpness.lean` | Compiling `ZMod 2` counterexamples establishing necessity of $q > 2$ in Lemmas 4.4–4.6 |
| `Papers/arxiv_2206_12743/ErrataCounterexamples.lean` | Compiling `ZMod 3` counterexamples establishing necessity of $\xi(n) \log n \le k \le n / B$ in Propositions 4.3 and 4.7 |
| `Papers/arxiv_2206_12743.lean` | Public root umbrella re-exporting all modules of the formalization |
