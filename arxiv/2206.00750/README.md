# Formalization of *A Hidden Signal in Hofstadter's $H$ Sequence*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statements in Rodrigo Angelo, *"A hidden signal in Hofstadter's $H$ sequence"* (`arXiv:2206.00750v1`, `hofstadter_h.ver4.tex`) where the compiled text differs from what holds under standard assumptions, together with the Lean counterexamples and amended theorems under `namespace Papers.arxiv_2206_00750`.

---

### 1. Degree $d = 5$ generalized Hofstadter sequence $H_5$

- **Compiled source location (`arXiv:2206.00750v1`)**: Section 1, Theorem 1.2 (lines 256–262); Section 8, lines 972–985 and line 1007.
- **Note**:
  Theorem 1.2 states that for $2 \le d \le 5$, the numbers $\alpha H_d(n) \bmod 1$ converge to a non-uniform, absolutely continuous distribution when $\alpha$ is the positive real root of $x^d + x = 1$. In Section 8 (line 972), the text describes $\alpha_5 \in (0, 1)$ (solving $x^5 + x = 1$) as a root of $x^3 - x - 1 = 0$ and claims that $\|\alpha_5 j_k\| \to 0$ for the associated generalized Narayana recurrence $j_k = \mathrm{genNarayana}\,5\,k$.

  In fact,
  $$x^5 + x - 1 = (x^2 - x + 1)(x^3 + x^2 - 1),$$
  and since $x^2 - x + 1 > 0$ on $\mathbb{R}$, the root $\alpha_5 \in (0, 1)$ satisfies $\alpha_5^3 + \alpha_5^2 - 1 = 0$, whereas its reciprocal $\alpha_5^{-1}$ is the Pisot root of $x^3 - x - 1 = 0$. The remaining roots of $x^5 + x - 1$ include the two primitive sixth roots of unity $\frac{1 \pm i\sqrt{3}}{2}$ of modulus $1$, which enter the recurrence $j_{k+5} = j_{k+4} + j_k$ with nonzero weight: the difference sequence $c_k := j_{k+3} - j_{k+1} - j_k$ satisfies $c_{k+3} = -c_k$ with $c_0 = j_3 - j_1 - j_0 = 4 - 2 - 1 = 1$, so $c_{6t} = 1$ for all $t \in \mathbb{N}$. Consequently $\|\beta j_k\| \to 0$ implies $\|\beta\| \le \lim_{t \to \infty}(\|\beta j_{6t+3}\| + \|\beta j_{6t+1}\| + \|\beta j_{6t}\|) = 0$, hence $\beta \in \mathbb{Z}$. By Theorems 4.2 and 4.4, $\beta H_5(n) \bmod 1$ is uniformly distributed (Haar measure) on `UnitAddCircle` for every irrational $\beta$, including $\beta = \alpha_5$.
- **Lean counterexample ([`LowDegreeHofstadter.lean`](Papers/arxiv_2206_00750/LowDegreeHofstadter.lean))**:
  - `not_root_plasticPoly_genNarayanaRoot_five`: `(genNarayanaRoot 5) ^ 3 - genNarayanaRoot 5 - 1 ≠ 0`
  - `tendsto_empiricalCircleMeasure_hofstadterSeq_five_root_haar`: `Tendsto (empiricalCircleMeasure (fun n ↦ genNarayanaRoot 5 * (hofstadterSeq 5 n : ℝ))) atTop (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure)`
- **Amended theorems ([`LowDegreeHofstadter.lean`](Papers/arxiv_2206_00750/LowDegreeHofstadter.lean), [`GeneralizedHofstadter.lean`](Papers/arxiv_2206_00750/GeneralizedHofstadter.lean))**:
  - `genNarayanaRoot_five_cubic`: `(genNarayanaRoot 5) ^ 3 + (genNarayanaRoot 5) ^ 2 - 1 = 0`
  - `tendsto_distToInt_genNarayana_five_iff`: `Tendsto (fun k ↦ Real.distInt (β * (genNarayana 5 k : ℝ))) atTop (𝓝 0) ↔ ∃ z : ℤ, β = (z : ℝ)`
  - `tendsto_empiricalCircleMeasure_hofstadterSeq_five_haar`: universal Haar equidistribution for every irrational $\beta$
  - `hofstadterSeq_low_degree_nonuniform_and_ac` ($d \in \{2, 3, 4\}$) and `hofstadterSeq_haar_of_eq_five_or_ge_six` ($d = 5$ or $d \ge 6$)

---

### 2. Rational multipliers in the $\mathbb{Z}[\alpha]$ extension of Corollary 6.3

- **Compiled source location (`arXiv:2206.00750v1`)**: Section 6, Corollary 6.3 (lines 841–845).
- **Note**:
  Corollary 6.3 states that the limit measure of $\alpha H(n) \bmod 1$ is absolutely continuous and adds: *"This still holds if $\alpha$ is replaced by a number in $\mathbb{Z}[\alpha]$."* However, Lemma 6.1 assumes that the multiplier is irrational. Since $\mathbb{Z} \subseteq \mathbb{Z}[\alpha]$, rational integers $\beta \in \mathbb{Z}[\alpha]$ (for instance $\beta = 1$) satisfy $\beta H(n) \bmod 1 \equiv 0$, yielding the Dirac probability measure $\delta_0$, which is singular with respect to Haar measure.
- **Lean counterexample ([`AbsoluteContinuity.lean`](Papers/arxiv_2206_00750/AbsoluteContinuity.lean))**:
  - `one_mem_adjoin_narayanaRoot`: `(1 : ℝ) ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ)`
  - `tendsto_empiricalCircleMeasure_hofstadterH_one`: `Tendsto (empiricalCircleMeasure (fun n ↦ (1 : ℝ) * (hofstadterH n : ℝ))) atTop (𝓝 (Measure.dirac (0 : UnitAddCircle)).toProbabilityMeasure)`
  - `not_absolutelyContinuous_dirac_zero_haarAddCircle`: `¬ ((Measure.dirac (0 : UnitAddCircle) : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle)`
- **Amended theorems ([`AbsoluteContinuity.lean`](Papers/arxiv_2206_00750/AbsoluteContinuity.lean))**:
  - `absolutelyContinuous_limitMeasure_hofstadterH_of_mem_adjoin`: assumes both `β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ)` and `Irrational β`
  - `absolutelyContinuous_limitMeasure_hofstadterH_of_irrational`: establishes absolute continuity and bounded Radon--Nikodym derivative for every irrational $\beta \in \mathbb{R}$

---

### 3. Off-by-one ceiling formula for $d = 2$

- **Compiled source location (`arXiv:2206.00750v1`)**: Section 8, lines 941, 951, and 953.
- **Note**:
  Section 8 writes the closed formula $G(n) = \lceil n / \phi \rceil$ for the $d = 2$ sequence ($H_2(1) = 1$, $H_2(n) = n - H_2(H_2(n-1))$ for $n > 1$) and applies it in lines 951 and 953. At $n = 2$, $H_2(2) = 2 - H_2(H_2(1)) = 1$, whereas $\lceil 2 / \varphi \rceil = 2$. The exact closed formula valid for all $n \in \mathbb{N}$ (with `hofstadterSeq 2 0 = 0`) is $H_2(n) = \lfloor (n + 1) / \varphi \rfloor$. Using the floor identity gives $\varphi H_2(n) = n + 1 - \varphi \{ (n + 1) / \varphi \}$, which preserves the stated step-function limit law for $\varphi^{-1} H_2(n) \bmod 1$ via equidistribution of $(n + 1) / \varphi \bmod 1$.
- **Lean counterexample ([`LowDegreeHofstadter.lean`](Papers/arxiv_2206_00750/LowDegreeHofstadter.lean))**:
  - `hofstadterSeq_two_at_two`: `hofstadterSeq 2 2 = 1`
  - `ceil_two_div_goldenRatio`: `Nat.ceil ((2 : ℝ) / Real.goldenRatio) = 2`
  - `hofstadterSeq_two_ne_ceil`: `hofstadterSeq 2 2 ≠ Nat.ceil ((2 : ℝ) / Real.goldenRatio)`
- **Amended theorems ([`LowDegreeHofstadter.lean`](Papers/arxiv_2206_00750/LowDegreeHofstadter.lean))**:
  - `hofstadterSeq_two_eq_floor`: `hofstadterSeq 2 n = Nat.floor (((n : ℝ) + 1) / Real.goldenRatio)` for all $n \in \mathbb{N}$
  - `tendsto_empiricalCircleMeasure_hofstadterSeq_two_goldenInv`: proves weak convergence of $\varphi^{-1} H_2(n) \bmod 1$ to `goldenInvLimitMeasure` directly from the floor formula

---

### 4. Nonzero constant term $P(0) \ne 0$ in Theorem 8.1

- **Compiled source location (`arXiv:2206.00750v1`)**: Section 8, Theorem 8.1 (lines 994–1005).
- **Note**:
  The forward direction of Theorem 8.1 states that if $P \in \mathbb{Z}[x]$ is monic and irreducible with splitting field $K \hookrightarrow \mathbb{C}$, $a_n$ is a nonzero integer sequence satisfying the linear recurrence of characteristic polynomial $P$, and $\alpha \in \mathbb{R}$ satisfies $\|\alpha a_n\| \to 0$, then $\alpha \in K$ is fixed by every big automorphism of $K / \mathbb{Q}$. When $P(x) = x$ (whose constant term vanishes), $K = \mathbb{Q}$ and the sequence $a_0 = 1$, $a_{n+1} = 0$ satisfies $a_{n+1} = 0$ (so `SatisfiesMonicRecurrence X a` holds) and $\alpha a_n = 0$ for all $n \ge 1$; hence $\|\alpha a_n\| \to 0$ holds for every $\alpha \in \mathbb{R}$, including $\alpha = \sqrt{2} \notin \mathbb{Q} = K$. Adding the hypothesis $P(0) \ne 0$ ensures that every root of $P$ is nonzero and at least one conjugate has modulus at least $1$.
- **Lean counterexample ([`GaloisRecurrence.lean`](Papers/arxiv_2206_00750/GaloisRecurrence.lean))**:
  - `erratum_alpharecurence_X_counterexample`: verifies that $P = \text{Polynomial.X}$ is monic and irreducible over $\mathbb{Q}$ with splitting field $K = \mathbb{Q}$, $a_0 = 1$, $a_{n+1} = 0$ satisfies `SatisfiesMonicRecurrence X a` and $\|\sqrt{2}\,a_n\| \to 0$, and yet no element of $\mathbb{Q}$ embeds as $\sqrt{2}$ in $\mathbb{C}$.
- **Amended theorem ([`GaloisRecurrence.lean`](Papers/arxiv_2206_00750/GaloisRecurrence.lean))**:
  - `mem_splittingField_and_fixed_of_tendsto_distToInt`: includes `(hP0 : P.coeff 0 ≠ 0)` and establishes $\alpha \in K$ fixed by all `IsBigGaloisAut P σ`.

## Source & Attribution

- **Title**: *A hidden signal in Hofstadter's $H$ sequence*
- **Author(s)**: Rodrigo Angelo
- **Copyright**: Copyright © 2022 Rodrigo Angelo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.00750 (`arXiv:2206.00750v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Lean Entrypoint**: [`Papers/arxiv_2206_00750.lean`](Papers/arxiv_2206_00750/) (`namespace Papers.arxiv_2206_00750`)
- **Axioms**: All declarations in `Papers/arxiv_2206_00750/` depend exclusively on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Documented Discrepancies

Every compiled mathematical definition, lemma, proposition, theorem, corollary, and proof in `arXiv:2206.00750v1` is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`UnitAddCircle`, `AddCircle.haarAddCircle`, `fourier`, `MeasureTheory.ProbabilityMeasure`, `TauCeti.Probability.empiricalMeasure`, `TauCeti.IsPisot`, `Polynomial.HasFullSymmetricGaloisGroup`, `Real.distInt`, `Real.IsEquidistributedModOne`, `PaperLib.Algebra.LinearRecurrence.Basic`), with the following documented boundaries:

1. **Formalization notes (`## Formalization Notes`)**: Four statements in `arXiv:2206.00750v1` require correction/qualification, each accompanied in Lean by an explicit counterexample and amended theorem (see [Formalization Notes](#formalization-notes)):
   - **Degree $d = 5$ (Theorem 1.2, lines 256–262; Section 8, lines 972–985, 1007)**: $\alpha_5$ solves $x^3 + x^2 - 1 = 0$ rather than $x^3 - x - 1 = 0$, and $H_5$ satisfies $\|\beta j_k\| \to 0 \iff \beta \in \mathbb{Z}$, so $\beta H_5(n) \bmod 1$ converges to Haar measure on `UnitAddCircle` for every irrational $\beta$ (including $\alpha_5$). Non-uniformity holds for $d \in \{2, 3, 4\}$, while both $d = 5$ and $d \ge 6$ are universally Haar-equidistributed.
   - **Corollary 6.3 ($\mathbb{Z}[\alpha]$ extension, lines 841–845)**: $\beta \in \mathbb{Z}[\alpha]$ requires the standing assumption `Irrational β`; for $\beta = 1 \in \mathbb{Z}[\alpha]$, the empirical distributions collapse to the Dirac mass $\delta_0$, which is not absolutely continuous with respect to Haar measure.
   - **Degree $d = 2$ closed formula (Section 8, lines 941, 951, 953)**: $H_2(2) = 1 \ne 2 = \lceil 2 / \varphi \rceil$; the exact identity for all $n \in \mathbb{N}$ is $H_2(n) = \lfloor (n + 1) / \varphi \rfloor$.
   - **Theorem 8.1 (lines 994–1005)**: The forward conclusion requires $P(0) \ne 0$; for $P(x) = x$, $K = \mathbb{Q}$, $a_0 = 1$, $a_{n+1} = 0$, and $\alpha = \sqrt{2}$, we have $\|\alpha a_n\| \to 0$ even though $\sqrt{2} \notin \mathbb{Q}$.
2. **Conditional and unproved remarks in the source**:
   - **Remark 6.5 (Ulam sequence)**: Formalized conditionally as `absolutelyContinuous_limitMeasure_ulam_conditional`, assuming linear growth and irrationality of the signal parameter just as stated in the paper.
   - **Section 6–7 open conjectures & numerical heuristics**: The paper's conjectures that the limit measure $\mu$ for $\beta \in \mathbb{Q}[\alpha]$ is never uniform (verified at $\beta = \alpha$), that its Fourier coefficients decay like $|n|^{-1.47}$, that its density is continuous yet nowhere differentiable (Conjecture 6.4), and that the Ulam sequence has positive density are open problems/empirical observations in the source and are not asserted as theorems.

## Module Map

| Source Section / Results | Module (`Papers.arxiv_2206_00750`) | Key Declarations |
|---|---|---|
| §1, §3, §4, §8 Definitions & greedy base | [`Defs.lean`](Papers/arxiv_2206_00750/Defs.lean) | `hofstadterSeq`, `hofstadterH`, `genNarayana`, `narayana`, `greedyBase`, `replacementSeq`, `replacementSeqNat`, `IsMildSignature`, `empiricalCircleMeasure`, `weylSum`, `tendsto_haarAddCircle_iff_isEquidistributedModOne` |
| §4 Theorems 4.1–4.2, Lemma 4.3, Theorem 4.4 | [`ReplacementWeyl.lean`](Papers/arxiv_2206_00750/ReplacementWeyl.lean) | `weylSum_replacementSeq_recurrence`, `tendsto_weylSum_replacementSeq_of_summable`, `tendsto_weylSum_replacementSeq_zero_of_not_tendsto`, `tendsto_probabilityMeasure_of_forall_fourier_tendsto` |
| §3 Lemmas 3.1–3.2, Narayana signal ring | [`HofstadterNarayana.lean`](Papers/arxiv_2206_00750/HofstadterNarayana.lean) | `hofstadterSeq_eq_replacementSeq`, `hofstadterH_eq_replacementSeq`, `narayanaRoot`, `exp_decay_distInt_narayana_of_mem_adjoin`, `tendsto_distInt_narayana_iff`, `summable_distInt_narayana_iff` |
| §4 Corollaries 4.5–4.7 & $m$-copy remark | [`HofstadterSignals.lean`](Papers/arxiv_2206_00750/HofstadterSignals.lean) | `tendsto_empiricalCircleMeasure_hofstadterH`, `tendsto_empiricalCircleMeasure_hofstadterH_haar_of_notMem`, `tendsto_empiricalCircleMeasure_hofstadterH_div_nat`, `tendsto_mod_hofstadterH`, `exists_min_nat_mul_mem_adjoin_int`, `hofstadterH_limitMeasure_mul_copies` |
| §5 Propositions 5.1–5.2 & dyadic formula | [`AdditionalApplications.lean`](Papers/arxiv_2206_00750/AdditionalApplications.lean) | `digitSum`, `base2To3`, `moserDeBruijn`, `fibToBinary`, `factorialSum`, `weylSum_two_pow_replacementSeq` |
| §5 Proposition 5.3 (smooth factorial signals) | [`FactorialDistribution.lean`](Papers/arxiv_2206_00750/FactorialDistribution.lean) | `tendsto_empiricalCircleMeasure_factorialSum_inv_exp`, `not_tendsto_empiricalCircleMeasure_factorialSum_exp` |
| §6 Lemma 6.1, Remark 6.2, Cor. 6.3, Rem. 6.5 | [`AbsoluteContinuity.lean`](Papers/arxiv_2206_00750/AbsoluteContinuity.lean) | `absolutelyContinuous_of_linear_growth_bounded_fibers`, `rnDeriv_le_of_linear_growth_bounded_fibers`, `absolutelyContinuous_limitMeasure_hofstadterH_of_irrational`, `tendsto_empiricalCircleMeasure_hofstadterH_one`, `absolutelyContinuous_limitMeasure_ulam_conditional` |
| §7 Fiber & hill/valley structure | [`FiberStructure.lean`](Papers/arxiv_2206_00750/FiberStructure.lean) | `card_fiber_hofstadterH_eq_one_or_two`, `measure_eq_narayanaRoot_mul_haar_of_subset_valley`, `measure_eq_two_mul_narayanaRoot_mul_haar_of_subset_hill`, `absolutelyContinuous_limitMeasure_hofstadterH` |
| §8 Theorems 8.1–8.2, note #4, remarks | [`GaloisRecurrence.lean`](Papers/arxiv_2206_00750/GaloisRecurrence.lean) | `SatisfiesMonicRecurrence`, `IsBigGaloisAut`, `mem_splittingField_and_fixed_of_tendsto_distToInt`, `erratum_alpharecurence_X_counterexample`, `exists_nz_int_mul_tendsto_distToInt_of_fixed_big`, `isIntegral_of_mem_recurrenceSignalSubring`, `isIntegral_adjoin_inv_of_mem_recurrenceSignalSubring`, `unitTailSeq`, `mem_recurrenceSignalSubring_iff_unitTail`, `mem_recurrenceSignalSubring_X_sub_two_iff` |
| §8 Examples 8.3–8.4 | [`RecurrenceExamples.lean`](Papers/arxiv_2206_00750/RecurrenceExamples.lean) | `sexticCyclotomicPoly`, `example_sextic_cyclotomic_recurrence`, `quarticBiquadraticPoly`, `example_quartic_biquadratic_recurrence` |
| §8 Proposition 8.6 (Rouché root counting) | [`TrinomialRoots.lean`](Papers/arxiv_2206_00750/TrinomialRoots.lean) | `narayanaCharPoly`, `outsideUnitRoots`, `exists_nonreal_outsideUnitRoots`, `two_le_card_outsideUnitRoots`, `tendsto_card_outsideUnitRoots_div` |
| §8 Proposition 8.7 ($S_n$ Galois group) | [`TrinomialGalois.lean`](Papers/arxiv_2206_00750/TrinomialGalois.lean) | `narayanaTrinomial`, `narayanaFactor`, `hasFullSymmetricGaloisGroup_narayanaTrinomial`, `hasFullSymmetricGaloisGroup_narayanaFactor` |
| §8 Low-degree cases $d \in \{1, 2, 5\}$ | [`LowDegreeHofstadter.lean`](Papers/arxiv_2206_00750/LowDegreeHofstadter.lean) | `hofstadterSeq_one_eq`, `hofstadterSeq_two_eq_floor`, `goldenInvLimitMeasure`, `goldenAdjoinLimitMeasure`, `tendsto_empiricalCircleMeasure_hofstadterSeq_two_nonuniform_iff`, `tendsto_empiricalCircleMeasure_hofstadterSeq_five_haar` |
| §8 Quartic case $d = 4$ | [`HofstadterDegreeFour.lean`](Papers/arxiv_2206_00750/HofstadterDegreeFour.lean) | `isPisot_genNarayanaRoot_four_inv`, `tendsto_distToInt_genNarayana_four_iff`, `absolutelyContinuous_limitMeasure_hofstadterSeq_four_of_irrational`, `tendsto_empiricalCircleMeasure_hofstadterSeq_four_nonuniform` |
| §8 Thm. 8.5 & Prop. 8.8 ($d \ge 6$) | [`HighDegreeHofstadter.lean`](Papers/arxiv_2206_00750/HighDegreeHofstadter.lean) | `closure_isBigGaloisAut_eq_top`, `tendsto_distToInt_genNarayana_iff_mem_range_intCast`, `tendsto_empiricalCircleMeasure_hofstadterSeq_haar_of_ge_six` |
| §1 Theorems 1.1 & 1.2 (repaired) | [`GeneralizedHofstadter.lean`](Papers/arxiv_2206_00750/GeneralizedHofstadter.lean) | `hofstadterH_limitMeasure_nonuniform_at_root`, `hofstadterH_alphadist`, `hofstadterSeq_low_degree_nonuniform_and_ac`, `hofstadterSeq_haar_of_eq_five_or_ge_six`, `hofstadterSeq_all_degrees_summary` |
