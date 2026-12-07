# Perfect Partitions of a Random Set of Integers (`arXiv:2210.00656`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Boris Pittel, *"Perfect partitions of a random set of integers"* (`arXiv:2210.00656`, `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using Mathlib, `TauCeti`, and `PaperLib` canonical carriers (`namespace Papers.arxiv_2210_00656`).

## Formalization Notes

The notes below record intermediate display and proof-step adjustments made while formalizing Boris Pittel, *"Perfect partitions of a random set of integers"* (`arXiv:2210.00656`, `main.tex`). None of these discrepancies affects the validity of the paper's main theorems (`Theorem \ref{main}`, `Theorem \ref{second}`, `Theorem \ref{newthm1}`, `Theorem \ref{newthm2}`), each of which holds under the adjusted intermediate bounds.

### 1. Missing Factor $\nu^\nu$ in Intermediate Combinatorial Sum `\eqref{coeff2}`

- **Source location**: Section 3, Part (I), `main.tex`, lines 413–418 (`\eqref{coeff2}`).
- **Printed display**:
  $$
  \sum_{\text{even } a \le 0} [\zeta^{-a\nu}] \sum_{\text{even } r \in [4, 2(\nu - 1)]} r \mathcal{F}_r(\zeta)
  = 2\left(1 - \frac{1}{\nu}\right) - 2(\nu - 1)^\nu - 2(\nu - 1)(-1)^\nu.
  $$
- **Note**: In evaluating $\frac{2}{\nu}\sum_{j=0}^{\nu-1} (\nu - 1)\left(\frac{1 - z_j^\nu}{1 - z_j}\right)^\nu$ at the root of unity $z_0 = 1$, the term $\frac{1 - z_0^\nu}{1 - z_0}$ evaluates to $\nu$ rather than $1$, so the first term carries a factor $\nu^\nu$ and simplifies to $2(\nu - 1)\nu^{\nu - 1}$ rather than $2(1 - 1/\nu)$.
- **Formal counterexample**: [`sum_tupleRange_admissibleEvenTuples_ne_coeff2_display_three`](Papers/arxiv_2210_00656/Combinatorics.lean#L1434-L1438) in [Combinatorics.lean](Papers/arxiv_2210_00656/Combinatorics.lean) proves at $\nu = 3$ that the true spread sum over admissible even zero-sum tuples equals $24$, whereas the printed formula evaluates to $-\frac{32}{3}$.
- **Formalization**: [`sum_tupleRange_admissibleEvenTuples`](Papers/arxiv_2210_00656/Combinatorics.lean) proves the exact identity $2(\nu - 1)\nu^{\nu - 1} - 2(\nu - 1)^\nu - 2(\nu - 1)(-1)^\nu$ for all $\nu \ge 2$. Note that line 422 (`\eqref{M=}`) uses the corrected first term $2(\nu - 1)\nu^{\nu - 1}$, yielding the paper's exact total $\mathcal{M} = 2\nu^{\nu - 1}$ (`sum_firstMomentGap_admissibleEvenTuples`, `sum_admissibleLineLength`).

### 2. Omitted Factor $\nu$ in Second-Moment Local Quadratic Expansion

- **Source location**: Section 4, `main.tex`, lines 1201, 1205, 1207, and 1212.
- **Printed display (line 1201)**:
  $$
  \mathbb{E}\bigl[f(\mathbf{x}, X)\overline{f(\mathbf{x}', X)}\bigr]
  = \nu^2 - \frac{\mathbb{E}[X^2]}{2M^2}\bigl(\|\boldsymbol{\xi}(\mathbf{x})\|^2 + \|\boldsymbol{\eta}(\mathbf{x}')\|^2\bigr)
  + O\bigl(\|\boldsymbol{\xi}(\mathbf{x})\|^3 + \|\boldsymbol{\eta}(\mathbf{x}')\|^3\bigr),
  $$
  followed on lines 1205, 1207, and 1212 by substituting $\|\boldsymbol{\xi}(\mathbf{x})\|^2 = (M\nu)^2\|\mathbf{x} - \mathbf{x}(t)\|^2$ without the factor $\nu$.
- **Note**: Summing $(\xi_\alpha(\mathbf{x}) - \eta_\beta(\mathbf{x}'))^2$ over all $\alpha, \beta \in [\nu]$ when $\sum_\alpha \xi_\alpha(\mathbf{x}) = \sum_\beta \eta_\beta(\mathbf{x}') = 0$ equals $\nu(\|\boldsymbol{\xi}(\mathbf{x})\|^2 + \|\boldsymbol{\eta}(\mathbf{x}')\|^2)$ rather than $\|\boldsymbol{\xi}(\mathbf{x})\|^2 + \|\boldsymbol{\eta}(\mathbf{x}')\|^2$. Thus the quadratic coefficient in line 1201 is missing a factor of $\nu$ (as are the resulting exponents on lines 1205, 1207, and 1212).
- **Formal counterexample**: [`not_doubleSum_unscaled_quad_witness_three`](Papers/arxiv_2210_00656/CylinderGeometry.lean#L202-L272) in [CylinderGeometry.lean](Papers/arxiv_2210_00656/CylinderGeometry.lean) constructs an explicit family at $\nu = 3, M = 2$ with $\boldsymbol{\xi}(t) = (t, -t, 0)$ and $\boldsymbol{\eta} = 0$, proving that the difference from the unscaled display has norm at least $\frac{1}{4} t^2$ on $(0, \frac{1}{10})$ and therefore admits no $O(t^3)$ cubic remainder bound.
- **Formalization**: [`norm_doubleSum_uniformIccCharFun_div_sub_le`](Papers/arxiv_2210_00656/CylinderGeometry.lean#L154-L197) proves the exact expansion with the corrected quadratic coefficient $-\frac{\nu c_M}{2}(\|\boldsymbol{\xi}\|^2 + \|\boldsymbol{\eta}\|^2)$ and an explicit $O(\|\boldsymbol{\xi}\|_3^3 + \|\boldsymbol{\eta}\|_3^3)$ error bound. Line 1217 of `main.tex` subsequently uses the intended Gaussian exponent $-\frac{c_M n}{2\nu}\rho^2$ (matching $\rho = M\nu\|\mathbf{x}-\mathbf{x}(t)\|$ under the corrected factor $\nu$).

### 3. Single-Pair Peripheral Contraction Threshold `\eqref{prov}` vs Second-Moment Threshold

- **Source location**: Section 4, `main.tex`, lines 1080–1088 and 1161–1170 (`\eqref{per}`, `\eqref{prov}`), invoked at lines 1281–1286.
- **Printed claim**: The peripheral bound `\eqref{per}` holds *"provided that $\lim \frac{n}{\log M} > \frac{2(\nu-1)}{\log\frac{1}{1-\nu^{-2}}}$"* (line 1169), derived from bounding a single pair $(\alpha,\beta)$ on $D_\varepsilon$ by $1 - \varepsilon\nu^2$ with $\varepsilon \in (0, \nu^{-2})$ (lines 1082–1088), and is subsequently applied at line 1286 down to the smaller threshold $\lim \frac{n}{\log M} > \frac{2(\nu-1)}{\log[(1 - 2\nu^{-2})^{-1}]}$.
- **Note**: Bounding only one pair $(\alpha,\beta)$ gives a contraction factor at best $(1 - \varepsilon)^n$ with $\varepsilon < \nu^{-2}$, which fails to absorb $M^{2(\nu-1)}$ throughout the theorem's range
  $$
  \frac{2(\nu-1)}{\log[(1 - 2\nu^{-2})^{-1}]} < \lim \frac{n}{\log M} \le \frac{2(\nu-1)}{\log[(1 - \nu^{-2})^{-1}]}.
  $$
  (Moreover, even above `\eqref{prov}`, `\eqref{per}` requires choosing $\varepsilon \in (0, \nu^{-2})$ sufficiently close to $\nu^{-2}$ rather than holding for an arbitrary $\varepsilon \in (0, \nu^{-2})$ as introduced at line 1080.)
- **Formal counterexample**: [`not_singlePair_prov_witness_three`](Papers/arxiv_2210_00656/SecondMomentPeripheral.lean#L1115-L1159) in [SecondMomentPeripheral.lean](Papers/arxiv_2210_00656/SecondMomentPeripheral.lean) exhibits $\nu = 3$ and $M(n) = \lfloor \exp(n/20)\rfloor + 1$, showing that $\lim \frac{n}{\log M} = 20$ satisfies `secondMomentThreshold 3 < 20` (the hypothesis of `Theorem \ref{second}` and `Theorem \ref{newthm2}`), yet violates `\eqref{prov}` ($20 < \frac{4}{\log(9/8)}$) and forces $(1 - \varepsilon)^n M(n)^4 \to \infty$ for every $\varepsilon < 1/9$.
- **Formalization**: Using the $2 \times 2$ cross-difference identity for $\nu \ge 2$, [`exists_two_pairs_norm_charFun_le_of_not_mem_coarsePairRegion`](Papers/arxiv_2210_00656/SecondMomentPeripheral.lean) shows that any large reduced coordinate outside `coarsePairRegion` forces **two** distinct cross pairs $(\alpha,\beta)$ to contract simultaneously, giving [`norm_covKernel_le_of_not_mem_coarsePairRegion`](Papers/arxiv_2210_00656/SecondMomentPeripheral.lean) with factor $\nu^2 (1 - 2\nu^{-2}(1 - \eta))$. This proves `\eqref{per}` ([`tendsto_setIntegral_sdiff_secondMomentCentralSet_div`](Papers/arxiv_2210_00656/SecondMomentPeripheral.lean)) across the entire claimed threshold $\lim \frac{n}{\log M} > \frac{2(\nu-1)}{\log[(1 - 2\nu^{-2})^{-1}]}$ of `Theorem \ref{second}` and `Theorem \ref{newthm2}`.

## Source & Attribution

- **Title**: *Perfect partitions of a random set of integers*
- **Author(s)**: Boris Pittel
- **Copyright**: Copyright © 2026 Boris Pittel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00656 (`arXiv:2210.00656v1`); DOI: https://doi.org/10.1017/jpr.2026.10086; Journal of Applied Probability (Rank #76)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Ordered partitions of `[n]` into `ν` nonempty parts (`OrderedSetPartition n ν`) bridge directly to surjections `Fin n → Fin ν` (`OrderedSetPartition.equivSurjection`) and Mathlib's `Finpartition` (`OrderedSetPartition.toFinpartition`). Independent uniform weights on `{1, …, M} ⊆ ℤ` are modeled via `Measure.pi` over `ProbabilityTheory.uniformOn (Set.Icc (1 : ℤ) M)` (`uniformIccMeasure`, `uniformIccPiMeasure`). Second-moment probability bounds use Cantelli's inequality from `PaperLib.Probability.Concentration.Cantelli`.
- **Unconditional extensions proved beyond the paper's statements**:
  1. `Theorem \ref{main}` in `main.tex` assumes $M = \exp(O(n))$; our formalization establishes both `Theorem \ref{main}` and `Theorem \ref{newthm1}` assuming only $M(n) \to \infty$ (covering also sub-exponential $M(n)$ with $n / \log M(n) \to \infty$, witnessed at $M(n) = n + 1$ in `supercritical_firstMoment_witness_atTop_three`).
  2. `main.tex` (lines 115, 269–272) conjectures that $\mathbb{E}[Z_n] \to \infty$ also holds at the boundary transitions $\kappa = 2$ ($\nu = 3$) and $\kappa = 2(\nu - 1)$ ($\nu \ge 3$). Our first-moment analysis proves these boundary cases unconditionally (`tendsto_expectation_perfectPartitionCount_div_asymptotic_unrestricted`, `exists_exp_le_expectation_perfectPartitionCount_boundary`, `tendsto_expectation_perfectPartitionCount_atTop_boundary`, `boundary_firstMoment_witness_three`), because at the integer transition of the discrete peripheral exponent the adjacent integer terms share the same subdominant scale.
  3. In the second moment, `SecondMoment.lean` establishes both the paper's lower bound $(1 - \delta)^2 / ((1 - \delta)^2 + \nu^2)$ and the sharper Cantelli bound $(1 - \delta)^2 / ((1 - \delta)^2 + \nu^2 - 1)$.
- **Source paper's open range**: For $\nu \ge 4$ and $\lim \frac{n}{\log M} \in \bigl(\frac{2}{\log \nu}, \frac{2}{\eta(\nu)}\bigr)$, the asymptotic behavior of $\mathbb{E}[Z_n]$ remains open in the paper itself (`main.tex`, lines 115, 274) and is left open here.
- **Formalization notes**: Three intermediate display/step discrepancies found in `main.tex` (with compiling counterexamples and adjusted formulations) are documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2210_00656.lean](Papers/arxiv_2210_00656/) | Umbrella re-export of all modules below |
| [Defs.lean](Papers/arxiv_2210_00656/Defs.lean) | `OrderedSetPartition`, `IsPerfectPartition`, `perfectPartitionCount`, `uniformIccPiMeasure`, moments, `secondMomentCoeff`, `partDiffCoord`, `perfectCharKernel`, `uniformIccCharFun` |
| [Combinatorics.lean](Papers/arxiv_2210_00656/Combinatorics.lean) | First- and second-moment admissible tuple enumeration (`Lemma \ref{lem1.6}`, `L^* = 2\pi\nu^{\nu-1/2}`) |
| [ModularLimit.lean](Papers/arxiv_2210_00656/ModularLimit.lean) | Acan's uniform modular divisibility limit `ℙ(ν ∣ ∑ X_j) → ν⁻¹` and `(1 + ν^2)⁻¹ < ν⁻¹` |
| [IntegralFormulas.lean](Papers/arxiv_2210_00656/IntegralFormulas.lean) | Fourier integral formulas for `Z_n`, `𝔼[Z_n]`, and `𝔼[Z_n^2]` (`Lemma \ref{newlem1}`) |
| [PhaseThresholds.lean](Papers/arxiv_2210_00656/PhaseThresholds.lean) | Critical root `criticalEta`, `secondMomentThreshold`, scale growth, and `expScaleSeq` |
| [CharFunBounds.lean](Papers/arxiv_2210_00656/CharFunBounds.lean) | Reduced coordinates, sine/quadratic bounds, and Cauchy–Schwarz estimate (`Lemma \ref{lem2.5}`) |
| [CylinderGeometry.lean](Papers/arxiv_2210_00656/CylinderGeometry.lean) | Shift cylinders, third-order kernel Taylor expansions, Householder Gaussian sandwich bounds |
| [CentralAsymptotics.lean](Papers/arxiv_2210_00656/CentralAsymptotics.lean) | First-moment central-union Gaussian asymptotic and boundary-touching cylinder bounds |
| [PeripheralEstimate.lean](Papers/arxiv_2210_00656/PeripheralEstimate.lean) | Pivot-`μ` shear Jacobian `M^(ν-1) ν^(ν-2)` and non-asymptotic peripheral bounds (`Lemma \ref{lem2.55}`) |
| [PeripheralRegimes.lean](Papers/arxiv_2210_00656/PeripheralRegimes.lean) | Subcritical vanishing and supercritical three-regime + unrestricted peripheral bounds |
| [SecondMomentPeripheral.lean](Papers/arxiv_2210_00656/SecondMomentPeripheral.lean) | Two-pair peripheral contraction down to `secondMomentThreshold ν` and local tail bounds |
| [SecondMomentCentral.lean](Papers/arxiv_2210_00656/SecondMomentCentral.lean) | Second-moment central pair asymptotics and marginal upper bound |
| [FirstMoment.lean](Papers/arxiv_2210_00656/FirstMoment.lean) | `Theorem \ref{main}`, `Theorem \ref{newthm1}`, Markov vanishing, boundary resolution, witnesses |
| [SecondMoment.lean](Papers/arxiv_2210_00656/SecondMoment.lean) | `Theorem \ref{second}`, `Theorem \ref{newthm2}`, Cantelli concentration, modular comparison, witnesses |

## Paper-to-Lean Correspondence

| Paper Location (`main.tex`) | Mathematical Content | Lean Declarations |
|:--- |:--- |:--- |
| Sec. 1 (L93–102) | Ordered partitions, perfect partitions, `Z_n`, `ν ∣ ∑ X_j` | `OrderedSetPartition`, `IsPerfectPartition`, `perfectPartitionCount`, `dvd_sum_of_isPerfectPartition`, `iIndepFun_eval_uniformIccPiMeasure` (`Defs.lean`) |
| Sec. 1 `Theorem \ref{main}` (L108–114) | First-moment phase transition (`subcritical` `→ 0`, `supercritical` exp. large) | `tendsto_expectation_perfectPartitionCount_zero_of_subcritical`, `exists_exp_le_expectation_perfectPartitionCount` (`FirstMoment.lean`) |
| Sec. 1 Boundary Conj. (L115, L270–272) | Exponential growth at `κ = 2` (`ν = 3`) and `κ = 2(ν - 1)` (`ν ≥ 3`) | `exists_exp_le_expectation_perfectPartitionCount_boundary`, `tendsto_expectation_perfectPartitionCount_atTop_boundary` (`FirstMoment.lean`) |
| Sec. 1 `Theorem \ref{second}` (L117–119) | Second-moment threshold & exponential `Z_n` with `liminf P ≳ (1 + ν^2)⁻¹` | `exists_exp_liminf_prob_perfectPartitionCount_ge`, `exists_exp_eventually_prob_perfectPartitionCount_ge` (`SecondMoment.lean`) |
| Sec. 1 Acan Remark (L119–120, L1052–1055) | Uniform modular limit `P(ν ∣ ∑ X_j) → ν⁻¹` and `(1 + ν^2)⁻¹ < ν⁻¹` | `abs_measureReal_dvd_sum_sub_inv_le`, `tendsto_measureReal_dvd_sum_uniformOn_uniform`, `inv_one_add_sq_lt_inv` (`ModularLimit.lean`); `liminf_prob_perfectPartitionCount_ge_lt_limsup_dvd_sum` (`SecondMoment.lean`) |
| Sec. 2 `Lemma \ref{newlem1}` (L122–151) | `\eqref{new1}`, `\eqref{new1.5}`, `\eqref{new1.51}` Fourier formulas | `perfectPartitionCount_eq_integral_of_pos`, `integral_perfectPartitionCount_eq_complex`, `integral_sq_perfectPartitionCount_eq_complex` (`IntegralFormulas.lean`) |
| Sec. 3 `Theorem \ref{newthm1}` (L245–260) | Exact Gaussian asymptotic `\eqref{?}` & `c_M → 1/3` | `tendsto_secondMomentCoeff`, `tendsto_expectation_perfectPartitionCount_div_asymptotic`, `tendsto_expectation_perfectPartitionCount_div_limit_form`, `tendsto_expectation_perfectPartitionCount_div_asymptotic_unrestricted` (`FirstMoment.lean`) |
| Sec. 3 `Lemma \ref{lem1.6}` (L285–434) | Enumeration of admissible lines (`∑ L(k) = 2π ν^(ν - 3/2)`) | `sum_firstMomentGap_admissibleEvenTuples`, `sum_admissibleLineLength` (`Combinatorics.lean`) |
| Sec. 3 `Lemma \ref{lem2.5}` (L450–562) | Characteristic function bounds & `\eqref{star2}` | `norm_uniformIccCharFun_le_min`, `sq_norm_integral_perfectCharKernel_le_split`, `exists_nat_sq_norm_integral_perfectCharKernel_le` (`CharFunBounds.lean`) |
| Sec. 3 `Lemma \ref{lem2.55}` (L566–810) | Peripheral decomposition `D = D₁ ∪ D₂`, shear Jacobian, `\eqref{3.501}` | `det_coordShear`, `exists_integral_peripheralSetD1_le`, `exists_integral_peripheralSetD2_le` (`PeripheralEstimate.lean`); `exists_eventually_integral_peripheralSetD_le_{top,mid,bot}` (`PeripheralRegimes.lean`) |
| Sec. 3 Part (III) (L813–968) | Disjoint cylinders `C_k` & Gaussian cylinder asymptotic | `disjoint_shiftCylinder_even_mul_pi`, `cylAsymptoticTerm` (`CylinderGeometry.lean`); `tendsto_centralUnion_div_firstMomentAsymptotic` (`CentralAsymptotics.lean`) |
| Sec. 4 `Theorem \ref{newthm2}` (L1043–1292) | Subcritical `P(Z_n > 0) → 0`, two-pair contraction, `L^* = 2π ν^(ν - 1/2)`, Cantelli bound | `tendsto_prob_perfectPartitionCount_pos_zero_of_subcritical` (`FirstMoment.lean`); `sum_secondMomentLineLength` (`Combinatorics.lean`); `tendsto_setIntegral_sdiff_secondMomentCentralSet_div` (`SecondMomentPeripheral.lean`); `eventually_setIntegral_secondMomentCentralSet_le` (`SecondMomentCentral.lean`); `limsup_integral_sq_div_sq_integral_le`, `liminf_prob_perfectPartitionCount_ge_cantelli`, `liminf_prob_perfectPartitionCount_ge_mul_expectation` (`SecondMoment.lean`) |
