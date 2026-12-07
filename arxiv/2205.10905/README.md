# Formalization of `arXiv:2205.10905v2` (*On the classification of UV completions of integrable $T \bar{T}$ deformations of CFT*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, exact algebraic and analytic identities,
integrable TBA plateaux classifications, and Lie-algebraic coset identifications from Changrim Ahn
and André LeClair, *On the classification of UV completions of integrable $T \bar{T}$ deformations
of CFT*, `arXiv:2205.10905v2`, published in JHEP08(2022)179
(`DOI: 10.1007/JHEP08(2022)179`).

All results are verified **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms and zero `sorry`. Six statement discrepancies identified in
the source LaTeX (`AhnAndreFINAL2.tex`) are documented with counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes). Figures 2 and 3 (`Fig2.jpg`, `AhnAndreFINAL2.tex:1566–1571`; `Fig3.jpg`,
`AhnAndreFINAL2.tex:1580–1587`) present empirical numerical TBA plots for $\mathrm{su}(3)$ at
$\hat{m} R = 10^{-7}$ and along RG trajectories rather than formal mathematical theorems.

## Source & Attribution

- **Title**: *On the classification of UV completions of integrable $T \bar{T}$ deformations of CFT*
- **Author(s)**: Changrim Ahn, André LeClair
- **Copyright**: Copyright © 2022 Changrim Ahn, André LeClair (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.10905 (`arXiv:2205.10905v2`); DOI: https://doi.org/10.1007/JHEP08(2022)179; JHEP08(2022)179
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [`Burgers.lean`](Papers/arxiv_2205_10905/Burgers.lean) | Sec. 1, Sec. 4.1 (`eqs. (408)–(425), (858)–(909)`) | `burgersEnergy_pde`, `uv_singularity_threshold`, `not_singularity_threshold_without_cIR`, `IsMasslessTBASolution`, `ttbar1_shifted_radius`, `ttbar1_reproduces_burgers`, `literal_twoPi_shift_ne_burgers_witness` |
| [`CDD.lean`](Papers/arxiv_2205_10905/CDD.lean) | Sec. 2, Sec. 3 (`eqs. (592)–(838)`) | `massiveCDD_{unitarity,crossing}`, `masslessSRL_{unitarity}`, `masslessSRL_even_not_unitary`, `cddT_logDeriv`, `cddF_logDeriv`, `cdd_coeff_matching`, `integral_kernelT`, `integral_kernelF`, `integral_kernelF_three_halves` |
| [`Cosets.lean`](Papers/arxiv_2205_10905/Cosets.lean) | Sec. 2, 4–6, App. A (`eqs. (688), (1888)–(1978)`) | `dualCoxeter_pos`, `lieDim_eq_dualCoxeter_add_one_mul_rank`, `wzwCentralCharge`, `gkoCosetCentralCharge_eq`, `gkoRelDim`, `gkoIrrelDim`, `gkoFsusySpin`, `parafermionCentralCharge_two_eq`, `unitaryMinimalCentralCharge_eq_gko_su2`, concrete $\mathrm{su}(2)/\mathrm{su}(3)/\mathrm{su}(4)/E_6/E_7/E_8$ evaluations |
| [`Plateaux.lean`](Papers/arxiv_2205_10905/Plateaux.lean) | Sec. 4.2, Sec. 6.2 (`eqs. (964)–(1090), (1349)`) | `IsPlateauxIR`, `IsPlateauxUV`, `cIR`, `cUV`, `cIR_lt_rank`, `cUVFromY_le_saturated`, `cIR_le_cUV_of_le`, `khatFromCDD_eq_of_Ioo`, `not_isPlateauxUV_saturated`, `cUV_diagonal_eq_parafermion`, `isPlateauxUV_add_of_const`, `isPlateauxUV_ade_iff` |
| [`IsingMajorana.lean`](Papers/arxiv_2205_10905/IsingMajorana.lean) | Sec. 5.1 (`eqs. (1108)–(1191)`) | `cIR_majorana_eq_gko`, `majorana_cdd_pairs_iff`, `cUV_majorana_diagonal`, `isPlateauxUV_majorana_minimal`, `cUV_majorana_minimal`, `not_isPlateauxUV_majorana_saturated`, `cUV_majorana_saturated`, `majorana_superShg_boundary_summary` |
| [`IsingE8.lean`](Papers/arxiv_2205_10905/IsingE8.lean) | Sec. 5.2, Fig. 1 (`eqs. (1200)–(1453)`) | `e8_lie_data`, `e8SpinMod30_lt_thirty_iff`, `two_sub_e8Inc_eq_cartan`, `e8Khat_half_int_iff`, `isPlateauxIR_e8`, `cIR_e8`, `isPlateauxUV_e8_minimal`, `cUV_e8_minimal`, `e8_minimal_coset_data`, `e8_saturated`, `e8_diagonal` |
| [`Su3.lean`](Papers/arxiv_2205_10905/Su3.lean) | Sec. 6.1, Table I (`eqs. (1472)–(1612)`) | `isPlateauxIR_su3_iff`, `cIR_su3`, `isPlateauxUV_su3_minimal`, `cUV_su3_minimal`, `cUV_su3_exceptional`, `not_isPlateauxUV_su3_two_two`, `cUV_su3_saturated_eq_wzw`, omitted `(0,2)/(2,0)` (`cUV = 6/5`) and `(0,1)/(1,0)` (`plasticNumber`, $x^3 - x - 1 = 0$) |
| [`Su4.lean`](Papers/arxiv_2205_10905/Su4.lean) | Sec. 6.2, Table II (`eqs. (1622)–(1733)`) | `su4_ir_coset_data`, `heptagonX8019_not_cubic_literal`, `heptagonal_rogers_identities`, all 16 Table II `(n_1, n_2, n_3)` cases across 12 $c_{\mathrm{UV}}$ blocks (`1, 9/7, 7/5, 11/7, 9/5, 13/7, 2, 11/5, 12/5, 13/5, 4, 5`), and omitted boundary-zero completions `(0,4,2)` (`3`), `(1,4,2)` (`17/5`), `(2,0,2)` (`19/5`), `(2,3,2)` (`21/5`) |
| [`SunGeneral.lean`](Papers/arxiv_2205_10905/SunGeneral.lean) | Sec. 6.3 (`eqs. (1770)–(1804)`) | `two_sub_anInc_eq_cartan`, `two_sub_anInc_mul_anKhatMin`, `rogersDilogarithm_cr_cocycle`, `isPlateauxIR_anXIR`, `cIR_anXIR` (`2n/(n+3)`), `isPlateauxUV_anXMin`, `cUV_anXMin` (`2n(2n+5)/((n+3)(n+4))`) for all $n \ge 1$ |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2205_10905'
lake exe axioms --module 'Papers.arxiv_2205_10905'
```

## Formalization Notes

All statements below refer to the compiled LaTeX source
`AhnAndreFINAL2.tex` (`arXiv:2205.10905v2`). Each discrepancy is
repaired cleanly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with an explicit counterexample witness on canonical real/complex/matrix carriers.

1. **Missing $c_{\mathrm{IR}}$ factor in the UV singularity threshold** (`AhnAndreFINAL2.tex:424`, Section 1):
   - *Compiled source statement*: States that for $\alpha < 0$ and $c_{\mathrm{IR}} > 0$, the ground-state energy develops a square-root singularity when $R^2 < 2\pi |\alpha| / 3$, omitting $c_{\mathrm{IR}}$.
   - *Sharp repair*: From eqs. (409) and (421), the discriminant $1 - \frac{2\pi h}{3} c_{\mathrm{IR}} = 1 + \frac{2\pi \alpha c_{\mathrm{IR}}}{3 R^2}$ is negative if and only if $R^2 < \frac{2\pi |\alpha| c_{\mathrm{IR}}}{3}$ (`Papers.arxiv_2205_10905.uv_singularity_threshold`).
   - *Counterexample*: At $c_{\mathrm{IR}} = 1/2$, $\alpha = -1$, and $R = \sqrt{\pi/2}$, we have $R^2 < 2\pi |\alpha| / 3$ while $1 - 2\pi (-\alpha / R^2) c_{\mathrm{IR}} / 3 = 1/3 > 0$ (`Papers.arxiv_2205_10905.not_singularity_threshold_without_cIR`).

2. **Missing odd-spin condition in the massless CDD unitarity relation** (`AhnAndreFINAL2.tex:632–650`, eqs. (632)–(633) and (648), Section 2):
   - *Compiled source statement*: Writes $S^{RL}_{ab}(\theta) = \exp\bigl(i \sum_{s \ge 1} \hat{g}_s^{ab} e^{s\theta} / 2\bigr)$ and $S^{LR}_{ab}(\theta) = \exp\bigl(-i \sum_{s \ge 1} \hat{g}_s^{ab} e^{-s\theta} / 2\bigr)$ summing over all $s \ge 1$ and asserts $S^{RL}(\theta) S^{RL}(\theta + i\pi) = S^{LR}(\theta) S^{LR}(\theta + i\pi) = 1$.
   - *Sharp repair*: Crossing/unitarity holds when all active coupling indices $s$ are odd, matching eqs. (380) and (748) (`Papers.arxiv_2205_10905.masslessSRL_unitarity`, `masslessSLR_unitarity`, `masslessSRLTsum_unitarity`, `masslessSLRTsum_unitarity`).
   - *Counterexample*: With a single even-spin coupling $s = 2$ and $\hat{g}_2 = 1$, $S^{RL}(0) S^{RL}(i\pi) = \exp(i) \neq 1$ (`Papers.arxiv_2205_10905.masslessSRL_even_not_unitary`).

3. **Sign-periodicity restriction on the $F_\gamma$ kernel integral** (`AhnAndreFINAL2.tex:827–833`, eq. (828), Section 3):
   - *Compiled source statement*: States $-i \int_{-\infty}^{\infty} \frac{d\theta}{2\pi}\, \partial_\theta \log F_\gamma(\theta) = +1$ for $\gamma > 0$ and $-1$ for $\gamma < 0$.
   - *Sharp repair*: For $\sin(\pi\gamma) \neq 0$, the exact integral equals $+1$ when $\sin(\pi\gamma) > 0$ and $-1$ when $\sin(\pi\gamma) < 0$ (`Papers.arxiv_2205_10905.integral_kernelF`), agreeing with $\pm 1$ on $\gamma \in (0, 1)$ and $(-1, 0)$ (`integral_kernelF_pos_Ioo`, `integral_kernelF_neg_Ioo`).
   - *Counterexample*: At $\gamma = 3/2 > 0$, $\sin(3\pi/2) = -1 < 0$ gives $\int_{\mathbb{R}} \frac{\mathrm{kernelF}(3/2, \theta)}{2\pi}\, d\theta = -1$ (`Papers.arxiv_2205_10905.integral_kernelF_three_halves`).

4. **Spurious $2\pi$ factor in the shifted TBA radius for pure $T\bar{T}_1$** (`AhnAndreFINAL2.tex:902–908`, eqs. (902) and (907), Section 4.1):
   - *Compiled source statement*: Writes $\tilde{R} = R - 2\pi \alpha_1 E_0(R)$ and $E_0(R) = -\pi c_{\mathrm{IR}} / (6(R - 2\pi \alpha_1 E_0(R)))$.
   - *Sharp repair*: Since the convolution $(G \star L)(\theta) = \int_{-\infty}^\infty G(\theta - \theta') L(\theta')\, d\theta' / (2\pi)$ already divides by $2\pi$, substituting $G^{RL}_{ab}(\theta) = -\tfrac{1}{2} \alpha_1 \hat{m}_a \hat{m}_b e^\theta$ into eqs. (866)–(868) and (880) gives $\tilde{R} = R - \alpha_1 E_0(R)$ (`Papers.arxiv_2205_10905.ttbar1_shifted_radius`), whose physical branch reproduces the Burgers energy `burgersEnergy` (`Papers.arxiv_2205_10905.ttbar1_reproduces_burgers`).
   - *Counterexample*: Any solution of the literal $2\pi$-shifted quadratic equation with $c_{\mathrm{IR}} \neq 0$ and $\alpha_1 \neq 0$ differs from `burgersEnergy cIR α₁ R` (`Papers.arxiv_2205_10905.literal_twoPi_shift_ne_burgers`), explicitly witnessed at $c_{\mathrm{IR}} = \alpha_1 = R = 1$ (`Papers.arxiv_2205_10905.literal_twoPi_shift_ne_burgers_witness`).

5. **Sign typo in the first heptagonal cubic polynomial for $\hat{x}_1 \approx 0.8019$** (`AhnAndreFINAL2.tex:1679–1684`, eq. (1682), Section 6.2):
   - *Compiled source statement*: Pairs $\hat{x}_1 = 0.8019$ with the cubic $x^3 - 2x^2 - x + 1 = 0$.
   - *Sharp repair*: $\hat{x}_1 = (2\cos(\pi/7))^{-1} \approx 0.8019377$ solves $x^3 + 2x^2 - x - 1 = 0$ (`Papers.arxiv_2205_10905.heptagonX8019_cubic_eq`), whereas $-\hat{x}_1$ and $\hat{x}_2 = 2\cos(\pi/7) + 2\cos(2\pi/7) - 1 \approx 2.2469796$ solve $x^3 - 2x^2 - x + 1 = 0$ (`neg_heptagonX8019_cubic_eq`, `heptagonX22469_cubic_eq`).
   - *Counterexample*: Evaluating the literal polynomial at $\hat{x}_1 = (2\cos(\pi/7))^{-1}$ gives $\hat{x}_1^3 - 2\hat{x}_1^2 - \hat{x}_1 + 1 < 0$ (`Papers.arxiv_2205_10905.heptagonX8019_not_cubic_literal`).

6. **Omitted solutions in the $\mathrm{su}(3)$ Table I and $\mathrm{su}(4)$ Table II classifications**:
   - *$\mathrm{su}(3)$ Table I* (`AhnAndreFINAL2.tex:1595–1612`, Section 6.1): Across $(n_1, n_2) \in \{0,1,2\}^2$, Table I omits $(0,2)$ and $(2,0)$ (each uniquely solved by $\hat{x}_1 = \hat{x}_2 = 1$ with $c_{\mathrm{UV}} = 6/5$: `Papers.arxiv_2205_10905.isPlateauxUV_su3_zero_two_iff`, `isPlateauxUV_su3_two_zero_iff`, `cUV_su3_minimal`), as well as $(0,1)$ and $(1,0)$ (uniquely solved by the plastic constant $p^3 - p - 1 = 0$ with $4/5 < c_{\mathrm{UV}} < 6/5$: `isPlateauxUV_su3_zero_one_iff`, `isPlateauxUV_su3_one_zero_iff`, `cIR_su3_lt_cUV_plastic_lt_minimal`).
   - *$\mathrm{su}(4)$ Table II* (`AhnAndreFINAL2.tex:1678, 1695–1733`, Section 6.2): Alongside the tabulated boundary-zero cases $(2,2,2)$ ($c_{\mathrm{UV}} = 4$) and $(2,4,2)$ ($c_{\mathrm{UV}} = 5$), the grid $(n_1,n_2,n_3)$ admits four additional boundary-zero rational UV completions: `(0, 4, 2)` ($c_{\mathrm{UV}} = 3$, `cUV_su4_zero_four_two`), `(1, 4, 2)` ($c_{\mathrm{UV}} = 17/5$, `cUV_su4_one_four_two`), `(2, 0, 2)` ($c_{\mathrm{UV}} = 19/5$, `cUV_su4_two_zero_two`), and `(2, 3, 2)` ($c_{\mathrm{UV}} = 21/5$, `cUV_su4_two_three_two`), together with their uniqueness characterizations on the non-zero components (`su4_zero_four_two_rows02`, `su4_one_four_two_rows02`, `su4_two_zero_two_row1`, `su4_two_three_two_row1`) and proofs that no strictly positive finite plateaux solution exists (`not_isPlateauxUV_su4_*`).
