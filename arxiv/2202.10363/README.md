# Performance of Dense Wireless Networks in 5G and Beyond Using Stochastic Geometry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Reza Aghazadeh Ayoubi and Umberto Spagnolini, *Performance of dense
wireless networks in 5G and beyond using stochastic geometry*, `arXiv:2202.10363v1` (`cs.IT`,
`eess.SP`, `math.IT`), strictly inside `namespace Papers.arxiv_2202_10363` under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Mathematical Fidelity

This formalization covers all analytical models, derivations, asymptotic limits, statistical
characterizations, and multipath MRC outage results of `arXiv:2202.10363v1` (Sections 2–5 and
Appendices A–C), using canonical upstream carriers (`ℂ`, `IsPoissonRandomMeasure`, `shotNoise`,
`Complex.tricomiIncompleteGamma`, `stableMeasure`, `ProbabilityTheory.gaussianReal`, and
`Real.besselJ 0`). Sections reporting numerical simulations and Matlab figures
(`Content/NumericalResults.tex` plots and the empirical curves in Sections 4–5) are reflected via
the underlying analytical service-probability, disk-averaging (`avgServiceProb_eq_ball_average`),
and crossover (`omegaBar`) formulas rather than numerical plot outputs.

For the Section 3 `h > 0` characteristic-function derivations (`Content/CF.tex`), the closed-form
`\bar{β}^{2α}` / `\bar{β}^2` expressions (`psiUcylACell`, `psiUcylAContinuum`, `psiUCASectored`,
`psiUCAContinuum`, and `psiPointAntenna`) specialize to constant fading `Measure.dirac βSq`, while
exact general-fading identities keeping the fading expectation inside
(`charFun_losInterference_cellGrid_eq_general`, `charFun_losInterference_disk_eq_general`,
`charFun_losInterference_disk_eq_charFun_fading`, `charFun_losInterference_ucaSectored_eq_general`,
`charFun_losInterference_ucaContinuum_eq_general`, and `charFun_losInterference_point_eq_general`),
together with their `*_of_nonneg` generalizations handling `u = 0` fading atoms and vanishing
antenna gains and finite-disk `b`-unrestricted versions (`*_of_finiteDisk`), are proved alongside
them. Full-plane (`R_max = ∞`) shot noise diverges almost surely at `b = 1`
(`ae_losInterferenceENNReal_eq_top_of_b_eq_one`, `not_integrable_min_pathLossKernel_one_top`,
`not_integrableOn_Ioi_r_div_sq_add_sq_one`), confirming why unbounded-domain formulas require `1 < b`.
The failure of the paper's general-fading `h > 0` moment formulas on non-constant fading laws,
together with all compiled source discrepancies across Sections 3–5 and Appendices B–C, is
documented with adjusted formulations and concrete counterexample / disproof theorems in
`## Formalization Notes`.

## Module Map

- [Papers/arxiv_2202_10363/](Papers/arxiv_2202_10363/): Directory containing all 14 submodules of
  the `Papers_arxiv_2202_10363` library target (`Defs`, `IncompleteGammaIntegral`,
  `CampbellCharacteristic`, `CharacteristicFunction`, `DiskCharacteristic`, `UcylAErrata`,
  `FadingMomentErrata`, `ArrayCases`, `ContinuumUCACases`, `GroundStableCases`, `HeightAnalysis`,
  `CharacterizationSeries`, `Characterization`, `MultipathMRC`).
- [Defs.lean](Papers/arxiv_2202_10363/Defs.lean): UCA (`Real.besselJ 0`), ULA (Dirichlet kernel
  continuously extended across removable singularities, including `|sin θ - sin θ₀| = 2`),
  point (`pointGain`), and UcylA array gains, planar marked-PPP shot-noise interference
  (`shotNoise`), conditional and disk-averaged service probabilities, `cAlpha`,
  `regularizedLowerGamma`, mean power gains, and `α`-stable dispersion.
- [IncompleteGammaIntegral.lean](Papers/arxiv_2202_10363/IncompleteGammaIntegral.lean): Appendix A (`Append_1.tex`)
  singularity-cancellation integral `∫₀^T (1 - exp(i μ t)) / t^(α+1) dt` in terms of
  `regularizedLowerGamma` and its `Ioi 0` stable-law improper integral (`P(-α, -i μ T) → 1`).
- [CampbellCharacteristic.lean](Papers/arxiv_2202_10363/CampbellCharacteristic.lean): Section 2–3 unconditional and
  disk-averaged service probabilities (`avgServiceProb_eq_ball_average`), truncation-radius
  antitonicity, Kingman `min |I| 1` integrability, `b`-unrestricted finite-disk Campbell formulas
  (`*_of_finiteDisk`), full-plane `b = 1` divergence (`ae_losInterferenceENNReal_eq_top_of_b_eq_one`),
  Campbell characteristic functional on `ℂ × ℝ`, and radial change-of-variables lemmas.
- [CharacteristicFunction.lean](Papers/arxiv_2202_10363/CharacteristicFunction.lean): Section 3.1 repaired cell-discretized
  UcylA characteristic functions (`psiUcylACell`) matched to `charFun (P.map I)` for both general
  positive and nonnegative fading (`charFun_losInterference_cellGrid_eq_general`,
  `charFun_losInterference_cellGrid_eq_general_of_nonneg`) and constant fading
  (`charFun_losInterference_cellGrid_eq_psiUcylACell`,
  `charFun_losInterference_cellGrid_eq_psiUcylACell_of_nonneg`).
- [DiskCharacteristic.lean](Papers/arxiv_2202_10363/DiskCharacteristic.lean): Section 3.1 continuum-azimuth and
  continuum-radius UcylA characteristic functions on `‖z‖ ≤ Rmax` (`psiUcylAContinuum`) matched to
  `charFun (P.map I)` for general nonnegative fading (`charFun_losInterference_disk_eq_general`,
  `charFun_losInterference_disk_eq_charFun_fading`, and `b`-unrestricted
  `charFun_losInterference_disk_eq_charFun_fading_of_finiteDisk`) and constant fading.
- [UcylAErrata.lean](Papers/arxiv_2202_10363/UcylAErrata.lean): Disproofs under standard Lean axioms
  of the Section 3.1 `\tilde{G}²` mismatch, negative-frequency substitution `CF.tex:27`, doubled
  `-2π λ R_max²` prefactor, `|ω|` symmetry failures, and `eq:PgUcylA` bisector/shifted-gain
  mismatches.
- [FadingMomentErrata.lean](Papers/arxiv_2202_10363/FadingMomentErrata.lean): Counterexamples via
  `twoPointFading` (`(1/2) δ_1 + (1/2) δ_9`) under standard Lean axioms disproving the Section 3
  `h > 0` general-fading moment formulas (`eq:CFUcylA`, `eq:PgUcylA`, `eq:PGUcylAAssymptotic`,
  `eq:CFUCA_h>0`, `eq:PGUCASummation`, `eq:PGUCAAsymptotic`, and `eq:CFpoint_antenna_h>0`).
- [ArrayCases.lean](Papers/arxiv_2202_10363/ArrayCases.lean): Section 3.2 UCA periodicity, planar azimuth gain maps,
  half-line radial Campbell integration, and finite-sector UCA characteristic function
  (`psiUCASectored`, plus general-fading `charFun_losInterference_ucaSectored_eq_general` and
  `*_of_nonneg` generalizations for `0 ≤ βSq` and arbitrary sector gains).
- [ContinuumUCACases.lean](Papers/arxiv_2202_10363/ContinuumUCACases.lean): Section 3.2 continuum-azimuth UCA and
  single-element point-antenna characteristic functions (`h > 0`) for general and constant fading
  (`charFun_losInterference_ucaContinuum_eq_general`, `charFun_losInterference_point_eq_general`,
  `charFun_losInterference_pointGain_eq_psiPointAntenna`, and `*_of_nonneg` generalizations),
  `h → 0⁺` skewed-stable limit, and disproofs of the paper's `|ω|` sectored and point-antenna
  formulas.
- [GroundStableCases.lean](Papers/arxiv_2202_10363/GroundStableCases.lean): Section 3.2 ground-plane (`h = 0`) sector and
  continuum UCA interference laws identified with `TauCeti.Probability.stableMeasure` and their
  convolution closure.
- [HeightAnalysis.lean](Papers/arxiv_2202_10363/HeightAnalysis.lean): Section 3.3 repaired mean aggregated interference
  `meanLosInterferenceUCA`, Campbell first-moment verification `expectation_losInterference_uca_eq`,
  `b = 1` half-line radial divergence `not_integrableOn_Ioi_r_div_sq_add_sq_one`,
  height/density monotonicity, received user power (`eq:UserPower`), and disproof of the negative
  `eq:MeanInterf` formula.
- [CharacterizationSeries.lean](Papers/arxiv_2202_10363/CharacterizationSeries.lean): Section 4 entire Taylor series
  `Ξ(α, ω)`, `sectorMeanPowerGain_eq_sectoredMeanPowerGain`, series identification
  `charFun_losInterference_ucaSectored_eq_exp_xiSeries` (for `0 ≤ βSq` and arbitrary `Gc`),
  ground-plane `h → 0⁺` limit (`Re(Ξ) < 0`), shift separation `Ξ'`, and interference variance `σ_h²`.
- [Characterization.lean](Papers/arxiv_2202_10363/Characterization.lean): Section 4 explicit finite-`h` Gaussian cubic
  remainder bound (`norm_charFun_ucaSectored_sub_gaussianReal_le` for `0 ≤ βSq` and arbitrary `Gc`),
  standardized `h → ∞` Gaussian CLT limit, two-regime Gaussian–stable mixture
  (`xiApproxMixture`, `psiApproxDecomposable`), series-term exponent disproof, complex crossover
  disproof, and sharp modulus crossover `ω̄`.
- [MultipathMRC.lean](Papers/arxiv_2202_10363/MultipathMRC.lean): Section 5 & Appendices B–C NLOS single-bounce reflected
  path geometry, MRC Rayleigh-quotient optimality over arbitrary and selection combiners, MRC outage
  event equivalences with additive noise and dynamic blockage, product characteristic function,
  denominator and spurious-`\sigma` counterexamples, and Appendix C `‖psiAugmented‖ > 1`
  disproof.

## Formalization Notes

The notes below record compiled source-statement discrepancies identified during formalization of
Reza Aghazadeh Ayoubi and Umberto Spagnolini, *Performance of dense wireless networks in 5G and
beyond using stochastic geometry* (`arXiv:2202.10363v1`), together with the adjusted formulations and
concrete counterexample / disproof theorems formalized under standard Lean axioms in
`namespace Papers.arxiv_2202_10363`.

### Summary of Repaired Source Discrepancies

1. **Effective directional gain square in `eq:Sum_interf_UcylA` and `eq:Campbell` (`Content/CF.tex:11, 25`)**
   - *Source text*: Defines `\tilde{G}(R_i, \phi_i) = G_c^2(\phi_i) G_v^2(\theta_i)` (`CF.tex:11`)
     and writes `\tilde{G}^2` inside both the aggregated interference sum (`eq:Sum_interf_UcylA`,
     `CF.tex:7`) and the sector Campbell integral (`eq:Campbell`, `CF.tex:25`, which also writes
     `\bar{\phi}_k` instead of `\Phi_k`), squaring the gain twice to `(G_c G_v)^4` instead of
     `(G_c G_v)^2` as required by the received amplitude model (`eq:LOSInterfAmplitude`).
   - *Formal disproof & repair*: `Papers.arxiv_2202_10363.erratum_tildeG_square_discrepancy`
     (`UcylAErrata.lean`) verifies the mismatch; `pathLossKernel` (`Defs.lean`) uses the true power
     gain `(G p.1) ^ 2`, and `charFun_losInterference_sector_eq_campbell` (`CampbellCharacteristic.lean`)
     proves the repaired sector Campbell formula.

2. **Unsigned radial substitution `t = ω / (r² + h²)^b` (`Content/CF.tex:27` vs `CF.tex:30`)**
   - *Source text*: Sets `t = ω (r² + h²)^{-b}` at `CF.tex:27` without `|ω|`, which gives `t < 0`
     for negative frequencies `ω < 0`, contradicting the positive integration domain `(0, |ω| / h^{2b})`
     restored immediately below at `CF.tex:30`.
   - *Formal disproof & repair*: `Papers.arxiv_2202_10363.erratum_cf27_negative_omega_substitution`
     (`UcylAErrata.lean`) certifies `ω / (r² + h²)^b < 0` alongside `0 < |ω| / (r² + h²)^b`;
     `radial_substitution_annulus` and `radial_substitution_Ioi` (`CampbellCharacteristic.lean`)
     use `t = |ω| / (r² + h²)^b`.

3. **Outer truncation prefactor `-2π λ R_max²` in `eq:CFUcylA` (`Content/CF.tex:44`)**
   - *Source text*: Prints `exp(-2π λ R_max²)` outside the incomplete-gamma factor, giving double
     the planar disk area `π R_max²`. As a result, `Ψ_paper(ω) → exp(-π λ R_max²) < 1` as
     `ω → 0⁺`, contradicting `charFun μ 0 = 1` and continuity of characteristic functions.
   - *Formal disproof & repair*: `Papers.arxiv_2202_10363.erratum_cfUcylA_prefactor_disproof`
     (`UcylAErrata.lean`) proves `Ψ_paper(ω) ≠ charFun (P.map I) ω` for small `ω > 0`. The
     amended definitions `psiUcylACell` (`CharacteristicFunction.lean`) and `psiUcylAContinuum`
     (`DiskCharacteristic.lean`) use `exp(-π λ R_max²)` and match Campbell's theorem exactly in
     `charFun_losInterference_cellGrid_eq_psiUcylACell` and
     `charFun_losInterference_disk_eq_psiUcylAContinuum`.

4. **Sign-erasing `|ω|` in `P(-α, -j |ω| ...)` and `exp(j |ω| ...)` (`Content/CF.tex:48, 61, 113, 117, 156`)**
   - *Source text*: Uses `|ω|` instead of signed `ω` inside the regularized lower incomplete gamma
     argument and exponential in `eq:PgUcylA` (`CF.tex:48`), `eq:PGUcylAAssymptotic` (`CF.tex:61`),
     `eq:PGUCASummation` (`CF.tex:113`), `eq:PGUCAAsymptotic` (`CF.tex:117`), and
     `eq:CFpoint_antenna_h>0` (`CF.tex:156`). This breaks Hermitian symmetry
     `Ψ(-ω) = conj(Ψ(ω))` and can violate `‖Ψ(ω)‖ ≤ 1` for `ω < 0`.
   - *Formal disproof & repair*: `UcylAErrata.lean` and `ContinuumUCACases.lean` commit disproofs
     under standard Lean axioms:
     - `Papers.arxiv_2202_10363.erratum_pgUcylA_abs_omega_not_hermitian`:
       `‖psiUcylACellAbsOmega ... (-1)‖ < ‖psiUcylACellAbsOmega ... 1‖` (cannot be a `charFun`).
     - `Papers.arxiv_2202_10363.erratum_cfUcylA_abs_omega_not_charFun`:
       `psiUcylAContinuumAbsOmega ... (-1) = psiUcylAContinuumAbsOmega ... 1` with strictly
       positive imaginary part (cannot be a `charFun`).
     - `Papers.arxiv_2202_10363.erratum_pgUCASummation_abs_omega_not_charFun`:
       `1 < ‖psiUCASectoredAbsOmega 1 (1 / 2) 2 1 1 (fun _ ↦ 1) (-1)‖` (violates `‖charFun μ ω‖ ≤ 1`).
     - `Papers.arxiv_2202_10363.erratum_cfPointAntenna_abs_omega_not_charFun`:
       `1 < ‖psiPointLOS 1 (1 / 2) 2 1 1 (-1)‖` (violates `‖charFun μ ω‖ ≤ 1`).
     The repaired functions `pgUcylACell`, `pgUcylAContinuum`, `pgUCASectored`, `pgUCAContinuum`,
     and `psiPointAntenna` keep signed `ω` in `-i ω β² G² / (h² + r²)^b` and match `charFun (P.map I)`.

5. **Bisector evaluation and shifted second-term gain in `eq:PgUcylA` (`Content/CF.tex:48, 53`)**
   - *Source text*: Writes `P(-α, -j |ω| ξ(\bar{ρ}_m, Φ_k)) - P(-α, -j |ω| ξ(\bar{ρ}_{m+1}, Φ_k))`
     where `ξ(r, φ) = \tilde{G}^2(r, φ) \bar{β}^2 / (h^2 + r^2)^b` (`CF.tex:53`). Relative to
     `CF.tex:40, 42`, this evaluates the radial denominators at cell bisectors `\bar{ρ}_m,
     \bar{ρ}_{m+1}` instead of ring boundary endpoints `ρ_m, ρ_{m+1}` (breaking the telescoping
     cancellation against `exp(-π λ R_max²)`), and evaluates the second term's gain at `\bar{ρ}_{m+1}`
     instead of keeping cell `(k, m)`'s constant gain `\tilde{G}^2(\bar{ρ}_m, Φ_k)`.
   - *Formal disproof & repair*: `UcylAErrata.lean` formalizes both disproofs under standard Lean
     axioms:
     - `Papers.arxiv_2202_10363.erratum_pgUcylA_bisector_disproof`: proves
       `‖psiUcylACellPaperBisector ... ω‖ → exp(2π) > 1` as `ω → 0⁺`, violating `‖charFun μ ω‖ ≤ 1`.
     - `Papers.arxiv_2202_10363.erratum_pgUcylA_shifted_gain_disproof`: proves
       `‖psiUcylACellPaperShiftedGain ... ω‖ → exp(-π) < 1` as `ω → 0⁺`, contradicting
       `charFun μ 0 = 1`.
     The repaired `pgUcylACell` (`CharacteristicFunction.lean`) uses ring boundary endpoints
     `ρ m.castSucc, ρ m.succ` with cell-constant gain `Gcell k m`.

6. **Non-constant fading moment separation in Section 3 `h > 0` CF formulas (`Content/CF.tex:40–64, 109–117, 151–156`)**
   - *Source text*: Claims `eq:CFUcylA`, `eq:PgUcylA`, `eq:PGUcylAAssymptotic`, `eq:CFUCA_h>0`,
     `eq:PGUCASummation`, `eq:PGUCAAsymptotic`, and `eq:CFpoint_antenna_h>0` for general iid fading
     `|\beta_i|^2` with `\bar{β}^{2α} = \mathbb{E}[|\beta|^{2α}]` factored outside and
     `\bar{β}^2 = \mathbb{E}[|\beta|^2]` placed inside `P(-α, ...)` / `exp(...)`. Because
     `u ↦ u^α` (`α ∈ (0, 1)`) is strictly concave, any non-constant positive fading law has
     `\bar{β}^{2α} < (\bar{β}^2)^α` by Jensen's inequality; consequently, even with signed `ω` and
     ring boundaries, the UCA and point-antenna formulas converge to
     `exp(π λ h² (1 - \bar{β}^{2α} / (\bar{β}^2)^α)) > 1` as `ω → 0⁺`, and the cell-grid and
     continuum UcylA disk formulas likewise disagree with `charFun (P.map I)`.
   - *Formal disproof & repair*: `FadingMomentErrata.lean` commits five disproofs under standard
     Lean axioms using the two-point fading witness `twoPointFading = (1/2) δ_1 + (1/2) δ_9`
     (`E[|β|] = 2`, `E[|β|²] = 5`):
     - `Papers.arxiv_2202_10363.erratum_nonDirac_fading_point_disproof` (`eq:CFpoint_antenna_h>0`,
       limit `exp(π(1 - 2/√5)) > 1`).
     - `Papers.arxiv_2202_10363.erratum_nonDirac_fading_uca_sectored_disproof` (`eq:CFUCA_h>0`,
       `eq:PGUCASummation`, `> 1`).
     - `Papers.arxiv_2202_10363.erratum_nonDirac_fading_uca_continuum_disproof`
       (`eq:PGUCAAsymptotic`, `> 1`).
     - `Papers.arxiv_2202_10363.erratum_nonDirac_fading_ucyla_cell_disproof` (`eq:CFUcylA`,
       `eq:PgUcylA`, limit `exp(π(2/√5 - 1)) < 1`).
     - `Papers.arxiv_2202_10363.erratum_nonDirac_fading_ucyla_continuum_disproof`
       (`eq:PGUcylAAssymptotic`, `‖charFun (P.map I) (1/4)‖ < ‖psiUcylAContinuum ... 5 ... (1/4)‖`).
     Exact general-fading characteristic functions keeping the `μβ`-expectation inside are proved in
     `charFun_losInterference_cellGrid_eq_general` (`CharacteristicFunction.lean`),
     `charFun_losInterference_disk_eq_general` and `charFun_losInterference_disk_eq_charFun_fading`
     (`DiskCharacteristic.lean`), `charFun_losInterference_ucaSectored_eq_general` (`ArrayCases.lean`),
     and `charFun_losInterference_ucaContinuum_eq_general` and
     `charFun_losInterference_point_eq_general` (`ContinuumUCACases.lean`); the closed-form
     `\bar{β}^{2α}` / `\bar{β}^2` expressions hold under constant fading `Measure.dirac βSq`.

7. **Negative mean interference formula in `eq:MeanInterf` (`Content/CF.tex:165`)**
   - *Source text*: Writes `𝔼[I] = (π λ α² / (α - 1)) (h²)^{1 - b} β̄² Ḡ_c²`. Since
     `α = b⁻¹ ∈ (0, 1)`, `α - 1 < 0`, making the printed right-hand side strictly negative, and the
     numerator carries an extra factor of `α`.
   - *Formal disproof & repair*: `Papers.arxiv_2202_10363.erratum_meanInterf_neg_and_false` and
     `Papers.arxiv_2202_10363.erratum_meanInterf_witness` (`HeightAnalysis.lean`) prove
     `meanLosInterferenceUCAPaper < 0` against `0 < 𝔼[I]`. The true mean `π λ (α / (1 - α))
     (h²)^{1 - b} β̄² Ḡ_c² = (π λ / (b - 1)) (h²)^{1 - b} β̄² Ḡ_c²` is formalized as
     `meanLosInterferenceUCA` and proved exact via Campbell's first-moment theorem in
     `expectation_losInterference_uca_eq`.

8. **Power on `G_avg^{(i)}` inside the series terms `S_i(ω)` (`Content/Characterization.tex:52`)**
   - *Source text*: Writes `S_i(ω)` with `G_avg^{(i)}` inside `(j ω β̄² G_avg^{(i)})^i`, raising
     `G_avg^{(i)}` to the `i`-th power rather than keeping `G_avg^{(i)}` linear outside
     `(j ω β̄²)^i` as obtained by averaging `(G_c(k)²)^i` termwise in `eq:CF_Series`.
   - *Formal disproof & repair*: `Papers.arxiv_2202_10363.erratum_seriesTerm_gain_power`
     (`Characterization.lean`) shows `xiSeriesTermPaper` disagrees with `xiSeriesTerm` whenever
     `2 ≤ i`, `G_avg^{(i)} ∉ {0, 1}`, and `ω ≠ 0`. `xiSeries_eq_tsum_xiSeriesTerm` proves `Ξ` is
     the sum of the linear-in-`G_avg^{(i)}` terms `xiSeriesTerm`.

9. **Complex crossover equation `S_2(ω) = S_3(ω) / β̄²` and `h = 10` m typo (`Content/Characterization.tex:55`, Fig. 8)**
   - *Source text*: Solves `S_2(ω) = S_3(ω) / β̄²` in `ℂ` and pairs `ω̄ = {32, 355, 13070, 858160}`
     with `h = {2, 5, 10, 100}` m (`Characterization.tex:55`). Because `S_2(ω)` is real and
     `S_3(ω)` is purely imaginary, the complex equation holds only at `ω = 0`. Moreover, at `h = 10`
     m and `b = 1.3`, `ω̄ < 2200`, whereas Fig. 8 (`MatlabFig/Charac_Point.eps.png`) plots `h = 20`
     m where `13050 < ω̄`.
   - *Formal disproof & repair*: `Papers.arxiv_2202_10363.erratum_crossover_complex_eq_only_zero`
     and `Papers.arxiv_2202_10363.erratum_omegaBar_h10_vs_h20` (`Characterization.lean`); the
     modulus balance `‖S_2(ω)‖ = ‖S_3(ω)‖ / β̄²` uniquely yields `ω = omegaBar b⁻¹ b h G2 G3`
     (`norm_xiSeriesTerm_two_eq_three_iff_omegaBar`).

10. **Denominator typos and spurious `\sigma` in MRC outage inequalities (`Content/NLOS_Noise_Blockage.tex:25, 88, 96`, `Content/Append_2.tex:16`)**
    - *Source text*: `eq:ProbMRC` (`Append_2.tex:16`) prints an undefined/spurious `\sigma` factor
      in `\mathbf{c}_{opt}^H \mathbf{h}\mathbf{h}^H \mathbf{c}_{opt} \frac{\sigma}{T}` before
      dropping it in `eq:MRC_Interf_Proof` (`Append_2.tex:21`). `eq:PserviceNLOSMRC` prints
      `\bar{I}_ℓ²` in the threshold denominator instead of `\bar{I}_ℓ`; `eq:PservieConsiderNoise`
      (`NLOS_Noise_Blockage.tex:88`) and `eq:ServiceDynamicBlockage` (`NLOS_Noise_Blockage.tex:96`)
      omit `+\sigma_n²` from the denominator factor `(\bar{I}_ℓ + \sigma_n²) D_ℓ^{2b}`.
    - *Formal disproof & repair*: `erratum_probMRC_spurious_sigma_counterexample`,
      `erratum_pserviceNLOSMRC_counterexample`, `erratum_pserviceNoise_counterexample`, and
      `erratum_serviceDynamicBlockage_counterexample` (`MultipathMRC.lean`) exhibit concrete
      parameter tuples where the true MRC outage event (`mrc_outage_event_iff`,
      `mrc_noise_outage_iff`, `mrc_noise_blockage_outage_iff`) disagrees with the misprinted
      inequality.

11. **Augmented NLOS factor `Ψ₂(ω)` in Appendix C (`Content/Append_3.tex:4, 5, 9`)**
    - *Source text*: Prints `+` instead of `-` and mismatched exponents/normalizations in `Ψ₂(ω)`,
      making `Ψ₂(ω) → exp(π λ d √(h² + d²) (2 + β̄^α C_{α/2} / C_α)) > 1` as `ω → 0⁺`. For any
      `L ≥ 2` and `h ≠ 0` (`h > 0` in `Content/CF.tex:154`), `‖Ψ_I(ω)‖ > 1` for small `ω > 0`, so
      `psiAugmented` cannot be the characteristic function of any probability distribution.
    - *Formal disproof*: `Papers.arxiv_2202_10363.erratum_append3_limit_gt_one` and
      `Papers.arxiv_2202_10363.erratum_append3_not_charFun` (`MultipathMRC.lean`).

### Domain and Regularity Clarifications

- **`1 < b` for unbounded-plane formulas (`Content/SystemModel.tex:14`, `Content/CF.tex`)**: Full-plane
  (`R_max = ∞`) shot noise requires `1 < b` (planar interference diverges almost surely at `b = 1`:
  `ae_losInterferenceENNReal_eq_top_of_b_eq_one`, `not_integrableOn_Ioi_r_div_sq_add_sq_one`).
  Bounded-disk formulas (`*_of_finiteDisk` in `CampbellCharacteristic.lean` and
  `DiskCharacteristic.lean`) hold for every `b : ℝ`.
- **Removable singularities in `ulaGain` (`Defs.lean`, `Content/SystemModel.tex:33`)**: At
  `sin(π (sin θ - sin θ₀) / 2) = 0`, `ulaGain` extends continuously across `sin θ - sin θ₀ ∈ 2ℤ`
  with value `(-1) ^ (k * (N_v + 1))` (giving `(-1) ^ (N_v + 1)` at `sin θ - sin θ₀ = ±2`).
- **Nonnegative fading & vanishing gains (`*_of_nonneg` and `xiSeries`)**:
  `charFun_losInterference_cellGrid_eq_general_of_nonneg`,
  `charFun_losInterference_cellGrid_eq_psiUcylACell_of_nonneg`,
  `charFun_losInterference_ucaSectored_eq_general_of_nonneg`,
  `charFun_losInterference_ucaSectored_eq_psiUCASectored_of_nonneg`,
  `charFun_losInterference_ucaContinuum_eq_general_of_nonneg`,
  `charFun_losInterference_ucaContinuum_eq_psiUCAContinuum_of_nonneg`, and
  `charFun_losInterference_point_eq_general_of_nonneg` hold under `0 ≤ u` / `0 ≤ βSq` and
  arbitrary (possibly vanishing) gains by restricting all `regularizedLowerGamma (-(b⁻¹ : ℂ))`
  sums and integrals strictly to active gains (`G ≠ 0`) and positive fading (`u ∈ Ioi 0`), with
  the `π λ h²` / `π λ R_max²` boundary terms weighted by `μβ.real (Ioi 0)` and active-gain
  fraction (avoiding the `0 ^ (-b⁻¹)` pole at `0`). The entire-series identity
  `charFun_losInterference_ucaSectored_eq_exp_xiSeries` (and
  `norm_charFun_ucaSectored_sub_gaussianReal_le`) avoids `regularizedLowerGamma` and holds
  directly for `0 ≤ βSq` and arbitrary `Gc` without restricting `u` or `Gc`.

## Source & Attribution

- **Title**: *Performance of dense wireless networks in 5G and beyond using stochastic geometry*
- **Authors / Creators**: Reza Aghazadeh Ayoubi, Umberto Spagnolini
- **Source**: <https://arxiv.org/abs/2202.10363> (`arXiv:2202.10363v1`, `cs.IT` / `eess.SP` /
  `math.IT`, submitted 2022-02-21)
- **License**: Public domain dedication under **CC0 1.0 Universal**
  (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Warranty disclaimer**: The work is provided as-is without warranties (see CC0 1.0 §4,
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Adaptation / Modification notice**: This Lean 4 formalization and accompanying documentation
  (`Papers/arxiv_2202_10363/*.lean` and `README.md`) are an AI-generated adapted work derived from
  the LaTeX source of `arXiv:2202.10363v1`.
- **Non-endorsement**: No endorsement by the original authors is implied.
