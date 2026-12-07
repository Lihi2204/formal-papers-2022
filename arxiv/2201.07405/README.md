# Localization for Almost-Periodic Operators with Power-law Long-range Hopping: A Nash-Moser Iteration Type Reducibility Approach

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yunfeng Shi, *"Localization for Almost-Periodic Operators with Power-law
Long-range Hopping: A Nash-Moser Iteration Type Reducibility Approach"* (`arXiv:2201.07405v3`;
published in *Communications in Mathematical Physics* (2023), DOI `10.1007/s00220-023-04756-z`).

## Formalization Notes

The notes below record four statement discrepancies identified in the compiled LaTeX source
`main.tex` (Yunfeng Shi, *Localization for Almost-Periodic Operators with Power-law Long-range
Hopping: A Nash-Moser Iteration Type Reducibility Approach*, `arXiv:2201.07405v3`; published in
*Communications in Mathematical Physics*, 2023, DOI `10.1007/s00220-023-04756-z`). Every item is
witnessed by a compiling Lean 4 counterexample on the paper's actual carriers under the paper's
standing assumptions and paired with the sharp amended statement used in the formalization.

---

### 1. Smoothing operator bound for `0 < θ < 1` in Lemma 3.3 (lines 741–750)

- **Compiled source statement**: Fix `θ > 0`. For `X ∈ ℳ^{s'}`, the first smoothing inequality
  (`main.tex` line 744) states
  `‖S_θ X‖_s ≤ θ^{s - s'} ‖X‖_{s'}` for `s ≥ s' ≥ 0`, where `(S_θ X)_{i, j} = X_{i, j}` for
  `|i - j| ≤ θ` and `0` for `|i - j| > θ` (Definition 3.2, lines 733–739) and
  `⟨k⟩ = max{1, |k|}` (line 246).
- **Note**: When `0 < θ < 1` and `s > s' ≥ 0`, the main diagonal `k = 0` satisfies
  `|0| = 0 ≤ θ`, so `S_θ I = I` and `‖S_θ I‖_s = ⟨0⟩^s = 1`, whereas
  `θ^{s - s'} ‖I‖_{s'} = θ^{s - s'} < 1`. Because `|k| ≤ θ` implies
  `⟨k⟩ = max(1, |k|) ≤ max(1, θ)`, the sharp factor valid for all `θ > 0` is `(max(1, θ))^{s - s'}`,
  which specializes to `θ^{s - s'}` whenever `θ ≥ 1` (covering every Nash–Moser scale
  `θ_l = θ_0 Θ^l ≥ θ_0 > 1` in Sections 4–6).
- **Lean counterexample**: `Papers.arxiv_2201_07405.not_sobolevNorm_smoothOp_le_half` in
  `Papers/arxiv_2201_07405/Basic.lean` (at `d = 1`, `B = (Fin 1 → ℤ) →ᵇ ℂ`, `θ = 1 / 2`, `s' = 0`,
  `s = 1`, `X = idMatrix 1`).
- **Amended theorems**: `Papers.arxiv_2201_07405.sobolevNorm_smoothOp_le_max` proves
  `‖S_θ X‖_s ≤ (max 1 θ)^{s - s'} ‖X‖_{s'}` for all `θ` and `0 ≤ s' ≤ s`, and
  `Papers.arxiv_2201_07405.sobolevNorm_smoothOp_le` proves `‖S_θ X‖_s ≤ θ^{s - s'} ‖X‖_{s'}`
  whenever `1 ≤ θ` and `0 ≤ s' ≤ s`.

---

### 2. Constant in Lemma 2.12 (Example 2.11, lines 639–644)

- **Compiled source statement**: For a `(τ, γ)`-Diophantine frequency vector `ω ∈ ℝ^d`
  (`main.tex` line 552) and the `1`-periodic sawtooth function `f(x) = x mod 1`, Lemma 2.12
  (`main.tex` line 642) states
  `(f - σ_{i · ω} f)^{-1} ∈ ℑ` and `‖(f - σ_{i · ω} f)^{-1}‖_ℑ ≤ γ^{-1} |i|^τ` for all `i ≠ 0`,
  where `‖h‖_ℑ = sup_{x ∈ ℝ} |h(x)| + ‖h‖_{BV}` (line 619).
- **Note**: Setting `a = (i · ω) mod 1 ∈ (0, 1)`, the reciprocal
  `h(x) = (f(x) - f(x - i · ω))^{-1}` is a two-valued `1`-periodic step function taking the values
  `-(1 - a)^{-1}` on `[0, a)` and `a^{-1}` on `[a, 1)`, with two jumps across `0` and `a` on
  `[0, 1]`. Its total variation on `[0, 1]` alone is `2 (a^{-1} + (1 - a)^{-1})`, so
  `‖h‖_ℑ = (dist(i · ω, ℤ))^{-1} + 2 (a^{-1} + (1 - a)^{-1}) ≤ 5 (dist(i · ω, ℤ))^{-1}`, which
  exceeds `γ^{-1} |i|^τ` whenever `dist(i · ω, ℤ)` is close to `γ |i|^{-τ}`.
- **Lean counterexample**: `Papers.arxiv_2201_07405.not_poschel_fract_unit_const` in
  `Papers/arxiv_2201_07405/QuasiPeriodicAlgebras.lean` (at `d = 1`, `τ = 1`, `γ = 1 / 3`, golden
  ratio `ω = (1 + √5) / 2`, and `i = 1`).
- **Formalized statement**: `Papers.arxiv_2201_07405.poschel_fract_distal` proves
  `‖(f - σ_{i · ω} f)^{-1}‖_ℑ ≤ 5 γ^{-1} ‖i‖^τ` for all `i ≠ 0`. In Example 2.11 (Corollary 2.13,
  `discontinuous_sawtooth_powerLaw_localization`), the factor `5` is absorbed into `ε₀` by applying
  Corollary 2.7 at `γ / 5`.

---

### 3. Initial diagonal counterterm in Proposition 4.13 (lines 1622–1658)

- **Compiled source statement**: Under `-α + α_0 + τ + 3δ < 0`, `‖T‖_{α + 3δ} ≤ θ_0^{α_0 - α} ≤ 1`,
  and `θ_0^δ ≥ C(α_0, α_1) Θ^{α - α_0 + δ}` (without assuming `\overline{T} = 0`), Proposition
  4.13 (`main.tex` lines 1622–1644) claims that for `θ_0 ≥ C`, there exist
  `W_1, R_1 ∈ ℳ` with `V_1 = I + W_1` and `T_0 = S_{θ_0} T` such that
  `V_1^{-1} (T_0 + D) V_1 = D + R_1` with `‖W_1‖_s ≤ θ_0^{s - α + τ + δ}` and
  `‖R_1‖_s ≤ θ_1^{s - α}` for `s ∈ [α_0, α_1]`. Its proof (line 1646) writes `"Note that
  \overline{T} = 0. Then [D, W_1] + T_0 = 0` has a unique solution `W_1"`, and Theorem 5.1
  (line 1788) likewise writes `D_0 = 0` without assuming `\overline{T} = 0`.
- **Note**: While `\overline{T_φ} = 0` holds for hopping operators with `φ_0 = 0`
  (line 342), general operators `T ∈ ℳ^{α + 4δ}` in Proposition 4.13, Theorem 5.1, and
  Theorem 2.1 need not have zero main diagonal. Because `[D, W_1]`
  always has zero main diagonal whereas `\overline{S_{θ_0} T} = \overline{T}`, the unshifted
  homological equation `[D, W_1] + T_0 = 0` is unsolvable whenever `\overline{T} ≠ 0`, and for
  `T = θ_0^{α_0 - α} I` no `W_1, R_1 ∈ ℳ^{α_0}` with `‖W_1‖_{α_0} ≤ 1 / 2` and
  `‖R_1‖_{α_0} ≤ θ_1^{α_0 - α}` can satisfy `V_1 (D + R_1) = (S_{θ_0} T + D) V_1`.
- **Lean counterexamples**:
  - `Papers.arxiv_2201_07405.not_init_comm_solvable_of_nonzero_diag_fin1` in
    `Papers/arxiv_2201_07405/IterationTheorem.lean` refutes `[diag(p), W] + S_{θ_0} I = 0` for
    `θ_0 ≥ 0`.
  - `Papers.arxiv_2201_07405.not_prop0_of_nonzero_diag_fin1` in
    `Papers/arxiv_2201_07405/IterationTheorem.lean` refutes `V_1 (diag(p) + R_1) =
    (S_{θ_0} T + diag(p)) V_1` under all hypotheses of Proposition 4.13 at `d = 1`,
    `B = (Fin 1 → ℤ) →ᵇ ℂ`, `p(i) = i_0`, and `T = θ_0^{α_0 - α} I`.
- **Amended theorems**: `Papers.arxiv_2201_07405.nashMoser_init_inverse` (`Iteration.lean`) and
  `Papers.arxiv_2201_07405.nashMoser_iteration_inverse` (`IterationTheorem.lean`) set
  `D_0 = -\overline{S_{θ_0} T}` (which equals `0` whenever `\overline{T} = 0`, recorded in
  `nashMoser_init_inverse_of_diag_zero`) and solve `[D, W_1] + (T_0 + D_0) = 0`, preserving every
  estimate in Proposition 4.13 and Theorem 5.1 and handling arbitrary
  `T ∈ ℳ^{α + 4δ}` in Theorem 2.1.

---

### 4. Exponent of `‖T‖_{α + 4δ}` in the diagonal shift bound of Theorems 2.1–2.2 and Corollaries 2.3, 2.4, 2.7, and 2.13

- **Compiled source statements**:
  - Theorem 2.1 (line 282; proof line 1877) and Theorem 2.2 (line 321) state
    `‖D_+‖_0 ≤ C ‖T‖_{α + 4δ}^{1 / (α - α_0)}`.
  - Corollaries 2.3 (line 361), 2.4 (line 456), 2.7 (line 533), and 2.13 (Example 2.11, line 654)
    correspondingly state `‖D - D'‖_0 ≤ C ‖T_φ‖_{s - d/2 - δ}^{1 / (s - d/2 - 5δ - α_0)}` (and
    analogously for `‖f' - f‖_𝔉` and `‖(x mod 1) - d'‖_ℑ`).
- **Note**: In the proof of Theorem 2.1, the initial scale is chosen by
  `‖T‖_{α + 4δ} = θ_0^{α_0 - α}` (line 1820), so `θ_0^{α_0 - α} = ‖T‖_{α + 4δ}` (exponent `1`),
  whereas line 1877 writes `θ_0^{α_0 - α} ≤ ‖T‖_{α + 4δ}^{1 / (α - α_0)}` (conflating
  `θ_0^{α_0 - α}` with `θ_0^{-1} = ‖T‖_{α + 4δ}^{1 / (α - α_0)}`). Whenever `0 < α - α_0 < 1`
  (equivalently `0 < s - d/2 - 5δ - α_0 < 1`), the exponent `1 / (α - α_0)` exceeds `1` (and
  exceeds `2` when `α - α_0 < 1 / 2`), so `‖T‖^{1 / (α - α_0)}` vanishes strictly faster than both
  `‖T‖` (diagonal perturbations `T = ε I`) and `‖T‖^2` (second-order eigenvalue shift for
  off-diagonal symmetric hopping `φ_0 = 0, φ(-k) = φ(k)`) as `‖T‖ → 0`.
- **Lean counterexamples**:
  - `Papers.arxiv_2201_07405.not_mthm1_literal_Dplus_exponent_fin1` in
    `Papers/arxiv_2201_07405/MainInverse.lean` provides a counterexample to the literal bound
    `‖D_+‖_0 ≤ C ‖T‖_{α + 4δ}^{1 / (α - α_0)}` in Theorem 2.1 at `d = 1`, `α_0 = 3 / 4`,
    `α = 1` (`1 / (α - α_0) = 4`), using `T = ε I`.
  - `Papers.arxiv_2201_07405.not_mthm2_literal_Dplus_exponent_fin1` in
    `Papers/arxiv_2201_07405/MainTheorems.lean` provides a counterexample to the literal bound in
    Theorem 2.2 at the same parameters.
  - `Papers.arxiv_2201_07405.not_mthm3_literal_Ddiff_exponent_fin1` in
    `Papers/arxiv_2201_07405/LocalizationErratum.lean` provides a counterexample to the literal bound
    in Corollary 2.3 even under the zero-diagonal even-hopping hypothesis `φ(0) = 0`, `φ(-k) = φ(k)`:
    at `d = 1`, `α_0 = 3 / 4`, `τ = 1 / 10`, `γ = 1 / 2`, `δ = 1 / 100`, `s = 31 / 20` (literal
    exponent `4`), nearest-neighbor hopping `φ(±1) = ε`, and real distal potential
    `p(i) = i + (1 / 2) δ_{i, 0}`, a Sherman–Morrison rank-1 resolvent calculation at `z = 1 / 2`
    shows that `1 / 2 ∈ σ(H')` forces an `Ω(ε^2)` shift of `p'(0) - p(0)`, incompatible with
    `O(ε^4)`.
- **Amended theorems**: `main_theorem_inverse`, `main_theorem_direct`, `main_theorem_direct_graded`,
  `powerLaw_localization_inverse`, `powerLaw_localization_direct`,
  `quasiPeriodic_powerLaw_localization_inverse`, `quasiPeriodic_powerLaw_localization_direct`, and
  `discontinuous_sawtooth_powerLaw_localization` prove the linear bound
  `‖D_+‖_0 ≤ C ‖T‖_{α + 4δ}` (resp. `‖D' - D‖_0 ≤ C ‖T_φ‖_{s - d/2 - δ}`) unconditionally for all
  `α > α_0 + τ + 7δ`, and also prove the literal exponent bound
  `‖D_+‖_0 ≤ C ‖T‖_{α + 4δ}^{1 / (α - α_0)}` under `1 ≤ α - α_0`
  (resp. `1 ≤ s - d/2 - 5δ - α_0`).

## Source & Attribution

- **Title**: *Localization for Almost-Periodic Operators with Power-law Long-range Hopping: A Nash-Moser Iteration Type Reducibility Approach*
- **Author(s)**: Yunfeng Shi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2201.07405 (`arXiv:2201.07405v3`); DOI: https://doi.org/10.1007/s00220-023-04756-z; *Communications in Mathematical Physics* (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every theorem in this formalization is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.
- **Coverage**: Formalization of all mathematical definitions, lemmas, propositions, theorems,
  corollaries, remarks, and examples in `main.tex` (Sections 2–6 and
  Appendix A), including the Sobolev Toeplitz matrix algebras `ℳ^s`, tame and smoothing estimates,
  Neumann-series and fixed-point lemmas, inverse and direct Nash–Moser iterations (both on fixed
  translation-invariant sequence Banach algebras and on contracting graded towers of strip
  algebras), the Section 6 unitary upgrade, Theorems 2.1 and 2.2, Remark 2.1 and Remark 2.3,
  Corollaries 2.3, 2.4, and 2.7, and the limit-periodic (Example 2.5 / Corollary 2.6: `[0, 1]` and
  zero-measure ternary Cantor spectra), meromorphic (Example 2.8 / Lemma 2.9 / Corollary 2.10:
  Maryland and Sarnak models; `meromorphic_powerLaw_localization` makes explicit the implicit
  pole-avoidance hypothesis `hf_ana` on `{i · ω}`, which is automatically discharged for Maryland
  and Sarnak), and discontinuous periodic bounded-variation sawtooth (Example 2.11 / Lemma 2.12 /
  Corollary 2.13) applications.
- **Formalization notes**: Four statement discrepancies in the compiled source are documented in
  `## Formalization Notes`, each backed by a compiling Lean 4 counterexample and paired with the
  corresponding amended statement.

## Section-to-Module Mapping

| Paper section / result | Lean module (`Papers.arxiv_2201_07405.*`) | Key declarations |
|---|---|---|
| Sec. 2.1–2.3, Sec. 3.1, Sec. 3.3, Def. 3.2, Lemma 3.3 | `Basic` | `TransInvSeqBanachAlgebra`, `MemSobolev`, `sobolevNorm`, `IsDistalSeq`, `smoothOp`, `sobolevNorm_smoothOp_le_max`, `sobolevNorm_smoothOp_le`, `not_sobolevNorm_smoothOp_le_half` |
| Sec. 3.2, Sec. 4.1, Appendix A, Lemmas 3.1, 4.2 | `Tame` | `tameK0`, `tameK1`, `tameC0`, `sobolevNorm_mulMatrix_le`, `sobolevNorm_listProdMatrix_le`, `sobolevNorm_powMatrix_le` |
| Sec. 4.1, Lemmas 4.4, 4.9, commutator solver | `Neumann` | `neumannInv`, `memSobolev_neumannInv`, `existsUnique_diag_homological`, `solveCommDiag` |
| Sec. 2.6, `QuasiPeriodicSeqAlgebra`, `PeriodicBV`, Lemma 2.12 | `QuasiPeriodicAlgebras` | `distToInt`, `IsDiophantineFreq`, `TransInvFunBanachAlgebra`, `QuasiPeriodicSeqAlgebra`, `PeriodicBV`, `poschel_fract_distal`, `not_poschel_fract_unit_const` |
| Sec. 2.6, Example 2.5, Limit-periodic algebra `𝔏`, sequences `d''`, `d'''` | `LimitPeriodic` | `LimitPeriodicSeq`, `poschelDenseSeq`, `poschelCantorSeq`, `isDistalSeq_poschelDenseSeq_common`, `isDistalSeq_poschelCantorSeq_common`, `closure_range_poschelDenseSeq`, `closure_range_poschelCantorSeq`, `volume_cantorSet` |
| Sec. 2.6, Example 2.8, Strip algebras `ℌ_r`, `𝔋_r`, Lemma 2.9 | `MeromorphicPotential` | `StripHolomorphic`, `StripHolomorphic.restrict`, `IsMeromorphicPotential`, `bls_meromorphic_distal_of_const`, `bls_meromorphic_distal`, `isMeromorphicPotential_tan_pi`, `isMeromorphicPotential_exp_two_pi_I` |
| Sec. 2.5–2.6, `ℓ²(ℤ^d)` operators & spectral transfer | `SpectralOps` | `toL2CLM`, `toL2UnitaryEquiv`, `perturbedDiagPMap`, `HasCompleteEigenfunctions`, `spectrum_perturbedDiagPMap_of_real`, `spectrum_perturbedDiagPMap_of_bdd`, `hoppingMatrix` |
| Sec. 4.1, Lemmas 4.3, 4.5 | `IterationScales` | `nashMoserTheta`, `scaleTheta`, `smoothPiece`, `nashMoser_Ql_bounds` |
| Sec. 4.1–4.2, Lemmas 4.6–4.12, Prop. 4.13 | `Iteration` | `nashMoser_Dk_solve`, `nashMoser_QDT_bounds`, `nashMoser_Wk1_Vk1_bounds`, `nashMoser_Rk1_prime_bounds`, `nashMoser_Rk1_double_prime_bounds`, `nashMoser_init_inverse` |
| Sec. 4.1, Sec. 5, Prop. 4.1, Theorem 5.1 | `IterationTheorem` | `nashMoser_step_inverse`, `nashMoser_iteration_inverse`, `not_init_comm_solvable_of_nonzero_diag_fin1`, `not_prop0_of_nonzero_diag_fin1` |
| Sec. 6, Direct Nash–Moser iteration (fixed & graded) | `DirectIteration` | `nashMoser_step_direct`, `nashMoser_iteration_direct_graded`, `nashMoser_iteration_direct` |
| Sec. 6, Unitary/orthogonal upgrade | `UnitaryUpgrade` | `invSqrtElem`, `unitaryMatrixOf`, `unitary_upgrade_of_intertwine` |
| Sec. 6, Telescoping convergence | `MainConvergence` | `converge_telescoping_matrix`, `converge_diag_series`, `extract_intertwine_of_conj` |
| Sec. 2.4, Sec. 6, Theorem 2.1, Remark 2.1 | `MainInverse` | `main_theorem_inverse`, `exists_params_of_gt_half_dim_add_tau`, `not_mthm1_literal_Dplus_exponent_fin1` |
| Sec. 2.4, Sec. 6, Theorem 2.2 | `MainTheorems` | `main_theorem_direct_graded`, `main_theorem_direct`, `not_mthm2_literal_Dplus_exponent_fin1` |
| Sec. 2.5, Corollaries 2.3, 2.4, Remark 2.3 | `Localization`, `LocalizationErratum` | `powerLaw_localization_inverse`, `exists_hopping_params_of_gt_dim_add_tau`, `powerLaw_localization_direct`, `not_mthm3_literal_Ddiff_exponent_fin1` |
| Sec. 2.6, Example 2.5 / Cor. 2.6, Cor. 2.7, Example 2.11 / Cor. 2.13 | `AlmostPeriodicApps` | `limitPeriodic_powerLaw_localization`, `quasiPeriodic_powerLaw_localization_inverse`, `quasiPeriodic_powerLaw_localization_direct`, `fractBV`, `discontinuous_sawtooth_powerLaw_localization` |
| Sec. 2.6, Example 2.8 / Corollary 2.10 (meromorphic with explicit pole-avoidance `hf_ana`, Maryland, Sarnak) | `MeromorphicApps` | `stripQuasiPeriodicRestrict`, `meromorphic_powerLaw_localization`, `maryland_powerLaw_localization`, `sarnak_powerLaw_localization` |
