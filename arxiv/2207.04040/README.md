# Log-CCDM: Distribution Matching via Multiplication-free Arithmetic Coding (`arXiv:2207.04040v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yunus Can Gültekin, Frans M. J. Willems, and Alex Alvarado, *Log-CCDM: Distribution Matching via Multiplication-free Arithmetic Coding* (`arXiv:2207.04040v1`, DOI: `10.1109/ISIT50566.2022.9834834`).

## Formalization Notes

All references below refer to the compiled LaTeX source `Main_logCCDM_CamRead.tex` of Yunus Can Gültekin, Frans M. J. Willems, and Alex Alvarado, *Log-CCDM: Distribution Matching via Multiplication-free Arithmetic Coding* (`arXiv:2207.04040v1`).

---

### 1. Sufficiency condition `S < M` for `F(s) < M` (Section III-A, line 402)

- **Source statement**: For `M` a power of two and `1 ≤ s ≤ S`, Section III-A states that `F(s) < M` "is ensured when `S < M` from (4)", so that every entry `F(1), ..., F(S)` fits in `log₂ M` bits.
- **Note**: Because `F(s) = ⌈M · 2^(-s / S)⌉`, whenever `M · 2^(-1 / S) > M - 1` the first entry attains `F(1) = M`. In particular, for `(S, M) = (6, 8)` (`M = 2³` and `S < M`), `7⁶ · 2 = 235298 < 262144 = 8⁶`, giving `F(1) = ⌈8 · 2^(-1/6)⌉ = 8 = M`. Whenever `S` and `M` are both powers of two (`S = 2ᵃ`, `M = 2ᵇ`), `S < M` is equivalent to `2 * S ≤ M`, which guarantees `F(1) < M`.
- **Lean witness & repair**:
  - Counterexample: `Papers.arxiv_2207_04040.erratum_S_lt_M_counterexample` (`LogTables.lean`: `6 < 8 ∧ 8 = 2 ^ 3 ∧ logExpLUT 6 8 1 = 8 ∧ ¬ (logExpLUT 6 8 1 < 8)`).
  - Adjusted formulation: `Papers.arxiv_2207_04040.logExpLUT_lt_iff` (`LogTables.lean`) proves `(∀ s ∈ [1, S], F(s) < M) ↔ F(1) < M`, `Papers.arxiv_2207_04040.logExpLUT_one_lt_of_two_mul_le` (`LogTables.lean`) proves `2 * S ≤ M → F(1) < M`, and `Papers.arxiv_2207_04040.logExpLUT_one_lt_of_pow_two_lt` (`LogTables.lean`) proves `S = 2 ^ a → M = 2 ^ bM → S < M → F(1) < M`. In `Precision.lean`, `Papers.arxiv_2207_04040.logExpLUT_mem_Ico_one_of_lt` and Theorem 1 (`Papers.arxiv_2207_04040.logCCDM_subtraction_bitPrecision`) are proved directly under the exact sharp condition `F(1) < M`, with corollary `logCCDM_subtraction_bitPrecision_of_pow_two` (assuming `S = 2 ^ a`, `M = 2 ^ bM`, `S < M`) alongside `logExpLUT_mem_Ico_one_of_two_mul_le` (`2 * S ≤ M`).

---

### 2. Figure 3 TikZ coordinates for `Lg⁺(1)` and `Lg⁻(n)` at `(S, M) = (16, 32)` (lines 541–609)

- **Source statement**: Figure 3 (lines 541–609) plots `Lg⁺(n)` and `Lg⁻(n)` for `1 ≤ n ≤ 32` at `(S, M) = (16, 32)`, referencing equations (7)–(8).
- **Note**: Directly from (4), (7), and (8), `Lg⁺(1) = 0` (since `F(s) ≥ 1 · F(s + 0)` for every `s`) and `Lg⁻(2^k) = k · S` (`Lg⁻(2) = 16`, `Lg⁻(4) = 32`, `Lg⁻(5) = 36`, `Lg⁻(8) = 48`, ...). The TikZ coordinate tables plot `Lg⁺(1) = 1` (line 542) and strictly smaller values for `Lg⁻(n)` at `n ∈ {2, 4, 5, 8, 9, 10, 16, 18, 19, 20, 32}` (plotting `(14, 30, 35, 46, 49, 51, 62, 65, 66, 67, 78)` instead of `(16, 32, 36, 48, 50, 52, 64, 66, 67, 68, 80)`).
- **Lean witness**: `Papers.arxiv_2207_04040.lgPlus_one`, `Papers.arxiv_2207_04040.lgMinus_two`, `Papers.arxiv_2207_04040.figure3_lut16_32_table`, and `Papers.arxiv_2207_04040.figure3_lut16_32_lgMinus_tikz_discrepancies` (`LogTables.lean`) formally verify `logExpLUT 16 32 r` for all `1 ≤ r ≤ 16`, `Lg⁺(1..3) = (0, 16, 26)`, `Lg⁻(1..5) = (0, 16, 24, 32, 36)`, and all remaining TikZ discrepancy points `Lg⁻(n)` for `n ∈ {8, 9, 10, 16, 18, 19, 20, 32}` (`(48, 50, 52, 64, 66, 67, 68, 80)`) directly from (4), (7), and (8).

---

### 3. Algorithm 2 unscaled initialization `I₀ ← d(v)` and `n₀ = 0` boundary guard (lines 653, 655, 782)

- **Source statement**: Algorithm 2 (line 653) initializes `s₀ ← 1` and `I₀ ← d(v) ∈ [0, 1)`, and Lemma 2's proof (line 782) argues `I₀ < 1 ≤ F(s₀ = 1)`. Line 3 of Algorithm 2 (line 655) tests `I_n ≥ F(s_n - Lg⁺(n₀) + Lg⁻(N - n))`.
- **Note**:
  1. Using `I₀ = d(v) ∈ [0, 1)` directly without scaling by `F(1)` keeps `I₀` in `[0, 1)` while the algorithm partitions the interval `[0, F(1))`. Whenever `F(1 - Lg⁺(n₀) + Lg⁻(N)) ≥ 1`, every `k`-bit input satisfies `d(v) < 1 ≤ F(s_{0,0})`, so step `0` always emits `0` and matching is not injective. At `(S, M) = (16, 32)`, `C = [3, 2]`, `F(s_{0,0}) = F(11) = 20`, so every `3`-bit input maps to `(0, 0, 0, 1, 1)`.
  2. When `n₀ = 0` at a positive step, `0` lies outside the `1 ≤ n ≤ N` domain of `Lg⁺` (line 623); the `n₀ = 0` guard assigns threshold `0` so all remaining `n₁` symbols emitted are `1` (whereas evaluating `F(s_n - Lg⁺(0) + Lg⁻(n₁))` directly yields a strictly positive threshold `> 0`, which at `I_n = 0` would emit `0`).
- **Lean witness & repair**:
  - Counterexamples: `Papers.arxiv_2207_04040.erratum_alg2_unscaled_dyadicVal_collapse` and `Papers.arxiv_2207_04040.erratum_alg2_remZero_unguarded` (`Matching.lean`).
  - Repair: Lemma 2 (`Papers.arxiv_2207_04040.logCCDMState_invariant`, `Algorithm.lean`) holds for any `0 ≤ I₀ < F(s₀)` with threshold `0` when `remZero = 0`; scaling `I₀ := F(1) · d(v)` (`Papers.arxiv_2207_04040.logCCDMMatch`, `Matching.lean`) restores injectivity and left inversion (`Papers.arxiv_2207_04040.logCCDMMatch_injective`, `Papers.arxiv_2207_04040.logCCDMDematch_logCCDMMatch`, instantiated on `(16, 32)`, `C = [3, 2]` in `Papers.arxiv_2207_04040.logCCDM_three_two_witness`).

---

### 4. Exact equalities and sign of `γ` in Section IV-A, eq. (18) (lines 732–737)

- **Source statement**: Section IV-A writes `|\mathcal{C}_{\mathrm{cc}}| = F(s₀) / F(s_N)` (line 732) and `F(s₀ + γ) = 2^(-⌊γ / S⌋) F(s₀)` in eq. (18) (line 736), obtaining `k = ⌊γ / S⌋` as the input bit length.
- **Note**:
  1. Because `Lg⁺`/`Lg⁻` produce overlapping subintervals and `F` is ceiling-quantized, `F(s₀) / F(s_N)` is only a real lower bound on `|\mathcal{C}_{\mathrm{cc}}|`, and `F(s₀ + γ)` is generally strictly less than `2^(-⌊γ / S⌋) F(s₀)` (so `F(s₀) / F(s₀ + γ)` exceeds `2^⌊γ / S⌋`) when `γ mod S ≠ 0`. For `(S, M) = (16, 32)`, `C = [3, 2]` (`γ = 50`), `F(1) / F(51) = 248 / 29 ≠ 10 = |\mathcal{C}_{\mathrm{cc}}|` and `F(51) = 29 / 8 < 31 / 8 = 2^(-3) F(1)`.
  2. For small `S` and unbalanced positive counts, `γ` can be negative (so `⌊γ / S⌋ < 0`, making `max(0, ⌊γ / S⌋)` the valid nonnegative bit length): for `(S, M) = (1, 2)` and `C = [6, 1]`, `γ = -1`.
- **Lean witness & repair**:
  - Counterexamples: `Papers.arxiv_2207_04040.erratum_eq18_exact_equality_false` and `Papers.arxiv_2207_04040.erratum_gamma_negative` (`Matching.lean`).
  - Repair: `Papers.arxiv_2207_04040.logExpLUT_inv_card_le_final` (`Matching.lean`) proves `F(s₀) / |\mathcal{C}_{\mathrm{cc}}| ≤ F(s₀ + γ)` and `Papers.arxiv_2207_04040.two_pow_logCCDMMaxK_mul_le` (`Matching.lean`) proves `2^(logCCDMMaxK) · F(s₀ + γ) ≤ F(s₀)` for `γ ≥ 0`, where `logCCDMMaxK S M n₀ n₁ = (γ / S).toNat`.

---

### 5. Equation cross-reference in Theorem 1 proof (Section IV-B, line 791)

- **Source statement**: Line 791 cites eq. (15) (line 710) to state `F(s_{n,0}) / F(s_n) ≥ n₀ / (n₀ + n₁)`.
- **Note**: Eq. (15) (line 710) bounds the `1`-branch `F(s_{n,1}) ≥ n₁ F(s_n) / (n₀ + n₁)`, whereas the `0`-branch bound `F(s_{n,0}) ≥ n₀ F(s_n) / (n₀ + n₁)` is eq. (16) (line 714).
- **Lean formalization**: `Papers.arxiv_2207_04040.logRepresentability_lemma` (`LogTables.lean`) establishes both branches separately, and `Papers.arxiv_2207_04040.eq20_logExpLUT_candZero_ratio` (`Precision.lean`) invokes the `0`-branch bound directly.

---

### 6. Value `k_max / N = 0.8063` at `N = 1024`, `C = [768, 256]` (Section IV-C, line 838)

- **Source statement**: Section IV-C (line 838) reports `k / N = 0.7988 < 0.8063 = k_max / N` at `N = 1024`, `S = 512`, `M = 1024` for the composition `C = [768, 256]`.
- **Note**: While `k / N = 818 / 1024 ∈ (0.7988, 0.7989)` reflects the integer input length `k = ⌊γ / S⌋ = 818`, the value `0.8063` is the rounded *unfloored* ratio `log₂ (1024 choose 256) / 1024 ≈ 0.80628`, whereas Section II (line 318) and Section IV-C (line 830) define `k_max = ⌊log₂ |\mathcal{C}_{\mathrm{cc}}|⌋ = 825`, which gives `k_max / N = 825 / 1024 ≈ 0.80566 < 0.8057`.
- **Lean witness**: `Papers.arxiv_2207_04040.section4c_operating_point_512_1024` (`OperatingPoint.lean`) proves `418816 ≤ logCCDMGamma 512 1024 768 256 < 419328`, `logCCDMMaxK 512 1024 768 256 = 818`, and `logCCDMRate 512 1024 768 256 = 818 / 1024 ∈ (0.7988, 0.7989)` (with matching injectivity and left inversion); `Papers.arxiv_2207_04040.erratum_fpCCDM_1024_256` (`RateLoss.lean`) proves `fpCCDMMaxK 1024 256 = 825`, `fpCCDMRate 1024 256 = 825 / 1024 < 0.8057`, and `0.80625 < Real.logb 2 ((Nat.choose 1024 256 : ℕ) : ℝ) / 1024 < 0.80635`.

## Source & Attribution

- **Title**: *Log-CCDM: Distribution Matching via Multiplication-free Arithmetic Coding*
- **Author(s)**: Yunus Can Gültekin, Frans M. J. Willems, Alex Alvarado
- **Copyright**: Copyright © 2022 Yunus Can Gültekin, Frans M. J. Willems, Alex Alvarado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.04040 (`arXiv:2207.04040v1`); DOI: https://doi.org/10.1109/ISIT50566.2022.9834834; arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All declarations in `Papers.arxiv_2207_04040` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- **Formalized results**:
  - **Section II (FP-CCDM)**: Algorithm 1 (`fpCCDMStep`, `fpCCDMState`, `fpCCDMMatch`), state invariants, exact agreement with canonical constant-composition arithmetic-coding matching (`InformationTheory.ccdmMatch`), injectivity and left-invertibility (`InformationTheory.ccdmDematch`), Example 1 (`C = [3, 2]`), and the complete 8-entry matching table and unused sequences of Figure 2.
  - **Section III (Log-CCDM and Representability)**: Lookup tables `F(s)`, `Lg⁺(n)`, and `Lg⁻(n)` (eqs. (4), (7), (8)), shift periodicity (line 419), multiplicative/divisive bounds (eqs. (13)–(14)), the representability theorem (Lemma 1, eqs. (12), (15)–(16)), exact Figure 3 table and TikZ discrepancy checks for `(S, M) = (16, 32)` (`figure3_lut16_32_table`, `figure3_lut16_32_lgMinus_tikz_discrepancies`), and Algorithm 2 (`logCCDMStep`, `logCCDMState`, `logCCDMSeq`).
  - **Section IV-A & IV-B (Input Length, Invertibility, Storage, Precision)**: Universal final exponent index `s_N = s₀ + γ` (eq. (17)), Lemma 2 residual invariant (eq. (19)), repaired interval-width/input-length bounds (eq. (18)), scaled fixed-length matcher `logCCDMMatch` and constructive dematcher `logCCDMDematch` with injectivity and left inversion, concrete `(16, 32), C = [3, 2]` witness, LUT storage formulas and monotonicity, dynamic-range ratio bound (eq. (20)), Theorem 1 `(log₂ M + log₂ N)`-bit subtraction precision under exact `F(1) < M` (`logCCDM_subtraction_bitPrecision`) and power-of-two `S < M` (`logCCDM_subtraction_bitPrecision_of_pow_two`) with concrete `(16, 32), C = [2, 2]` witness (`logCCDM_subtraction_bitPrecision_witness`), and Remark 1 shift-register decomposition.
  - **Section IV-C (Rate Loss & Asymptotics)**: Non-asymptotic bounds and convergence `k_max / N → H₂(p)` for FP-CCDM (`H₂(0.75) ∈ (0.8112, 0.8114)`), universal LUT product shift identity and `Lg⁻(n) ≤ S · log₂ n ≤ Lg⁺(n)`, quantitative LUT approximation bounds (`logExpLUT_sandwich`, `lgPlus_le_mul_logb_add`, `mul_logb_sub_le_lgMinus`), uniform asymptotic rate deficit showing Log-CCDM at fixed `(S, M)` does not converge to `H₂(p)`, quantitative rate-recovery bounds showing Log-CCDM approaches `k_max / N` and `H₂(p)` as `S, M → ∞` (`logCCDMRate_le_binEntropy`, `logCCDMRate_ge_sub`, `fpCCDMRate_sub_le_logCCDMRate`, `logCCDMRate_approx_binEntropy`), the Figure 4 operating points (`20`-bit arithmetic precision, `3.79 kB` vs. `3.22 kB` storage, `0.032 kB` delta on doubling `M`), and the concrete `(S, M) = (512, 1024)`, `C = [768, 256]` verification (`k = 818`, `k / N = 818 / 1024 ∈ (0.7988, 0.7989)` with matching injectivity and inversion).
- **Scope notes outside formal proofs**:
  - Qualitative hardware comparison commentary (Remark 2) and empirical simulation plot sweeps across unstated intermediate `(S, M, N)` points in Figure 4 are non-theorem exposition; the underlying precision, storage, asymptotic, and named operating-point claims in Section IV-C are formally proved.
  - Six small discrepancies in `arXiv:2207.04040v1` (boundary conditions in Section III-A and eq. (18), Figure 3 TikZ coordinates, Algorithm 2 `I₀ = d(v)` initialization and `n₀ = 0` guard, a branch label cross-reference in Theorem 1's proof, and `k_max / N` rounding in Section IV-C) are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

All paper declarations live in `namespace Papers.arxiv_2207_04040`:

- `Papers/arxiv_2207_04040/FullPrecision.lean`: Section II, Algorithm 1, equivalence with `InformationTheory.ccdmMatch`, Example 1, Figure 2.
- `Papers/arxiv_2207_04040/LogTables.lean`: Section III-A/B lookup tables `logExpLUT`, `lgPlus`, `lgMinus`, Lemma 1 representability, Figure 3 `(16, 32)` and TikZ discrepancy checks, `S < M` counterexample.
- `Papers/arxiv_2207_04040/Algorithm.lean`: Section III-A & IV-A/B Algorithm 2, Lemma 2 invariant, universal final index `s_N = s₀ + γ`.
- `Papers/arxiv_2207_04040/Matching.lean`: Section IV-A input length `logCCDMMaxK`, scaled `logCCDMMatch` / `logCCDMDematch`, injectivity & inversion, `(16, 32), C = [3, 2]` witness, Algorithm 2 / eq. (18) counterexamples.
- `Papers/arxiv_2207_04040/Precision.lean`: Section IV-B storage complexity, eq. (20), Theorem 1 & Remark 1 fixed-point `(log₂ M + log₂ N)`-bit subtraction precision and concrete witness.
- `Papers/arxiv_2207_04040/RateLoss.lean`: Section IV-C FP-CCDM entropy convergence, Log-CCDM fixed-`(S, M)` suboptimality, quantitative LUT approximation and large-`(S, M)` rate recovery, Figure 4 operating points, `fpCCDMMaxK 1024 256 = 825` formalization note witness.
- `Papers/arxiv_2207_04040/OperatingPoint.lean`: Section IV-C concrete verification for `(S, M) = (512, 1024)`, `C = [768, 256]` (`k = 818`, `k / N = 818 / 1024`, injectivity, and left inversion).

Shared upstream library modules imported:

- `PaperLib.InformationTheory.Coding.Enumerative.Basic`
- `PaperLib.InformationTheory.Coding.DistributionMatching.Basic`
- `PaperLib.InformationTheory.Coding.DistributionMatching.ArithmeticCoding`
- `PaperLib.InformationTheory.Coding.DistributionMatching.ConstantComposition`
- `PaperLib.InformationTheory.Coding.CoveringRate`
