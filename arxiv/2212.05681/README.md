# Multipliers in the Scale of Periodic Bessel Potential Spaces with Smoothness Indices of Different Signs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of `arXiv:2212.05681v1` in Lean 4, verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or `sorry`.

## Source & Attribution

- **Title**: *Multipliers in the scale of periodic Bessel potential spaces with smoothness indices of different signs*
- **Author(s)**: Alexei A. Belyaev, Andrei A. Shkalikov
- **Copyright**: Copyright © 2022 Alexei A. Belyaev, Andrei A. Shkalikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05681 (`arXiv:2212.05681v1`, posted 2022-12-11); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every compiled definition, lemma, proposition, remark, corollary, and theorem of Sections 2–6 of `arXiv:2212.05681v1` is formalized inside `namespace Papers.arxiv_2212_05681`, including complete proofs under standard Lean axioms of the two analytical results whose proofs were cited or deferred in the preprint:

- **Periodic Bessel–Sobolev Embedding** (Section 5, Theorem 4), proved via multidimensional periodic Bessel kernels, Young's convolution inequality, and Hardy–Littlewood–Sobolev Riesz potential bounds in `PaperLib.Analysis.Sobolev.PeriodicBesselKernel`.
- **Periodic Multiplicative Estimate** (Section 5, Proposition 8), proved unconditionally via periodic Mihlin–Hörmander multipliers, box-windowed scalar and vector-valued de Leeuw transference, periodic inhomogeneous Littlewood–Paley theory (`PaperLib.Analysis.Sobolev.PeriodicFourierMultiplier`), and Bony paraproduct / periodic Kato–Ponce estimates (`PaperLib.Analysis.Sobolev.PeriodicKatoPonce`).
- **Constructive Multiplier Description** (Section 1, Theorem 1 / Section 6, Theorem 6): for `s, t ≥ 0` and `1 < p, q < ∞` satisfying the Strichartz-type index conditions,
  $$M_\pi\bigl[H^s_p(\mathbb{T}^n) \to H^{-t}_q(\mathbb{T}^n)\bigr] = H^{-t}_q(\mathbb{T}^n) \cap H^{-s}_{p'}(\mathbb{T}^n)$$
  with equivalent norms (both set-theoretically and as a continuous linear equivalence `periodicMultipliersEquiv` preserving underlying periodic distributions).

Three minor discrepancies in displayed statements of `arXiv:2212.05681v1` are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations (`Papers.arxiv_2212_05681`) |
|---|---|---|
| Sections 2–3 (Torus, `𝓓(𝕋ⁿ)`, `𝓓'(𝕋ⁿ)`, Fourier series) | `Papers/arxiv_2212_05681/Defs.lean` | `Torus`, `torusMeasure`, `SmoothTorus`, `PeriodicDist`, `smulSmooth`, `regularDistOfSmooth`, `fourierBasisFn`, `fourierCoeff`, `distFourierCoeff`, `HasPolyGrowth`, `HasRapidDecay`, `periodic_function_Fourier_coefficients`, `exists_periodicDist_of_hasPolyGrowth` |
| Section 4 (Periodization `G`, `J_s`, and `J_{s,π}`) | `Papers/arxiv_2212_05681/PeriodicBesselOp.lean` | `action_of_distribution_on_function`, `IsPeriodicTemperedDist`, `periodization_of_toric_D_prime_tfae`, `periodizationEquiv`, `paperFourierDist`, `temperedJ`, `J_s_periodicity`, `periodicJ`, `smoothPeriodicJ`, `J_s_pi_eigenfunctions`, `periodicJ_comp`, `periodicJEquiv` |
| Section 5 (`H^s_p(𝕋ⁿ)`, duality, Sobolev embedding) | `Papers/arxiv_2212_05681/BesselSpaces.lean` | `MemH0p`, `MemHsp`, `PeriodicBesselSpace`, `gammaEquiv`, `ofSmooth`, `memHsp_two_iff_summable`, `norm_hsp_two_eq_sqrt_tsum`, `periodicJIsometry`, `denseRange_ofSmooth`, `dualPairing`, `dualPairing_right_ofSmooth`, `dualPairing_left_ofSmooth`, `exists_memHsp_norm_le_of_forall_norm_le`, `dualityEquiv`, `periodicEmbeddingCLM`, `periodic_embedding_mem` |
| Section 6 (Localized spaces, multipliers, duality symmetry) | `Papers/arxiv_2212_05681/MultiplierSpace.lean` | `MemHspLoc`, `IsMultiplier`, `MultiplierSpace`, `multiplierNorm`, `mulOpCLM`, `norm_mulOpCLM_eq`, `isMultiplier_dual_iff`, `multiplierSymmetryEquiv`, `norm_hsp_le_of_isMultiplier`, `toPeriodicBesselSpaceCLM`, errata counterexamples |
| Sections 5–6 (Multiplicative estimate & Main Theorem) | `Papers/arxiv_2212_05681/MainTheorem.lean` | `main_multiplicative_estimate`, `MemHspInter`, `PeriodicBesselInter`, `periodicMultipliersEquivOfGe`, `periodicMultipliersEquivOfLe`, `periodicMultipliersEquiv`, `periodic_multipliers_description_disj`, `periodic_multipliers_description`, `periodic_multipliers_description_dirac_witness` |
| Reusable Harmonic Analysis Prerequisites | `PaperLib/Analysis/Sobolev/PeriodicBesselKernel.lean`, `PeriodicFourierMultiplier.lean`, `PeriodicKatoPonce.lean` | `UnitAddTorus.exists_eLpNorm_besselPotentialSmooth_le_of_embedding`, `UnitAddTorus.exists_eLpNorm_periodicMihlin_le`, `UnitAddTorus.exists_eLpNorm_weighted_lpSquare_le`, `UnitAddTorus.katoPonce_periodic`, `UnitAddTorus.strichartzRunstSickel_periodic` |

## Formalization Notes

All items below refer strictly to the compiled LaTeX source of Alexei A. Belyaev and Andrei A. Shkalikov, *Multipliers in the scale of periodic Bessel potential spaces with smoothness indices of different signs*, `arXiv:2212.05681v1` (`main.tex`). Each discrepancy is verified by a compiling Lean 4 counterexample on the paper's actual carriers in `Papers/arxiv_2212_05681/MultiplierSpace.lean`, alongside the repaired statement used throughout the formalization.

---

### 1. Polynomial Growth Condition at the Zero Frequency (`k = 0`)

- **Location**: `arXiv:2212.05681v1`, Section 3, Proposition 2 (`main.tex`, line 304).
- **Compiled statement**: The sequence `(c_k(u))_{k ∈ ℤⁿ}` of Fourier coefficients of a periodic distribution `u ∈ 𝓓'(𝕋ⁿ)` is said to have at most polynomial growth when there exist `m ∈ ℕ` and `K_m > 0` such that
  $$|c_k(u)| \le K_m \cdot |k|^m \qquad \text{for all } k \in \mathbb{Z}^n.$$
- **Discrepancy**: For any `m ≥ 1`, the right-hand side vanishes at `k = 0`, which forces `c_0(u) = 0`; for `m = 0`, the bound requires `(c_k(u))` to be uniformly bounded. Consequently, any periodic distribution with `c_0(u) ≠ 0` and unbounded Fourier coefficients fails the literal `K_m · |k|^m` inequality for all `m ∈ ℕ` and `K_m > 0`.
- **Lean counterexample**: `Papers.arxiv_2212_05681.errata_prop_periodic_distribution_poly_growth_counterexample` (`Papers/arxiv_2212_05681/MultiplierSpace.lean`), using the periodic distribution `u ∈ 𝓓'(𝕋ⁿ)` (`n ≥ 1`) with Fourier coefficients `c_k(u) = 1 + k₀`.
- **Repaired statement**: Replace `|k|^m` with `(1 + |k|)^m` (equivalently `1 + |k|^m`), formalized as `HasPolyGrowth` and proved in `Papers.arxiv_2212_05681.Defs` (`periodic_distribution_Fourier_coefficients`, `exists_periodicDist_of_hasPolyGrowth`).

---

### 2. Missing Complex Conjugation in the Displayed Statement of Proposition 6

- **Location**: `arXiv:2212.05681v1`, Section 5, Proposition 6 (`main.tex`, line 1103).
- **Compiled statement**: For `u ∈ H^s_p(𝕋ⁿ)` and `f ∈ 𝓓(𝕋ⁿ)`, the displayed formula in the proposition statement reads
  $$\langle u ; \mathbf{f} \rangle_{-s, \pi} = \langle \mathbf{f} ; u \rangle_{s, \pi} = u(\overline{f}).$$
- **Discrepancy**: The pairing `⟨· ; ·⟩_{s,π}` is sesquilinear (linear in the first argument and antilinear in the second), so `⟨𝐟 ; u⟩_{s,π} = \overline{⟨u ; 𝐟⟩_{-s,π}} = \overline{u(\overline{f})}` rather than `u(\overline{f})`. Indeed, the proof in the paper itself arrives at the conjugated identity `⟨𝐟 ; u⟩_{s,π} = \overline{u(\overline{f})}` at line 1155.
- **Lean counterexample**: `Papers.arxiv_2212_05681.errata_prop_dual_scalar_product_representation_counterexample` (`Papers/arxiv_2212_05681/MultiplierSpace.lean`), taking `u = i · 𝐟₀ ∈ H^s_p(𝕋ⁿ)` and `f = f₀ ∈ 𝓓(𝕋ⁿ)`, for which `⟨u ; 𝐟⟩_{-s,π} = u(\overline{f}) = i` whereas `⟨𝐟 ; u⟩_{s,π} = -i ≠ u(\overline{f})`.
- **Repaired statement**: `⟨u ; 𝐟⟩_{-s,π} = u(\overline{f})` and `⟨𝐟 ; u⟩_{s,π} = \overline{u(\overline{f})}`, formalized as `dualPairing_right_neg_ofSmooth` and `dualPairing_left_ofSmooth` in `Papers/arxiv_2212_05681/BesselSpaces.lean`.

---

### 3. Restated Fourier Coefficient Formula in Remark 4 and Lemma 1

- **Location**: `arXiv:2212.05681v1`, Section 3, Remark 4 (line 357) and Section 4, Lemma 1 (line 386).
- **Compiled statement**: In Section 3 (lines 281–282 and 324), the Fourier coefficient `C_k(f)` of `f ∈ 𝓓(𝕋ⁿ)` is defined with complex conjugation on the normalized basis function `g_k(x) = (2π)^{-n/2} e^{i ⟨k, x⟩}`:
  $$C_k(f) = \int_{[-\pi, \pi]^n} f_\pi(x) \cdot \overline{g_k(x)} \, dx.$$
  However, the restated reminder in Lemma 1 (line 386) omits the complex conjugation on `g_k(x)`, writing `∫_{[-π,π]ⁿ} f_π(x) · g_k(x) dx` (which equals `C_{-k}(f)`), and Remark 4 (line 357) additionally inserts a redundant prefactor `(2π)^{-n/2}` even though `g_k` already includes `(2π)^{-n/2}`.
- **Discrepancy**: Substituting the unconjugated reminder formula from line 386 into the pairing identity `u(f) = ∑_k c_k(u) · C_{-k}(f)` (line 382) yields `∑_k c_k(u) · C_k(f) ≠ u(f)`, and the line 357 formula differs from `C_k(f)` both by the missing conjugation and by the factor `(2π)^{-n/2}` when `n ≥ 1`.
- **Lean counterexamples**: `Papers.arxiv_2212_05681.errata_lemma_action_unconjugated_coeff_counterexample` (taking `n ≥ 1`, `u = 𝐟_{e₁}`, and `f = f_{-e₁}`, giving `u(f) = 1` vs. unconjugated sum `0`) and `Papers.arxiv_2212_05681.errata_remark_fourier_coeff_inverse_counterexample` (`Papers/arxiv_2212_05681/MultiplierSpace.lean`).
- **Repaired statement**: Retain the primary definition `C_k(f) = ∫_{[-π,π]ⁿ} f_π(x) · \overline{g_k(x)} dx` (`fourierCoeff` in `Papers/arxiv_2212_05681/Defs.lean`), with which both Remark 4 and Lemma 1 (`action_of_distribution_on_function` in `Papers/arxiv_2212_05681/PeriodicBesselOp.lean`) hold exactly.
