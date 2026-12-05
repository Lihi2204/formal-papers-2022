module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Paweł Siedlecki, Mario Ullrich,
   and Henryk Woźniakowski, "Exponential tractability of L_2-approximation with function values",
   arXiv:2205.04141 (v2), https://arxiv.org/abs/2205.04141 (Adv. Comput. Math. 49, 18 (2023),
   DOI 10.1007/s10444-023-10021-7). Original paper copyright (c) 2022-2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Approximation.L2SamplingWidth.Basic
public import PaperLib.Analysis.Approximation.L2SamplingWidth.DolbeaultKriegUllrich

import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Pietsch

/-!
# Information-Based Complexities, Exponential Width Duality, and Pietsch Comparison

This module formalizes the worst-case information-based complexities for $L_2(\mu)$-approximation
on function spaces in `MeasureTheory.FunctionSpaceL2`, their duality with stretched-exponential
Gelfand width decay, Pietsch's universal upper bound comparing linear widths against Gelfand
widths, and the 1-to-1 paper recall of the Dolbeault–Krieg–Ullrich $L_2$ sampling theorem under
standard Lean axioms:

1. **Extended-natural information complexities**: `Papers.arxiv_2205_04141.allComplexity`
   ($n^{\mathrm{all}}(\varepsilon, F)$), `Papers.arxiv_2205_04141.stdComplexity`
   ($n^{\mathrm{std}}(\varepsilon, F)$), and `Papers.arxiv_2205_04141.stdLinComplexity`
   ($n^{\mathrm{std\text{-}lin}}(\varepsilon, F)$), valued in `ℕ∞` (`ENat`) so unattainable error
   thresholds evaluate to `⊤` (`∞`) rather than clamping to `0` (witnessed on $\ell_2(\mathbb{N})$
   for all $\varepsilon < 1$).
2. **Stretched-exponential complexity-width equivalence**: mutual implications between
   polylogarithmic bounds on $n^{\mathrm{all}}(\varepsilon, F)$ and stretched-exponential bounds
   $c_n(F, L_2) \le \mathrm{e}\,\exp(-(n / A)^{1 / B})$ for all real $A, B > 0$ and integers
   $n \ge A$ (including the boundary equality $n = A$).
3. **Pietsch's linear-to-Gelfand width inequality**: $a_n(F, L_2) \le (1 + \sqrt{n})\,c_n(F, L_2)$
   for all $n \in \mathbb{N}$, and $a_n(F, L_2) \le 2\sqrt{n}\,c_n(F, L_2)$ for $n \ge 1$.
4. **Dolbeault–Krieg–Ullrich $L_2$ sampling theorem recall**: 1-to-1 paper recalls of Theorem 1 from
   `PaperLib.Analysis.Approximation.L2SamplingWidth.DolbeaultKriegUllrich`
   (`MeasureTheory.dolbeault_krieg_ullrich_samplingWidth_le` and
   `MeasureTheory.exists_nat_linearSamplingWidth_le_of_summable`), proved under standard Lean
   axioms.

## Main declarations

* `Papers.arxiv_2205_04141.stdComplexity`, `Papers.arxiv_2205_04141.allComplexity`,
  `Papers.arxiv_2205_04141.stdLinComplexity`: worst-case information-based complexities in `ℕ∞`.
* `Papers.arxiv_2205_04141.allComplexity_le_nat_iff`,
  `Papers.arxiv_2205_04141.stdComplexity_le_nat_iff`,
  `Papers.arxiv_2205_04141.stdLinComplexity_le_nat_iff`,
  `Papers.arxiv_2205_04141.toENNReal_allComplexity_le_ofReal_iff`,
  `Papers.arxiv_2205_04141.toENNReal_stdComplexity_le_ofReal_iff`,
  `Papers.arxiv_2205_04141.toENNReal_stdLinComplexity_le_ofReal_iff`: exact `ℕ` and `ℝ≥0∞` bound
  characterizations.
* `Papers.arxiv_2205_04141.allComplexity_ne_top_iff`,
  `Papers.arxiv_2205_04141.stdComplexity_ne_top_iff`,
  `Papers.arxiv_2205_04141.stdLinComplexity_ne_top_iff`,
  `Papers.arxiv_2205_04141.gelfandWidth_toNat_allComplexity_le`,
  `Papers.arxiv_2205_04141.samplingWidth_toNat_stdComplexity_le`,
  `Papers.arxiv_2205_04141.linearSamplingWidth_toNat_stdLinComplexity_le`: finiteness and
  `ENat.toNat` attainment.
* `Papers.arxiv_2205_04141.antitone_allComplexity`,
  `Papers.arxiv_2205_04141.antitone_stdComplexity`,
  `Papers.arxiv_2205_04141.antitone_stdLinComplexity`,
  `Papers.arxiv_2205_04141.allComplexity_le_stdComplexity`,
  `Papers.arxiv_2205_04141.stdComplexity_le_stdLinComplexity`,
  `Papers.arxiv_2205_04141.allComplexity_le_stdLinComplexity`: monotonicity and universal
  complexity inequalities.
* `Papers.arxiv_2205_04141.gelfandWidth_le_exp_of_allComplexity_le_Ioo`,
  `Papers.arxiv_2205_04141.gelfandWidth_le_exp_of_allComplexity_le_Ioc`,
  `Papers.arxiv_2205_04141.allComplexity_le_of_gelfandWidth_le_exp`: stretched-exponential
  equivalence between complexity and Gelfand widths.
* `Papers.arxiv_2205_04141.linearWidth_le_one_add_sqrt_mul_gelfandWidth`,
  `Papers.arxiv_2205_04141.linearWidth_le_two_sqrt_mul_gelfandWidth`: Pietsch's inequality for
  function-space unit-ball widths.
* `Papers.arxiv_2205_04141.allComplexity_lpTwoNat_eq_top_of_lt_one`,
  `Papers.arxiv_2205_04141.stdComplexity_lpTwoNat_eq_top_of_lt_one`,
  `Papers.arxiv_2205_04141.stdLinComplexity_lpTwoNat_eq_top_of_lt_one`,
  `Papers.arxiv_2205_04141.allComplexity_euclideanSpace_of_lt_one`,
  `Papers.arxiv_2205_04141.stdComplexity_euclideanSpace_of_lt_one`,
  `Papers.arxiv_2205_04141.stdLinComplexity_euclideanSpace_of_lt_one`: exact evaluations on
  $\ell_2(\mathbb{N})$ and $\mathbb{K}^d$.
* `Papers.arxiv_2205_04141.dolbeault_krieg_ullrich_samplingWidth_le`,
  `Papers.arxiv_2205_04141.exists_nat_linearSamplingWidth_le_of_summable`: 1-to-1 paper recalls of
  Theorem 1 from
  `PaperLib.Analysis.Approximation.L2SamplingWidth.DolbeaultKriegUllrich` under standard Lean
  axioms.

## Source correspondence

From `20230202-std-exp-tract.tex` (Section 1):
* Information-based complexities $n^{\mathrm{std}}$, $n^{\mathrm{all}}$, and
  $n^{\mathrm{std\text{-}lin}}$, together with universal ordering: `stdComplexity`,
  `allComplexity`, `stdLinComplexity`, `allComplexity_le_stdComplexity`,
  `stdComplexity_le_stdLinComplexity`, `allComplexity_le_stdLinComplexity`.
* `\label{eq:n}` and `\label{eq:c}` equivalence:
  `gelfandWidth_le_exp_of_allComplexity_le_Ioo`,
  `gelfandWidth_le_exp_of_allComplexity_le_Ioc`,
  `allComplexity_le_of_gelfandWidth_le_exp`.
* `\label{thm:DKU}` (Theorem 1): `dolbeault_krieg_ullrich_samplingWidth_le`,
  `exists_nat_linearSamplingWidth_le_of_summable`.
* `\label{thm:pietsch}`: `linearWidth_le_one_add_sqrt_mul_gelfandWidth`,
  `linearWidth_le_two_sqrt_mul_gelfandWidth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_04141

open MeasureTheory
open scoped ENNReal NNReal

/-! ### 1. Information-Based Complexities in `ℕ∞` -/

section Helpers

private lemma iInf_natCast_ne_top_iff {P : ℕ → Prop} :
    (⨅ (n : ℕ) (_ : P n), (n : ℕ∞)) ≠ ⊤ ↔ ∃ n : ℕ, P n :=
  ⟨fun hne ↦ by
    by_contra! hall
    exact hne (by simp [hall]),
    fun ⟨n, hn⟩ ↦ ((iInf₂_le n hn).trans_lt (ENat.natCast_lt_top n)).ne⟩

private lemma prop_toNat_iInf_natCast {P : ℕ → Prop}
    (hne : (⨅ (n : ℕ) (_ : P n), (n : ℕ∞)) ≠ ⊤) :
    P (ENat.toNat (⨅ (n : ℕ) (_ : P n), (n : ℕ∞))) := by
  set x : ℕ∞ := ⨅ (n : ℕ) (_ : P n), (n : ℕ∞)
  set k : ℕ := ENat.toNat x
  have hk : (k : ℕ∞) = x := ENat.natCast_toNat hne
  have hlt : x < ((k + 1 : ℕ) : ℕ∞) := by
    rw [← hk]
    exact_mod_cast Nat.lt_succ_self k
  obtain ⟨m, hm⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hmP, hmk⟩ := iInf_lt_iff.mp hm
  have hmk' : m ≤ k := Nat.lt_succ_iff.mp (by exact_mod_cast hmk)
  have hkm' : k ≤ m := by exact_mod_cast hk.le.trans (iInf₂_le m hmP)
  obtain rfl : m = k := le_antisymm hmk' hkm'
  exact hmP

private lemma iInf_natCast_le_iff_of_antitone {w : ℕ → ℝ} (hw : Antitone w) {ε : ℝ} {n : ℕ} :
    (⨅ (m : ℕ) (_ : w m ≤ ε), (m : ℕ∞)) ≤ (n : ℕ∞) ↔ w n ≤ ε :=
  ⟨fun hle ↦ by
    have hlt : (⨅ (m : ℕ) (_ : w m ≤ ε), (m : ℕ∞)) < ((n + 1 : ℕ) : ℕ∞) :=
      hle.trans_lt (by exact_mod_cast Nat.lt_succ_self n)
    obtain ⟨m, hm_lt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hm, hmn⟩ := iInf_lt_iff.mp hm_lt
    exact (hw (Nat.lt_succ_iff.mp (by exact_mod_cast hmn))).trans hm,
    fun hwn ↦ iInf₂_le n hwn⟩

private lemma toENNReal_iInf_natCast_le_ofReal_iff {P : ℕ → Prop} {B : ℝ} (hB : 0 ≤ B) :
    (((⨅ (n : ℕ) (_ : P n), (n : ℕ∞)) : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal B ↔
      ∃ n : ℕ, (n : ℝ) ≤ B ∧ P n := by
  set x : ℕ∞ := ⨅ (n : ℕ) (_ : P n), (n : ℕ∞)
  constructor
  · intro hxB
    have hx_top : x ≠ ⊤ := by
      rw [← ENat.toENNReal_ne_top]
      exact (hxB.trans_lt ENNReal.ofReal_lt_top).ne
    set k : ℕ := ENat.toNat x
    have hkP : P k := prop_toNat_iInf_natCast hx_top
    have hk_eq : (k : ℕ∞) = x := ENat.natCast_toNat hx_top
    have hk_enn : ENNReal.ofReal (k : ℝ) ≤ ENNReal.ofReal B := by
      calc ENNReal.ofReal (k : ℝ) = (k : ℝ≥0∞) := ENNReal.ofReal_natCast k
        _ = ((k : ℕ∞) : ℝ≥0∞) := (ENat.toENNReal_coe k).symm
        _ = (x : ℝ≥0∞) := by rw [hk_eq]
        _ ≤ ENNReal.ofReal B := hxB
    exact ⟨k, (ENNReal.ofReal_le_ofReal_iff hB).mp hk_enn, hkP⟩
  · rintro ⟨n, hnB, hPn⟩
    calc (x : ℝ≥0∞) ≤ ((n : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono (iInf₂_le n hPn)
      _ = ENNReal.ofReal (n : ℝ) := by rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hnB

private lemma antitone_iInf_natCast (w : ℕ → ℝ) :
    Antitone (fun ε : ℝ ↦ ⨅ (n : ℕ) (_ : w n ≤ ε), (n : ℕ∞)) :=
  fun _ _ hε ↦ le_iInf₂ fun n hn ↦ iInf₂_le n (hn.trans hε)

private lemma iInf_natCast_mono {w₁ w₂ : ℕ → ℝ} (hw : ∀ n : ℕ, w₁ n ≤ w₂ n) (ε : ℝ) :
    (⨅ (n : ℕ) (_ : w₁ n ≤ ε), (n : ℕ∞)) ≤ ⨅ (n : ℕ) (_ : w₂ n ≤ ε), (n : ℕ∞) :=
  le_iInf₂ fun n hn ↦ iInf₂_le n ((hw n).trans hn)

end Helpers

section ComplexityDefinitions

variable (𝕜 : Type*) (F : Type*) (D : Type*) [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D] (μ : Measure D)
  [FunctionSpaceL2 𝕜 F D μ]

/-- Worst-case standard information complexity
$n^{\mathrm{std}}(\varepsilon, F) \in \mathbb{N}_\infty$, defined as the minimal number of function
evaluations needed to approximate the unit ball of `F` in `Lp 𝕜 2 μ` within absolute error `ε`
(or `⊤` if no finite sample budget suffices). -/
noncomputable def stdComplexity (ε : ℝ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : samplingWidth 𝕜 F D μ n ≤ ε), (n : ℕ∞)

/-- Definitional unfolding of `stdComplexity`. -/
theorem stdComplexity_def (ε : ℝ) :
    stdComplexity 𝕜 F D μ ε = ⨅ (n : ℕ) (_ : samplingWidth 𝕜 F D μ n ≤ ε), (n : ℕ∞) :=
  (rfl)

/-- Worst-case linear information complexity
$n^{\mathrm{all}}(\varepsilon, F) \in \mathbb{N}_\infty$, defined as the minimal number of
continuous linear functionals needed to approximate the unit ball of `F` in `Lp 𝕜 2 μ` within
absolute error `ε` (or `⊤` if no finite budget suffices). -/
noncomputable def allComplexity (ε : ℝ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : gelfandWidth 𝕜 F D μ n ≤ ε), (n : ℕ∞)

/-- Definitional unfolding of `allComplexity`. -/
theorem allComplexity_def (ε : ℝ) :
    allComplexity 𝕜 F D μ ε = ⨅ (n : ℕ) (_ : gelfandWidth 𝕜 F D μ n ≤ ε), (n : ℕ∞) :=
  (rfl)

/-- Worst-case linear standard information complexity
$n^{\mathrm{std\text{-}lin}}(\varepsilon, F) \in \mathbb{N}_\infty$, defined as the minimal number
of function evaluations needed by a linear sampling algorithm to achieve unit-ball `Lp 𝕜 2 μ` error
at most `ε` (or `⊤` if no finite sample budget suffices). -/
noncomputable def stdLinComplexity (ε : ℝ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : linearSamplingWidth 𝕜 F D μ n ≤ ε), (n : ℕ∞)

/-- Definitional unfolding of `stdLinComplexity`. -/
theorem stdLinComplexity_def (ε : ℝ) :
    stdLinComplexity 𝕜 F D μ ε = ⨅ (n : ℕ) (_ : linearSamplingWidth 𝕜 F D μ n ≤ ε), (n : ℕ∞) :=
  (rfl)

end ComplexityDefinitions

section ComplexityAPI

variable {𝕜 : Type*} {F : Type*} {D : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D] {μ : Measure D}
  [FunctionSpaceL2 𝕜 F D μ]

/-- If `samplingWidth 𝕜 F D μ n ≤ ε`, then `stdComplexity 𝕜 F D μ ε ≤ n`. -/
theorem stdComplexity_le_nat_of_samplingWidth_le {n : ℕ} {ε : ℝ}
    (h : samplingWidth 𝕜 F D μ n ≤ ε) :
    stdComplexity 𝕜 F D μ ε ≤ (n : ℕ∞) :=
  iInf₂_le n h

/-- If `gelfandWidth 𝕜 F D μ n ≤ ε`, then `allComplexity 𝕜 F D μ ε ≤ n`. -/
theorem allComplexity_le_nat_of_gelfandWidth_le {n : ℕ} {ε : ℝ}
    (h : gelfandWidth 𝕜 F D μ n ≤ ε) :
    allComplexity 𝕜 F D μ ε ≤ (n : ℕ∞) :=
  iInf₂_le n h

/-- If `linearSamplingWidth 𝕜 F D μ n ≤ ε`, then `stdLinComplexity 𝕜 F D μ ε ≤ n`. -/
theorem stdLinComplexity_le_nat_of_linearSamplingWidth_le {n : ℕ} {ε : ℝ}
    (h : linearSamplingWidth 𝕜 F D μ n ≤ ε) :
    stdLinComplexity 𝕜 F D μ ε ≤ (n : ℕ∞) :=
  iInf₂_le n h

/-- Exact characterization of natural upper bounds on `allComplexity` via `gelfandWidth`. -/
theorem allComplexity_le_nat_iff {ε : ℝ} {n : ℕ} :
    allComplexity 𝕜 F D μ ε ≤ (n : ℕ∞) ↔ gelfandWidth 𝕜 F D μ n ≤ ε :=
  iInf_natCast_le_iff_of_antitone antitone_gelfandWidth

/-- On a nonempty domain `D`, `stdComplexity 𝕜 F D μ ε ≤ n` if and only if
`samplingWidth 𝕜 F D μ n ≤ ε`. -/
theorem stdComplexity_le_nat_iff [Nonempty D] {ε : ℝ} {n : ℕ} :
    stdComplexity 𝕜 F D μ ε ≤ (n : ℕ∞) ↔ samplingWidth 𝕜 F D μ n ≤ ε :=
  iInf_natCast_le_iff_of_antitone antitone_samplingWidth

/-- On a nonempty domain `D`, `stdLinComplexity 𝕜 F D μ ε ≤ n` if and only if
`linearSamplingWidth 𝕜 F D μ n ≤ ε`. -/
theorem stdLinComplexity_le_nat_iff [Nonempty D] {ε : ℝ} {n : ℕ} :
    stdLinComplexity 𝕜 F D μ ε ≤ (n : ℕ∞) ↔ linearSamplingWidth 𝕜 F D μ n ≤ ε :=
  iInf_natCast_le_iff_of_antitone antitone_linearSamplingWidth

/-- For `0 ≤ B`, `(allComplexity 𝕜 F D μ ε : ℝ≥0∞) ≤ ENNReal.ofReal B` holds if and only if there
exists `n : ℕ` with `(n : ℝ) ≤ B` and `gelfandWidth 𝕜 F D μ n ≤ ε`. -/
theorem toENNReal_allComplexity_le_ofReal_iff {ε B : ℝ} (hB : 0 ≤ B) :
    (allComplexity 𝕜 F D μ ε : ℝ≥0∞) ≤ ENNReal.ofReal B ↔
      ∃ n : ℕ, (n : ℝ) ≤ B ∧ gelfandWidth 𝕜 F D μ n ≤ ε :=
  toENNReal_iInf_natCast_le_ofReal_iff hB

/-- For `0 ≤ B`, `(stdComplexity 𝕜 F D μ ε : ℝ≥0∞) ≤ ENNReal.ofReal B` holds if and only if there
exists `n : ℕ` with `(n : ℝ) ≤ B` and `samplingWidth 𝕜 F D μ n ≤ ε`. -/
theorem toENNReal_stdComplexity_le_ofReal_iff {ε B : ℝ} (hB : 0 ≤ B) :
    (stdComplexity 𝕜 F D μ ε : ℝ≥0∞) ≤ ENNReal.ofReal B ↔
      ∃ n : ℕ, (n : ℝ) ≤ B ∧ samplingWidth 𝕜 F D μ n ≤ ε :=
  toENNReal_iInf_natCast_le_ofReal_iff hB

/-- For `0 ≤ B`, `(stdLinComplexity 𝕜 F D μ ε : ℝ≥0∞) ≤ ENNReal.ofReal B` holds if and only if
there exists `n : ℕ` with `(n : ℝ) ≤ B` and `linearSamplingWidth 𝕜 F D μ n ≤ ε`. -/
theorem toENNReal_stdLinComplexity_le_ofReal_iff {ε B : ℝ} (hB : 0 ≤ B) :
    (stdLinComplexity 𝕜 F D μ ε : ℝ≥0∞) ≤ ENNReal.ofReal B ↔
      ∃ n : ℕ, (n : ℝ) ≤ B ∧ linearSamplingWidth 𝕜 F D μ n ≤ ε :=
  toENNReal_iInf_natCast_le_ofReal_iff hB

/-- `allComplexity 𝕜 F D μ ε` is finite (`≠ ⊤`) if and only if some finite `n : ℕ` achieves
`gelfandWidth 𝕜 F D μ n ≤ ε`. -/
theorem allComplexity_ne_top_iff {ε : ℝ} :
    allComplexity 𝕜 F D μ ε ≠ ⊤ ↔ ∃ n : ℕ, gelfandWidth 𝕜 F D μ n ≤ ε :=
  iInf_natCast_ne_top_iff

/-- `stdComplexity 𝕜 F D μ ε` is finite (`≠ ⊤`) if and only if some finite `n : ℕ` achieves
`samplingWidth 𝕜 F D μ n ≤ ε`. -/
theorem stdComplexity_ne_top_iff {ε : ℝ} :
    stdComplexity 𝕜 F D μ ε ≠ ⊤ ↔ ∃ n : ℕ, samplingWidth 𝕜 F D μ n ≤ ε :=
  iInf_natCast_ne_top_iff

/-- `stdLinComplexity 𝕜 F D μ ε` is finite (`≠ ⊤`) if and only if some finite `n : ℕ` achieves
`linearSamplingWidth 𝕜 F D μ n ≤ ε`. -/
theorem stdLinComplexity_ne_top_iff {ε : ℝ} :
    stdLinComplexity 𝕜 F D μ ε ≠ ⊤ ↔ ∃ n : ℕ, linearSamplingWidth 𝕜 F D μ n ≤ ε :=
  iInf_natCast_ne_top_iff

/-- Whenever `allComplexity 𝕜 F D μ ε ≠ ⊤`, its natural-number projection attains Gelfand width at
most `ε`. -/
theorem gelfandWidth_toNat_allComplexity_le {ε : ℝ} (h : allComplexity 𝕜 F D μ ε ≠ ⊤) :
    gelfandWidth 𝕜 F D μ (ENat.toNat (allComplexity 𝕜 F D μ ε)) ≤ ε :=
  prop_toNat_iInf_natCast h

/-- Whenever `stdComplexity 𝕜 F D μ ε ≠ ⊤`, its natural-number projection attains sampling width at
most `ε`. -/
theorem samplingWidth_toNat_stdComplexity_le {ε : ℝ} (h : stdComplexity 𝕜 F D μ ε ≠ ⊤) :
    samplingWidth 𝕜 F D μ (ENat.toNat (stdComplexity 𝕜 F D μ ε)) ≤ ε :=
  prop_toNat_iInf_natCast h

/-- Whenever `stdLinComplexity 𝕜 F D μ ε ≠ ⊤`, its natural-number projection attains linear
sampling width at most `ε`. -/
theorem linearSamplingWidth_toNat_stdLinComplexity_le {ε : ℝ}
    (h : stdLinComplexity 𝕜 F D μ ε ≠ ⊤) :
    linearSamplingWidth 𝕜 F D μ (ENat.toNat (stdLinComplexity 𝕜 F D μ ε)) ≤ ε :=
  prop_toNat_iInf_natCast h

/-- `allComplexity 𝕜 F D μ` is antitone in the error threshold `ε`. -/
theorem antitone_allComplexity : Antitone (allComplexity 𝕜 F D μ) :=
  antitone_iInf_natCast _

/-- `stdComplexity 𝕜 F D μ` is antitone in the error threshold `ε`. -/
theorem antitone_stdComplexity : Antitone (stdComplexity 𝕜 F D μ) :=
  antitone_iInf_natCast _

/-- `stdLinComplexity 𝕜 F D μ` is antitone in the error threshold `ε`. -/
theorem antitone_stdLinComplexity : Antitone (stdLinComplexity 𝕜 F D μ) :=
  antitone_iInf_natCast _

/-- Arbitrary continuous linear information requires no more evaluations than standard point
evaluations: $n^{\mathrm{all}}(\varepsilon, F) \le n^{\mathrm{std}}(\varepsilon, F)$. -/
theorem allComplexity_le_stdComplexity (ε : ℝ) :
    allComplexity 𝕜 F D μ ε ≤ stdComplexity 𝕜 F D μ ε :=
  iInf_natCast_mono gelfandWidth_le_samplingWidth ε

/-- Nonlinear algorithms based on point evaluations require no more samples than linear sampling
algorithms: $n^{\mathrm{std}}(\varepsilon, F) \le n^{\mathrm{std\text{-}lin}}(\varepsilon, F)$. -/
theorem stdComplexity_le_stdLinComplexity (ε : ℝ) :
    stdComplexity 𝕜 F D μ ε ≤ stdLinComplexity 𝕜 F D μ ε :=
  iInf_natCast_mono samplingWidth_le_linearSamplingWidth ε

/-- Arbitrary continuous linear information requires no more evaluations than linear sampling
algorithms: $n^{\mathrm{all}}(\varepsilon, F) \le n^{\mathrm{std\text{-}lin}}(\varepsilon, F)$. -/
theorem allComplexity_le_stdLinComplexity (ε : ℝ) :
    allComplexity 𝕜 F D μ ε ≤ stdLinComplexity 𝕜 F D μ ε :=
  (allComplexity_le_stdComplexity ε).trans (stdComplexity_le_stdLinComplexity ε)

/-! ### 2. Equivalence Between Polylogarithmic Complexity and Exponential Gelfand Decay -/

/-- If $n^{\mathrm{all}}(\varepsilon, F) \le A\,(1 + \ln \varepsilon^{-1})^B$ for all
$\varepsilon \in (0, 1)$ with $A > 0$ and $B > 0$, then for every integer $n \ge A$,
$c_n(F, L_2) \le \mathrm{e}\,\exp(-(n / A)^{1 / B})$. -/
theorem gelfandWidth_le_exp_of_allComplexity_le_Ioo {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (allComplexity 𝕜 F D μ ε : ℝ≥0∞) ≤ ENNReal.ofReal (A * (1 + Real.log ε⁻¹) ^ B))
    {n : ℕ} (hn : A ≤ (n : ℝ)) :
    gelfandWidth 𝕜 F D μ n ≤ Real.exp 1 * Real.exp (-(((n : ℝ) / A) ^ (1 / B))) := by
  rcases hn.lt_or_eq with hlt | heq
  · have hdiv_gt : 1 < (n : ℝ) / A := (one_lt_div hA).mpr hlt
    set x : ℝ := ((n : ℝ) / A) ^ (1 / B)
    have hx_gt : 1 < x := Real.one_lt_rpow hdiv_gt (one_div_pos.mpr hB)
    set ε : ℝ := Real.exp (1 - x)
    have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    have hlog : 1 + Real.log ε⁻¹ = x := by
      have hinv : ε⁻¹ = Real.exp (x - 1) := by
        rw [← Real.exp_neg]
        ring_nf
      rw [hinv, Real.log_exp]
      ring
    have hrhs : A * (1 + Real.log ε⁻¹) ^ B = (n : ℝ) := by
      rw [hlog]
      dsimp [x]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hB.ne', Real.rpow_one,
        mul_div_cancel₀ _ hA.ne']
    have hle_enn : (allComplexity 𝕜 F D μ ε : ℝ≥0∞) ≤ ((n : ℕ∞) : ℝ≥0∞) := by
      have h1 := h ε hε_mem
      rwa [hrhs, ENNReal.ofReal_natCast, ← ENat.toENNReal_coe] at h1
    have hle_nat : allComplexity 𝕜 F D μ ε ≤ (n : ℕ∞) := ENat.toENNReal_le.mp hle_enn
    have hgelf : gelfandWidth 𝕜 F D μ n ≤ ε := allComplexity_le_nat_iff.mp hle_nat
    refine hgelf.trans_eq ?_
    dsimp [ε, x]
    rw [sub_eq_add_neg, Real.exp_add]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := heq ▸ hA
    have hrhs_one : Real.exp 1 * Real.exp (-(((n : ℝ) / A) ^ (1 / B))) = 1 := by
      rw [← heq, div_self hA.ne', Real.one_rpow, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hrhs_one]
    set u : ℝ := ((n : ℝ) + 1 / 2) / (n : ℝ)
    have hu_gt : 1 < u := (one_lt_div hn_pos).mpr (by linarith)
    set δ : ℝ := u ^ (1 / B) - 1
    have hδ_pos : 0 < δ := sub_pos.mpr (Real.one_lt_rpow hu_gt (one_div_pos.mpr hB))
    set ε : ℝ := Real.exp (-δ)
    have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ_pos)⟩
    have hlog : 1 + Real.log ε⁻¹ = u ^ (1 / B) := by
      rw [show ε⁻¹ = Real.exp δ by simp [ε, Real.exp_neg], Real.log_exp]
      dsimp [δ]
      ring
    have hval : A * (1 + Real.log ε⁻¹) ^ B = (n : ℝ) + 1 / 2 := by
      rw [heq, hlog, ← Real.rpow_mul (by positivity), one_div_mul_cancel hB.ne', Real.rpow_one]
      exact mul_div_cancel₀ _ hn_pos.ne'
    have hlt_enn : (allComplexity 𝕜 F D μ ε : ℝ≥0∞) < (((n + 1 : ℕ) : ℕ∞) : ℝ≥0∞) := by
      refine (h ε hε_mem).trans_lt ?_
      rw [hval, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
      push_cast
      linarith
    have hlt_nat : allComplexity 𝕜 F D μ ε < ((n + 1 : ℕ) : ℕ∞) :=
      ENat.toENNReal_lt.mp hlt_enn
    have hle_nat : allComplexity 𝕜 F D μ ε ≤ (n : ℕ∞) := by
      cases hc : allComplexity 𝕜 F D μ ε with
      | top => simp [hc] at hlt_nat
      | coe m =>
        rw [hc] at hlt_nat
        exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt_nat))
    exact (allComplexity_le_nat_iff.mp hle_nat).trans hε_mem.2.le

/-- If $n^{\mathrm{all}}(\varepsilon, F) \le A\,(1 + \ln \varepsilon^{-1})^B$ for all
$\varepsilon \in (0, 1]$ with $A > 0$ and $B > 0$, then for every integer $n \ge A$,
$c_n(F, L_2) \le \mathrm{e}\,\exp(-(n / A)^{1 / B})$. -/
theorem gelfandWidth_le_exp_of_allComplexity_le_Ioc {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      (allComplexity 𝕜 F D μ ε : ℝ≥0∞) ≤ ENNReal.ofReal (A * (1 + Real.log ε⁻¹) ^ B))
    {n : ℕ} (hn : A ≤ (n : ℝ)) :
    gelfandWidth 𝕜 F D μ n ≤ Real.exp 1 * Real.exp (-(((n : ℝ) / A) ^ (1 / B))) :=
  gelfandWidth_le_exp_of_allComplexity_le_Ioo hA hB
    (fun ε hε ↦ h ε (Set.Ioo_subset_Ioc_self hε)) hn

/-- Conversely, if $c_n(F, L_2) \le \mathrm{e}\,\exp(-(n / A)^{1 / B})$ for all integers $n \ge A$
(with $A > 0$ and $B > 0$), then for every $\varepsilon \in (0, 1]$,
$n^{\mathrm{all}}(\varepsilon, F) \le A\,(1 + \ln \varepsilon^{-1})^B + 1$. -/
theorem allComplexity_le_of_gelfandWidth_le_exp {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ n : ℕ, A ≤ (n : ℝ) →
      gelfandWidth 𝕜 F D μ n ≤ Real.exp 1 * Real.exp (-(((n : ℝ) / A) ^ (1 / B))))
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    (allComplexity 𝕜 F D μ ε : ℝ≥0∞) ≤ ENNReal.ofReal (A * (1 + Real.log ε⁻¹) ^ B + 1) := by
  have hinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2
  have hlog_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg hinv_ge
  have hbase_ge : 1 ≤ 1 + Real.log ε⁻¹ := by linarith
  have hrpow_ge : 1 ≤ (1 + Real.log ε⁻¹) ^ B := Real.one_le_rpow hbase_ge hB.le
  set x : ℝ := A * (1 + Real.log ε⁻¹) ^ B
  have hAx : A ≤ x := le_mul_of_one_le_right hA.le hrpow_ge
  have hx_pos : 0 < x := hA.trans_le hAx
  set n : ℕ := ⌈x⌉₊
  have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
  have hn_lt : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have hgelf : gelfandWidth 𝕜 F D μ n ≤ ε := by
    refine (h n (hAx.trans hxn)).trans ?_
    have hdiv_ge : (1 + Real.log ε⁻¹) ^ B ≤ (n : ℝ) / A :=
      (le_div_iff₀' hA).mpr hxn
    have hpow_ge : 1 + Real.log ε⁻¹ ≤ ((n : ℝ) / A) ^ (1 / B) := by
      calc 1 + Real.log ε⁻¹
          = ((1 + Real.log ε⁻¹) ^ B) ^ (1 / B) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hB.ne', Real.rpow_one]
        _ ≤ ((n : ℝ) / A) ^ (1 / B) :=
            Real.rpow_le_rpow (by positivity) hdiv_ge (one_div_nonneg.mpr hB.le)
    rw [← Real.exp_add, ← Real.exp_log hε.1]
    refine Real.exp_le_exp.mpr ?_
    have hlog_inv : Real.log ε⁻¹ = -Real.log ε := Real.log_inv ε
    linarith
  exact (toENNReal_allComplexity_le_ofReal_iff (by positivity)).mpr ⟨n, hn_lt.le, hgelf⟩

end ComplexityAPI

/-! ### 3. Pietsch's Linear-to-Gelfand Width Inequality -/

section PietschWidthBounds

/-- **Pietsch's linear-to-Gelfand width inequality**: for every $L_2(\mu)$-embedded function space
`F` over $\mathbb{R}$ or $\mathbb{C}$ and every $n \in \mathbb{N}$,
$a_n(F, L_2) \le (1 + \sqrt{n})\,c_n(F, L_2)$. -/
theorem linearWidth_le_one_add_sqrt_mul_gelfandWidth
    {𝕜 F D : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [MeasurableSpace D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ] (n : ℕ) :
    linearWidth 𝕜 F D μ n ≤ (1 + Real.sqrt n) * gelfandWidth 𝕜 F D μ n := by
  rw [linearWidth_eq_singularValue]
  exact ((FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D)
    (μ := μ)).singularValue_le_one_add_sqrt_mul_gelfandNumber n).trans
    (mul_le_mul_of_nonneg_left (gelfandNumber_le_gelfandWidth n) (by positivity))

/-- **Pietsch's $2\sqrt{n}$ linear-to-Gelfand width inequality**: for every $L_2(\mu)$-embedded
function space `F` over $\mathbb{R}$ or $\mathbb{C}$ and every integer $n \ge 1$,
$a_n(F, L_2) \le 2\sqrt{n}\,c_n(F, L_2)$. -/
theorem linearWidth_le_two_sqrt_mul_gelfandWidth
    {𝕜 F D : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [MeasurableSpace D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ] {n : ℕ} (hn : 1 ≤ n) :
    linearWidth 𝕜 F D μ n ≤ 2 * Real.sqrt n * gelfandWidth 𝕜 F D μ n := by
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  exact (linearWidth_le_one_add_sqrt_mul_gelfandWidth μ n).trans
    (mul_le_mul_of_nonneg_right (by linarith) (gelfandWidth_nonneg n))

end PietschWidthBounds

/-! ### 4. Exact Complexity Evaluations on $\ell_2(\mathbb{N})$ and $\mathbb{K}^d$ -/

section ConcreteEvaluations

/-- On $\ell_2(\mathbb{N})$ over `(ℕ, Measure.count)`, every error threshold $\varepsilon < 1$ is
unattainable by finitely many continuous linear functionals: `allComplexity = ⊤`. -/
@[simp, grind =]
theorem allComplexity_lpTwoNat_eq_top_of_lt_one (𝕜 : Type*) [RCLike 𝕜] {ε : ℝ} (hε : ε < 1) :
    allComplexity 𝕜 (lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) ℕ Measure.count ε = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := allComplexity_ne_top_iff.mp hne
  rw [gelfandWidth_lpTwoNat] at hn
  exact hε.not_ge hn

/-- On $\ell_2(\mathbb{N})$ over `(ℕ, Measure.count)`, every error threshold $\varepsilon < 1$ has
`stdComplexity = ⊤`. -/
@[simp, grind =]
theorem stdComplexity_lpTwoNat_eq_top_of_lt_one (𝕜 : Type*) [RCLike 𝕜] {ε : ℝ} (hε : ε < 1) :
    stdComplexity 𝕜 (lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) ℕ Measure.count ε = ⊤ :=
  top_unique ((allComplexity_lpTwoNat_eq_top_of_lt_one 𝕜 hε).symm.le.trans
    (allComplexity_le_stdComplexity ε))

/-- On $\ell_2(\mathbb{N})$ over `(ℕ, Measure.count)`, every error threshold $\varepsilon < 1$ has
`stdLinComplexity = ⊤`. -/
@[simp, grind =]
theorem stdLinComplexity_lpTwoNat_eq_top_of_lt_one (𝕜 : Type*) [RCLike 𝕜] {ε : ℝ} (hε : ε < 1) :
    stdLinComplexity 𝕜 (lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) ℕ Measure.count ε = ⊤ :=
  top_unique ((stdComplexity_lpTwoNat_eq_top_of_lt_one 𝕜 hε).symm.le.trans
    (stdComplexity_le_stdLinComplexity ε))

/-- On `EuclideanSpace 𝕜 (Fin d)` over `(Fin d, Measure.count)`, for $0 \le \varepsilon < 1$, the
linear information complexity equals `(d : ℕ∞)`. -/
@[simp, grind =]
theorem allComplexity_euclideanSpace_of_lt_one (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    allComplexity 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count ε = d := by
  refine le_antisymm ?_ ?_
  · refine allComplexity_le_nat_of_gelfandWidth_le ?_
    simp [gelfandWidth_euclideanSpace, hε0]
  · refine le_iInf₂ fun n hn ↦ ?_
    rw [gelfandWidth_euclideanSpace] at hn
    split_ifs at hn with hnd
    · exact absurd hn hε1.not_ge
    · exact Nat.cast_le.mpr (not_lt.mp hnd)

/-- On `EuclideanSpace 𝕜 (Fin d)` over `(Fin d, Measure.count)`, for $0 \le \varepsilon < 1$, the
linear standard information complexity equals `(d : ℕ∞)`. -/
@[simp, grind =]
theorem stdLinComplexity_euclideanSpace_of_lt_one (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    stdLinComplexity 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count ε = d := by
  refine le_antisymm ?_ ?_
  · refine stdLinComplexity_le_nat_of_linearSamplingWidth_le ?_
    simp [linearSamplingWidth_euclideanSpace, hε0]
  · exact (allComplexity_euclideanSpace_of_lt_one 𝕜 d hε0 hε1).symm.le.trans
      (allComplexity_le_stdLinComplexity ε)

/-- On `EuclideanSpace 𝕜 (Fin d)` over `(Fin d, Measure.count)`, for $0 \le \varepsilon < 1$, the
standard information complexity equals `(d : ℕ∞)`. -/
@[simp, grind =]
theorem stdComplexity_euclideanSpace_of_lt_one (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    stdComplexity 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count ε = d :=
  le_antisymm
    ((stdComplexity_le_stdLinComplexity ε).trans_eq
      (stdLinComplexity_euclideanSpace_of_lt_one 𝕜 d hε0 hε1))
    ((allComplexity_euclideanSpace_of_lt_one 𝕜 d hε0 hε1).symm.le.trans
      (allComplexity_le_stdComplexity ε))

end ConcreteEvaluations

/-! ### 5. Dolbeault–Krieg–Ullrich $L_2$ Sampling Theorem Recall -/

section DolbeaultKriegUllrichRecall

/-- **Dolbeault–Krieg–Ullrich sharp $L_2$ sampling bound** (`\label{thm:DKU}`, recalling
`MeasureTheory.dolbeault_krieg_ullrich_samplingWidth_le` from
`PaperLib.Analysis.Approximation.L2SamplingWidth.DolbeaultKriegUllrich`, proved under standard
Lean axioms via Srivastava's Kadison–Singer spectral partition theorem): for every `0 < r < 2`,
there exists an integer `b ≥ 1` such that for every separable `𝕜`-Banach space `F` (`RCLike 𝕜`)
of functions on a nonempty measurable space `(D, μ)` satisfying `FunctionSpaceL2 𝕜 F D μ` and every
integer `n ≥ 2`, the `(b * n)`-point linear sampling width in `Lp 𝕜 2 μ` is bounded in `ℝ≥0∞` by
the normalized $\ell_r$ tail of the linear widths. -/
theorem dolbeault_krieg_ullrich_samplingWidth_le.{u, v, w}
    {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    ∃ b : ℕ, 1 ≤ b ∧
      ∀ (𝕜 : Type u) (F : Type v) (D : Type w) [RCLike 𝕜]
        [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
        [TopologicalSpace.SeparableSpace F]
        [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
        (n : ℕ), 2 ≤ n →
        ENNReal.ofReal (linearSamplingWidth 𝕜 F D μ (b * n)) ≤
          ((n : ℝ≥0∞)⁻¹ *
            ∑' k : ℕ, ENNReal.ofReal (linearWidth 𝕜 F D μ (n + k)) ^ r) ^ (1 / r) :=
  MeasureTheory.dolbeault_krieg_ullrich_samplingWidth_le.{u, v, w} hr0 hr2

/-- **Real-valued Dolbeault–Krieg–Ullrich $L_2$ sampling bound** (`\label{thm:DKU}`, recalling
`MeasureTheory.exists_nat_linearSamplingWidth_le_of_summable` from
`PaperLib.Analysis.Approximation.L2SamplingWidth.DolbeaultKriegUllrich`, proved under standard
Lean axioms): for every `0 < r < 2`, there exists `b ≥ 1` such that for every separable Banach
function space `F` in `FunctionSpaceL2 𝕜 F D μ` on a nonempty domain `D` and every `n ≥ 2`,
summability of `k ↦ linearWidth 𝕜 F D μ k ^ r` bounds `linearSamplingWidth 𝕜 F D μ (b * n)` by
`((n : ℝ)⁻¹ * ∑' k, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r)`. -/
theorem exists_nat_linearSamplingWidth_le_of_summable.{u, v, w}
    {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    ∃ b : ℕ, 1 ≤ b ∧
      ∀ (𝕜 : Type u) (F : Type v) (D : Type w) [RCLike 𝕜]
        [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
        [TopologicalSpace.SeparableSpace F]
        [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
        (n : ℕ), 2 ≤ n →
        Summable (fun k : ℕ ↦ linearWidth 𝕜 F D μ k ^ r) →
        linearSamplingWidth 𝕜 F D μ (b * n) ≤
          ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r) :=
  MeasureTheory.exists_nat_linearSamplingWidth_le_of_summable.{u, v, w} hr0 hr2

end DolbeaultKriegUllrichRecall

end Papers.arxiv_2205_04141
