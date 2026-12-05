module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ingebretson, "The Hausdorff and
   packing measure of some digital expansions", arXiv:2204.04725,
   https://arxiv.org/abs/2204.04725, DOI: https://doi.org/10.4064/aa220124-25-11. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04725.SelfSimilarDensity
public import Papers.arxiv_2204_04725.HausdorffMeasure
public import Papers.arxiv_2204_04725.PackingMeasure

/-!
# Exact Hausdorff and Packing Measure of Restricted-Digit Cantor Sets $C(n, l)$

Main theorem of Daniel Ingebretson, *The Hausdorff and packing measure of some
digital expansions* (`arXiv:2204.04725`), together with exact real-valued / ENNReal formulas and
concrete ternary and decimal instantiations verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_04725.maximalIntervalDensity_eq`: exact evaluation
  $d_{\max} = ((n - 1) / (l - 1))^{-s(n, l)}$.
* `Papers.arxiv_2204_04725.hausdorffMeasure_digitCantorSet_eq`: exact Hausdorff measure
  $\mathcal{H}^{s(n, l)}(C(n, l)) = \bigl(\frac{n - 1}{l - 1}\bigr)^{s(n, l)}$.
* `Papers.arxiv_2204_04725.packingMeasure_digitCantorSet_eq`: exact packing measure
  $\mathcal{P}^{s(n, l)}(C(n, l)) = 2^{s(n, l)}$.
* `Papers.arxiv_2204_04725.exactMeasures_digitCantorSet`: combined statement of Theorem 1.
* `Papers.arxiv_2204_04725.exactMeasures_ternaryExample`: concrete instantiation $C(2, 3)$
  giving $\mathcal{H}^{\log 2 / \log 3}(C(2, 3)) = 2^{-\log 2 / \log 3}$ and
  $\mathcal{P}^{\log 2 / \log 3}(C(2, 3)) = 2^{\log 2 / \log 3}$.
* `Papers.arxiv_2204_04725.exactMeasures_nonTernary_example`: concrete instantiation $C(3, 10)$
  giving $\mathcal{H}^{\log 3 / \log 10}(C(3, 10)) = (2 / 9)^{\log 3 / \log 10}$ and
  $\mathcal{P}^{\log 3 / \log 10}(C(3, 10)) = 2^{\log 3 / \log 10}$.

## Source correspondence

* `main.tex` (`arXiv:2204.04725`):
  * Theorem 1 (, lines 78–86): `exactMeasures_digitCantorSet`,
    `hausdorffMeasure_digitCantorSet_eq`, `packingMeasure_digitCantorSet_eq`.
  * Section 3 (lines 234–252): `maximalIntervalDensity_eq`.

## Formalization Notes

See `README.md#formalization-notes` for Proposition 3.6, which fails for
$i \ge 1$ and is replaced in `HausdorffMeasure.lean` by cluster-boundary rounding while keeping
Proposition 3.1 and Theorem 1 unconditionally true.
-/

public section

namespace Papers.arxiv_2204_04725

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

section MainTheorem

/-- Exact maximal closed-interval density $d_{\max} = ((n - 1) / (l - 1))^{-s(n, l)}$ for
$2 \le n < l$. -/
theorem maximalIntervalDensity_eq {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    maximalIntervalDensity n l = (((n : ℝ) - 1) / ((l : ℝ) - 1)) ^ (-digitDim n l) := by
  rw [← digitSup_def]
  exact tendsto_nhds_unique (tendsto_maxBasicDensity_maximalIntervalDensity hn hl)
    (tendsto_maxBasicDensity_digitSup_rpow_neg hn hl)

/-- Exact $s(n, l)$-dimensional Hausdorff measure of $C(n, l)$:
$\mathcal{H}^{s(n, l)}(C(n, l)) = \bigl(\frac{n - 1}{l - 1}\bigr)^{s(n, l)}$ for $2 \le n < l$. -/
theorem hausdorffMeasure_digitCantorSet_eq {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    μH[digitDim n l] (digitCantorSet n l) =
      ENNReal.ofReal ((((n : ℝ) - 1) / ((l : ℝ) - 1)) ^ digitDim n l) := by
  have hr_pos : 0 < ((n : ℝ) - 1) / ((l : ℝ) - 1) := by
    rw [← digitSup_def]; exact digitSup_pos hn (by omega)
  rw [hausdorffMeasure_digitCantorSet_eq_inv_maximalIntervalDensity hn hl,
    maximalIntervalDensity_eq hn hl, Real.rpow_neg hr_pos.le, inv_inv]

/-- Exact $s(n, l)$-dimensional packing measure of $C(n, l)$:
$\mathcal{P}^{s(n, l)}(C(n, l)) = 2^{s(n, l)}$ for $2 \le n < l$. -/
theorem packingMeasure_digitCantorSet_eq {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    packingMeasure (digitDim n l) (digitCantorSet n l) =
      ENNReal.ofReal ((2 : ℝ) ^ digitDim n l) := by
  rw [packingMeasure_digitCantorSet_eq_inv_minimalCenteredDensity hn hl,
    minimalCenteredDensity_eq hn hl, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]

/-- Exact Hausdorff and packing measures of $C(n, l)$: for integers $l > n \ge 2$ and
$s(n, l) = \log n / \log l$, $\mathcal{H}^{s(n, l)}(C(n, l)) = ((n - 1) / (l - 1))^{s(n, l)}$ and
$\mathcal{P}^{s(n, l)}(C(n, l)) = 2^{s(n, l)}$ (together with the matching real-measure
equalities, Hausdorff/packing dimension $s(n, l)$, and zero Lebesgue measure). -/
theorem exactMeasures_digitCantorSet {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    μH[digitDim n l] (digitCantorSet n l) =
        ENNReal.ofReal ((((n : ℝ) - 1) / ((l : ℝ) - 1)) ^ digitDim n l) ∧
      packingMeasure (digitDim n l) (digitCantorSet n l) =
        ENNReal.ofReal ((2 : ℝ) ^ digitDim n l) ∧
      (μH[digitDim n l]).real (digitCantorSet n l) =
        (((n : ℝ) - 1) / ((l : ℝ) - 1)) ^ digitDim n l ∧
      (packingMeasure (digitDim n l)).real (digitCantorSet n l) =
        (2 : ℝ) ^ digitDim n l ∧
      dimH (digitCantorSet n l) = ENNReal.ofReal (digitDim n l) ∧
      Metric.packingDim (digitCantorSet n l) = ENNReal.ofReal (digitDim n l) ∧
      volume (digitCantorSet n l) = 0 := by
  have hH := hausdorffMeasure_digitCantorSet_eq hn hl
  have hP := packingMeasure_digitCantorSet_eq hn hl
  have hHr : (μH[digitDim n l]).real (digitCantorSet n l) =
      (((n : ℝ) - 1) / ((l : ℝ) - 1)) ^ digitDim n l := by
    rw [Measure.real_def, hH, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n)))
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ l)))) _)]
  have hPr : (packingMeasure (digitDim n l)).real (digitCantorSet n l) =
      (2 : ℝ) ^ digitDim n l := by
    rw [Measure.real_def, hP, ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)]
  exact ⟨hH, hP, hHr, hPr, dimH_digitCantorSet hn hl, packingDim_digitCantorSet hn hl,
    volume_digitCantorSet hn hl⟩

end MainTheorem

section ConcreteWitnesses

/-- Concrete intended-domain witness on $C(2, 3)$ (numbers in $[0, 1]$ with base-$3$ digits in
$\{0, 1\}$): $\mathcal{H}^{\log 2 / \log 3}(C(2, 3)) = (1/2)^{\log 2 / \log 3} =
2^{-\log 2 / \log 3}$ and $\mathcal{P}^{\log 2 / \log 3}(C(2, 3)) = 2^{\log 2 / \log 3}$. -/
theorem exactMeasures_ternaryExample :
    μH[digitDim 2 3] (digitCantorSet 2 3) =
        ENNReal.ofReal ((2 : ℝ) ^ (-digitDim 2 3)) ∧
      packingMeasure (digitDim 2 3) (digitCantorSet 2 3) =
        ENNReal.ofReal ((2 : ℝ) ^ digitDim 2 3) := by
  have h := exactMeasures_digitCantorSet (n := 2) (l := 3) (by omega) (by omega)
  refine ⟨?_, h.2.1⟩
  have hH := h.1
  have hfrac : (((2 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) - 1) = (2 : ℝ)⁻¹ := by norm_num
  rw [hfrac, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hH
  exact hH

/-- Concrete non-ternary decimal witness on $C(3, 10)$:
$\mathcal{H}^{\log 3 / \log 10}(C(3, 10)) = (2 / 9)^{\log 3 / \log 10}$ and
$\mathcal{P}^{\log 3 / \log 10}(C(3, 10)) = 2^{\log 3 / \log 10}$. -/
theorem exactMeasures_nonTernary_example :
    μH[digitDim 3 10] (digitCantorSet 3 10) =
        ENNReal.ofReal (((2 : ℝ) / 9) ^ digitDim 3 10) ∧
      packingMeasure (digitDim 3 10) (digitCantorSet 3 10) =
        ENNReal.ofReal ((2 : ℝ) ^ digitDim 3 10) := by
  have h := exactMeasures_digitCantorSet (n := 3) (l := 10) (by omega) (by omega)
  refine ⟨?_, h.2.1⟩
  have hH := h.1
  norm_num at hH
  exact hH

end ConcreteWitnesses

end Papers.arxiv_2204_04725

end
