/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Xu, Shanli Ye, Zhihui Zhou, "A
   Derivative-Hilbert operator Acting on Dirichlet spaces", arXiv:2207.08368,
   https://arxiv.org/abs/2207.08368. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08368.BergmanDefs
public import Papers.arxiv_2207_08368.Defs

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2207_08368.Boundedness
import Papers.arxiv_2207_08368.CarlesonMoments
import Papers.arxiv_2207_08368.Compactness
import Papers.arxiv_2207_08368.WellDefined

/-!
# Finite-Measure Non-Vacuity and Sharpness Witnesses

This module collects concrete finite-measure witness theorems for `arXiv:2207.08368`:
* Lebesgue measure restricted to $[0, 1)$, giving a well-defined and bounded yet non-compact
  Derivative-Hilbert operator $\mathcal{D}_1 \to \mathcal{D}_3$ (`lebesgueUnitIco`,
  `lebesgueUnitIco_bounded_not_compact`);
* the Dirac point mass $\delta_{1/2}$, giving a nonzero compact operator
  $\mathcal{D}_\alpha \to \mathcal{D}_\beta$ ($0 < \alpha \le 2$, $2 \le \beta < 4$) and
  boundedness on the Bergman space $A^2$ (`diracHalf_compact_and_bergman_bounded`).

Split-monotonicity and infinite-measure rejection witnesses live in `SplitMonotoneWitness` and
`InfiniteMeasureWitnesses`.

## Main declarations

* `Papers.arxiv_2207_08368.lebesgueUnitIco`,
  `Papers.arxiv_2207_08368.lebesgueUnitIco_bounded_not_compact`: Lebesgue measure on $[0, 1)$
  separating boundedness from compactness.
* `Papers.arxiv_2207_08368.diracHalf_compact_and_bergman_bounded`: Dirac witness $\delta_{1/2}$
  satisfying `IsCompactDerivHilbert` and `IsBoundedDerivHilbertOnBergman`.

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Theorems 2.1, 2.2, Corollary 2.1, and Theorem 2.3 (`main.tex:107-326`): intended-domain finite
  Borel measures on $[0, 1)$ (`lebesgueUnitIco_bounded_not_compact`,
  `diracHalf_compact_and_bergman_bounded`).

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08368

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Section 1: Finite-Measure Non-Vacuity and Sharpness Witnesses -/

/-- Lebesgue measure restricted to $[0, 1)$, which induces the classical Hilbert matrix
$\mu_{n,k} = (n + k + 1)^{-1}$. -/
def lebesgueUnitIco : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Definitional equality for `lebesgueUnitIco`. -/
theorem lebesgueUnitIco_def :
    lebesgueUnitIco = volume.restrict (Set.Ico (0 : ℝ) 1) := by rfl

/-- `lebesgueUnitIco` is a finite positive Borel measure on $\mathbb{R}$. -/
instance instIsFiniteMeasureLebesgueUnitIco : IsFiniteMeasure lebesgueUnitIco where
  measure_univ_lt_top := by
    rw [lebesgueUnitIco_def, Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top

/-- **Sharpness and non-vacuity witness (bounded non-compact)**: for Lebesgue measure on $[0, 1)$,
$\mathcal{DH}_\mu : \mathcal{D}_1 \to \mathcal{D}_3$ is well defined and bounded, but not compact,
confirming joint inhabitance of Theorems 2.1, 2.2, and 2.3 and strict separation between
boundedness and compactness. -/
theorem lebesgueUnitIco_bounded_not_compact :
    SatisfiesMomentDecay lebesgueUnitIco 1 ∧
      IsWellDefinedDerivHilbert lebesgueUnitIco 1 ∧
      IsBoundedDerivHilbert lebesgueUnitIco 1 3 ∧
      ¬ IsCompactDerivHilbert lebesgueUnitIco 1 3 := by
  have htail : ∀ t ∈ Set.Ico (0 : ℝ) 1, lebesgueUnitIco.real (Set.Ico t 1) = 1 - t := by
    intro t ht
    rw [lebesgueUnitIco_def, Measure.real, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr (Set.Ico_subset_Ico_left ht.1), Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith [ht.2])]
  have hcarl : IsCarlesonMeasure lebesgueUnitIco (2 - ((3 : ℝ) - 1) / 2) := by
    rw [show (2 : ℝ) - ((3 : ℝ) - 1) / 2 = 1 by norm_num, isCarlesonMeasure_iff]
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    rw [htail t ht, one_mul, Real.rpow_one]
  have hO : (fun n : ℕ ↦ moment lebesgueUnitIco n) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(2 - ((3 : ℝ) - 1) / 2))) :=
    hcarl.moment_isBigO (by norm_num)
  have hdecay : SatisfiesMomentDecay lebesgueUnitIco 1 :=
    satisfiesMomentDecay_of_moment_isBigO (β := 3) (by norm_num) hO
  have hwd : IsWellDefinedDerivHilbert lebesgueUnitIco 1 := derivHilbert_wellDefined hdecay
  have hbd : IsBoundedDerivHilbert lebesgueUnitIco 1 3 :=
    (isBoundedDerivHilbert_iff_isCarlesonMeasure (α := 1) (β := 3)
      zero_lt_one (by norm_num) (by norm_num) (by norm_num) hdecay).mpr hcarl
  have hnot_van : ¬ IsVanishingCarlesonMeasure lebesgueUnitIco (2 - ((3 : ℝ) - 1) / 2) := by
    rw [show (2 : ℝ) - ((3 : ℝ) - 1) / 2 = 1 by norm_num, isVanishingCarlesonMeasure_iff]
    intro hlim
    have hconst : Tendsto
        (fun t : ℝ ↦ lebesgueUnitIco.real (Set.Ico t 1) / (1 - t) ^ (1 : ℝ))
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      rw [htail t ⟨ht.1.le, ht.2⟩, Real.rpow_one, div_self (by linarith [ht.2])]
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim hconst
    norm_num at h01
  have hnot_cpt : ¬ IsCompactDerivHilbert lebesgueUnitIco 1 3 := fun hcpt ↦
    hnot_van ((isCompactDerivHilbert_iff_isVanishingCarlesonMeasure (α := 1) (β := 3)
      zero_lt_one (by norm_num) (by norm_num) (by norm_num) hdecay).mp hcpt)
  exact ⟨hdecay, hwd, hbd, hnot_cpt⟩

/-- **Nonzero compact and Bergman witness**: for the Dirac measure $\delta_{1/2}$ on $[0, 1)$, all
moments are strictly positive ($\mu_n = 2^{-n} > 0$), `SatisfiesMomentDecay` holds for every
$\alpha \in \mathbb{R}$, $\mathcal{DH}_{\delta_{1/2}}$ is compact from $\mathcal{D}_\alpha$ into
$\mathcal{D}_\beta$ for every $0 < \alpha \le 2$ and $2 \le \beta < 4$, and bounded on the Bergman
space $A^2 = \mathrm{DiskBergmanSpace}\;2$. -/
theorem diracHalf_compact_and_bergman_bounded {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4) :
    moment (Measure.dirac (1 / 2 : ℝ)) 0 = 1 ∧
      SatisfiesMomentDecay (Measure.dirac (1 / 2 : ℝ)) α ∧
      IsCompactDerivHilbert (Measure.dirac (1 / 2 : ℝ)) α β ∧
      IsBoundedDerivHilbertOnBergman (Measure.dirac (1 / 2 : ℝ)) := by
  have hvan : ∀ s : ℝ, IsVanishingCarlesonMeasure (Measure.dirac (1 / 2 : ℝ)) s := by
    intro s
    rw [isVanishingCarlesonMeasure_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    have hnot : (1 / 2 : ℝ) ∉ Set.Ico t 1 := fun hmem ↦ not_le.mpr ht.1 hmem.1
    rw [Measure.real, Measure.dirac_apply' _ measurableSet_Ico,
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero, zero_div]
  have hmom0 : moment (Measure.dirac (1 / 2 : ℝ)) 0 = 1 := by
    have h0 : ENNReal.ofReal (moment (Measure.dirac (1 / 2 : ℝ)) 0) = ENNReal.ofReal 1 := by
      rw [moment_zero, Measure.dirac_apply' _ measurableSet_Ico,
        Set.indicator_of_mem (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1),
        Pi.one_apply, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff (moment_nonneg _ 0) zero_le_one).mp h0
  have ho := (hvan (2 - (β - α) / 2)).moment_isLittleO (by linarith)
  have hdecay : SatisfiesMomentDecay (Measure.dirac (1 / 2 : ℝ)) α :=
    satisfiesMomentDecay_of_moment_isBigO hβ₄ ho.isBigO
  have hcpt : IsCompactDerivHilbert (Measure.dirac (1 / 2 : ℝ)) α β :=
    (isCompactDerivHilbert_iff_isVanishingCarlesonMeasure hα₀ hα₂ hβ₂ hβ₄ hdecay).mpr
      (hvan (2 - (β - α) / 2))
  have hcarl2 : IsCarlesonMeasure (Measure.dirac (1 / 2 : ℝ)) 2 :=
    (hvan 2).isCarlesonMeasure zero_lt_two
  have hdecay2 : SatisfiesMomentDecay (Measure.dirac (1 / 2 : ℝ)) 2 :=
    satisfiesMomentDecay_of_moment_isBigO (α := 2) (β := 2) (by norm_num)
      (by simpa only [sub_self, zero_div, sub_zero] using hcarl2.moment_isBigO zero_lt_two)
  have hberg : IsBoundedDerivHilbertOnBergman (Measure.dirac (1 / 2 : ℝ)) :=
    (derivHilbert_bounded_bergman_iff hdecay2).mpr hcarl2
  exact ⟨hmom0, hdecay, hcpt, hberg⟩

end Papers.arxiv_2207_08368
