module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Watanabe, "On Sub-optimality of Random
   Binning for Distributed Hypothesis Testing", arXiv:2201.13005 (v1),
   https://arxiv.org/abs/2201.13005. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_13005.BSDS
public import Papers.arxiv_2201_13005.ProductBSDS
public import Papers.arxiv_2201_13005.SequentialScheme

import PaperLib.InformationTheory.Entropy.DistributedTesting.BinningAchievability
import PaperLib.InformationTheory.Entropy.DistributedTesting.Converse

/-!
# Sub-optimality of Random Binning for Reversely Aligned Product BSDS

This module combines the Slepian–Wolf binning achievability theorem
(`InformationTheory.binningExponent_le_maxExponent`), the Stein-regime data-processing converse
(`InformationTheory.maxExponent_le_klDiv`), the single-source and product BSDS binning exponent
evaluations (`BSDS.lean`, `ProductBSDS.lean`), and the sequential product testing scheme
(`SequentialScheme.lean`) to prove the main headline results of Shun Watanabe's paper
(`arXiv:2201.13005v1`, Sections IV–VI) under standard Lean axioms:

1. **Sequential scheme exponent and critical-rate bound under same-side alignment (Section VI)**:
   - `seqProductBsdsExponent` and `seqProduct_bsds_exponent_le_maxExponent`: for $p_1 = q_2$,
     $p_2 = q_1$, $h(q_1) < h(p_1)$, and $(p_1 - 1/2)(q_1 - 1/2) \ge 0$, the sequential scheme
     achieves $\tilde{E}_{\mathrm{b}}(R_1, R_2) = D(p_1 \Vert q_1) + \min(|R_2 - h(p_2)|^+,
     D(p_2 \Vert q_2)) \le E(R_1 + R_2)$ for all $R_1 \ge h(p_1)$ and $R_2 \ge h(p_2)$.
   - `criticalRate_prodBSDS_reverselyAligned_sequential_le`: setting $R_1 = h(p_1)$ and
     $R_2 = h(p_2) + D(p_2 \Vert q_2)$ yields
     $R_{\mathrm{cr}} \le h(p_1) + h(p_2) + D(p_2 \Vert q_2)$.
   - `sequential_strictly_improves_sha_criticalRate` and
     `nonvacuity_reverselyAligned_product_bsds`: proves the strict improvement
     $h(p_1) + h(p_2) + D(p_2 \Vert q_2) < h(p_1) + h(p_2) + D(p_1 \Vert q_1) + D(p_2 \Vert q_2)$
     whenever $0 < q_1 < 1$ and $h(q_1) < h(p_1)$, instantiated at $(p_1, q_1) = (1/4, 1/8)$.
2. **General sequential scheme exponent, opposite-side repair, and universal sub-optimality**:
   - `seqProductBsdsExponentGeneral` and `seqProduct_bsds_exponent_general_le_maxExponent`: exact
     achievable exponent of the componentwise sequential scheme for all $0 < q_1 < 1$ with
     $h(q_1) < h(p_1)$, using $p_1^* = 1 - p_1$ when $(p_1 - 1/2)(q_1 - 1/2) < 0$.
   - `criticalRate_prodBSDS_reverselyAligned_sequential_general_le` and
     `sequential_general_strictly_improves_sha_criticalRate`: proves
     $R_{\mathrm{cr}} \le h(p_1) + h(q_1) + D(p_1 \Vert q_1) + D(q_1 \Vert p_1) - D(p_1^* \Vert q_1)
     < h(p_1) + h(q_1) + D(p_1 \Vert q_1) + D(q_1 \Vert p_1)$ for all $0 < p_1, q_1 < 1$ with
     $h(q_1) < h(p_1)$.
   - `seqProduct_bsds_errata_counterexample_and_repair`: explicit opposite-side counterexample
     $(p_1, q_1) = (3/4, 1/8)$ at $(R_1, R_2) = (h(3/4), h(1/8) + D(1/8 \Vert 3/4))$ where
     `seqProductBsdsExponentGeneral p₁ q₁ R₁ R₂ < seqProductBsdsExponent p₁ q₁ R₂`, together with
     its repaired critical-rate bound.

## Main declarations

- `Papers.arxiv_2201_13005.seqProductBsdsExponent`,
  `Papers.arxiv_2201_13005.seqProduct_bsds_exponent_le_maxExponent`
- `Papers.arxiv_2201_13005.criticalRate_prodBSDS_reverselyAligned_sequential_le`
- `Papers.arxiv_2201_13005.sequential_strictly_improves_sha_criticalRate`,
  `Papers.arxiv_2201_13005.nonvacuity_reverselyAligned_product_bsds`
- `Papers.arxiv_2201_13005.seqProductBsdsExponentGeneral`,
  `Papers.arxiv_2201_13005.seqProduct_bsds_exponent_general_le_maxExponent`,
  `Papers.arxiv_2201_13005.criticalRate_prodBSDS_reverselyAligned_sequential_general_le`,
  `Papers.arxiv_2201_13005.sequential_general_strictly_improves_sha_criticalRate`,
  `Papers.arxiv_2201_13005.seqProduct_bsds_errata_counterexample_and_repair`

## Source correspondence

Formalizes `isit2022hypo.tex` (`arXiv:2201.13005v1`), Section VI,
eqs. (10)–(11).

## Formalization Notes

See `README.md#formalization-notes` for the same-side alignment condition
$((p_1 - 1/2)(q_1 - 1/2) \ge 0)$ required in eqs. (10)–(11) and its general repair via
$p_1^* = 1 - p_1$ when $(p_1 - 1/2)(q_1 - 1/2) < 0$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2201_13005

/-! ### Sequential scheme exponent and strict sub-optimality of random binning -/

section SequentialSuboptimality

/-- Equality between `prodBSDSPMF p₁ p₂` and `prodSource (bsdsPMF p₁) (bsdsPMF p₂)`. -/
theorem prodBSDSPMF_eq_prodSource (p₁ p₂ : unitInterval) :
    prodBSDSPMF p₁ p₂ = prodSource (bsdsPMF p₁) (bsdsPMF p₂) := by
  ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
  rw [prodBSDSPMF_apply, prodSource_apply]

/-- Attainable Type II error exponent $\tilde{E}_{\mathrm{b}}(R_1, R_2) = D(p_1 \Vert q_1) +
\min(|R_2 - h(q_1)|^+, D(q_1 \Vert p_1))$ of the sequential componentwise SHA scheme for reversely
aligned product BSDSs ($p_1 = q_2$, $p_2 = q_1$) with $h(q_1) < h(p_1)$ and same-side
parameters $(p_1 - 1/2)(q_1 - 1/2) \ge 0$. -/
def seqProductBsdsExponent (p₁ q₁ : unitInterval) (R₂ : ℝ) : ℝ≥0∞ :=
  binaryKL p₁ q₁ +
    min (ENNReal.ofReal (max (R₂ - Real.binEntropy (q₁ : ℝ)) 0)) (binaryKL q₁ p₁)

/-- Definitional unfolding of `seqProductBsdsExponent`. -/
lemma seqProductBsdsExponent_def (p₁ q₁ : unitInterval) (R₂ : ℝ) :
    seqProductBsdsExponent p₁ q₁ R₂ =
      binaryKL p₁ q₁ +
        min (ENNReal.ofReal (max (R₂ - Real.binEntropy (q₁ : ℝ)) 0)) (binaryKL q₁ p₁) := by
  rfl

/-- General attainable Type II error exponent $\tilde{E}_{\mathrm{b}}(R_1, R_2)$ of the
sequential componentwise SHA scheme for reversely aligned product BSDSs ($p_1 = q_2$, $p_2 = q_1$)
with $h(q_1) < h(p_1)$ for arbitrary parameter alignment, using
$p_1^* = p_1$ if $(p_1 - 1/2)(q_1 - 1/2) \ge 0$ and $p_1^* = 1 - p_1$ otherwise. -/
def seqProductBsdsExponentGeneral (p₁ q₁ : unitInterval) (R₁ R₂ : ℝ) : ℝ≥0∞ :=
  let p₁Star : unitInterval :=
    if 0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2) then p₁ else unitInterval.symm p₁
  min (binaryKL p₁ q₁)
      (binaryKL p₁Star q₁ + ENNReal.ofReal (max (R₁ - Real.binEntropy (p₁ : ℝ)) 0)) +
    min (ENNReal.ofReal (max (R₂ - Real.binEntropy (q₁ : ℝ)) 0)) (binaryKL q₁ p₁)

/-- Definitional unfolding of `seqProductBsdsExponentGeneral`. -/
lemma seqProductBsdsExponentGeneral_def (p₁ q₁ : unitInterval) (R₁ R₂ : ℝ) :
    seqProductBsdsExponentGeneral p₁ q₁ R₁ R₂ =
      let p₁Star : unitInterval :=
        if 0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2) then p₁ else unitInterval.symm p₁
      min (binaryKL p₁ q₁)
          (binaryKL p₁Star q₁ + ENNReal.ofReal (max (R₁ - Real.binEntropy (p₁ : ℝ)) 0)) +
        min (ENNReal.ofReal (max (R₂ - Real.binEntropy (q₁ : ℝ)) 0)) (binaryKL q₁ p₁) := by
  rfl

/-- Under same-side parameter alignment $0 \le (p_1 - 1/2)(q_1 - 1/2)$,
`seqProductBsdsExponentGeneral p₁ q₁ R₁ R₂` reduces to `seqProductBsdsExponent p₁ q₁ R₂`. -/
theorem seqProductBsdsExponentGeneral_eq_of_same_side {p₁ q₁ : unitInterval}
    (hsame : 0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2)) (R₁ R₂ : ℝ) :
    seqProductBsdsExponentGeneral p₁ q₁ R₁ R₂ = seqProductBsdsExponent p₁ q₁ R₂ := by
  rw [seqProductBsdsExponentGeneral_def, seqProductBsdsExponent_def]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsame h), min_eq_left le_self_add]

/-- General achievability bound for the sequential product scheme on reversely aligned product
BSDSs: for $0 < q_1 < 1$ with $h(q_1) < h(p_1)$ and component rates $R_1 \ge h(p_1)$ and
$R_2 \ge h(q_1)$, `seqProductBsdsExponentGeneral p₁ q₁ R₁ R₂` is at most
`maxExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) (R₁ + R₂)`. -/
theorem seqProduct_bsds_exponent_general_le_maxExponent
    {p₁ q₁ : unitInterval}
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1)
    (hpq_ent : Real.binEntropy (q₁ : ℝ) < Real.binEntropy (p₁ : ℝ))
    {R₁ R₂ : ℝ} (hR₁ : Real.binEntropy (p₁ : ℝ) ≤ R₁) (hR₂ : Real.binEntropy (q₁ : ℝ) ≤ R₂) :
    seqProductBsdsExponentGeneral p₁ q₁ R₁ R₂ ≤
      maxExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) (R₁ + R₂) := by
  have hR₁_cond : pmfCondEntropy (bsdsPMF p₁) ≤ R₁ := by
    rw [pmfCondEntropy_bsdsPMF]; exact hR₁
  have hR₂_cond : pmfCondEntropy (bsdsPMF q₁) ≤ R₂ := by
    rw [pmfCondEntropy_bsdsPMF]; exact hR₂
  have hbin₁ := binningExponent_bsdsPMF_eq_of_binEntropy_gt hq₁0 hq₁1 hpq_ent R₁
  dsimp only at hbin₁
  have hbin₂ :
      binningExponent (bsdsPMF q₁) (bsdsPMF p₁) R₂ =
        min (ENNReal.ofReal (max (R₂ - Real.binEntropy (q₁ : ℝ)) 0)) (binaryKL q₁ p₁) :=
    binningExponent_bsdsPMF_eq_of_binEntropy_le q₁ p₁ R₂ hpq_ent.le
  have h1_le :
      min (binaryKL p₁ q₁)
          (binaryKL
              (if 0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2) then p₁
                else unitInterval.symm p₁) q₁ +
            ENNReal.ofReal (max (R₁ - Real.binEntropy (p₁ : ℝ)) 0)) ≤
        maxExponent (bsdsPMF p₁) (bsdsPMF q₁) R₁ :=
    hbin₁.symm.trans_le (binningExponent_le_maxExponent _ _ hR₁_cond)
  have h2_le :
      min (ENNReal.ofReal (max (R₂ - Real.binEntropy (q₁ : ℝ)) 0)) (binaryKL q₁ p₁) ≤
        maxExponent (bsdsPMF q₁) (bsdsPMF p₁) R₂ :=
    hbin₂.symm.trans_le (binningExponent_le_maxExponent _ _ hR₂_cond)
  have hR₁_nn : 0 ≤ R₁ := (Real.binEntropy_nonneg p₁.2.1 p₁.2.2).trans hR₁
  have hR₂_nn : 0 ≤ R₂ := (Real.binEntropy_nonneg q₁.2.1 q₁.2.2).trans hR₂
  rw [seqProductBsdsExponentGeneral_def, prodBSDSPMF_eq_prodSource, prodBSDSPMF_eq_prodSource]
  dsimp only
  exact (add_le_add h1_le h2_le).trans
    (add_maxExponent_le_maxExponent_prodSource
      (bsdsPMF p₁) (bsdsPMF q₁) (bsdsPMF q₁) (bsdsPMF p₁) hR₁_nn hR₂_nn)

/-- Attainable exponent of the sequential scheme under same-side alignment: for $0 < q_1 < 1$
with $h(q_1) < h(p_1)$ and $(p_1 - 1/2)(q_1 - 1/2) \ge 0$, and component rates $R_1 \ge h(p_1)$ and
$R_2 \ge h(q_1)$, the sequential product scheme achieves
`seqProductBsdsExponent p₁ q₁ R₂ ≤ maxExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) (R₁ + R₂)`.
-/
theorem seqProduct_bsds_exponent_le_maxExponent
    {p₁ q₁ : unitInterval}
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1)
    (hpq_ent : Real.binEntropy (q₁ : ℝ) < Real.binEntropy (p₁ : ℝ))
    (hsame : 0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2))
    {R₁ R₂ : ℝ} (hR₁ : Real.binEntropy (p₁ : ℝ) ≤ R₁) (hR₂ : Real.binEntropy (q₁ : ℝ) ≤ R₂) :
    seqProductBsdsExponent p₁ q₁ R₂ ≤
      maxExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) (R₁ + R₂) := by
  rw [← seqProductBsdsExponentGeneral_eq_of_same_side hsame R₁ R₂]
  exact seqProduct_bsds_exponent_general_le_maxExponent hq₁0 hq₁1 hpq_ent hR₁ hR₂

private lemma binaryKL_toReal_eq (r q : unitInterval) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (binaryKL r q).toReal =
      -Real.binEntropy (r : ℝ) - (r : ℝ) * Real.log (q : ℝ) -
        (1 - (r : ℝ)) * Real.log (1 - (q : ℝ)) := by
  rcases eq_or_ne r q with rfl | hrq
  · rw [binaryKL_self, ENNReal.toReal_zero, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog]
    ring
  · have hpos : 0 < (binaryKL r q).toReal :=
      ENNReal.toReal_pos (fun h ↦ hrq (binaryKL_eq_zero_iff.mp h))
        (binaryKL_ne_top_of_pos_of_lt_one r hq0 hq1)
    rw [binaryKL_of_pos_of_lt_one r hq0 hq1] at hpos ⊢
    have hnn : 0 ≤ (r : ℝ) * Real.log ((r : ℝ) / (q : ℝ)) +
        (1 - (r : ℝ)) * Real.log ((1 - (r : ℝ)) / (1 - (q : ℝ))) := by
      by_contra hlt
      push Not at hlt
      rw [ENNReal.ofReal_of_nonpos hlt.le, ENNReal.toReal_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [ENNReal.toReal_ofReal hnn, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have ht1 : (r : ℝ) * Real.log ((r : ℝ) / (q : ℝ)) =
        -Real.negMulLog (r : ℝ) - (r : ℝ) * Real.log (q : ℝ) := by
      rcases eq_or_ne (r : ℝ) 0 with hr | hr
      · simp [hr]
      · rw [Real.log_div hr hq0.ne', Real.negMulLog]; ring
    have ht2 : (1 - (r : ℝ)) * Real.log ((1 - (r : ℝ)) / (1 - (q : ℝ))) =
        -Real.negMulLog (1 - (r : ℝ)) - (1 - (r : ℝ)) * Real.log (1 - (q : ℝ)) := by
      rcases eq_or_ne (1 - (r : ℝ)) 0 with hr1 | hr1
      · simp [hr1]
      · rw [Real.log_div hr1 (by linarith), Real.negMulLog]; ring
    rw [ht1, ht2]
    ring

private lemma binaryKL_pStar_le_binaryKL {p₁ q₁ : unitInterval}
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1) :
    let p₁Star : unitInterval :=
      if 0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2) then p₁ else unitInterval.symm p₁
    binaryKL p₁Star q₁ ≤ binaryKL p₁ q₁ := by
  dsimp only
  split_ifs with hsame
  · exact le_rfl
  · push Not at hsame
    have hfin₁ : binaryKL p₁ q₁ ≠ ∞ := binaryKL_ne_top_of_pos_of_lt_one p₁ hq₁0 hq₁1
    have hfin₂ : binaryKL (unitInterval.symm p₁) q₁ ≠ ∞ :=
      binaryKL_ne_top_of_pos_of_lt_one (unitInterval.symm p₁) hq₁0 hq₁1
    rw [← ENNReal.ofReal_toReal hfin₁, ← ENNReal.ofReal_toReal hfin₂]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [binaryKL_toReal_eq (unitInterval.symm p₁) q₁ hq₁0 hq₁1,
      binaryKL_toReal_eq p₁ q₁ hq₁0 hq₁1, unitInterval.coe_symm_eq, Real.binEntropy_one_sub]
    have hdiff :
        (-Real.binEntropy (p₁ : ℝ) - (1 - (p₁ : ℝ)) * Real.log (q₁ : ℝ) -
            (1 - (1 - (p₁ : ℝ))) * Real.log (1 - (q₁ : ℝ))) -
          (-Real.binEntropy (p₁ : ℝ) - (p₁ : ℝ) * Real.log (q₁ : ℝ) -
            (1 - (p₁ : ℝ)) * Real.log (1 - (q₁ : ℝ))) =
        2 * ((p₁ : ℝ) - 1 / 2) * (Real.log (q₁ : ℝ) - Real.log (1 - (q₁ : ℝ))) := by ring
    have hneg : 2 * ((p₁ : ℝ) - 1 / 2) * (Real.log (q₁ : ℝ) - Real.log (1 - (q₁ : ℝ))) ≤ 0 := by
      rcases lt_or_ge (q₁ : ℝ) (1 / 2) with hq_lt | hq_ge
      · have hlog : Real.log (q₁ : ℝ) < Real.log (1 - (q₁ : ℝ)) :=
          Real.log_lt_log hq₁0 (by linarith)
        have hp_gt : 0 < (p₁ : ℝ) - 1 / 2 := by nlinarith [show (q₁ : ℝ) - 1 / 2 < 0 by linarith]
        nlinarith
      · have hlog : Real.log (1 - (q₁ : ℝ)) ≤ Real.log (q₁ : ℝ) :=
          Real.log_le_log (by linarith) (by linarith)
        have hp_lt : (p₁ : ℝ) - 1 / 2 < 0 := by nlinarith [show 0 ≤ (q₁ : ℝ) - 1 / 2 by linarith]
        nlinarith
    linarith

/-- General critical-rate upper bound of the sequential scheme for reversely aligned product
BSDSs: for $0 < p_1, q_1 < 1$ with $h(q_1) < h(p_1)$, setting
$p_1^* = p_1$ if $(p_1 - 1/2)(q_1 - 1/2) \ge 0$ and $p_1^* = 1 - p_1$ otherwise,
$R_1 = h(p_1) + D(p_1 \Vert q_1) - D(p_1^* \Vert q_1)$, and $R_2 = h(q_1) + D(q_1 \Vert p_1)$ yields
$R_{\mathrm{cr}} \le h(p_1) + h(q_1) + D(p_1 \Vert q_1) + D(q_1 \Vert p_1) - D(p_1^* \Vert q_1)$. -/
theorem criticalRate_prodBSDS_reverselyAligned_sequential_general_le {p₁ q₁ : unitInterval}
    (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1)
    (hpq_ent : Real.binEntropy (q₁ : ℝ) < Real.binEntropy (p₁ : ℝ)) :
    let p₁Star : unitInterval :=
      if 0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2) then p₁ else unitInterval.symm p₁
    criticalRate (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) ≤
      Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
        ((binaryKL p₁ q₁).toReal - (binaryKL p₁Star q₁).toReal) + (binaryKL q₁ p₁).toReal := by
  dsimp only
  set p₁Star : unitInterval :=
    if 0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2) then p₁ else unitInterval.symm p₁
  have hfin₁ : binaryKL p₁ q₁ ≠ ∞ := binaryKL_ne_top_of_pos_of_lt_one p₁ hq₁0 hq₁1
  have hfin₁Star : binaryKL p₁Star q₁ ≠ ∞ := binaryKL_ne_top_of_pos_of_lt_one p₁Star hq₁0 hq₁1
  have hfin₂ : binaryKL q₁ p₁ ≠ ∞ := binaryKL_ne_top_of_pos_of_lt_one q₁ hp₁0 hp₁1
  have hkl_le : (binaryKL p₁Star q₁).toReal ≤ (binaryKL p₁ q₁).toReal :=
    ENNReal.toReal_mono hfin₁ (binaryKL_pStar_le_binaryKL hq₁0 hq₁1)
  set R₁ : ℝ := Real.binEntropy (p₁ : ℝ) + ((binaryKL p₁ q₁).toReal - (binaryKL p₁Star q₁).toReal)
  set R₂ : ℝ := Real.binEntropy (q₁ : ℝ) + (binaryKL q₁ p₁).toReal
  have hR₁_ge : Real.binEntropy (p₁ : ℝ) ≤ R₁ := by dsimp [R₁]; linarith
  have hR₂_ge : Real.binEntropy (q₁ : ℝ) ≤ R₂ := by
    dsimp [R₂]; linarith [ENNReal.toReal_nonneg (a := binaryKL q₁ p₁)]
  have hseq_eq :
      seqProductBsdsExponentGeneral p₁ q₁ R₁ R₂ =
        klDiv (prodBSDSPMF p₁ q₁).toMeasure (prodBSDSPMF q₁ p₁).toMeasure := by
    rw [seqProductBsdsExponentGeneral_def, klDiv_prodBSDSPMF]
    dsimp only
    congr 1
    · have hsub₁ : max (R₁ - Real.binEntropy (p₁ : ℝ)) 0 =
          (binaryKL p₁ q₁).toReal - (binaryKL p₁Star q₁).toReal := by
        dsimp [R₁]
        rw [add_sub_cancel_left, max_eq_left (by linarith)]
      rw [hsub₁, min_eq_left]
      change binaryKL p₁ q₁ ≤
        binaryKL p₁Star q₁ + ENNReal.ofReal ((binaryKL p₁ q₁).toReal - (binaryKL p₁Star q₁).toReal)
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin₁]
      conv_rhs =>
        rw [← ENNReal.ofReal_toReal hfin₁Star,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg
            (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)]
      exact ENNReal.ofReal_le_ofReal
        (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)
    · have hsub₂ : max (R₂ - Real.binEntropy (q₁ : ℝ)) 0 = (binaryKL q₁ p₁).toReal := by
        dsimp [R₂]
        rw [add_sub_cancel_left, max_eq_left ENNReal.toReal_nonneg]
      rw [hsub₂, ENNReal.ofReal_toReal hfin₂, min_self]
  have hach :
      klDiv (prodBSDSPMF p₁ q₁).toMeasure (prodBSDSPMF q₁ p₁).toMeasure ≤
        maxExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) (R₁ + R₂) :=
    hseq_eq.symm.trans_le
      (seqProduct_bsds_exponent_general_le_maxExponent hq₁0 hq₁1 hpq_ent hR₁_ge hR₂_ge)
  have hmax_eq :
      maxExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) (R₁ + R₂) =
        klDiv (prodBSDSPMF p₁ q₁).toMeasure (prodBSDSPMF q₁ p₁).toMeasure :=
    le_antisymm (maxExponent_le_klDiv _ _ _) hach
  have hR_nn : 0 ≤ R₁ + R₂ := by
    linarith [Real.binEntropy_nonneg p₁.2.1 p₁.2.2, Real.binEntropy_nonneg q₁.2.1 q₁.2.2]
  have hsum :
      R₁ + R₂ =
        Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
          ((binaryKL p₁ q₁).toReal - (binaryKL p₁Star q₁).toReal) + (binaryKL q₁ p₁).toReal := by
    dsimp [R₁, R₂]; ring
  rw [criticalRate_def, ← hsum]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hR_nn, hmax_eq⟩

/-- Critical-rate upper bound of the sequential scheme under same-side alignment:
for $0 < p_1, q_1 < 1$ with $h(q_1) < h(p_1)$ and $(p_1 - 1/2)(q_1 - 1/2) \ge 0$, setting
$R_1 = h(p_1)$ and $R_2 = h(q_1) + D(q_1 \Vert p_1)$ shows that the critical rate of the reversely
aligned product BSDS satisfies
$R_{\mathrm{cr}} \le h(p_1) + h(q_1) + D(q_1 \Vert p_1)$. -/
theorem criticalRate_prodBSDS_reverselyAligned_sequential_le {p₁ q₁ : unitInterval}
    (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1)
    (hpq_ent : Real.binEntropy (q₁ : ℝ) < Real.binEntropy (p₁ : ℝ))
    (hsame : 0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2)) :
    criticalRate (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) ≤
      Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) + (binaryKL q₁ p₁).toReal := by
  have hgen := criticalRate_prodBSDS_reverselyAligned_sequential_general_le
    hp₁0 hp₁1 hq₁0 hq₁1 hpq_ent
  dsimp only at hgen
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsame h), sub_self, add_zero] at hgen
  exact hgen

/-- Universal strict sub-optimality of the SHA random-binning critical-rate bound: whenever
$0 < q_1 < 1$ and $h(q_1) < h(p_1)$, the general critical-rate upper bound achieved by the
sequential scheme is strictly smaller than the SHA binning critical-rate threshold
$h(p_1) + h(q_1) + D(p_1 \Vert q_1) + D(q_1 \Vert p_1)$ for both same-side and opposite-side
parameters. -/
theorem sequential_general_strictly_improves_sha_criticalRate {p₁ q₁ : unitInterval}
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1)
    (hpq_ent : Real.binEntropy (q₁ : ℝ) < Real.binEntropy (p₁ : ℝ)) :
    let p₁Star : unitInterval :=
      if 0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2) then p₁ else unitInterval.symm p₁
    Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
        ((binaryKL p₁ q₁).toReal - (binaryKL p₁Star q₁).toReal) + (binaryKL q₁ p₁).toReal <
      Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
        (binaryKL p₁ q₁).toReal + (binaryKL q₁ p₁).toReal := by
  dsimp only
  set p₁Star : unitInterval :=
    if 0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2) then p₁ else unitInterval.symm p₁
  have hent_pStar : Real.binEntropy (p₁Star : ℝ) = Real.binEntropy (p₁ : ℝ) := by
    dsimp only [p₁Star]
    split_ifs
    · rfl
    · rw [unitInterval.coe_symm_eq, Real.binEntropy_one_sub]
  have hpStar_ne : p₁Star ≠ q₁ := by
    intro h
    rw [h] at hent_pStar
    linarith
  have hkl_pos : 0 < binaryKL p₁Star q₁ := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ hpStar_ne (binaryKL_eq_zero_iff.mp h0)
  have hkl_fin : binaryKL p₁Star q₁ ≠ ∞ := binaryKL_ne_top_of_pos_of_lt_one p₁Star hq₁0 hq₁1
  have hreal_pos : 0 < (binaryKL p₁Star q₁).toReal := ENNReal.toReal_pos hkl_pos.ne' hkl_fin
  linarith

/-- Strict sub-optimality of the SHA random-binning critical-rate bound: whenever
$0 < q_1 < 1$ and $h(q_1) < h(p_1)$ (so $p_1 \neq q_1$), the critical-rate upper bound
$h(p_1) + h(q_1) + D(q_1 \Vert p_1)$ achieved by the sequential scheme under same-side alignment
is strictly smaller than the SHA binning critical-rate threshold
$h(p_1) + h(q_1) + D(p_1 \Vert q_1) + D(q_1 \Vert p_1)$. -/
theorem sequential_strictly_improves_sha_criticalRate {p₁ q₁ : unitInterval}
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1)
    (hpq_ent : Real.binEntropy (q₁ : ℝ) < Real.binEntropy (p₁ : ℝ)) :
    Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) + (binaryKL q₁ p₁).toReal <
      Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
        (binaryKL p₁ q₁).toReal + (binaryKL q₁ p₁).toReal := by
  have hpq : p₁ ≠ q₁ := fun h ↦ by subst h; exact lt_irrefl _ hpq_ent
  have hkl_pos : 0 < binaryKL p₁ q₁ := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ hpq (binaryKL_eq_zero_iff.mp h0)
  have hkl_fin : binaryKL p₁ q₁ ≠ ∞ := binaryKL_ne_top_of_pos_of_lt_one p₁ hq₁0 hq₁1
  have hreal_pos : 0 < (binaryKL p₁ q₁).toReal := ENNReal.toReal_pos hkl_pos.ne' hkl_fin
  linarith

/-- Non-vacuity instantiation on a concrete reversely aligned product BSDS: for
$(p_1, q_1) = (1/4, 1/8)$ (with $p_2 = 1/8, q_2 = 1/4$), all hypotheses of the sequential
sub-optimality theorem hold jointly, and the sequential critical rate is strictly smaller than
the SHA binning critical-rate threshold. -/
theorem nonvacuity_reverselyAligned_product_bsds :
    let p₁ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let q₁ : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
    Real.binEntropy (q₁ : ℝ) < Real.binEntropy (p₁ : ℝ) ∧
      0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2) ∧
      criticalRate (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) ≤
        Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) + (binaryKL q₁ p₁).toReal ∧
      Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) + (binaryKL q₁ p₁).toReal <
        Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
          (binaryKL p₁ q₁).toReal + (binaryKL q₁ p₁).toReal := by
  intro p₁ q₁
  have hp₁0 : 0 < (p₁ : ℝ) := by dsimp [p₁]; norm_num
  have hp₁1 : (p₁ : ℝ) < 1 := by dsimp [p₁]; norm_num
  have hq₁0 : 0 < (q₁ : ℝ) := by dsimp [q₁]; norm_num
  have hq₁1 : (q₁ : ℝ) < 1 := by dsimp [q₁]; norm_num
  have hmono : StrictMonoOn Real.binEntropy (Set.Icc (1 / 8 : ℝ) (1 / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      Real.binEntropy_continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [Real.deriv_binEntropy, sub_pos]
    exact Real.log_lt_log (by linarith [hx.1]) (by linarith [hx.2])
  have hpq_ent : Real.binEntropy (q₁ : ℝ) < Real.binEntropy (p₁ : ℝ) := by
    dsimp [p₁, q₁]
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hsame : 0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2) := by
    dsimp [p₁, q₁]; norm_num
  exact ⟨hpq_ent, hsame,
    criticalRate_prodBSDS_reverselyAligned_sequential_le hp₁0 hp₁1 hq₁0 hq₁1 hpq_ent hsame,
    sequential_strictly_improves_sha_criticalRate hq₁0 hq₁1 hpq_ent⟩

/-- Opposite-side counterexample and repair for the sequential product BSDS scheme:
for $(p_1, q_1) = (3/4, 1/8)$ (so $0 < p_1, q_1 < 1$, $p_1 \neq q_1$, and $h(1/8) < h(3/4)$),
at $R_1 = h(3/4)$ and $R_2 = h(1/8) + D(1/8 \Vert 3/4)$, the true sequential exponent
`seqProductBsdsExponentGeneral p₁ q₁ R₁ R₂` is strictly smaller than the same-side formula
`seqProductBsdsExponent p₁ q₁ R₂`, whereas the repaired sequential critical-rate bound
still strictly improves upon the SHA critical-rate bound. -/
theorem seqProduct_bsds_errata_counterexample_and_repair :
    let p₁ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let q₁ : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
    let R₁ : ℝ := Real.binEntropy (p₁ : ℝ)
    let R₂ : ℝ := Real.binEntropy (q₁ : ℝ) + (binaryKL q₁ p₁).toReal
    0 < (p₁ : ℝ) ∧ (p₁ : ℝ) < 1 ∧ 0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < 1 ∧ p₁ ≠ q₁ ∧
      Real.binEntropy (q₁ : ℝ) < Real.binEntropy (p₁ : ℝ) ∧
      seqProductBsdsExponentGeneral p₁ q₁ R₁ R₂ < seqProductBsdsExponent p₁ q₁ R₂ ∧
      criticalRate (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) ≤
        Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
          ((binaryKL p₁ q₁).toReal - (binaryKL (unitInterval.symm p₁) q₁).toReal) +
          (binaryKL q₁ p₁).toReal ∧
      Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
          ((binaryKL p₁ q₁).toReal - (binaryKL (unitInterval.symm p₁) q₁).toReal) +
          (binaryKL q₁ p₁).toReal <
        Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
          (binaryKL p₁ q₁).toReal + (binaryKL q₁ p₁).toReal := by
  intro p₁ q₁ R₁ R₂
  obtain ⟨hp₁0, hp₁1, hq₁0, hq₁1, hpq, hpq_ent, hbin_lt⟩ :=
    bsds_binningExponent_errata_counterexample
  have hopp : ¬ (0 ≤ ((p₁ : ℝ) - 1 / 2) * ((q₁ : ℝ) - 1 / 2)) := by
    dsimp [p₁, q₁]; norm_num
  have h1_lt : binaryKL (unitInterval.symm p₁) q₁ < binaryKL p₁ q₁ := by
    have h1 := binningExponent_bsdsPMF_eq_of_binEntropy_gt hq₁0 hq₁1 hpq_ent R₁
    dsimp only at h1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hopp), sub_self, max_self, ENNReal.ofReal_zero,
      add_zero] at h1
    rw [h1, min_lt_iff] at hbin_lt
    exact hbin_lt.resolve_left (lt_irrefl _)
  have hfin₂ : binaryKL q₁ p₁ ≠ ∞ := binaryKL_ne_top_of_pos_of_lt_one q₁ hp₁0 hp₁1
  have hmin₂ :
      min (ENNReal.ofReal (max (R₂ - Real.binEntropy (q₁ : ℝ)) 0)) (binaryKL q₁ p₁) =
        binaryKL q₁ p₁ := by
    have hsub₂ : max (R₂ - Real.binEntropy (q₁ : ℝ)) 0 = (binaryKL q₁ p₁).toReal := by
      dsimp [R₂]
      rw [add_sub_cancel_left, max_eq_left ENNReal.toReal_nonneg]
    rw [hsub₂, ENNReal.ofReal_toReal hfin₂, min_self]
  have hseq_lt : seqProductBsdsExponentGeneral p₁ q₁ R₁ R₂ < seqProductBsdsExponent p₁ q₁ R₂ := by
    rw [seqProductBsdsExponentGeneral_def, seqProductBsdsExponent_def]
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hopp), sub_self, max_self, ENNReal.ofReal_zero,
      add_zero, min_eq_right h1_lt.le, hmin₂]
    exact ENNReal.add_lt_add_right hfin₂ h1_lt
  have hcrit_gen := criticalRate_prodBSDS_reverselyAligned_sequential_general_le
    hp₁0 hp₁1 hq₁0 hq₁1 hpq_ent
  dsimp only at hcrit_gen
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hopp)] at hcrit_gen
  have himpr_gen := sequential_general_strictly_improves_sha_criticalRate hq₁0 hq₁1 hpq_ent
  dsimp only at himpr_gen
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hopp)] at himpr_gen
  exact ⟨hp₁0, hp₁1, hq₁0, hq₁1, hpq, hpq_ent, hseq_lt, hcrit_gen, himpr_gen⟩

end SequentialSuboptimality

end Papers.arxiv_2201_13005

end
