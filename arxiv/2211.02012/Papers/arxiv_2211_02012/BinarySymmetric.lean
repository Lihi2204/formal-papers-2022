module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingchao Gao, Ao Tang, Weiyu Xu, "Optimal
   Compression for Minimizing Classification Error Probability: an Information-Theoretic
   Approach", arXiv:2211.02012 (v1), https://arxiv.org/abs/2211.02012. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import Papers.arxiv_2211_02012.Model
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Analytical Optimal Compression for the Binary Symmetric Channel

Formalizes Section 3 (, Figure 2 `222.png`, and Theorem 1 with its full
proof) of Gao, Tang, and Xu (`arXiv:2211.02012v1`).

For equiprobable binary labels $Y \in \{0, 1\}$, binary data $X \in \{0, 1\}$ generated through a
binary symmetric channel $\mathrm{BSC}(p_1)$ with crossover probability $0 \le p_1 < \frac{1}{2}$,
and binary compressed alphabet $\tilde{X} \in \{0, 1\}$, every compression channel
$W_{X \to \tilde{X}}$ is dominated (achieving identical MAP error probability and no larger mutual
information $I(X; \tilde{X})$) by a symmetric channel $\mathrm{BSC}(p_2)$ with
$0 \le p_2 \le \frac{1}{2}$, yielding the exact tradeoff curve
$I = 1 - H_2(p_2)$ and $P_e = p_1 + p_2 - 2 p_1 p_2$.

## Main declarations

- `Papers.arxiv_2211_02012.binaryPosterior_true_given_false`,
  `Papers.arxiv_2211_02012.binaryPosterior_false_given_true`,
  `Papers.arxiv_2211_02012.binaryPosterior_false_given_false`,
  `Papers.arxiv_2211_02012.binaryPosterior_true_given_true`: exact posterior label formulas
  $P(Y=1 \mid \tilde{X}=0)$, $P(Y=0 \mid \tilde{X}=1)$, $P(Y=0 \mid \tilde{X}=0)$, and
  $P(Y=1 \mid \tilde{X}=1)$ for general binary compression channels
  `InformationTheory.binaryAsymmetricChannel p₂ p₃`.
- `Papers.arxiv_2211_02012.binaryPosterior_true_given_true_ne_false_given_true`,
  `Papers.arxiv_2211_02012.binaryPosterior_true_given_true_counterexample`: disproof and
  concrete witness for the printed equation
  $\mathrm{P}(Y=1 \mid \tilde{X}=1) = \mathrm{P}(Y=0 \mid \tilde{X}=1)$ at `Template.tex:386`.
- `Papers.arxiv_2211_02012.binaryPosterior_gt_of_sum_lt_one`,
  `Papers.arxiv_2211_02012.binaryPosterior_symmetric`: posterior dominance under $p_2 + p_3 < 1$
  and symmetric-channel posterior reduction.
- `Papers.arxiv_2211_02012.minClassificationErrorProb_binary_of_sum_le_one`,
  `Papers.arxiv_2211_02012.minClassificationErrorProb_binary_of_one_le_sum`: exact MAP
  classification error probability across $p_2 + p_3 \le 1$ and $p_2 + p_3 \ge 1$.
- `Papers.arxiv_2211_02012.channelMutualInfo_uniformBool_bsc_midpoint_le`: symmetrization
  inequality $I(P_X, \mathrm{BSC}((p_2 + p_3)/2)) \le I(P_X, W_{(p_2, p_3)})$ via convexity.
- `Papers.arxiv_2211_02012.theorem_1_binary_symmetric_optimal_compression`: main analytical
  optimality theorem (Theorem 1).
- `Papers.arxiv_2211_02012.binary_optimal_tradeoff_curve`: explicit optimal tradeoff curve
  achieving minimum $I(X; \tilde{X})$ for every error budget $\epsilon \in [p_1, 1/2]$.

## Source correspondence

- `Template.tex`, Section 3 (, lines 344–488,
  Figure 2 `222.png`, Theorem 1 lines 370–372, proof lines 373–486).

## Formalization Notes

- **Typographical omission in posterior identity (`Template.tex:386`, `arXiv:2211.02012v1`)**:
  Section 3 prints $\mathrm{P}(Y=1\mid\tilde{X}=1)=\mathrm{P}(Y=0\mid\tilde{X}=1)$, omitting the
  complement `1 -`. The repaired identity is
  $P(Y=1 \mid \tilde{X}=1) = 1 - P(Y=0 \mid \tilde{X}=1)$ (`binaryPosterior_true_given_true`),
  while literal equality fails whenever $0 \le p_1 < 1/2$, $0 \le p_2, p_3 \le 1$, and
  $p_2 + p_3 \neq 1$ (`binaryPosterior_true_given_true_ne_false_given_true`, with concrete
  witness `binaryPosterior_true_given_true_counterexample` at
  $p_1 = 3/10, p_2 = 1/5, p_3 = 1/5$).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_02012

open scoped BigOperators ENNReal NNReal
open InformationTheory

section BinaryChannelConstruction

/-- Every discrete channel `W : DiscreteChannel Bool Bool` has the form
`binaryAsymmetricChannel p₂ p₃` for `p₂ = (W false true).toReal` and
`p₃ = (W true false).toReal`. -/
theorem exists_binaryAsymmetricChannel_params (W : DiscreteChannel Bool Bool) :
    ∃ (p₂ p₃ : ℝ) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1),
      W = binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1 := by
  let p₂ := (W false true).toReal
  let p₃ := (W true false).toReal
  have hsum_f : p₂ + (W false false).toReal = 1 := by
    simpa [Fintype.sum_bool, p₂] using PMF.sum_toReal_eq_one (μ := W false)
  have hsum_t : (W true true).toReal + p₃ = 1 := by
    simpa [Fintype.sum_bool, p₃] using PMF.sum_toReal_eq_one (μ := W true)
  have hp₂0 : 0 ≤ p₂ := ENNReal.toReal_nonneg
  have hp₃0 : 0 ≤ p₃ := ENNReal.toReal_nonneg
  have hp₂1 : p₂ ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := W false false)]
  have hp₃1 : p₃ ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := W true true)]
  refine ⟨p₂, p₃, hp₂0, hp₂1, hp₃0, hp₃1, ?_⟩
  ext x y
  apply (ENNReal.toReal_eq_toReal_iff' ((W x).apply_ne_top y)
    ((binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1 x).apply_ne_top y)).mp
  rw [toReal_binaryAsymmetricChannel_apply]
  cases x <;> cases y <;> simp [p₂, p₃] <;> linarith

/-- The equal-weight convex mixture of `binaryAsymmetricChannel p₂ p₃` and
`binaryAsymmetricChannel p₃ p₂` equals `binarySymmetricChannel ((p₂ + p₃) / 2)`. -/
theorem binaryAsymmetricChannel_midpoint_eq_channelMix (p₂ p₃ : ℝ) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1) :
    channelMix (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1)
        (binaryAsymmetricChannel p₃ p₂ hp₃0 hp₃1 hp₂0 hp₂1) =
      binarySymmetricChannel ((p₂ + p₃) / 2) (by linarith) (by linarith) := by
  ext x y
  apply (ENNReal.toReal_eq_toReal_iff' ((channelMix _ _ _ x).apply_ne_top y)
    ((binarySymmetricChannel _ _ _ x).apply_ne_top y)).mp
  rw [channelMix_apply, PMF.mix_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        ((binaryAsymmetricChannel _ _ _ _ _ _ x).apply_ne_top y))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        ((binaryAsymmetricChannel _ _ _ _ _ _ x).apply_ne_top y)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_binaryAsymmetricChannel_apply,
    toReal_binaryAsymmetricChannel_apply, toReal_binarySymmetricChannel_apply,
    show ((1 / 2 : ℝ≥0) : ℝ≥0∞).toReal = 1 / 2 by norm_num]
  cases x <;> cases y <;> simp <;> ring

end BinaryChannelConstruction

/-! ### Joint probabilities, posteriors, and MAP error probability -/

section BinaryPosteriorsAndError

/-- Under equiprobable binary labels `PMF.uniformFintype Bool` and a binary symmetric data
channel `binarySymmetricChannel p₁`, the induced data marginal `dataPrior` is also uniform. -/
theorem dataPrior_uniformBool_bsc (p₁ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) :
    dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 hp₁1) =
      PMF.uniformFintype Bool := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff'
    ((dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 hp₁1)).apply_ne_top x)
    ((PMF.uniformFintype Bool).apply_ne_top x)).mp
  rw [toReal_dataPrior_apply, Fintype.sum_bool]
  simp only [toReal_binarySymmetricChannel_apply, PMF.uniformFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  cases x <;> simp <;> ring

/-- Exact joint probabilities $P(Y, \tilde{X})$ for equiprobable binary labels, `BSC(p₁)`, and
`binaryAsymmetricChannel p₂ p₃`. -/
theorem toReal_labelCompressedJointPMF_binary (p₁ p₂ p₃ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1) (y k : Bool) :
    (labelCompressedJointPMF (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₁ hp₁0 hp₁1)
      (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) (y, k)).toReal =
      match y, k with
        | false, false => ((1 - p₁) * (1 - p₂) + p₁ * p₃) / 2
        | true, false => (p₁ + p₃ - p₁ * p₂ - p₁ * p₃) / 2
        | false, true => (p₁ + p₂ - p₁ * p₂ - p₁ * p₃) / 2
        | true, true => (p₁ * p₂ + (1 - p₁) * (1 - p₃)) / 2 := by
  rw [toReal_labelCompressedJointPMF_apply, Fintype.sum_bool]
  simp only [toReal_binarySymmetricChannel_apply, toReal_binaryAsymmetricChannel_apply,
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  cases y <;> cases k <;> simp <;> ring

/-- Marginal compressed probabilities $P(\tilde{X}=0) = \frac{1 - p_2 + p_3}{2}$ and
$P(\tilde{X}=1) = \frac{1 + p_2 - p_3}{2}$. -/
theorem toReal_binaryCompressedMarginal (p₁ p₂ p₃ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1) (k : Bool) :
    (channelOutputPMF (dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 hp₁1))
      (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) k).toReal =
      if k then (1 + p₂ - p₃) / 2 else (1 - p₂ + p₃) / 2 := by
  rw [dataPrior_uniformBool_bsc, toReal_channelOutputPMF_apply, Fintype.sum_bool]
  simp only [toReal_binaryAsymmetricChannel_apply, PMF.uniformFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  cases k <;> simp <;> ring

/-- Posterior probability
$P(Y=1 \mid \tilde{X}=0) = \frac{p_1 + p_3 - p_1 p_2 - p_1 p_3}{1 - p_2 + p_3}$
when $1 - p_2 + p_3 \neq 0$. -/
theorem binaryPosterior_true_given_false (p₁ p₂ p₃ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1)
    (hden : 1 - p₂ + p₃ ≠ 0) :
    (labelCompressedJointPMF (PMF.uniformFintype Bool)
        (binarySymmetricChannel p₁ hp₁0 hp₁1)
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) (true, false)).toReal /
      (channelOutputPMF (dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 hp₁1))
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) false).toReal =
      (p₁ + p₃ - p₁ * p₂ - p₁ * p₃) / (1 - p₂ + p₃) := by
  rw [toReal_labelCompressedJointPMF_binary, toReal_binaryCompressedMarginal]
  simp only [Bool.false_eq_true, ↓reduceIte]
  field_simp [hden]

/-- Posterior probability
$P(Y=0 \mid \tilde{X}=1) = \frac{p_1 + p_2 - p_1 p_3 - p_1 p_2}{1 + p_2 - p_3}$
when $1 + p_2 - p_3 \neq 0$. -/
theorem binaryPosterior_false_given_true (p₁ p₂ p₃ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1)
    (hden : 1 + p₂ - p₃ ≠ 0) :
    (labelCompressedJointPMF (PMF.uniformFintype Bool)
        (binarySymmetricChannel p₁ hp₁0 hp₁1)
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) (false, true)).toReal /
      (channelOutputPMF (dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 hp₁1))
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) true).toReal =
      (p₁ + p₂ - p₁ * p₃ - p₁ * p₂) / (1 + p₂ - p₃) := by
  rw [toReal_labelCompressedJointPMF_binary, toReal_binaryCompressedMarginal]
  simp only [↓reduceIte]
  field_simp [hden]
  ring

private lemma binaryPosterior_diag_sub_offdiag (p₁ p₂ p₃ : ℝ) (hp₁0 : 0 ≤ p₁)
    (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1)
    (k : Bool) (hden : (if k then 1 + p₂ - p₃ else 1 - p₂ + p₃) ≠ 0) :
    (labelCompressedJointPMF (PMF.uniformFintype Bool)
        (binarySymmetricChannel p₁ hp₁0 hp₁1)
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) (k, k)).toReal /
      (channelOutputPMF (dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 hp₁1))
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) k).toReal -
    (labelCompressedJointPMF (PMF.uniformFintype Bool)
        (binarySymmetricChannel p₁ hp₁0 hp₁1)
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) (!k, k)).toReal /
      (channelOutputPMF (dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 hp₁1))
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) k).toReal =
      (1 - 2 * p₁) * (1 - p₂ - p₃) / (if k then 1 + p₂ - p₃ else 1 - p₂ + p₃) := by
  rw [toReal_labelCompressedJointPMF_binary, toReal_labelCompressedJointPMF_binary,
    toReal_binaryCompressedMarginal]
  cases k <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at hden ⊢ <;>
    field_simp [hden] <;> ring

/-- Posterior identity $P(Y=0 \mid \tilde{X}=0) = 1 - P(Y=1 \mid \tilde{X}=0)$
(`Template.tex:386`) when $1 - p_2 + p_3 \neq 0$. -/
theorem binaryPosterior_false_given_false (p₁ p₂ p₃ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1)
    (hden : 1 - p₂ + p₃ ≠ 0) :
    (labelCompressedJointPMF (PMF.uniformFintype Bool)
        (binarySymmetricChannel p₁ hp₁0 hp₁1)
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) (false, false)).toReal /
      (channelOutputPMF (dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 hp₁1))
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) false).toReal =
      1 - (labelCompressedJointPMF (PMF.uniformFintype Bool)
          (binarySymmetricChannel p₁ hp₁0 hp₁1)
          (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) (true, false)).toReal /
        (channelOutputPMF
          (dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 hp₁1))
          (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) false).toReal := by
  rw [toReal_labelCompressedJointPMF_binary, toReal_labelCompressedJointPMF_binary,
    toReal_binaryCompressedMarginal]
  simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hden]; ring

/-- Sharp repair of the second posterior identity in `Template.tex:386`:
$P(Y=1 \mid \tilde{X}=1) = 1 - P(Y=0 \mid \tilde{X}=1)$ when $1 + p_2 - p_3 \neq 0$
(correcting the source misprint `P(Y=1|\tilde{X}=1) = P(Y=0|\tilde{X}=1)` omitting `1 -`). -/
theorem binaryPosterior_true_given_true (p₁ p₂ p₃ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1)
    (hden : 1 + p₂ - p₃ ≠ 0) :
    (labelCompressedJointPMF (PMF.uniformFintype Bool)
        (binarySymmetricChannel p₁ hp₁0 hp₁1)
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) (true, true)).toReal /
      (channelOutputPMF (dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 hp₁1))
        (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) true).toReal =
      1 - (labelCompressedJointPMF (PMF.uniformFintype Bool)
          (binarySymmetricChannel p₁ hp₁0 hp₁1)
          (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) (false, true)).toReal /
        (channelOutputPMF
          (dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 hp₁1))
          (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) true).toReal := by
  rw [toReal_labelCompressedJointPMF_binary, toReal_labelCompressedJointPMF_binary,
    toReal_binaryCompressedMarginal]
  simp only [↓reduceIte]; field_simp [hden]; ring

/-- Disproof of the literal printed equation
$\mathrm{P}(Y=1 \mid \tilde{X}=1) = \mathrm{P}(Y=0 \mid \tilde{X}=1)$ in `Template.tex:386`
(`arXiv:2211.02012v1`): under all standing hypotheses of Section 3 ($0 \le p_1 < 1/2$ and
$0 \le p_2, p_3 \le 1$) with $p_2 + p_3 \neq 1$, we have $1 + p_2 - p_3 \neq 0$ and
$P(Y=1 \mid \tilde{X}=1) \neq P(Y=0 \mid \tilde{X}=1)$. -/
theorem binaryPosterior_true_given_true_ne_false_given_true
    {p₁ p₂ p₃ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁_lt : p₁ < 1 / 2)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1)
    (hsum : p₂ + p₃ ≠ 1) :
    1 + p₂ - p₃ ≠ 0 ∧
      (labelCompressedJointPMF (PMF.uniformFintype Bool)
          (binarySymmetricChannel p₁ hp₁0 (by linarith))
          (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) (true, true)).toReal /
        (channelOutputPMF
          (dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 (by linarith)))
          (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) true).toReal ≠
      (labelCompressedJointPMF (PMF.uniformFintype Bool)
          (binarySymmetricChannel p₁ hp₁0 (by linarith))
          (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) (false, true)).toReal /
        (channelOutputPMF
          (dataPrior (PMF.uniformFintype Bool) (binarySymmetricChannel p₁ hp₁0 (by linarith)))
          (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) true).toReal := by
  have hden : 1 + p₂ - p₃ ≠ 0 := fun h ↦ hsum (by linarith)
  refine ⟨hden, sub_ne_zero.mp ?_⟩
  have hdiff := binaryPosterior_diag_sub_offdiag p₁ p₂ p₃ hp₁0 (by linarith) hp₂0 hp₂1 hp₃0 hp₃1
    true hden
  simp only [Bool.not_true, ↓reduceIte] at hdiff
  rw [hdiff]
  exact div_ne_zero (mul_ne_zero (by linarith) (fun h ↦ hsum (by linarith))) hden

/-- Concrete intended-domain witness at $p_1 = 3 / 10$, $p_2 = 1 / 5$, $p_3 = 1 / 5$
(`Template.tex:386`, `arXiv:2211.02012v1`):
$P(Y=1 \mid \tilde{X}=1) = 31 / 50 \neq 19 / 50 = P(Y=0 \mid \tilde{X}=1)$, proving non-vacuity
of the Section 3 hypotheses and refuting the literal printed equation at line 386. -/
theorem binaryPosterior_true_given_true_counterexample :
    let pY := PMF.uniformFintype Bool
    let WYX := binarySymmetricChannel (3 / 10) (by norm_num) (by norm_num)
    let WXX' := binaryAsymmetricChannel (1 / 5) (1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (labelCompressedJointPMF pY WYX WXX' (true, true)).toReal /
        (channelOutputPMF (dataPrior pY WYX) WXX' true).toReal = 31 / 50 ∧
    (labelCompressedJointPMF pY WYX WXX' (false, true)).toReal /
        (channelOutputPMF (dataPrior pY WYX) WXX' true).toReal = 19 / 50 ∧
    (labelCompressedJointPMF pY WYX WXX' (true, true)).toReal /
        (channelOutputPMF (dataPrior pY WYX) WXX' true).toReal ≠
      (labelCompressedJointPMF pY WYX WXX' (false, true)).toReal /
        (channelOutputPMF (dataPrior pY WYX) WXX' true).toReal := by
  dsimp only
  rw [toReal_labelCompressedJointPMF_binary, toReal_labelCompressedJointPMF_binary,
    toReal_binaryCompressedMarginal]
  norm_num

/-- Strict posterior dominance when $0 \le p_1 < 1 / 2$ and $p_2 + p_3 < 1$
(`Template.tex`, Section 3, line 388): both denominators $1 - p_2 + p_3$ and $1 + p_2 - p_3$ are
strictly positive, $P(Y=1 \mid \tilde{X}=1) > P(Y=0 \mid \tilde{X}=1)$, and
$P(Y=0 \mid \tilde{X}=0) > P(Y=1 \mid \tilde{X}=0)$. -/
theorem binaryPosterior_gt_of_sum_lt_one {p₁ p₂ p₃ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁_lt : p₁ < 1 / 2)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1)
    (hsum : p₂ + p₃ < 1) :
    let pY := PMF.uniformFintype Bool
    let WYX := binarySymmetricChannel p₁ hp₁0 (by linarith)
    let WXX' := binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1
    1 - p₂ + p₃ > 0 ∧ 1 + p₂ - p₃ > 0 ∧
      (labelCompressedJointPMF pY WYX WXX' (true, true)).toReal /
          (channelOutputPMF (dataPrior pY WYX) WXX' true).toReal >
        (labelCompressedJointPMF pY WYX WXX' (false, true)).toReal /
          (channelOutputPMF (dataPrior pY WYX) WXX' true).toReal ∧
      (labelCompressedJointPMF pY WYX WXX' (false, false)).toReal /
          (channelOutputPMF (dataPrior pY WYX) WXX' false).toReal >
        (labelCompressedJointPMF pY WYX WXX' (true, false)).toReal /
          (channelOutputPMF (dataPrior pY WYX) WXX' false).toReal := by
  dsimp only
  have hden0 : 0 < 1 - p₂ + p₃ := by linarith
  have hden1 : 0 < 1 + p₂ - p₃ := by linarith
  refine ⟨hden0, hden1, sub_pos.mp ?_, sub_pos.mp ?_⟩
  · have hdiff := binaryPosterior_diag_sub_offdiag p₁ p₂ p₃ hp₁0 (by linarith) hp₂0 hp₂1 hp₃0 hp₃1
      true hden1.ne'
    simp only [Bool.not_true, ↓reduceIte] at hdiff
    rw [hdiff]
    exact div_pos (mul_pos (by linarith) (by linarith)) hden1
  · have hdiff := binaryPosterior_diag_sub_offdiag p₁ p₂ p₃ hp₁0 (by linarith) hp₂0 hp₂1 hp₃0 hp₃1
      false hden0.ne'
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hdiff
    rw [hdiff]
    exact div_pos (mul_pos (by linarith) (by linarith)) hden0

/-- Posterior probabilities for a symmetric compression channel $\mathrm{BSC}(p_2)$ with
$p_2 \in [0, 1]$ (`Template.tex`, Section 3, line 465):
$P(Y=1 \mid \tilde{X}=0) = p_1 + p_2 - 2 p_1 p_2$ and
$P(Y=0 \mid \tilde{X}=1) = p_1 + p_2 - 2 p_1 p_2$. -/
theorem binaryPosterior_symmetric (p₁ p₂ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    let pY := PMF.uniformFintype Bool
    let WYX := binarySymmetricChannel p₁ hp₁0 hp₁1
    let WXX' := binarySymmetricChannel p₂ hp₂0 hp₂1
    (labelCompressedJointPMF pY WYX WXX' (true, false)).toReal /
        (channelOutputPMF (dataPrior pY WYX) WXX' false).toReal =
      p₁ + p₂ - 2 * p₁ * p₂ ∧
    (labelCompressedJointPMF pY WYX WXX' (false, true)).toReal /
        (channelOutputPMF (dataPrior pY WYX) WXX' true).toReal =
      p₁ + p₂ - 2 * p₁ * p₂ := by
  dsimp only
  rw [← binaryAsymmetricChannel_diag p₂ hp₂0 hp₂1,
    binaryPosterior_true_given_false p₁ p₂ p₂ hp₁0 hp₁1 hp₂0 hp₂1 hp₂0 hp₂1 (by norm_num),
    binaryPosterior_false_given_true p₁ p₂ p₂ hp₁0 hp₁1 hp₂0 hp₂1 hp₂0 hp₂1 (by norm_num)]
  constructor <;> ring

/-- When $p_1 < \frac{1}{2}$ and $p_2 + p_3 \le 1$, the identity decoder `id : Bool → Bool` is a
MAP decoder and achieves minimum classification error probability
$P_e = p_1 (1 - p_2 - p_3) + \frac{p_2 + p_3}{2}$. -/
theorem minClassificationErrorProb_binary_of_sum_le_one {p₁ p₂ p₃ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁_lt : p₁ < 1 / 2)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1)
    (hsum : p₂ + p₃ ≤ 1) :
    minClassificationErrorProb (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₁ hp₁0 (by linarith))
      (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) =
      p₁ * (1 - p₂ - p₃) + (p₂ + p₃) / 2 := by
  have hp₁1 : p₁ ≤ 1 := by linarith
  have hid : IsMAPDecoder (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₁ hp₁0 hp₁1)
      (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) id := by
    intro k y
    rw [toReal_labelCompressedJointPMF_binary, toReal_labelCompressedJointPMF_binary]
    cases k <;> cases y <;> simp <;> nlinarith
  rw [hid.minClassificationErrorProb_eq, classificationErrorProb_def, Fintype.sum_bool]
  simp only [id_eq, toReal_labelCompressedJointPMF_binary]
  ring

/-- When $p_1 < \frac{1}{2}$ and $1 \le p_2 + p_3$, the bit-flip decoder `Bool.not` is a MAP
decoder and achieves minimum classification error probability
$P_e = 1 - p_1 (1 - p_2 - p_3) - \frac{p_2 + p_3}{2}$. -/
theorem minClassificationErrorProb_binary_of_one_le_sum {p₁ p₂ p₃ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁_lt : p₁ < 1 / 2)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1)
    (hsum : 1 ≤ p₂ + p₃) :
    minClassificationErrorProb (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₁ hp₁0 (by linarith))
      (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) =
      1 - p₁ * (1 - p₂ - p₃) - (p₂ + p₃) / 2 := by
  have hp₁1 : p₁ ≤ 1 := by linarith
  have hnot : IsMAPDecoder (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₁ hp₁0 hp₁1)
      (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) Bool.not := by
    intro k y
    rw [toReal_labelCompressedJointPMF_binary, toReal_labelCompressedJointPMF_binary]
    cases k <;> cases y <;> simp <;> nlinarith
  rw [hnot.minClassificationErrorProb_eq, classificationErrorProb_def, Fintype.sum_bool]
  simp only [Bool.not_false, Bool.not_true, toReal_labelCompressedJointPMF_binary]
  ring

/-- Symmetrizing $(p_2, p_3)$ to $(\bar{p}, \bar{p})$ with $\bar{p} = \frac{p_2 + p_3}{2}$ leaves
the MAP classification error probability unchanged. -/
theorem minClassificationErrorProb_binary_symm_eq {p₁ p₂ p₃ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁_lt : p₁ < 1 / 2)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1) :
    minClassificationErrorProb (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₁ hp₁0 (by linarith))
      (binarySymmetricChannel ((p₂ + p₃) / 2) (by linarith) (by linarith)) =
    minClassificationErrorProb (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₁ hp₁0 (by linarith))
      (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) := by
  rw [← binaryAsymmetricChannel_diag ((p₂ + p₃) / 2)]
  rcases le_total (p₂ + p₃) 1 with hle | hge
  · rw [minClassificationErrorProb_binary_of_sum_le_one hp₁0 hp₁_lt _ _ _ _ (by linarith),
      minClassificationErrorProb_binary_of_sum_le_one hp₁0 hp₁_lt hp₂0 hp₂1 hp₃0 hp₃1 hle]; ring
  · rw [minClassificationErrorProb_binary_of_one_le_sum hp₁0 hp₁_lt _ _ _ _ (by linarith),
      minClassificationErrorProb_binary_of_one_le_sum hp₁0 hp₁_lt hp₂0 hp₂1 hp₃0 hp₃1 hge]; ring

/-- Flipping a symmetric compression channel from `p` to `1 - p` preserves the MAP classification
error probability. -/
theorem minClassificationErrorProb_binary_bsc_one_sub {p₁ p : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁_lt : p₁ < 1 / 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    minClassificationErrorProb (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₁ hp₁0 (by linarith))
      (binarySymmetricChannel (1 - p) (by linarith) (by linarith)) =
    minClassificationErrorProb (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₁ hp₁0 (by linarith))
      (binarySymmetricChannel p hp0 hp1) := by
  rw [← binaryAsymmetricChannel_diag (1 - p), ← binaryAsymmetricChannel_diag p]
  rcases le_total p (1 / 2) with hle | hge
  · rw [minClassificationErrorProb_binary_of_one_le_sum hp₁0 hp₁_lt _ _ _ _ (by linarith),
      minClassificationErrorProb_binary_of_sum_le_one hp₁0 hp₁_lt hp0 hp1 hp0 hp1 (by linarith)]
    ring
  · rw [minClassificationErrorProb_binary_of_sum_le_one hp₁0 hp₁_lt _ _ _ _ (by linarith),
      minClassificationErrorProb_binary_of_one_le_sum hp₁0 hp₁_lt hp0 hp1 hp0 hp1 (by linarith)]
    ring

/-- Closed-form MAP classification error probability $P_e = p_1 + p - 2 p_1 p$ for a symmetric
compression channel `BSC(p)` with $p \le \frac{1}{2}$. -/
theorem minClassificationErrorProb_binary_bsc_of_le_half {p₁ p : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁_lt : p₁ < 1 / 2) (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2) :
    minClassificationErrorProb (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₁ hp₁0 (by linarith))
      (binarySymmetricChannel p hp0 (hp_half.trans (by norm_num))) =
      p₁ + p - 2 * p₁ * p := by
  rw [← binaryAsymmetricChannel_diag p,
    minClassificationErrorProb_binary_of_sum_le_one hp₁0 hp₁_lt hp0 _ hp0 _ (by linarith)]
  ring

/-- Universal lower bound $p_1 \le P_e^{\mathrm{MAP}}(W)$ for every binary compression channel
`W : DiscreteChannel Bool Bool`. -/
theorem le_minClassificationErrorProb_binary {p₁ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁_lt : p₁ < 1 / 2)
    (W : DiscreteChannel Bool Bool) :
    p₁ ≤ minClassificationErrorProb (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₁ hp₁0 (by linarith)) W := by
  obtain ⟨p₂, p₃, hp₂0, hp₂1, hp₃0, hp₃1, rfl⟩ := exists_binaryAsymmetricChannel_params W
  rcases le_total (p₂ + p₃) 1 with hle | hge
  · rw [minClassificationErrorProb_binary_of_sum_le_one hp₁0 hp₁_lt hp₂0 hp₂1 hp₃0 hp₃1 hle]
    nlinarith
  · rw [minClassificationErrorProb_binary_of_one_le_sum hp₁0 hp₁_lt hp₂0 hp₂1 hp₃0 hp₃1 hge]
    nlinarith

end BinaryPosteriorsAndError

/-! ### Mutual information symmetrization and Theorem 1 -/

section BinaryMutualInfoAndTheorem1

/-- Relabeling symmetry: for uniform binary input, swapping $(p_2, p_3)$ to $(p_3, p_2)$ preserves
channel mutual information `channelMutualInfo`. -/
theorem channelMutualInfo_uniformBool_swap (p₂ p₃ : ℝ) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1) :
    channelMutualInfo (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p₃ p₂ hp₃0 hp₃1 hp₂0 hp₂1) =
    channelMutualInfo (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) := by
  rw [channelMutualInfo_binaryAsymmetricChannel, channelMutualInfo_binaryAsymmetricChannel]
  simp only [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  rw [show (1 - (2 : ℝ)⁻¹) * p₃ + (2 : ℝ)⁻¹ * (1 - p₂) =
    1 - ((1 - (2 : ℝ)⁻¹) * p₂ + (2 : ℝ)⁻¹ * (1 - p₃)) by ring, qaryEntropyBase_two_one_sub]
  ring

/-- Symmetrization inequality (convexity step in the proof of Theorem 1):
$I(\mathrm{Unif}, \mathrm{BSC}((p_2 + p_3)/2)) \le I(\mathrm{Unif}, W_{(p_2, p_3)})$. -/
theorem channelMutualInfo_uniformBool_bsc_midpoint_le (p₂ p₃ : ℝ) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (hp₃0 : 0 ≤ p₃) (hp₃1 : p₃ ≤ 1) :
    channelMutualInfo (PMF.uniformFintype Bool)
      (binarySymmetricChannel ((p₂ + p₃) / 2) (by linarith) (by linarith)) ≤
    channelMutualInfo (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1) := by
  have hconv := channelMutualInfo_channelMix_le (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
    (PMF.uniformFintype Bool) (binaryAsymmetricChannel p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1)
    (binaryAsymmetricChannel p₃ p₂ hp₃0 hp₃1 hp₂0 hp₂1)
  rw [binaryAsymmetricChannel_midpoint_eq_channelMix,
    channelMutualInfo_uniformBool_swap p₂ p₃ hp₂0 hp₂1 hp₃0 hp₃1,
    show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] at hconv
  linarith

/-- Bit-flip invariance of mutual information for a binary symmetric channel:
$I(\mathrm{Unif}, \mathrm{BSC}(1 - p)) = I(\mathrm{Unif}, \mathrm{BSC}(p))$. -/
theorem channelMutualInfo_uniformBool_bsc_one_sub (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    channelMutualInfo (PMF.uniformFintype Bool)
      (binarySymmetricChannel (1 - p) (by linarith) (by linarith)) =
    channelMutualInfo (PMF.uniformFintype Bool)
      (binarySymmetricChannel p hp0 hp1) := by
  rw [channelMutualInfo_uniformFintype_binarySymmetricChannel,
    channelMutualInfo_uniformFintype_binarySymmetricChannel,
    qaryEntropyBase_two_one_sub]

/-- Explicit logarithmic formula
$I = 1 - p_2 \log_2 \frac{1}{p_2} - (1 - p_2) \log_2 \frac{1}{1 - p_2}$
from Theorem 1 for $0 < p_2 < 1$. -/
theorem channelMutualInfo_uniformBool_bsc_eq_log_inv {p₂ : ℝ} (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    channelMutualInfo (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₂ hp₂0.le hp₂1.le) =
      1 - p₂ * Real.logb 2 (1 / p₂) - (1 - p₂) * Real.logb 2 (1 / (1 - p₂)) := by
  rw [channelMutualInfo_uniformFintype_binarySymmetricChannel, Real.qaryEntropyBase_eq_logb,
    Nat.cast_ofNat, show Real.logb 2 ((2 : ℝ) - 1) = 0 by norm_num,
    one_div, Real.logb_inv, one_div, Real.logb_inv]
  ring

/-- Antitonicity of `p ↦ channelMutualInfo (PMF.uniformFintype Bool) (binarySymmetricChannel p)` on
`[0, 1 / 2]`. -/
theorem channelMutualInfo_uniformBool_bsc_anti {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq_half : q ≤ 1 / 2) :
    channelMutualInfo (PMF.uniformFintype Bool)
      (binarySymmetricChannel q (hp0.trans hpq) (hq_half.trans (by norm_num))) ≤
    channelMutualInfo (PMF.uniformFintype Bool)
      (binarySymmetricChannel p hp0 (hpq.trans (hq_half.trans (by norm_num)))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmono : StrictMonoOn Real.binEntropy (Set.Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
      Real.binEntropy_continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [Real.deriv_binEntropy x]
    exact sub_pos.mpr (Real.log_lt_log hx.1 (by linarith [hx.2]))
  have hbin : Real.binEntropy p ≤ Real.binEntropy q :=
    hmono.monotoneOn ⟨hp0, hpq.trans hq_half⟩ ⟨hp0.trans hpq, hq_half⟩ hpq
  rw [channelMutualInfo_uniformFintype_binarySymmetricChannel,
    channelMutualInfo_uniformFintype_binarySymmetricChannel,
    Real.qaryEntropyBase_def, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]
  exact div_le_div_of_nonneg_right hbin hlog2.le |> fun h ↦ by linarith

/-- Boundary mutual information $I(\mathrm{Unif}, \mathrm{BSC}(0)) = 1$ bit. -/
theorem channelMutualInfo_uniformBool_bsc_zero :
    channelMutualInfo (PMF.uniformFintype Bool)
      (binarySymmetricChannel 0 (by norm_num) (by norm_num)) = 1 := by
  rw [channelMutualInfo_uniformFintype_binarySymmetricChannel, Real.qaryEntropyBase_def,
    Nat.cast_ofNat, Real.qaryEntropy_two, Real.binEntropy_zero, zero_div, sub_zero]

/-- Boundary mutual information $I(\mathrm{Unif}, \mathrm{BSC}(1 / 2)) = 0$ bits. -/
theorem channelMutualInfo_uniformBool_bsc_half :
    channelMutualInfo (PMF.uniformFintype Bool)
      (binarySymmetricChannel (1 / 2) (by norm_num) (by norm_num)) = 0 := by
  rw [channelMutualInfo_uniformFintype_binarySymmetricChannel, Real.qaryEntropyBase_def,
    Nat.cast_ofNat, Real.qaryEntropy_two, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
    Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne', sub_self]

/-- **Theorem 1 (`Template.tex`, Section 3, lines 370–372)**:
For equiprobable binary labels $Y \in \{0, 1\}$, binary data $X \in \{0, 1\}$ generated via
$\mathrm{BSC}(p_1)$ with $0 \le p_1 < \frac{1}{2}$, and any binary compression channel
$W : \mathrm{DiscreteChannel}\,\mathrm{Bool}\,\mathrm{Bool}$, there exists a symmetric channel
$\mathrm{BSC}(p_2)$ with $0 \le p_2 \le \frac{1}{2}$ achieving the exact same MAP classification
error probability $P_e = p_1 + p_2 - 2 p_1 p_2$ and no larger mutual information
$I(X; \tilde{X}) = 1 - H_2(p_2)$. -/
theorem theorem_1_binary_symmetric_optimal_compression {p₁ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁_lt : p₁ < 1 / 2) (W : DiscreteChannel Bool Bool) :
    ∃ (p₂ : ℝ) (hp₂0 : 0 ≤ p₂) (hp₂_half : p₂ ≤ 1 / 2),
      let pY := PMF.uniformFintype Bool
      let WYX := binarySymmetricChannel p₁ hp₁0 (by linarith)
      let Wopt := binarySymmetricChannel p₂ hp₂0 (hp₂_half.trans (by norm_num))
      minClassificationErrorProb pY WYX Wopt = minClassificationErrorProb pY WYX W ∧
      minClassificationErrorProb pY WYX Wopt = p₁ + p₂ - 2 * p₁ * p₂ ∧
      channelMutualInfo (dataPrior pY WYX) Wopt ≤ channelMutualInfo (dataPrior pY WYX) W ∧
      channelMutualInfo (dataPrior pY WYX) Wopt = 1 - Real.qaryEntropyBase 2 p₂ := by
  have hp₁1 : p₁ ≤ 1 := by linarith
  obtain ⟨a, b, ha0, ha1, hb0, hb1, rfl⟩ := exists_binaryAsymmetricChannel_params W
  let m := (a + b) / 2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 1 := by dsimp [m]; linarith
  have herr_mid := minClassificationErrorProb_binary_symm_eq hp₁0 hp₁_lt ha0 ha1 hb0 hb1
  have hmi_mid := channelMutualInfo_uniformBool_bsc_midpoint_le a b ha0 ha1 hb0 hb1
  rcases le_total m (1 / 2) with hm_half | hm_ge
  · refine ⟨m, hm0, hm_half, ?_⟩
    dsimp only; rw [dataPrior_uniformBool_bsc]
    exact ⟨herr_mid, minClassificationErrorProb_binary_bsc_of_le_half hp₁0 hp₁_lt hm0 hm_half,
      hmi_mid, channelMutualInfo_uniformFintype_binarySymmetricChannel m hm0 hm1⟩
  · refine ⟨1 - m, by linarith, by linarith, ?_⟩
    dsimp only; rw [dataPrior_uniformBool_bsc]
    exact ⟨(minClassificationErrorProb_binary_bsc_one_sub hp₁0 hp₁_lt hm0 hm1).trans herr_mid,
      minClassificationErrorProb_binary_bsc_of_le_half hp₁0 hp₁_lt (by linarith) (by linarith),
      (channelMutualInfo_uniformBool_bsc_one_sub m hm0 hm1).le.trans hmi_mid,
      channelMutualInfo_uniformFintype_binarySymmetricChannel (1 - m) (by linarith) (by linarith)⟩

/-- **Exact optimal tradeoff curve (`Template.tex`, Section 3 & Figure 3)**:
For $0 \le p_1 < \frac{1}{2}$ and any target error probability $\epsilon \in [p_1, \frac{1}{2}]$,
setting $p_2^* = \frac{\epsilon - p_1}{1 - 2 p_1} \in [0, \frac{1}{2}]$ yields a symmetric
compression channel $\mathrm{BSC}(p_2^*)$ with MAP error probability equal to $\epsilon$ and
mutual information $1 - H_2(p_2^*)$ that lower-bounds $I(X; \tilde{X})$ for every binary
compression channel achieving MAP error probability at most $\epsilon$. -/
theorem binary_optimal_tradeoff_curve {p₁ ε : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁_lt : p₁ < 1 / 2) (hε_lo : p₁ ≤ ε) (hε_hi : ε ≤ 1 / 2) :
    let p₂ := (ε - p₁) / (1 - 2 * p₁)
    have hp₂0 : 0 ≤ p₂ := div_nonneg (by linarith) (by linarith)
    have hp₂_half : p₂ ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    let pY := PMF.uniformFintype Bool
    let WYX := binarySymmetricChannel p₁ hp₁0 (by linarith)
    let Wopt := binarySymmetricChannel p₂ hp₂0 (hp₂_half.trans (by norm_num))
    minClassificationErrorProb pY WYX Wopt = ε ∧
    channelMutualInfo (dataPrior pY WYX) Wopt = 1 - Real.qaryEntropyBase 2 p₂ ∧
    ∀ W : DiscreteChannel Bool Bool,
      minClassificationErrorProb pY WYX W ≤ ε →
        channelMutualInfo (dataPrior pY WYX) Wopt ≤ channelMutualInfo (dataPrior pY WYX) W := by
  intro p₂ hp₂0 hp₂_half pY WYX Wopt
  have herr_opt : minClassificationErrorProb pY WYX Wopt = ε := by
    rw [minClassificationErrorProb_binary_bsc_of_le_half hp₁0 hp₁_lt hp₂0 hp₂_half]
    linear_combination div_mul_cancel₀ (ε - p₁) (by linarith : 1 - 2 * p₁ ≠ 0)
  have hmi_opt : channelMutualInfo (dataPrior pY WYX) Wopt = 1 - Real.qaryEntropyBase 2 p₂ := by
    dsimp [Wopt, pY, WYX]
    rw [dataPrior_uniformBool_bsc, channelMutualInfo_uniformFintype_binarySymmetricChannel]
  refine ⟨herr_opt, hmi_opt, fun W hW ↦ ?_⟩
  obtain ⟨q, hq0, hq_half, herr_q, herr_q_eq, hmi_q_le, _⟩ :=
    theorem_1_binary_symmetric_optimal_compression hp₁0 hp₁_lt W
  have hq_le_p₂ : q ≤ p₂ := by
    rw [le_div_iff₀ (by linarith)]
    linarith [show p₁ + q * (1 - 2 * p₁) = p₁ + q - 2 * p₁ * q by ring]
  refine le_trans ?_ hmi_q_le
  dsimp [Wopt, pY, WYX]
  rw [dataPrior_uniformBool_bsc]
  exact channelMutualInfo_uniformBool_bsc_anti hq0 hq_le_p₂ hp₂_half

/-- Concrete instantiation of `binary_optimal_tradeoff_curve` at $p_1 = 3 / 10$ (Section 5,
line 529) and error threshold $\epsilon = 19 / 50$, where $p_2^* = 1 / 5$. -/
theorem binary_bsc_example_p1_three_tenths :
    let pY := PMF.uniformFintype Bool
    let WYX := binarySymmetricChannel (3 / 10) (by norm_num) (by norm_num)
    let Wopt := binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num)
    minClassificationErrorProb pY WYX Wopt = 19 / 50 ∧
    channelMutualInfo (dataPrior pY WYX) Wopt = 1 - Real.qaryEntropyBase 2 (1 / 5) := by
  dsimp only; rw [dataPrior_uniformBool_bsc]
  refine ⟨?_, channelMutualInfo_uniformFintype_binarySymmetricChannel (1 / 5)
    (by norm_num) (by norm_num)⟩
  rw [minClassificationErrorProb_binary_bsc_of_le_half (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

end BinaryMutualInfoAndTheorem1

end Papers.arxiv_2211_02012

end
