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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.RateDistortion.Defs
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Classification-Aware Compression Model and MAP / Minimum-Cost Decoding

Formalizes the finite-alphabet label-data-compression Markov cascade
$Y \xrightarrow{W_{Y \to X}} X \xrightarrow{W_{X \to \tilde{X}}} \tilde{X}
\xrightarrow{\delta} \hat{Y}$
from Section 2 (, Figure 1) and Section 4 of
Gao, Tang, and Xu (`arXiv:2211.02012v1`).

## Main declarations

- `Papers.arxiv_2211_02012.dataPrior`: marginal distribution $P(X)$ induced by label prior $P(Y)$
  and data-generation channel $W_{Y \to X}$.
- `Papers.arxiv_2211_02012.labelToCompressedChannel`: composite channel $W_{Y \to \tilde{X}}$
  from labels $Y$ to compressed data $\tilde{X}$.
- `Papers.arxiv_2211_02012.labelCompressedJointPMF`: joint distribution $P(Y, \tilde{X})$.
- `Papers.arxiv_2211_02012.classificationErrorProb`: classification error probability
  $P_e(W_{X \to \tilde{X}}, \delta)$ under decision rule $\delta : \tilde{X} \to Y$.
- `Papers.arxiv_2211_02012.IsMAPDecoder`: maximum a posteriori (MAP) optimality predicate for a
  decoder $\delta : \tilde{X} \to Y$.
- `Papers.arxiv_2211_02012.minClassificationErrorProb`: minimum classification error probability
  over all decoders $\delta : \tilde{X} \to Y$, achieved by every MAP decoder.
- `Papers.arxiv_2211_02012.classificationExpectedCost`,
  `Papers.arxiv_2211_02012.IsMinCostDecoder`,
  `Papers.arxiv_2211_02012.minClassificationExpectedCost`: asymmetric classification cost
  generalizations reducing to the error-probability quantities under Hamming cost.

## Source correspondence

- `Template.tex`, Section 2 (, lines 332–343,
  Figure 1 `general_new.png`) and Section 4 (, lines 492–513).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_02012

open scoped BigOperators ENNReal NNReal
open InformationTheory

section MarkovCascade

variable {Y X X' : Type*}

/-- Marginal distribution $P(X)$ of the observed data induced by label prior `pY : PMF Y` and
data-generation channel `WYX : DiscreteChannel Y X`. -/
def dataPrior (pY : PMF Y) (WYX : DiscreteChannel Y X) : PMF X :=
  channelOutputPMF pY WYX

/-- Definitional unfolding of `dataPrior`. -/
lemma dataPrior_def (pY : PMF Y) (WYX : DiscreteChannel Y X) :
    dataPrior pY WYX = channelOutputPMF pY WYX := rfl

/-- Real-valued pointwise probability of `dataPrior pY WYX` on a finite label alphabet `Y`. -/
theorem toReal_dataPrior_apply [Fintype Y] (pY : PMF Y) (WYX : DiscreteChannel Y X) (x : X) :
    (dataPrior pY WYX x).toReal = ∑ y : Y, (pY y).toReal * (WYX y x).toReal :=
  toReal_channelOutputPMF_apply pY WYX x

/-- Composite discrete channel $P(\tilde{X} \mid Y)$ obtained by cascading `WYX` and `WXX'`. -/
def labelToCompressedChannel (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') :
    DiscreteChannel Y X' :=
  fun y ↦ (WYX y).bind WXX'

/-- Definitional unfolding of `labelToCompressedChannel`. -/
lemma labelToCompressedChannel_def (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') :
    labelToCompressedChannel WYX WXX' = fun y ↦ (WYX y).bind WXX' := rfl

/-- Real-valued transition probability of `labelToCompressedChannel WYX WXX'` on finite `X`. -/
theorem toReal_labelToCompressedChannel_apply [Fintype X] (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') (y : Y) (k : X') :
    (labelToCompressedChannel WYX WXX' y k).toReal =
      ∑ x : X, (WYX y x).toReal * (WXX' x k).toReal :=
  toReal_channelOutputPMF_apply (WYX y) WXX' k

/-- Linearity of `labelToCompressedChannel` in convex mixtures of compression channels. -/
theorem labelToCompressedChannel_channelMix {a b : ℝ≥0} (hab : a + b = 1)
    (WYX : DiscreteChannel Y X) (W₁ W₂ : DiscreteChannel X X') :
    labelToCompressedChannel WYX (channelMix hab W₁ W₂) =
      channelMix hab (labelToCompressedChannel WYX W₁) (labelToCompressedChannel WYX W₂) := by
  funext y
  exact channelOutputPMF_channelMix hab (WYX y) W₁ W₂

/-- Joint probability mass function $P(Y, \tilde{X})$ induced by label prior `pY`, data channel
`WYX`, and compression channel `WXX'`. -/
def labelCompressedJointPMF (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') : PMF (Y × X') :=
  channelJointPMF pY (labelToCompressedChannel WYX WXX')

/-- Definitional unfolding of `labelCompressedJointPMF`. -/
lemma labelCompressedJointPMF_def (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') :
    labelCompressedJointPMF pY WYX WXX' =
      channelJointPMF pY (labelToCompressedChannel WYX WXX') := rfl

/-- Real-valued pointwise joint probability $P(y, \tilde{x}_k)$ on finite data alphabet `X`. -/
theorem toReal_labelCompressedJointPMF_apply [Fintype X] (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') (y : Y) (k : X') :
    (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal =
      ∑ x : X, (pY y).toReal * (WYX y x).toReal * (WXX' x k).toReal := by
  rw [labelCompressedJointPMF_def, channelJointPMF_apply, ENNReal.toReal_mul,
    toReal_labelToCompressedChannel_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Joint probability `labelCompressedJointPMF` is nonnegative. -/
theorem toReal_labelCompressedJointPMF_nonneg (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') (y : Y) (k : X') :
    0 ≤ (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal :=
  ENNReal.toReal_nonneg

/-- Second marginal of `labelCompressedJointPMF` equals
`channelOutputPMF (dataPrior pY WYX) WXX'`. -/
theorem map_snd_labelCompressedJointPMF (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') :
    (labelCompressedJointPMF pY WYX WXX').map Prod.snd =
      channelOutputPMF (dataPrior pY WYX) WXX' := by
  rw [labelCompressedJointPMF_def, map_snd_channelJointPMF, channelOutputPMF_def,
    labelToCompressedChannel_def, dataPrior_def, channelOutputPMF_def, ← PMF.bind_bind]
  rfl

/-- Total mass of `labelCompressedJointPMF` sums to `1` on finite alphabets `Y` and `X'`. -/
theorem sum_toReal_labelCompressedJointPMF [Fintype Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') :
    ∑ k : X', ∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal = 1 := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type
    (f := fun z : Y × X' ↦ (labelCompressedJointPMF pY WYX WXX' z).toReal)]
  exact PMF.sum_toReal_eq_one (μ := labelCompressedJointPMF pY WYX WXX')

/-- Affine linearity of `toReal_labelCompressedJointPMF` in convex mixtures of compression
channels. -/
theorem toReal_labelCompressedJointPMF_channelMix {a b : ℝ≥0} (hab : a + b = 1) (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (W₁ W₂ : DiscreteChannel X X') (y : Y) (k : X') :
    (labelCompressedJointPMF pY WYX (channelMix hab W₁ W₂) (y, k)).toReal =
      (a : ℝ) * (labelCompressedJointPMF pY WYX W₁ (y, k)).toReal +
        (b : ℝ) * (labelCompressedJointPMF pY WYX W₂ (y, k)).toReal := by
  have hmix : labelCompressedJointPMF pY WYX (channelMix hab W₁ W₂) =
      (labelCompressedJointPMF pY WYX W₁).mix hab (labelCompressedJointPMF pY WYX W₂) := by
    rw [labelCompressedJointPMF_def, labelToCompressedChannel_channelMix,
      channelJointPMF_channelMix]
    rfl
  rw [hmix, PMF.mix_apply,
    ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((labelCompressedJointPMF _ _ _).apply_ne_top _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((labelCompressedJointPMF _ _ _).apply_ne_top _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

end MarkovCascade

/-! ### Expected classification cost and minimum-cost decoding -/

section CostAndDecoding

variable {Y X X' : Type*}

/-- Expected classification cost
$\sum_{k \in \tilde{X}} \sum_{y \in Y} \sum_{x \in X} P(y) P(x \mid y) P(\tilde{x}_k \mid x)\,
c(y, \delta(\tilde{x}_k))$
for decoder $\delta : \tilde{X} \to Y$ and cost matrix $c : Y \to Y \to \mathbb{R}$. -/
def classificationExpectedCost [Fintype Y] [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') (c : Y → Y → ℝ) (δ : X' → Y) : ℝ :=
  ∑ k : X', ∑ y : Y,
    (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal * c y (δ k)

/-- Definitional unfolding of `classificationExpectedCost`. -/
lemma classificationExpectedCost_def [Fintype Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') (c : Y → Y → ℝ) (δ : X' → Y) :
    classificationExpectedCost pY WYX WXX' c δ =
      ∑ k : X', ∑ y : Y,
        (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal * c y (δ k) := rfl

/-- Expanded triple-sum formula for `classificationExpectedCost`. -/
theorem classificationExpectedCost_eq_triple_sum [Fintype Y] [Fintype X] [Fintype X']
    (pY : PMF Y) (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X')
    (c : Y → Y → ℝ) (δ : X' → Y) :
    classificationExpectedCost pY WYX WXX' c δ =
      ∑ k : X', ∑ y : Y, ∑ x : X,
        (pY y).toReal * (WYX y x).toReal * (WXX' x k).toReal * c y (δ k) := by
  rw [classificationExpectedCost_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [toReal_labelCompressedJointPMF_apply, Finset.sum_mul]

/-- Affine linearity of `classificationExpectedCost` in convex mixtures of compression channels. -/
theorem classificationExpectedCost_channelMix [Fintype Y] [Fintype X'] {a b : ℝ≥0}
    (hab : a + b = 1) (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (W₁ W₂ : DiscreteChannel X X') (c : Y → Y → ℝ) (δ : X' → Y) :
    classificationExpectedCost pY WYX (channelMix hab W₁ W₂) c δ =
      (a : ℝ) * classificationExpectedCost pY WYX W₁ c δ +
        (b : ℝ) * classificationExpectedCost pY WYX W₂ c δ := by
  simp only [classificationExpectedCost_def, toReal_labelCompressedJointPMF_channelMix hab,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- A decoder $\delta : \tilde{X} \to Y$ is a minimum-cost decoder for `(pY, WYX, WXX', c)` if for
every compressed symbol $k \in \tilde{X}$, $\delta(k)$ minimizes the expected posterior cost
$\sum_{y \in Y} P(y, k)\, c(y, y')$ over all $y' \in Y$. -/
def IsMinCostDecoder [Fintype Y] (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') (c : Y → Y → ℝ) (δ : X' → Y) : Prop :=
  ∀ (k : X') (y' : Y),
    ∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal * c y (δ k) ≤
      ∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal * c y y'

/-- Characterization of `IsMinCostDecoder`. -/
@[simp, grind =]
theorem isMinCostDecoder_iff [Fintype Y] (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') (c : Y → Y → ℝ) (δ : X' → Y) :
    IsMinCostDecoder pY WYX WXX' c δ ↔
      ∀ (k : X') (y' : Y),
        ∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal * c y (δ k) ≤
          ∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal * c y y' := Iff.rfl

/-- Convexity of the minimum-cost optimality predicate `IsMinCostDecoder` in the compression
channel `WXX'`. -/
theorem isMinCostDecoder_channelMix [Fintype Y] {a b : ℝ≥0} (hab : a + b = 1) (pY : PMF Y)
    (WYX : DiscreteChannel Y X) {W₁ W₂ : DiscreteChannel X X'} (c : Y → Y → ℝ) {δ : X' → Y}
    (h₁ : IsMinCostDecoder pY WYX W₁ c δ) (h₂ : IsMinCostDecoder pY WYX W₂ c δ) :
    IsMinCostDecoder pY WYX (channelMix hab W₁ W₂) c δ := by
  intro k y'
  simp only [toReal_labelCompressedJointPMF_channelMix hab, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ k y') a.coe_nonneg)
    (mul_le_mul_of_nonneg_left (h₂ k y') b.coe_nonneg)

/-- Existence of a minimum-cost decoder on any nonempty finite label alphabet `Y`. -/
theorem exists_isMinCostDecoder [Fintype Y] [Nonempty Y] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') (c : Y → Y → ℝ) :
    ∃ δ : X' → Y, IsMinCostDecoder pY WYX WXX' c δ := by
  choose δ hδ using fun k : X' ↦
    Finset.exists_min_image Finset.univ
      (fun y' : Y ↦ ∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal * c y y')
      Finset.univ_nonempty
  exact ⟨δ, fun k y' ↦ (hδ k).2 y' (Finset.mem_univ y')⟩

/-- Every minimum-cost decoder achieves expected cost at most that of any other decoder `δ'`. -/
theorem IsMinCostDecoder.classificationExpectedCost_le [Fintype Y] [Fintype X'] {pY : PMF Y}
    {WYX : DiscreteChannel Y X} {WXX' : DiscreteChannel X X'} {c : Y → Y → ℝ} {δ : X' → Y}
    (hδ : IsMinCostDecoder pY WYX WXX' c δ) (δ' : X' → Y) :
    classificationExpectedCost pY WYX WXX' c δ ≤
      classificationExpectedCost pY WYX WXX' c δ' :=
  Finset.sum_le_sum fun k _ ↦ hδ k (δ' k)

/-- Minimum expected classification cost over all deterministic decoders $\delta : \tilde{X} \to Y$.
-/
def minClassificationExpectedCost [Fintype Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') (c : Y → Y → ℝ) : ℝ :=
  sInf (Set.range (classificationExpectedCost pY WYX WXX' c))

/-- Definitional unfolding of `minClassificationExpectedCost`. -/
lemma minClassificationExpectedCost_def [Fintype Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') (c : Y → Y → ℝ) :
    minClassificationExpectedCost pY WYX WXX' c =
      sInf (Set.range (classificationExpectedCost pY WYX WXX' c)) := rfl

/-- Any minimum-cost decoder `δ` evaluates `minClassificationExpectedCost` exactly. -/
theorem IsMinCostDecoder.minClassificationExpectedCost_eq [Fintype Y] [Fintype X'] {pY : PMF Y}
    {WYX : DiscreteChannel Y X} {WXX' : DiscreteChannel X X'} {c : Y → Y → ℝ} {δ : X' → Y}
    (hδ : IsMinCostDecoder pY WYX WXX' c δ) :
    minClassificationExpectedCost pY WYX WXX' c =
      classificationExpectedCost pY WYX WXX' c δ := by
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨classificationExpectedCost pY WYX WXX' c δ, by
      rintro _ ⟨δ', rfl⟩; exact hδ.classificationExpectedCost_le δ'⟩ ⟨δ, rfl⟩
  · exact le_csInf ⟨classificationExpectedCost pY WYX WXX' c δ, ⟨δ, rfl⟩⟩ (by
      rintro _ ⟨δ', rfl⟩; exact hδ.classificationExpectedCost_le δ')

/-- Characterization of `minClassificationExpectedCost ≤ ε` on nonempty finite label sets `Y`. -/
theorem minClassificationExpectedCost_le_iff [Fintype Y] [Nonempty Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') (c : Y → Y → ℝ) (ε : ℝ) :
    minClassificationExpectedCost pY WYX WXX' c ≤ ε ↔
      ∃ δ : X' → Y, IsMinCostDecoder pY WYX WXX' c δ ∧
        classificationExpectedCost pY WYX WXX' c δ ≤ ε := by
  obtain ⟨δ₀, hδ₀⟩ := exists_isMinCostDecoder pY WYX WXX' c
  rw [hδ₀.minClassificationExpectedCost_eq]
  refine ⟨fun h ↦ ⟨δ₀, hδ₀, h⟩, ?_⟩
  rintro ⟨δ, _, hle⟩
  exact (hδ₀.classificationExpectedCost_le δ).trans hle

/-! ### Classification error probability and MAP decoding -/

/-- Classification error probability
$P_e = 1 - \sum_{k \in \tilde{X}} P(\delta(\tilde{x}_k), \tilde{x}_k) =
\sum_{k \in \tilde{X}} \sum_{y \neq \delta(\tilde{x}_k)} \sum_{x \in X}
P(y) P(x \mid y) P(\tilde{x}_k \mid x)$
for decoder $\delta : \tilde{X} \to Y$. -/
def classificationErrorProb [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') (δ : X' → Y) : ℝ :=
  1 - ∑ k : X', (labelCompressedJointPMF pY WYX WXX' (δ k, k)).toReal

/-- Definitional unfolding of `classificationErrorProb`. -/
lemma classificationErrorProb_def [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') (δ : X' → Y) :
    classificationErrorProb pY WYX WXX' δ =
      1 - ∑ k : X', (labelCompressedJointPMF pY WYX WXX' (δ k, k)).toReal := rfl

/-- Under Hamming cost `hammingDistortion Y`, `classificationExpectedCost` equals
`classificationErrorProb`. -/
theorem classificationExpectedCost_hamming [Fintype Y] [DecidableEq Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') (δ : X' → Y) :
    classificationExpectedCost pY WYX WXX' (hammingDistortion Y) δ =
      classificationErrorProb pY WYX WXX' δ := by
  rw [classificationExpectedCost_def, classificationErrorProb_def]
  have hrow : ∀ k : X',
      (∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal *
        hammingDistortion Y y (δ k)) =
      (∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal) -
        (labelCompressedJointPMF pY WYX WXX' (δ k, k)).toReal := fun k ↦ by
    have hsplit : (∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal *
        hammingDistortion Y y (δ k)) +
        (labelCompressedJointPMF pY WYX WXX' (δ k, k)).toReal =
        ∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun y : Y ↦ (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal)
        (Finset.mem_univ (δ k))
      have herase : (∑ y ∈ Finset.univ.erase (δ k),
          (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal) =
          ∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal *
            hammingDistortion Y y (δ k) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.erase (δ k)))]
        · refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hne : y ≠ δ k := (Finset.mem_erase.mp hy).1
          simp [hammingDistortion_of_ne hne]
        · intro y _ hy
          have heq : y = δ k := by
            by_contra hne
            exact hy (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
          simp [heq]
      linarith
    linarith
  simp_rw [hrow, Finset.sum_sub_distrib, sum_toReal_labelCompressedJointPMF]

/-- Double-sum formula for `classificationErrorProb` over misclassified pairs `y ≠ δ k`. -/
theorem classificationErrorProb_eq_sum_ne [Fintype Y] [DecidableEq Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') (δ : X' → Y) :
    classificationErrorProb pY WYX WXX' δ =
      ∑ k : X', ∑ y ∈ Finset.univ.filter (fun y : Y ↦ y ≠ δ k),
        (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal := by
  rw [← classificationExpectedCost_hamming, classificationExpectedCost_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y = δ k <;> simp [hy]

/-- Expanded triple-sum formula for `classificationErrorProb` matching Section 4. -/
theorem classificationErrorProb_eq_triple_sum [Fintype Y] [Fintype X] [DecidableEq Y]
    [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X')
    (δ : X' → Y) :
    classificationErrorProb pY WYX WXX' δ =
      ∑ k : X', ∑ y ∈ Finset.univ.filter (fun y : Y ↦ y ≠ δ k), ∑ x : X,
        (pY y).toReal * (WYX y x).toReal * (WXX' x k).toReal := by
  rw [classificationErrorProb_eq_sum_ne]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  exact toReal_labelCompressedJointPMF_apply pY WYX WXX' y k

/-- `classificationErrorProb` is always nonnegative on finite label alphabets `Y`. -/
theorem classificationErrorProb_nonneg [Finite Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') (δ : X' → Y) :
    0 ≤ classificationErrorProb pY WYX WXX' δ := by
  classical
  have := Fintype.ofFinite Y
  rw [← classificationExpectedCost_hamming, classificationExpectedCost_def]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hammingDistortion_nonneg Y y (δ k))

/-- `classificationErrorProb` is always at most `1`. -/
theorem classificationErrorProb_le_one [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') (δ : X' → Y) :
    classificationErrorProb pY WYX WXX' δ ≤ 1 := by
  rw [classificationErrorProb_def]
  have hnn : 0 ≤ ∑ k : X', (labelCompressedJointPMF pY WYX WXX' (δ k, k)).toReal :=
    Finset.sum_nonneg fun k _ ↦ ENNReal.toReal_nonneg
  linarith

/-- Affine linearity of `classificationErrorProb` in convex mixtures of compression channels. -/
theorem classificationErrorProb_channelMix [Fintype X'] {a b : ℝ≥0} (hab : a + b = 1)
    (pY : PMF Y) (WYX : DiscreteChannel Y X) (W₁ W₂ : DiscreteChannel X X') (δ : X' → Y) :
    classificationErrorProb pY WYX (channelMix hab W₁ W₂) δ =
      (a : ℝ) * classificationErrorProb pY WYX W₁ δ +
        (b : ℝ) * classificationErrorProb pY WYX W₂ δ := by
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  simp only [classificationErrorProb_def, toReal_labelCompressedJointPMF_channelMix hab,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab_r

/-- Maximum a posteriori (MAP) decoder predicate: for every compressed symbol $k \in \tilde{X}$ and
every label $y \in Y$, $P(y, \tilde{x}_k) \le P(\delta(\tilde{x}_k), \tilde{x}_k)$. -/
def IsMAPDecoder (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') (δ : X' → Y) : Prop :=
  ∀ (k : X') (y : Y),
    (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal ≤
      (labelCompressedJointPMF pY WYX WXX' (δ k, k)).toReal

/-- Characterization of `IsMAPDecoder`. -/
@[simp, grind =]
theorem isMAPDecoder_iff (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') (δ : X' → Y) :
    IsMAPDecoder pY WYX WXX' δ ↔
      ∀ (k : X') (y : Y),
        (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal ≤
          (labelCompressedJointPMF pY WYX WXX' (δ k, k)).toReal := Iff.rfl

/-- Under Hamming cost `hammingDistortion Y`, `IsMinCostDecoder` is equivalent to `IsMAPDecoder`. -/
theorem isMinCostDecoder_hamming_iff [Fintype Y] [DecidableEq Y] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') (δ : X' → Y) :
    IsMinCostDecoder pY WYX WXX' (hammingDistortion Y) δ ↔
      IsMAPDecoder pY WYX WXX' δ := by
  have hsum : ∀ (k : X') (y' : Y),
      (∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal *
        hammingDistortion Y y y') =
      (∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal) -
        (labelCompressedJointPMF pY WYX WXX' (y', k)).toReal := fun k y' ↦ by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun y : Y ↦ (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal)
      (Finset.mem_univ y')
    have herase : (∑ y ∈ Finset.univ.erase y',
        (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal) =
        ∑ y : Y, (labelCompressedJointPMF pY WYX WXX' (y, k)).toReal *
          hammingDistortion Y y y' := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.erase y'))]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hne : y ≠ y' := (Finset.mem_erase.mp hy).1
        simp [hammingDistortion_of_ne hne]
      · intro y _ hy
        have heq : y = y' := by
          by_contra hne
          exact hy (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
        simp [heq]
    linarith
  simp only [isMinCostDecoder_iff, isMAPDecoder_iff, hsum]
  constructor <;> intro h k y' <;> have hk := h k y' <;> linarith

/-- Convexity of the MAP-optimality region `IsMAPDecoder · δ` under channel mixtures. -/
theorem isMAPDecoder_channelMix {a b : ℝ≥0} (hab : a + b = 1) (pY : PMF Y)
    (WYX : DiscreteChannel Y X) {W₁ W₂ : DiscreteChannel X X'} {δ : X' → Y}
    (h₁ : IsMAPDecoder pY WYX W₁ δ) (h₂ : IsMAPDecoder pY WYX W₂ δ) :
    IsMAPDecoder pY WYX (channelMix hab W₁ W₂) δ := by
  intro k y
  simp only [toReal_labelCompressedJointPMF_channelMix hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ k y) a.coe_nonneg)
    (mul_le_mul_of_nonneg_left (h₂ k y) b.coe_nonneg)

/-- Existence of a MAP decoder on any nonempty finite label alphabet `Y`. -/
theorem exists_isMAPDecoder [Finite Y] [Nonempty Y] (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') :
    ∃ δ : X' → Y, IsMAPDecoder pY WYX WXX' δ := by
  classical
  have := Fintype.ofFinite Y
  obtain ⟨δ, hδ⟩ := exists_isMinCostDecoder pY WYX WXX' (hammingDistortion Y)
  exact ⟨δ, (isMinCostDecoder_hamming_iff pY WYX WXX' δ).mp hδ⟩

/-- Every MAP decoder minimizes `classificationErrorProb` over all decoders `δ'`. -/
theorem IsMAPDecoder.classificationErrorProb_le [Fintype X'] {pY : PMF Y}
    {WYX : DiscreteChannel Y X} {WXX' : DiscreteChannel X X'} {δ : X' → Y}
    (hδ : IsMAPDecoder pY WYX WXX' δ) (δ' : X' → Y) :
    classificationErrorProb pY WYX WXX' δ ≤ classificationErrorProb pY WYX WXX' δ' := by
  simp only [classificationErrorProb_def]
  have hsum : ∑ k : X', (labelCompressedJointPMF pY WYX WXX' (δ' k, k)).toReal ≤
      ∑ k : X', (labelCompressedJointPMF pY WYX WXX' (δ k, k)).toReal :=
    Finset.sum_le_sum fun k _ ↦ hδ k (δ' k)
  linarith

/-- Minimum classification error probability over deterministic decoders $\delta : \tilde{X} \to Y$.
-/
def minClassificationErrorProb [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') : ℝ :=
  sInf (Set.range (classificationErrorProb pY WYX WXX'))

/-- Definitional unfolding of `minClassificationErrorProb`. -/
lemma minClassificationErrorProb_def [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (WXX' : DiscreteChannel X X') :
    minClassificationErrorProb pY WYX WXX' =
      sInf (Set.range (classificationErrorProb pY WYX WXX')) := rfl

/-- Under Hamming cost `hammingDistortion Y`, `minClassificationExpectedCost` equals
`minClassificationErrorProb`. -/
theorem minClassificationExpectedCost_hamming [Fintype Y] [DecidableEq Y] [Fintype X']
    (pY : PMF Y) (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') :
    minClassificationExpectedCost pY WYX WXX' (hammingDistortion Y) =
      minClassificationErrorProb pY WYX WXX' := by
  have hfun : classificationExpectedCost pY WYX WXX' (hammingDistortion Y) =
      classificationErrorProb pY WYX WXX' :=
    funext fun δ ↦ classificationExpectedCost_hamming pY WYX WXX' δ
  rw [minClassificationExpectedCost_def, minClassificationErrorProb_def, hfun]

/-- Any MAP decoder `δ` achieves `minClassificationErrorProb` with equality. -/
theorem IsMAPDecoder.minClassificationErrorProb_eq [Fintype X'] {pY : PMF Y}
    {WYX : DiscreteChannel Y X} {WXX' : DiscreteChannel X X'} {δ : X' → Y}
    (hδ : IsMAPDecoder pY WYX WXX' δ) :
    minClassificationErrorProb pY WYX WXX' = classificationErrorProb pY WYX WXX' δ := by
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨classificationErrorProb pY WYX WXX' δ, by
      rintro _ ⟨δ', rfl⟩; exact hδ.classificationErrorProb_le δ'⟩ ⟨δ, rfl⟩
  · exact le_csInf ⟨classificationErrorProb pY WYX WXX' δ, ⟨δ, rfl⟩⟩ (by
      rintro _ ⟨δ', rfl⟩; exact hδ.classificationErrorProb_le δ')

/-- Characterization of `minClassificationErrorProb ≤ ε` via existence of a MAP decoder. -/
theorem minClassificationErrorProb_le_iff [Finite Y] [Nonempty Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (WXX' : DiscreteChannel X X') (ε : ℝ) :
    minClassificationErrorProb pY WYX WXX' ≤ ε ↔
      ∃ δ : X' → Y, IsMAPDecoder pY WYX WXX' δ ∧
        classificationErrorProb pY WYX WXX' δ ≤ ε := by
  classical
  have := Fintype.ofFinite Y
  simp only [← minClassificationExpectedCost_hamming, ← isMinCostDecoder_hamming_iff,
    ← classificationExpectedCost_hamming]
  exact minClassificationExpectedCost_le_iff pY WYX WXX' (hammingDistortion Y) ε

end CostAndDecoding

end Papers.arxiv_2211_02012

end
