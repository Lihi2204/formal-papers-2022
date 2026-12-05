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

public import Papers.arxiv_2211_02012.BinarySymmetric
public import Papers.arxiv_2211_02012.ConvexOptimization
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Compactness, Attainment, and Non-Convexity of Optimal Classification Compression

Formalizes the analytical properties of the optimization problems in Section 4
(, lines 495–513) of Gao, Tang, and Xu (`arXiv:2211.02012v1`) and bridges
Section 3 (, Theorem 1) with the general global optimization formulation:

1. **Compactness and attainment (`min` vs. `sInf`)**: By parametrizing finite-alphabet channels
   `W : DiscreteChannel X X'` via their row-stochastic transition matrices in the closed bounded
   simplex $\Delta \subset \mathbb{R}^{X \times X'}$, each fixed-decoder feasible set
   `decoderCostFeasibleChannels` / `decoderErrorFeasibleChannels` is compact, and the continuous
   mutual information objective $W \mapsto I(P_X, W)$ attains its minimum on every nonempty
   subproblem and on the nonempty global feasible set
   (`exists_optimal_channel_decoderCostSubproblem`, `exists_optimal_channel_globalCost`,
   `exists_optimal_channel_decoderSubproblem`, `exists_optimal_channel_globalError`).
2. **Non-convexity of the global problem (`Template.tex`, line 495)**: Proves that
   `globalErrorFeasibleChannels` and `globalCostFeasibleChannels` fail to be convex under
   `channelMix` even on binary alphabets with noiseless observations ($p_1 = 0, \epsilon = 0$),
   where $\mathrm{BSC}(0)$ and $\mathrm{BSC}(1)$ both achieve zero MAP error while their equal
   mixture $\mathrm{BSC}(1/2)$ has MAP error $1/2 > 0$.
3. **Section 3–4 exact value bridge**: Evaluates `optimalCompressionInfo` on equiprobable binary
   labels through $\mathrm{BSC}(p_1)$ as $1 - H_2\!\left(\frac{\epsilon - p_1}{1 - 2 p_1}\right)$.

## Main declarations

- `Papers.arxiv_2211_02012.exists_optimal_channel_decoderCostSubproblem`,
  `Papers.arxiv_2211_02012.exists_optimal_channel_globalCost`: compactness attainment of minimum
  mutual information for asymmetric-cost subproblems and the global asymmetric-cost problem.
- `Papers.arxiv_2211_02012.exists_optimal_channel_decoderSubproblem`,
  `Papers.arxiv_2211_02012.exists_optimal_channel_globalError`: compactness attainment of minimum
  mutual information for MAP error-probability subproblems and the global problem.
- `Papers.arxiv_2211_02012.globalErrorFeasibleChannels_not_convex`,
  `Papers.arxiv_2211_02012.globalCostFeasibleChannels_not_convex`: explicit counterexamples
  establishing non-convexity of the global feasible sets (`Template.tex:495`).
- `Papers.arxiv_2211_02012.optimalCompressionInfo_binary_eq`: exact evaluation of the global
  optimal mutual information in the binary symmetric setting of Theorem 1.

## Source correspondence

- `Template.tex`, Section 3 (, Theorem 1) and
  Section 4 (, lines 495–513).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_02012

open scoped BigOperators ENNReal NNReal
open InformationTheory

section CompactnessAndAttainment

private def channelToMatrix {X X' : Type*} (W : DiscreteChannel X X') : X × X' → ℝ :=
  fun p ↦ (W p.1 p.2).toReal

private def channelMatrixSimplex (X X' : Type*) [Fintype X'] : Set (X × X' → ℝ) :=
  {M | (∀ x k, 0 ≤ M (x, k)) ∧ (∀ x, ∑ k : X', M (x, k) = 1)}

private lemma channelToMatrix_mem_simplex {X X' : Type*} [Fintype X']
    (W : DiscreteChannel X X') :
    channelToMatrix W ∈ channelMatrixSimplex X X' :=
  ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ PMF.sum_toReal_eq_one (μ := W x)⟩

private def matrixToChannel {X X' : Type*} [Fintype X'] {M : X × X' → ℝ}
    (hM : M ∈ channelMatrixSimplex X X') : DiscreteChannel X X' :=
  fun x ↦ PMF.ofFintype (fun k : X' ↦ ENNReal.ofReal (M (x, k)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hM.1 x k), hM.2 x, ENNReal.ofReal_one])

private lemma channelToMatrix_matrixToChannel {X X' : Type*} [Fintype X']
    {M : X × X' → ℝ} (hM : M ∈ channelMatrixSimplex X X') :
    channelToMatrix (matrixToChannel hM) = M := by
  ext ⟨x, k⟩
  simp only [channelToMatrix, matrixToChannel, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (hM.1 x k)

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have h2 : Continuous (fun a ↦ ∑ j ∈ s, f j a) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hsum]
    exact h1.add h2

private lemma isClosed_channelMatrixSimplex (X X' : Type*) [Fintype X'] :
    IsClosed (channelMatrixSimplex X X') := by
  have hnonneg : IsClosed {M : X × X' → ℝ | ∀ x k, 0 ≤ M (x, k)} := by
    have heq : {M : X × X' → ℝ | ∀ x k, 0 ≤ M (x, k)} =
        ⋂ x : X, ⋂ k : X', {M : X × X' → ℝ | 0 ≤ M (x, k)} := by
      ext M; simp
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun k ↦ ?_
    exact isClosed_le continuous_const (continuous_apply (x, k))
  have hsum : IsClosed {M : X × X' → ℝ | ∀ x, ∑ k : X', M (x, k) = 1} := by
    have heq : {M : X × X' → ℝ | ∀ x, ∑ k : X', M (x, k) = 1} =
        ⋂ x : X, {M : X × X' → ℝ | ∑ k : X', M (x, k) = 1} := by
      ext M; simp
    rw [heq]
    refine isClosed_iInter fun x ↦ ?_
    exact isClosed_eq
      (continuous_finset_sum_real Finset.univ fun k _ ↦ continuous_apply (x, k))
      continuous_const
  exact hnonneg.inter hsum

private lemma isBounded_channelMatrixSimplex (X X' : Type*) [Finite X] [Fintype X'] :
    Bornology.IsBounded (channelMatrixSimplex X X') := by
  have := Fintype.ofFinite X
  refine (Metric.isBounded_closedBall (x := (0 : X × X' → ℝ)) (r := 1)).subset fun M hM ↦ ?_
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro ⟨x, k⟩
  rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hM.1 x k)]
  calc M (x, k) ≤ ∑ k' : X', M (x, k') :=
        Finset.single_le_sum (fun k' _ ↦ hM.1 x k') (Finset.mem_univ k)
    _ = 1 := hM.2 x

private lemma isCompact_channelMatrixSimplex (X X' : Type*) [Finite X] [Fintype X'] :
    IsCompact (channelMatrixSimplex X X') := by
  have := Fintype.ofFinite X
  exact Metric.isCompact_of_isClosed_isBounded
    (isClosed_channelMatrixSimplex X X') (isBounded_channelMatrixSimplex X X')

private def decoderCostMatrixSet {Y X X' : Type*} [Fintype Y] [Fintype X] [Fintype X']
    (pY : PMF Y) (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (δ : X' → Y) (ε : ℝ) :
    Set (X × X' → ℝ) :=
  channelMatrixSimplex X X' ∩
    {M | (∑ k : X', ∑ y : Y, ∑ x : X,
          (pY y).toReal * (WYX y x).toReal * M (x, k) * c y (δ k) ≤ ε) ∧
         (∀ (k : X') (y' : Y),
          ∑ y : Y, ∑ x : X, (pY y).toReal * (WYX y x).toReal * M (x, k) * c y (δ k) ≤
          ∑ y : Y, ∑ x : X, (pY y).toReal * (WYX y x).toReal * M (x, k) * c y y')}

private lemma isCompact_decoderCostMatrixSet {Y X X' : Type*} [Fintype Y] [Fintype X] [Fintype X']
    (pY : PMF Y) (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (δ : X' → Y) (ε : ℝ) :
    IsCompact (decoderCostMatrixSet pY WYX c δ ε) := by
  have hterm : ∀ (y y' : Y) (x : X) (k : X'),
      Continuous (fun M : X × X' → ℝ ↦
        (pY y).toReal * (WYX y x).toReal * M (x, k) * c y y') := fun y y' x k ↦
    ((continuous_const.mul (continuous_apply (x, k))).mul continuous_const)
  have hcost : IsClosed {M : X × X' → ℝ |
      ∑ k : X', ∑ y : Y, ∑ x : X,
        (pY y).toReal * (WYX y x).toReal * M (x, k) * c y (δ k) ≤ ε} := by
    refine isClosed_le ?_ continuous_const
    exact continuous_finset_sum_real Finset.univ fun k _ ↦
      continuous_finset_sum_real Finset.univ fun y _ ↦
        continuous_finset_sum_real Finset.univ fun x _ ↦ hterm y (δ k) x k
  have hmin : IsClosed {M : X × X' → ℝ | ∀ (k : X') (y' : Y),
      ∑ y : Y, ∑ x : X, (pY y).toReal * (WYX y x).toReal * M (x, k) * c y (δ k) ≤
      ∑ y : Y, ∑ x : X, (pY y).toReal * (WYX y x).toReal * M (x, k) * c y y'} := by
    have heq : {M : X × X' → ℝ | ∀ (k : X') (y' : Y),
        ∑ y : Y, ∑ x : X, (pY y).toReal * (WYX y x).toReal * M (x, k) * c y (δ k) ≤
        ∑ y : Y, ∑ x : X, (pY y).toReal * (WYX y x).toReal * M (x, k) * c y y'} =
        ⋂ k : X', ⋂ y' : Y, {M : X × X' → ℝ |
          ∑ y : Y, ∑ x : X, (pY y).toReal * (WYX y x).toReal * M (x, k) * c y (δ k) ≤
          ∑ y : Y, ∑ x : X, (pY y).toReal * (WYX y x).toReal * M (x, k) * c y y'} := by
      ext M; simp
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun y' ↦ isClosed_le ?_ ?_
    · exact continuous_finset_sum_real Finset.univ fun y _ ↦
        continuous_finset_sum_real Finset.univ fun x _ ↦ hterm y (δ k) x k
    · exact continuous_finset_sum_real Finset.univ fun y _ ↦
        continuous_finset_sum_real Finset.univ fun x _ ↦ hterm y y' x k
  exact (isCompact_channelMatrixSimplex X X').inter_right (hcost.inter hmin)

private lemma mem_decoderCostFeasibleChannels_iff_matrix {Y X X' : Type*} [Fintype Y]
    [Fintype X] [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ)
    (δ : X' → Y) (ε : ℝ) (W : DiscreteChannel X X') :
    W ∈ decoderCostFeasibleChannels pY WYX c δ ε ↔
      (∑ k : X', ∑ y : Y, ∑ x : X,
        (pY y).toReal * (WYX y x).toReal * channelToMatrix W (x, k) * c y (δ k) ≤ ε) ∧
      (∀ (k : X') (y' : Y),
        ∑ y : Y, ∑ x : X, (pY y).toReal * (WYX y x).toReal * channelToMatrix W (x, k) * c y (δ k) ≤
        ∑ y : Y, ∑ x : X, (pY y).toReal * (WYX y x).toReal * channelToMatrix W (x,
          k) * c y y') := by
  rw [mem_decoderCostFeasibleChannels_iff, isMinCostDecoder_iff,
    classificationExpectedCost_eq_triple_sum]
  simp only [toReal_labelCompressedJointPMF_apply, Finset.sum_mul, channelToMatrix]
  tauto

private lemma image_channelToMatrix_decoderCostFeasibleChannels {Y X X' : Type*} [Fintype Y]
    [Fintype X] [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ)
    (δ : X' → Y) (ε : ℝ) :
    channelToMatrix '' decoderCostFeasibleChannels pY WYX c δ ε =
      decoderCostMatrixSet pY WYX c δ ε := by
  ext M
  constructor
  · rintro ⟨W, hW, rfl⟩
    rw [mem_decoderCostFeasibleChannels_iff_matrix] at hW
    exact ⟨channelToMatrix_mem_simplex W, hW⟩
  · rintro ⟨hM_simp, hM_feas⟩
    refine ⟨matrixToChannel hM_simp, ?_, channelToMatrix_matrixToChannel hM_simp⟩
    rw [mem_decoderCostFeasibleChannels_iff_matrix, channelToMatrix_matrixToChannel hM_simp]
    exact hM_feas

private def matrixMutualInfo {X X' : Type*} [Fintype X] [Fintype X'] (pX : PMF X)
    (M : X × X' → ℝ) : ℝ :=
  ((∑ k : X', Real.negMulLog (∑ x : X, (pX x).toReal * M (x, k))) -
    ∑ x : X, (pX x).toReal * ∑ k : X', Real.negMulLog (M (x, k))) / Real.log 2

private lemma continuous_matrixMutualInfo {X X' : Type*} [Fintype X] [Fintype X'] (pX : PMF X) :
    Continuous (matrixMutualInfo (X' := X') pX) := by
  unfold matrixMutualInfo
  refine Continuous.div_const (Continuous.sub ?_ ?_) (Real.log 2)
  · refine continuous_finset_sum_real Finset.univ fun k _ ↦ Real.continuous_negMulLog.comp ?_
    exact continuous_finset_sum_real Finset.univ fun x _ ↦
      continuous_const.mul (continuous_apply (x, k))
  · refine continuous_finset_sum_real Finset.univ fun x _ ↦ continuous_const.mul ?_
    exact continuous_finset_sum_real Finset.univ fun k _ ↦
      Real.continuous_negMulLog.comp (continuous_apply (x, k))

private lemma matrixMutualInfo_channelToMatrix {X X' : Type*} [Fintype X] [Fintype X']
    (pX : PMF X) (W : DiscreteChannel X X') :
    matrixMutualInfo pX (channelToMatrix W) = channelMutualInfo pX W := by
  rw [channelMutualInfo_def]
  simp only [matrixMutualInfo, channelToMatrix, pmfShannonEntropyReal_def,
    toReal_channelOutputPMF_apply]

/-- **Attainment on fixed-decoder asymmetric-cost subproblems (`Template.tex`, Section 4)**:
Whenever `decoderCostFeasibleChannels pY WYX c δ ε` is nonempty, there exists an optimal
compression channel `Wopt` in that feasible set attaining `decoderCostSubproblemInfo pY WYX c δ ε`.
-/
theorem exists_optimal_channel_decoderCostSubproblem {Y X X' : Type*} [Fintype Y] [Fintype X]
    [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (δ : X' → Y)
    (ε : ℝ) (hne : (decoderCostFeasibleChannels pY WYX c δ ε).Nonempty) :
    ∃ Wopt ∈ decoderCostFeasibleChannels pY WYX c δ ε,
      channelMutualInfo (dataPrior pY WYX) Wopt = decoderCostSubproblemInfo pY WYX c δ ε ∧
      ∀ W ∈ decoderCostFeasibleChannels pY WYX c δ ε,
        channelMutualInfo (dataPrior pY WYX) Wopt ≤ channelMutualInfo (dataPrior pY WYX) W := by
  have hcomp : IsCompact (channelToMatrix '' decoderCostFeasibleChannels pY WYX c δ ε) := by
    rw [image_channelToMatrix_decoderCostFeasibleChannels]
    exact isCompact_decoderCostMatrixSet pY WYX c δ ε
  obtain ⟨M₀, hM₀_mem, hM₀_min⟩ :=
    hcomp.exists_isMinOn (hne.image channelToMatrix)
      (continuous_matrixMutualInfo (dataPrior pY WYX)).continuousOn
  obtain ⟨Wopt, hWopt_mem, rfl⟩ := hM₀_mem
  have hle : ∀ W ∈ decoderCostFeasibleChannels pY WYX c δ ε,
      channelMutualInfo (dataPrior pY WYX) Wopt ≤ channelMutualInfo (dataPrior pY WYX) W := by
    intro W hW
    have h : matrixMutualInfo (dataPrior pY WYX) (channelToMatrix Wopt) ≤
        matrixMutualInfo (dataPrior pY WYX) (channelToMatrix W) :=
      hM₀_min ⟨W, hW, rfl⟩
    rwa [matrixMutualInfo_channelToMatrix, matrixMutualInfo_channelToMatrix] at h
  refine ⟨Wopt, hWopt_mem, le_antisymm ?_ ?_, hle⟩
  · rw [decoderCostSubproblemInfo_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨W, hW, rfl⟩
    exact hle W hW
  · rw [decoderCostSubproblemInfo_def]
    exact csInf_le ⟨0, by rintro _ ⟨W, _, rfl⟩; exact channelMutualInfo_nonneg _ W⟩
      ⟨Wopt, hWopt_mem, rfl⟩

/-- **Global attainment for asymmetric classification cost (`Template.tex`, Section 4, line 512)**:
Whenever `globalCostFeasibleChannels X' pY WYX c ε` is nonempty on a nonempty finite label
alphabet `Y`, there exists a globally optimal compression channel `Wopt` attaining
`optimalCostCompressionInfo X' pY WYX c ε`. -/
theorem exists_optimal_channel_globalCost (X' : Type*) {Y X : Type*} [Fintype Y] [Nonempty Y]
    [Fintype X] [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ)
    (ε : ℝ) (hne : (globalCostFeasibleChannels X' pY WYX c ε).Nonempty) :
    ∃ Wopt ∈ globalCostFeasibleChannels X' pY WYX c ε,
      channelMutualInfo (dataPrior pY WYX) Wopt = optimalCostCompressionInfo X' pY WYX c ε ∧
      ∀ W ∈ globalCostFeasibleChannels X' pY WYX c ε,
        channelMutualInfo (dataPrior pY WYX) Wopt ≤ channelMutualInfo (dataPrior pY WYX) W := by
  obtain ⟨δ, hδ_ne, heq⟩ := exists_decoder_achieving_optimalCostCompressionInfo X' pY WYX c ε hne
  obtain ⟨Wopt, hWopt_δ, hWopt_eq, _⟩ :=
    exists_optimal_channel_decoderCostSubproblem pY WYX c δ ε hδ_ne
  have hWopt_glob : Wopt ∈ globalCostFeasibleChannels X' pY WYX c ε := by
    rw [globalCostFeasibleChannels_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨δ, hWopt_δ⟩
  have hval : channelMutualInfo (dataPrior pY WYX) Wopt =
    optimalCostCompressionInfo X' pY WYX c ε :=
    hWopt_eq.trans heq.symm
  refine ⟨Wopt, hWopt_glob, hval, fun W hW ↦ ?_⟩
  rw [hval, optimalCostCompressionInfo_def]
  exact csInf_le ⟨0, by rintro _ ⟨W', _, rfl⟩; exact channelMutualInfo_nonneg _ W'⟩ ⟨W, hW, rfl⟩

/-- **Attainment on fixed-decoder error-probability subproblems (`Template.tex`, Section 4,
lines 501–510)**:
Whenever `decoderErrorFeasibleChannels pY WYX δ ε` is nonempty, there exists an optimal
compression channel `Wopt` in that feasible set attaining `decoderSubproblemInfo pY WYX δ ε`. -/
theorem exists_optimal_channel_decoderSubproblem {Y X X' : Type*} [Finite Y] [Fintype X]
    [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X) (δ : X' → Y) (ε : ℝ)
    (hne : (decoderErrorFeasibleChannels pY WYX δ ε).Nonempty) :
    ∃ Wopt ∈ decoderErrorFeasibleChannels pY WYX δ ε,
      channelMutualInfo (dataPrior pY WYX) Wopt = decoderSubproblemInfo pY WYX δ ε ∧
      ∀ W ∈ decoderErrorFeasibleChannels pY WYX δ ε,
        channelMutualInfo (dataPrior pY WYX) Wopt ≤ channelMutualInfo (dataPrior pY WYX) W := by
  classical
  obtain ⟨_⟩ := nonempty_fintype Y
  have hne' : (decoderCostFeasibleChannels pY WYX (hammingDistortion Y) δ ε).Nonempty := by
    rwa [decoderCostFeasibleChannels_hamming]
  obtain ⟨Wopt, hWopt, heq, hmin⟩ :=
    exists_optimal_channel_decoderCostSubproblem pY WYX (hammingDistortion Y) δ ε hne'
  rw [decoderCostFeasibleChannels_hamming] at hWopt
  refine ⟨Wopt, hWopt, ?_, fun W hW ↦ hmin W (by rwa [decoderCostFeasibleChannels_hamming])⟩
  rw [decoderSubproblemInfo_def]
  rw [decoderCostSubproblemInfo_def, decoderCostFeasibleChannels_hamming] at heq
  exact heq

/-- **Global attainment for MAP classification error probability (`Template.tex`, Section 4,
line 512)**:
Whenever `globalErrorFeasibleChannels X' pY WYX ε` is nonempty on a nonempty finite label
alphabet `Y`, there exists a globally optimal compression channel `Wopt` attaining
`optimalCompressionInfo X' pY WYX ε`. -/
theorem exists_optimal_channel_globalError (X' : Type*) {Y X : Type*} [Finite Y] [Nonempty Y]
    [Fintype X] [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X) (ε : ℝ)
    (hne : (globalErrorFeasibleChannels X' pY WYX ε).Nonempty) :
    ∃ Wopt ∈ globalErrorFeasibleChannels X' pY WYX ε,
      channelMutualInfo (dataPrior pY WYX) Wopt = optimalCompressionInfo X' pY WYX ε ∧
      ∀ W ∈ globalErrorFeasibleChannels X' pY WYX ε,
        channelMutualInfo (dataPrior pY WYX) Wopt ≤ channelMutualInfo (dataPrior pY WYX) W := by
  classical
  obtain ⟨_⟩ := nonempty_fintype Y
  have hne' : (globalCostFeasibleChannels X' pY WYX (hammingDistortion Y) ε).Nonempty := by
    rwa [globalCostFeasibleChannels_hamming]
  obtain ⟨Wopt, hWopt, heq, hmin⟩ :=
    exists_optimal_channel_globalCost X' pY WYX (hammingDistortion Y) ε hne'
  rw [globalCostFeasibleChannels_hamming] at hWopt
  refine ⟨Wopt, hWopt, ?_, fun W hW ↦ hmin W (by rwa [globalCostFeasibleChannels_hamming])⟩
  rw [optimalCompressionInfo_def]
  rw [optimalCostCompressionInfo_def, globalCostFeasibleChannels_hamming] at heq
  exact heq

end CompactnessAndAttainment

/-! ### Non-convexity of the global optimization problem -/

section GlobalNonConvexity

/-- **Non-convexity of the global error-constrained feasible set (`Template.tex`, Section 4,
line 495)**:
For equiprobable binary labels, noiseless observations $W_{Y \to X} = \mathrm{BSC}(0)$, and
zero error budget $\epsilon = 0$, both $\mathrm{BSC}(0)$ and $\mathrm{BSC}(1)$ lie in
`globalErrorFeasibleChannels Bool pY WYX 0` (achieving $P_e^{\mathrm{MAP}} = 0$), whereas their
equal-weight convex mixture $\mathrm{BSC}(1/2)$ has $P_e^{\mathrm{MAP}} = 1/2 > 0$ and is
therefore infeasible. -/
theorem globalErrorFeasibleChannels_not_convex :
    let pY := PMF.uniformFintype Bool
    let WYX := binarySymmetricChannel 0 (by norm_num) (by norm_num)
    let W₀ := binarySymmetricChannel 0 (by norm_num) (by norm_num)
    let W₁ := binarySymmetricChannel 1 (by norm_num) (by norm_num)
    W₀ ∈ globalErrorFeasibleChannels Bool pY WYX 0 ∧
    W₁ ∈ globalErrorFeasibleChannels Bool pY WYX 0 ∧
    channelMix (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1) W₀ W₁ ∉
      globalErrorFeasibleChannels Bool pY WYX 0 := by
  intro pY WYX W₀ W₁
  have hW₀ : minClassificationErrorProb pY WYX W₀ = 0 := by
    rw [minClassificationErrorProb_binary_bsc_of_le_half (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num
  have hW₁ : minClassificationErrorProb pY WYX W₁ = 0 := by
    have h1 : W₁ = binarySymmetricChannel (1 - 0) (by norm_num) (by norm_num) := by
      ext x y
      simp only [W₁, binarySymmetricChannel_apply]
      norm_num
    rw [h1, minClassificationErrorProb_binary_bsc_one_sub (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    exact hW₀
  have hmix_eq : channelMix (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1) W₀ W₁ =
      binarySymmetricChannel (1 / 2) (by norm_num) (by norm_num) := by
    ext x y
    apply (ENNReal.toReal_eq_toReal_iff' ((channelMix _ _ _ x).apply_ne_top y)
      ((binarySymmetricChannel _ _ _ x).apply_ne_top y)).mp
    rw [channelMix_apply, PMF.mix_apply, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ((W₀ x).apply_ne_top y))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ((W₁ x).apply_ne_top y)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      show ((1 / 2 : ℝ≥0) : ℝ≥0∞).toReal = 1 / 2 by norm_num]
    dsimp only [W₀, W₁]
    rw [toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply,
      toReal_binarySymmetricChannel_apply]
    cases x <;> cases y <;> norm_num
  have hmix_err : minClassificationErrorProb pY WYX
      (channelMix (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1) W₀ W₁) = 1 / 2 := by
    rw [hmix_eq, minClassificationErrorProb_binary_bsc_of_le_half (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_globalErrorFeasibleChannels_iff]; linarith
  · rw [mem_globalErrorFeasibleChannels_iff]; linarith
  · rw [mem_globalErrorFeasibleChannels_iff]; linarith

/-- **Non-convexity of the global asymmetric-cost feasible set (`Template.tex`, Section 4)**:
Under Hamming cost `hammingDistortion Bool`, `globalCostFeasibleChannels` is non-convex. -/
theorem globalCostFeasibleChannels_not_convex :
    let pY := PMF.uniformFintype Bool
    let WYX := binarySymmetricChannel 0 (by norm_num) (by norm_num)
    let W₀ := binarySymmetricChannel 0 (by norm_num) (by norm_num)
    let W₁ := binarySymmetricChannel 1 (by norm_num) (by norm_num)
    W₀ ∈ globalCostFeasibleChannels Bool pY WYX (hammingDistortion Bool) 0 ∧
    W₁ ∈ globalCostFeasibleChannels Bool pY WYX (hammingDistortion Bool) 0 ∧
    channelMix (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1) W₀ W₁ ∉
      globalCostFeasibleChannels Bool pY WYX (hammingDistortion Bool) 0 := by
  simp only [globalCostFeasibleChannels_hamming]
  exact globalErrorFeasibleChannels_not_convex

end GlobalNonConvexity

/-! ### Exact evaluation of `optimalCompressionInfo` in the binary symmetric case -/

section BinaryOptimalInfoBridge

/-- **Bridge between Section 3 Theorem 1 and Section 4 `optimalCompressionInfo`**:
For equiprobable binary labels $Y \in \{0, 1\}$, binary data $X \in \{0, 1\}$ generated through
$\mathrm{BSC}(p_1)$ with $0 \le p_1 < \frac{1}{2}$, and any target classification error probability
$\epsilon \in [p_1, \frac{1}{2}]$, the global optimal mutual information in Section 4 equals
$1 - H_2\!\left(\frac{\epsilon - p_1}{1 - 2 p_1}\right)$. -/
theorem optimalCompressionInfo_binary_eq {p₁ ε : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁_lt : p₁ < 1 / 2) (hε_lo : p₁ ≤ ε) (hε_hi : ε ≤ 1 / 2) :
    optimalCompressionInfo Bool (PMF.uniformFintype Bool)
      (binarySymmetricChannel p₁ hp₁0 (by linarith)) ε =
      1 - Real.qaryEntropyBase 2 ((ε - p₁) / (1 - 2 * p₁)) := by
  obtain ⟨herr_opt, hmi_opt, hmin_opt⟩ :=
    binary_optimal_tradeoff_curve hp₁0 hp₁_lt hε_lo hε_hi
  let p₂ := (ε - p₁) / (1 - 2 * p₁)
  have hp₂0 : 0 ≤ p₂ := div_nonneg (by linarith) (by linarith)
  have hp₂_half : p₂ ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  let pY := PMF.uniformFintype Bool
  let WYX := binarySymmetricChannel p₁ hp₁0 (by linarith)
  let Wopt := binarySymmetricChannel p₂ hp₂0 (hp₂_half.trans (by norm_num))
  have hWopt_mem : Wopt ∈ globalErrorFeasibleChannels Bool pY WYX ε := by
    rw [mem_globalErrorFeasibleChannels_iff]
    exact le_of_eq herr_opt
  rw [← hmi_opt, optimalCompressionInfo_def]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, by rintro _ ⟨W, _, rfl⟩; exact channelMutualInfo_nonneg _ W⟩
      ⟨Wopt, hWopt_mem, rfl⟩
  · refine le_csInf ⟨channelMutualInfo (dataPrior pY WYX) Wopt, ⟨Wopt, hWopt_mem, rfl⟩⟩ ?_
    rintro _ ⟨W, hW, rfl⟩
    exact hmin_opt W hW

end BinaryOptimalInfoBridge

end Papers.arxiv_2211_02012

end
