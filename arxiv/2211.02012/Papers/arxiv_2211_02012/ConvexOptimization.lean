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

public import Papers.arxiv_2211_02012.Model

/-!
# Convex Optimization Decomposition for Multi-Label Optimal Compression

Formalizes Section 4 (, lines 489–513) and the concrete multi-label
asymmetric-cost problem setups of Section 5 (, lines 536–628) of
Gao, Tang, and Xu (`arXiv:2211.02012v1`).

Minimizing $I(X; \tilde{X})$ over compression channels $W_{X \to \tilde{X}}$ subject to a MAP
classification error probability constraint $P_e^{\mathrm{MAP}}(W) \le \epsilon$ (or minimum-cost
decoding constraint under asymmetric cost matrix $c$) is non-convex overall, but decomposes
exactly into $|\mathcal{Y}|^{|\tilde{\mathcal{X}}|} = m^l$ convex optimization subproblems indexed
by all decision rules $\delta : \tilde{\mathcal{X}} \to \mathcal{Y}$. Each subproblem minimizes the
convex objective $W \mapsto I(P_X, W)$ over a convex feasible set, and the minimum value across
these $m^l$ convex programs equals the global optimum.

## Main declarations

- `Papers.arxiv_2211_02012.globalErrorFeasibleChannels`: global feasible compression channels
  satisfying $P_e^{\mathrm{MAP}}(W) \le \epsilon$.
- `Papers.arxiv_2211_02012.decoderErrorFeasibleChannels`: fixed-decoder convex feasible set
  $\mathcal{F}_\delta(\epsilon)$ satisfying $P_e(W, \delta) \le \epsilon$ and the linear MAP
  optimality inequalities for $\delta$.
- `Papers.arxiv_2211_02012.optimalCompressionInfo`,
  `Papers.arxiv_2211_02012.decoderSubproblemInfo`: global and fixed-decoder optimal mutual
  information values.
- `Papers.arxiv_2211_02012.channelMix_mem_decoderErrorFeasibleChannels`,
  `Papers.arxiv_2211_02012.channelMutualInfo_convex_on_decoderSubproblem`,
  `Papers.arxiv_2211_02012.channelMutualInfo_convex_on_decoderCostSubproblem`: convexity of
  each fixed-$\delta$ feasible set and mutual information objective under `channelMix`.
- `Papers.arxiv_2211_02012.card_decoders_eq_pow`: cardinality $|Y|^{|\tilde{X}|}$ of the
  finite family of deterministic decision rules $\delta : \tilde{X} \to Y$.
- `Papers.arxiv_2211_02012.globalErrorFeasibleChannels_eq_iUnion`: exact union decomposition of
  the global feasible set into the $m^l$ fixed-$\delta$ convex feasible sets.
- `Papers.arxiv_2211_02012.exists_decoder_achieving_optimalCompressionInfo`,
  `Papers.arxiv_2211_02012.exists_decoder_achieving_optimalCompressionInfo_min`: global optimality
  and subproblem minimality over the $m^l$ convex subproblems.
- `Papers.arxiv_2211_02012.globalCostFeasibleChannels`,
  `Papers.arxiv_2211_02012.decoderCostFeasibleChannels`,
  `Papers.arxiv_2211_02012.exists_decoder_achieving_optimalCostCompressionInfo`,
  `Papers.arxiv_2211_02012.exists_decoder_achieving_optimalCostCompressionInfo_min`: asymmetric
  classification cost generalizations reducing to the error-probability results under Hamming cost.
- `Papers.arxiv_2211_02012.multilabel_fin3_fin4_fin3_asymmetric_nonempty`,
  `Papers.arxiv_2211_02012.multilabel_fin3_fin2_asymmetric_nonempty`: concrete non-vacuity
  witnesses for the multi-label asymmetric-cost optimization problems in Section 5.

## Source correspondence

- `Template.tex`, Section 4 (, lines 489–513)
  and Section 5 (, lines 536–628).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_02012

open scoped BigOperators ENNReal NNReal
open InformationTheory

section AsymmetricCostOptimization

variable {Y X : Type*}

/-- Global feasible set of compression channels `W : DiscreteChannel X X'` whose minimum expected
classification cost under cost matrix `c : Y → Y → ℝ` is at most `ε`. -/
def globalCostFeasibleChannels (X' : Type*) [Fintype Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (ε : ℝ) : Set (DiscreteChannel X X') :=
  {W : DiscreteChannel X X' | minClassificationExpectedCost pY WYX W c ≤ ε}

/-- Definitional unfolding of `globalCostFeasibleChannels`. -/
lemma globalCostFeasibleChannels_def (X' : Type*) [Fintype Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (ε : ℝ) :
    globalCostFeasibleChannels X' pY WYX c ε =
      {W : DiscreteChannel X X' | minClassificationExpectedCost pY WYX W c ≤ ε} := rfl

/-- Membership characterization for `globalCostFeasibleChannels`. -/
@[simp, grind =]
theorem mem_globalCostFeasibleChannels_iff {X' : Type*} [Fintype Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (ε : ℝ) (W : DiscreteChannel X X') :
    W ∈ globalCostFeasibleChannels X' pY WYX c ε ↔
      minClassificationExpectedCost pY WYX W c ≤ ε := Iff.rfl

/-- Fixed-decoder convex feasible set $\mathcal{F}_{\delta, c}(\epsilon)$ of compression channels
`W : DiscreteChannel X X'` for which `δ : X' → Y` is a minimum-cost decoder and achieves expected
classification cost at most `ε`. -/
def decoderCostFeasibleChannels {X' : Type*} [Fintype Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (δ : X' → Y) (ε : ℝ) :
    Set (DiscreteChannel X X') :=
  {W : DiscreteChannel X X' |
    IsMinCostDecoder pY WYX W c δ ∧ classificationExpectedCost pY WYX W c δ ≤ ε}

/-- Definitional unfolding of `decoderCostFeasibleChannels`. -/
lemma decoderCostFeasibleChannels_def {X' : Type*} [Fintype Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (δ : X' → Y) (ε : ℝ) :
    decoderCostFeasibleChannels pY WYX c δ ε =
      {W : DiscreteChannel X X' |
        IsMinCostDecoder pY WYX W c δ ∧ classificationExpectedCost pY WYX W c δ ≤ ε} := rfl

/-- Membership characterization for `decoderCostFeasibleChannels`. -/
@[simp, grind =]
theorem mem_decoderCostFeasibleChannels_iff {X' : Type*} [Fintype Y] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (δ : X' → Y) (ε : ℝ)
    (W : DiscreteChannel X X') :
    W ∈ decoderCostFeasibleChannels pY WYX c δ ε ↔
      IsMinCostDecoder pY WYX W c δ ∧ classificationExpectedCost pY WYX W c δ ≤ ε := Iff.rfl

/-- Convexity of each fixed-decoder feasible set `decoderCostFeasibleChannels pY WYX c δ ε`
under `channelMix`. -/
theorem channelMix_mem_decoderCostFeasibleChannels {X' : Type*} [Fintype Y] [Fintype X']
    {a b : ℝ≥0} (hab : a + b = 1) (pY : PMF Y) (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ)
    (δ : X' → Y) (ε : ℝ) {W₁ W₂ : DiscreteChannel X X'}
    (hW₁ : W₁ ∈ decoderCostFeasibleChannels pY WYX c δ ε)
    (hW₂ : W₂ ∈ decoderCostFeasibleChannels pY WYX c δ ε) :
    channelMix hab W₁ W₂ ∈ decoderCostFeasibleChannels pY WYX c δ ε := by
  rw [mem_decoderCostFeasibleChannels_iff] at hW₁ hW₂ ⊢
  refine ⟨isMinCostDecoder_channelMix hab pY WYX c hW₁.1 hW₂.1, ?_⟩
  rw [classificationExpectedCost_channelMix]
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  calc (a : ℝ) * classificationExpectedCost pY WYX W₁ c δ +
        (b : ℝ) * classificationExpectedCost pY WYX W₂ c δ
      ≤ (a : ℝ) * ε + (b : ℝ) * ε :=
        add_le_add (mul_le_mul_of_nonneg_left hW₁.2 a.coe_nonneg)
          (mul_le_mul_of_nonneg_left hW₂.2 b.coe_nonneg)
    _ = ((a : ℝ) + (b : ℝ)) * ε := by ring
    _ = ε := by rw [hab_r, one_mul]

/-- **Convexity of the objective on each fixed-$\delta$ asymmetric-cost subproblem**:
For any channels `W₁, W₂` feasible for `(δ, c, ε)`, their convex mixture `channelMix hab W₁ W₂`
is also feasible and satisfies
$I(P_X, a W_1 + b W_2) \le a\, I(P_X, W_1) + b\, I(P_X, W_2)$. -/
theorem channelMutualInfo_convex_on_decoderCostSubproblem {X' : Type*} [Fintype Y] [Fintype X]
    [Fintype X'] {a b : ℝ≥0} (hab : a + b = 1) (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (c : Y → Y → ℝ) (δ : X' → Y) (ε : ℝ) {W₁ W₂ : DiscreteChannel X X'}
    (hW₁ : W₁ ∈ decoderCostFeasibleChannels pY WYX c δ ε)
    (hW₂ : W₂ ∈ decoderCostFeasibleChannels pY WYX c δ ε) :
    channelMix hab W₁ W₂ ∈ decoderCostFeasibleChannels pY WYX c δ ε ∧
      channelMutualInfo (dataPrior pY WYX) (channelMix hab W₁ W₂) ≤
        (a : ℝ) * channelMutualInfo (dataPrior pY WYX) W₁ +
          (b : ℝ) * channelMutualInfo (dataPrior pY WYX) W₂ :=
  ⟨channelMix_mem_decoderCostFeasibleChannels hab pY WYX c δ ε hW₁ hW₂,
    channelMutualInfo_channelMix_le hab (dataPrior pY WYX) W₁ W₂⟩

/-- Exact union decomposition of `globalCostFeasibleChannels` over all deterministic decision
rules `δ : X' → Y`. -/
theorem globalCostFeasibleChannels_eq_iUnion (X' : Type*) [Fintype Y] [Nonempty Y] [Fintype X']
    (pY : PMF Y) (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (ε : ℝ) :
    globalCostFeasibleChannels X' pY WYX c ε =
      ⋃ δ : X' → Y, decoderCostFeasibleChannels pY WYX c δ ε := by
  ext W
  simp only [mem_globalCostFeasibleChannels_iff, Set.mem_iUnion,
    mem_decoderCostFeasibleChannels_iff]
  exact minClassificationExpectedCost_le_iff pY WYX W c ε

/-- Globally optimal mutual information $\inf_{W \in \mathcal{F}_{\mathrm{global}, c}(\epsilon)}
I(P_X, W)$ under asymmetric classification cost budget `ε`. -/
def optimalCostCompressionInfo (X' : Type*) [Fintype Y] [Fintype X] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (ε : ℝ) : ℝ :=
  sInf ((fun W : DiscreteChannel X X' ↦ channelMutualInfo (dataPrior pY WYX) W) ''
    globalCostFeasibleChannels X' pY WYX c ε)

/-- Definitional unfolding of `optimalCostCompressionInfo`. -/
lemma optimalCostCompressionInfo_def (X' : Type*) [Fintype Y] [Fintype X] [Fintype X']
    (pY : PMF Y) (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (ε : ℝ) :
    optimalCostCompressionInfo X' pY WYX c ε =
      sInf ((fun W : DiscreteChannel X X' ↦ channelMutualInfo (dataPrior pY WYX) W) ''
        globalCostFeasibleChannels X' pY WYX c ε) := rfl

/-- Optimal mutual information of the convex subproblem for fixed decision rule `δ : X' → Y` under
asymmetric cost budget `ε`. -/
def decoderCostSubproblemInfo {X' : Type*} [Fintype Y] [Fintype X] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (δ : X' → Y) (ε : ℝ) : ℝ :=
  sInf ((fun W : DiscreteChannel X X' ↦ channelMutualInfo (dataPrior pY WYX) W) ''
    decoderCostFeasibleChannels pY WYX c δ ε)

/-- Definitional unfolding of `decoderCostSubproblemInfo`. -/
lemma decoderCostSubproblemInfo_def {X' : Type*} [Fintype Y] [Fintype X] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) (δ : X' → Y) (ε : ℝ) :
    decoderCostSubproblemInfo pY WYX c δ ε =
      sInf ((fun W : DiscreteChannel X X' ↦ channelMutualInfo (dataPrior pY WYX) W) ''
        decoderCostFeasibleChannels pY WYX c δ ε) := rfl

private theorem bddBelow_image_channelMutualInfo {X' : Type*} [Fintype X] [Fintype X']
    (pX : PMF X) (S : Set (DiscreteChannel X X')) :
    BddBelow ((fun W : DiscreteChannel X X' ↦ channelMutualInfo pX W) '' S) :=
  ⟨0, by rintro _ ⟨W, _, rfl⟩; exact channelMutualInfo_nonneg pX W⟩

/-- Every nonempty fixed-decoder subproblem bounds `optimalCostCompressionInfo` from above. -/
theorem optimalCostCompressionInfo_le_decoderCostSubproblemInfo {X' : Type*} [Fintype Y]
    [Nonempty Y] [Fintype X] [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (c : Y → Y → ℝ) (δ : X' → Y) (ε : ℝ)
    (hne : (decoderCostFeasibleChannels pY WYX c δ ε).Nonempty) :
    optimalCostCompressionInfo X' pY WYX c ε ≤ decoderCostSubproblemInfo pY WYX c δ ε := by
  rw [optimalCostCompressionInfo_def, decoderCostSubproblemInfo_def]
  refine csInf_le_csInf (bddBelow_image_channelMutualInfo _ _) (hne.image _)
    (Set.image_mono ?_)
  rw [globalCostFeasibleChannels_eq_iUnion]
  exact Set.subset_iUnion (fun δ' : X' → Y ↦ decoderCostFeasibleChannels pY WYX c δ' ε) δ

/-- **Global optimality of the finite convex decomposition (asymmetric cost)**:
Whenever `globalCostFeasibleChannels X' pY WYX c ε` is nonempty, there exists a decision rule
`δ* : X' → Y` among the $|\mathcal{Y}|^{|\tilde{\mathcal{X}}|}$ convex subproblems whose
feasible set is nonempty and whose subproblem infimum equals the exact global infimum. -/
theorem exists_decoder_achieving_optimalCostCompressionInfo (X' : Type*) [Fintype Y] [Nonempty Y]
    [Fintype X] [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ)
    (ε : ℝ) (hne : (globalCostFeasibleChannels X' pY WYX c ε).Nonempty) :
    ∃ δ : X' → Y, (decoderCostFeasibleChannels pY WYX c δ ε).Nonempty ∧
      optimalCostCompressionInfo X' pY WYX c ε = decoderCostSubproblemInfo pY WYX c δ ε := by
  classical
  let S : Finset (X' → Y) :=
    Finset.univ.filter fun δ : X' → Y ↦ (decoderCostFeasibleChannels pY WYX c δ ε).Nonempty
  have hS_ne : S.Nonempty := by
    obtain ⟨W, hW⟩ := hne
    rw [globalCostFeasibleChannels_eq_iUnion, Set.mem_iUnion] at hW
    obtain ⟨δ, hδ⟩ := hW
    exact ⟨δ, Finset.mem_filter.mpr ⟨Finset.mem_univ δ, ⟨W, hδ⟩⟩⟩
  obtain ⟨δ₀, hδ₀_mem, hδ₀_min⟩ :=
    Finset.exists_min_image S (fun δ ↦ decoderCostSubproblemInfo pY WYX c δ ε) hS_ne
  have hδ₀_ne : (decoderCostFeasibleChannels pY WYX c δ₀ ε).Nonempty :=
    (Finset.mem_filter.mp hδ₀_mem).2
  refine ⟨δ₀, hδ₀_ne, le_antisymm
    (optimalCostCompressionInfo_le_decoderCostSubproblemInfo pY WYX c δ₀ ε hδ₀_ne) ?_⟩
  rw [optimalCostCompressionInfo_def, decoderCostSubproblemInfo_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨W, hW, rfl⟩
  rw [globalCostFeasibleChannels_eq_iUnion, Set.mem_iUnion] at hW
  obtain ⟨δ, hWδ⟩ := hW
  have hδ_ne : (decoderCostFeasibleChannels pY WYX c δ ε).Nonempty := ⟨W, hWδ⟩
  have hle1 : decoderCostSubproblemInfo pY WYX c δ₀ ε ≤
      decoderCostSubproblemInfo pY WYX c δ ε :=
    hδ₀_min δ (Finset.mem_filter.mpr ⟨Finset.mem_univ δ, hδ_ne⟩)
  have hle2 : decoderCostSubproblemInfo pY WYX c δ ε ≤
      channelMutualInfo (dataPrior pY WYX) W :=
    csInf_le (bddBelow_image_channelMutualInfo _ _) ⟨W, hWδ, rfl⟩
  exact hle1.trans hle2

/-- **Global optimality and subproblem minimality (asymmetric cost)**:
Whenever `globalCostFeasibleChannels X' pY WYX c ε` is nonempty, there exists a decision rule
`δ : X' → Y` among the $|\mathcal{Y}|^{|\tilde{\mathcal{X}}|}$ convex subproblems whose
feasible set is nonempty, whose subproblem infimum equals the global infimum, and whose
subproblem infimum is minimal among all nonempty fixed-decoder subproblems. -/
theorem exists_decoder_achieving_optimalCostCompressionInfo_min (X' : Type*) [Fintype Y]
    [Nonempty Y] [Fintype X] [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X)
    (c : Y → Y → ℝ) (ε : ℝ) (hne : (globalCostFeasibleChannels X' pY WYX c ε).Nonempty) :
    ∃ δ : X' → Y, (decoderCostFeasibleChannels pY WYX c δ ε).Nonempty ∧
      optimalCostCompressionInfo X' pY WYX c ε = decoderCostSubproblemInfo pY WYX c δ ε ∧
      ∀ δ' : X' → Y, (decoderCostFeasibleChannels pY WYX c δ' ε).Nonempty →
        decoderCostSubproblemInfo pY WYX c δ ε ≤ decoderCostSubproblemInfo pY WYX c δ' ε := by
  obtain ⟨δ, hδ_ne, heq⟩ :=
    exists_decoder_achieving_optimalCostCompressionInfo X' pY WYX c ε hne
  refine ⟨δ, hδ_ne, heq, fun δ' hδ'_ne ↦ ?_⟩
  rw [← heq]
  exact optimalCostCompressionInfo_le_decoderCostSubproblemInfo pY WYX c δ' ε hδ'_ne

/-- Antitonicity of `optimalCostCompressionInfo` in the cost threshold `ε`. -/
theorem optimalCostCompressionInfo_anti (X' : Type*) [Fintype Y] [Fintype X] [Fintype X']
    (pY : PMF Y) (WYX : DiscreteChannel Y X) (c : Y → Y → ℝ) {ε₁ ε₂ : ℝ}
    (hne : (globalCostFeasibleChannels X' pY WYX c ε₁).Nonempty) (hε : ε₁ ≤ ε₂) :
    optimalCostCompressionInfo X' pY WYX c ε₂ ≤ optimalCostCompressionInfo X' pY WYX c ε₁ := by
  rw [optimalCostCompressionInfo_def, optimalCostCompressionInfo_def]
  refine csInf_le_csInf (bddBelow_image_channelMutualInfo _ _) (hne.image _)
    (Set.image_mono ?_)
  intro W hW
  exact le_trans hW hε

end AsymmetricCostOptimization

/-! ### Error-probability convex optimization decomposition (Section 4) -/

section ErrorProbabilityOptimization

variable {Y X : Type*}

/-- Global feasible set of compression channels `W : DiscreteChannel X X'` whose MAP
classification error probability is at most `ε`. -/
def globalErrorFeasibleChannels (X' : Type*) [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (ε : ℝ) : Set (DiscreteChannel X X') :=
  {W : DiscreteChannel X X' | minClassificationErrorProb pY WYX W ≤ ε}

/-- Definitional unfolding of `globalErrorFeasibleChannels`. -/
lemma globalErrorFeasibleChannels_def (X' : Type*) [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (ε : ℝ) :
    globalErrorFeasibleChannels X' pY WYX ε =
      {W : DiscreteChannel X X' | minClassificationErrorProb pY WYX W ≤ ε} := rfl

/-- Membership characterization for `globalErrorFeasibleChannels`. -/
@[simp, grind =]
theorem mem_globalErrorFeasibleChannels_iff {X' : Type*} [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (ε : ℝ) (W : DiscreteChannel X X') :
    W ∈ globalErrorFeasibleChannels X' pY WYX ε ↔
      minClassificationErrorProb pY WYX W ≤ ε := Iff.rfl

/-- Fixed-decoder convex feasible set $\mathcal{F}_\delta(\epsilon)$ of compression channels
`W : DiscreteChannel X X'` for which `δ : X' → Y` is a MAP decoder and achieves error probability
at most `ε` (`Template.tex`, lines 504–509). -/
def decoderErrorFeasibleChannels {X' : Type*} [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (δ : X' → Y) (ε : ℝ) : Set (DiscreteChannel X X') :=
  {W : DiscreteChannel X X' |
    IsMAPDecoder pY WYX W δ ∧ classificationErrorProb pY WYX W δ ≤ ε}

/-- Definitional unfolding of `decoderErrorFeasibleChannels`. -/
lemma decoderErrorFeasibleChannels_def {X' : Type*} [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (δ : X' → Y) (ε : ℝ) :
    decoderErrorFeasibleChannels pY WYX δ ε =
      {W : DiscreteChannel X X' |
        IsMAPDecoder pY WYX W δ ∧ classificationErrorProb pY WYX W δ ≤ ε} := rfl

/-- Membership characterization for `decoderErrorFeasibleChannels`. -/
@[simp, grind =]
theorem mem_decoderErrorFeasibleChannels_iff {X' : Type*} [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (δ : X' → Y) (ε : ℝ) (W : DiscreteChannel X X') :
    W ∈ decoderErrorFeasibleChannels pY WYX δ ε ↔
      IsMAPDecoder pY WYX W δ ∧ classificationErrorProb pY WYX W δ ≤ ε := Iff.rfl

/-- Explicit triple-sum linear-inequality characterization of `decoderErrorFeasibleChannels`
matching Equations (504) and (507)–(508) in Section 4 of `Template.tex`. -/
theorem mem_decoderErrorFeasibleChannels_iff_expanded {X' : Type*} [Fintype Y] [Fintype X]
    [DecidableEq Y] [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X) (δ : X' → Y) (ε : ℝ)
    (W : DiscreteChannel X X') :
    W ∈ decoderErrorFeasibleChannels pY WYX δ ε ↔
      (∑ k : X', ∑ y ∈ Finset.univ.filter (fun y : Y ↦ y ≠ δ k), ∑ x : X,
        (pY y).toReal * (WYX y x).toReal * (W x k).toReal ≤ ε) ∧
      (∀ (k : X') (y : Y), y ≠ δ k →
        ∑ x : X, (pY y).toReal * (WYX y x).toReal * (W x k).toReal ≤
          ∑ x : X, (pY (δ k)).toReal * (WYX (δ k) x).toReal * (W x k).toReal) := by
  rw [mem_decoderErrorFeasibleChannels_iff, classificationErrorProb_eq_triple_sum,
    isMAPDecoder_iff]
  simp only [toReal_labelCompressedJointPMF_apply]
  constructor
  · rintro ⟨hmap, herr⟩
    exact ⟨herr, fun k y _ ↦ hmap k y⟩
  · rintro ⟨herr, hmap⟩
    refine ⟨fun k y ↦ ?_, herr⟩
    by_cases hy : y = δ k
    · subst hy; exact le_rfl
    · exact hmap k y hy

/-- Under Hamming cost `hammingDistortion Y`, `globalCostFeasibleChannels` equals
`globalErrorFeasibleChannels`. -/
theorem globalCostFeasibleChannels_hamming (X' : Type*) [Fintype Y] [DecidableEq Y] [Fintype X']
    (pY : PMF Y) (WYX : DiscreteChannel Y X) (ε : ℝ) :
    globalCostFeasibleChannels X' pY WYX (hammingDistortion Y) ε =
      globalErrorFeasibleChannels X' pY WYX ε := by
  ext W
  rw [mem_globalCostFeasibleChannels_iff, mem_globalErrorFeasibleChannels_iff,
    minClassificationExpectedCost_hamming]

/-- Under Hamming cost `hammingDistortion Y`, `decoderCostFeasibleChannels` equals
`decoderErrorFeasibleChannels`. -/
theorem decoderCostFeasibleChannels_hamming {X' : Type*} [Fintype Y] [DecidableEq Y] [Fintype X']
    (pY : PMF Y) (WYX : DiscreteChannel Y X) (δ : X' → Y) (ε : ℝ) :
    decoderCostFeasibleChannels pY WYX (hammingDistortion Y) δ ε =
      decoderErrorFeasibleChannels pY WYX δ ε := by
  ext W
  rw [mem_decoderCostFeasibleChannels_iff, mem_decoderErrorFeasibleChannels_iff,
    isMinCostDecoder_hamming_iff, classificationExpectedCost_hamming]

/-- Globally optimal mutual information $\inf_{W \in \mathcal{F}_{\mathrm{global}}(\epsilon)}
I(P_X, W)$ subject to MAP classification error probability at most `ε`. -/
def optimalCompressionInfo (X' : Type*) [Fintype X] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (ε : ℝ) : ℝ :=
  sInf ((fun W : DiscreteChannel X X' ↦ channelMutualInfo (dataPrior pY WYX) W) ''
    globalErrorFeasibleChannels X' pY WYX ε)

/-- Definitional unfolding of `optimalCompressionInfo`. -/
lemma optimalCompressionInfo_def (X' : Type*) [Fintype X] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (ε : ℝ) :
    optimalCompressionInfo X' pY WYX ε =
      sInf ((fun W : DiscreteChannel X X' ↦ channelMutualInfo (dataPrior pY WYX) W) ''
        globalErrorFeasibleChannels X' pY WYX ε) := rfl

/-- Optimal mutual information of the convex subproblem for fixed MAP decoding rule
`δ : X' → Y` under error probability budget `ε`. -/
def decoderSubproblemInfo {X' : Type*} [Fintype X] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (δ : X' → Y) (ε : ℝ) : ℝ :=
  sInf ((fun W : DiscreteChannel X X' ↦ channelMutualInfo (dataPrior pY WYX) W) ''
    decoderErrorFeasibleChannels pY WYX δ ε)

/-- Definitional unfolding of `decoderSubproblemInfo`. -/
lemma decoderSubproblemInfo_def {X' : Type*} [Fintype X] [Fintype X'] (pY : PMF Y)
    (WYX : DiscreteChannel Y X) (δ : X' → Y) (ε : ℝ) :
    decoderSubproblemInfo pY WYX δ ε =
      sInf ((fun W : DiscreteChannel X X' ↦ channelMutualInfo (dataPrior pY WYX) W) ''
        decoderErrorFeasibleChannels pY WYX δ ε) := rfl

/-- **Convexity of each fixed-$\delta$ feasible set (`Template.tex`, Section 4, line 500)**:
For every decision rule `δ : X' → Y` and error tolerance `ε`, the feasible set
`decoderErrorFeasibleChannels pY WYX δ ε` is convex under channel mixtures `channelMix`. -/
theorem channelMix_mem_decoderErrorFeasibleChannels {X' : Type*} [Fintype X'] {a b : ℝ≥0}
    (hab : a + b = 1) (pY : PMF Y) (WYX : DiscreteChannel Y X) (δ : X' → Y) (ε : ℝ)
    {W₁ W₂ : DiscreteChannel X X'}
    (hW₁ : W₁ ∈ decoderErrorFeasibleChannels pY WYX δ ε)
    (hW₂ : W₂ ∈ decoderErrorFeasibleChannels pY WYX δ ε) :
    channelMix hab W₁ W₂ ∈ decoderErrorFeasibleChannels pY WYX δ ε := by
  rw [mem_decoderErrorFeasibleChannels_iff] at hW₁ hW₂ ⊢
  refine ⟨isMAPDecoder_channelMix hab pY WYX hW₁.1 hW₂.1, ?_⟩
  rw [classificationErrorProb_channelMix]
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  calc (a : ℝ) * classificationErrorProb pY WYX W₁ δ +
        (b : ℝ) * classificationErrorProb pY WYX W₂ δ
      ≤ (a : ℝ) * ε + (b : ℝ) * ε :=
        add_le_add (mul_le_mul_of_nonneg_left hW₁.2 a.coe_nonneg)
          (mul_le_mul_of_nonneg_left hW₂.2 b.coe_nonneg)
    _ = ((a : ℝ) + (b : ℝ)) * ε := by ring
    _ = ε := by rw [hab_r, one_mul]

/-- **Convexity of the objective on each fixed-$\delta$ subproblem**:
For any channels `W₁, W₂` feasible for `δ`, their convex mixture `channelMix hab W₁ W₂` is also
feasible and satisfies $I(P_X, a W_1 + b W_2) \le a\, I(P_X, W_1) + b\, I(P_X, W_2)$. -/
theorem channelMutualInfo_convex_on_decoderSubproblem {X' : Type*} [Fintype X] [Fintype X']
    {a b : ℝ≥0} (hab : a + b = 1) (pY : PMF Y) (WYX : DiscreteChannel Y X) (δ : X' → Y) (ε : ℝ)
    {W₁ W₂ : DiscreteChannel X X'}
    (hW₁ : W₁ ∈ decoderErrorFeasibleChannels pY WYX δ ε)
    (hW₂ : W₂ ∈ decoderErrorFeasibleChannels pY WYX δ ε) :
    channelMix hab W₁ W₂ ∈ decoderErrorFeasibleChannels pY WYX δ ε ∧
      channelMutualInfo (dataPrior pY WYX) (channelMix hab W₁ W₂) ≤
        (a : ℝ) * channelMutualInfo (dataPrior pY WYX) W₁ +
          (b : ℝ) * channelMutualInfo (dataPrior pY WYX) W₂ :=
  ⟨channelMix_mem_decoderErrorFeasibleChannels hab pY WYX δ ε hW₁ hW₂,
    channelMutualInfo_channelMix_le hab (dataPrior pY WYX) W₁ W₂⟩

/-- Number of deterministic decision rules $\delta : \tilde{X} \to Y$:
$|\tilde{X} \to Y| = |Y|^{|\tilde{X}|}$. -/
theorem card_decoders_eq_pow (X' Y : Type*) [Fintype X'] [DecidableEq X'] [Fintype Y] :
    Fintype.card (X' → Y) = (Fintype.card Y) ^ (Fintype.card X') :=
  Fintype.card_fun

/-- **Exact union decomposition (`Template.tex`, Section 4, lines 497–512)**:
The global feasible set `globalErrorFeasibleChannels X' pY WYX ε` equals the finite union of the
$|\mathcal{Y}|^{|\tilde{\mathcal{X}}|}$ convex feasible sets
`decoderErrorFeasibleChannels pY WYX δ ε`. -/
theorem globalErrorFeasibleChannels_eq_iUnion (X' : Type*) [Finite Y] [Nonempty Y] [Fintype X']
    (pY : PMF Y) (WYX : DiscreteChannel Y X) (ε : ℝ) :
    globalErrorFeasibleChannels X' pY WYX ε =
      ⋃ δ : X' → Y, decoderErrorFeasibleChannels pY WYX δ ε := by
  classical
  obtain ⟨_⟩ := nonempty_fintype Y
  rw [← globalCostFeasibleChannels_hamming, globalCostFeasibleChannels_eq_iUnion]
  simp_rw [decoderCostFeasibleChannels_hamming]

/-- Every nonempty fixed-decoder subproblem bounds `optimalCompressionInfo` from above. -/
theorem optimalCompressionInfo_le_decoderSubproblemInfo {X' : Type*} [Fintype X] [Fintype X']
    (pY : PMF Y) (WYX : DiscreteChannel Y X) (δ : X' → Y) (ε : ℝ)
    (hne : (decoderErrorFeasibleChannels pY WYX δ ε).Nonempty) :
    optimalCompressionInfo X' pY WYX ε ≤ decoderSubproblemInfo pY WYX δ ε := by
  rw [optimalCompressionInfo_def, decoderSubproblemInfo_def]
  refine csInf_le_csInf (bddBelow_image_channelMutualInfo _ _) (hne.image _)
    (Set.image_mono fun W hW ↦ ?_)
  rw [mem_decoderErrorFeasibleChannels_iff] at hW
  rw [mem_globalErrorFeasibleChannels_iff, hW.1.minClassificationErrorProb_eq]
  exact hW.2

/-- **Global optimality theorem (`Template.tex`, Section 4, line 512)**:
Whenever `globalErrorFeasibleChannels X' pY WYX ε` is nonempty, there exists a decision rule
`δ* : X' → Y` among the $m^l$ convex optimization subproblems whose feasible set is nonempty and
whose subproblem infimum equals the exact globally optimal mutual information. -/
theorem exists_decoder_achieving_optimalCompressionInfo (X' : Type*) [Finite Y] [Nonempty Y]
    [Fintype X] [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X) (ε : ℝ)
    (hne : (globalErrorFeasibleChannels X' pY WYX ε).Nonempty) :
    ∃ δ : X' → Y, (decoderErrorFeasibleChannels pY WYX δ ε).Nonempty ∧
      optimalCompressionInfo X' pY WYX ε = decoderSubproblemInfo pY WYX δ ε := by
  classical
  obtain ⟨_⟩ := nonempty_fintype Y
  have hne' : (globalCostFeasibleChannels X' pY WYX (hammingDistortion Y) ε).Nonempty := by
    rwa [globalCostFeasibleChannels_hamming]
  obtain ⟨δ, hδ_ne, heq⟩ := exists_decoder_achieving_optimalCostCompressionInfo
    X' pY WYX (hammingDistortion Y) ε hne'
  refine ⟨δ, ?_, ?_⟩
  · rwa [decoderCostFeasibleChannels_hamming] at hδ_ne
  · rw [optimalCompressionInfo_def, decoderSubproblemInfo_def]
    rw [optimalCostCompressionInfo_def, decoderCostSubproblemInfo_def,
      globalCostFeasibleChannels_hamming, decoderCostFeasibleChannels_hamming] at heq
    exact heq

/-- **Global optimality and subproblem minimality (error probability)**:
Whenever `globalErrorFeasibleChannels X' pY WYX ε` is nonempty, there exists a decision rule
`δ : X' → Y` among the $|\mathcal{Y}|^{|\tilde{\mathcal{X}}|}$ convex subproblems whose
feasible set is nonempty, whose subproblem infimum equals the global infimum, and whose
subproblem infimum is minimal among all nonempty fixed-decoder subproblems. -/
theorem exists_decoder_achieving_optimalCompressionInfo_min (X' : Type*) [Finite Y]
    [Nonempty Y] [Fintype X] [Fintype X'] (pY : PMF Y) (WYX : DiscreteChannel Y X) (ε : ℝ)
    (hne : (globalErrorFeasibleChannels X' pY WYX ε).Nonempty) :
    ∃ δ : X' → Y, (decoderErrorFeasibleChannels pY WYX δ ε).Nonempty ∧
      optimalCompressionInfo X' pY WYX ε = decoderSubproblemInfo pY WYX δ ε ∧
      ∀ δ' : X' → Y, (decoderErrorFeasibleChannels pY WYX δ' ε).Nonempty →
        decoderSubproblemInfo pY WYX δ ε ≤ decoderSubproblemInfo pY WYX δ' ε := by
  obtain ⟨δ, hδ_ne, heq⟩ := exists_decoder_achieving_optimalCompressionInfo X' pY WYX ε hne
  refine ⟨δ, hδ_ne, heq, fun δ' hδ'_ne ↦ ?_⟩
  rw [← heq]
  exact optimalCompressionInfo_le_decoderSubproblemInfo pY WYX δ' ε hδ'_ne

/-- Antitonicity of `optimalCompressionInfo` in the error probability budget `ε`. -/
theorem optimalCompressionInfo_anti (X' : Type*) [Fintype X] [Fintype X']
    (pY : PMF Y) (WYX : DiscreteChannel Y X) {ε₁ ε₂ : ℝ}
    (hne : (globalErrorFeasibleChannels X' pY WYX ε₁).Nonempty) (hε : ε₁ ≤ ε₂) :
    optimalCompressionInfo X' pY WYX ε₂ ≤ optimalCompressionInfo X' pY WYX ε₁ := by
  rw [optimalCompressionInfo_def, optimalCompressionInfo_def]
  refine csInf_le_csInf (bddBelow_image_channelMutualInfo _ _) (hne.image _)
    (Set.image_mono ?_)
  intro W hW
  exact le_trans hW hε

/-- Concrete non-vacuity check on a 3-label, 3-data-letter, 2-compressed-letter channel from
Section 5 (`Template.tex`, lines 581–598) with prior $(1/4, 1/4, 1/2)$: the deterministic
compressor mapping $\{x_0, x_1\} \mapsto \tilde{x}_0$ and $x_2 \mapsto \tilde{x}_1$ with decoder
$\delta(\tilde{x}_0) = y_0$, $\delta(\tilde{x}_1) = y_2$ is MAP-optimal and achieves classification
error probability $3/10$, inhabiting both `decoderErrorFeasibleChannels` and
`globalErrorFeasibleChannels`. -/
theorem multilabel_fin3_fin2_nonempty :
    let pY : PMF (Fin 3) := PMF.ofFintype
      (fun y : Fin 3 ↦ ENNReal.ofReal (match y with | 0 => 1 / 4 | 1 => 1 / 4 | 2 => 1 / 2))
      (by rw [Fin.sum_univ_three]; repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num)
    let WYX : DiscreteChannel (Fin 3) (Fin 3) := fun y ↦ match y with
      | 0 => PMF.ofFintype
          (fun x : Fin 3 ↦ ENNReal.ofReal (match x with | 0 => 9 / 10 | 1 => 1 / 10 | 2 => 0))
          (by rw [Fin.sum_univ_three]; repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num)
      | 1 => PMF.ofFintype
          (fun x : Fin 3 ↦ ENNReal.ofReal (match x with | 0 => 1 / 10 | 1 => 9 / 10 | 2 => 0))
          (by rw [Fin.sum_univ_three]; repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num)
      | 2 => PMF.ofFintype
          (fun x : Fin 3 ↦ ENNReal.ofReal (match x with | 0 => 1 / 20 | 1 => 1 / 20 | 2 => 9 / 10))
          (by rw [Fin.sum_univ_three]; repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num)
    let δ : Fin 2 → Fin 3 := fun k ↦ match k with | 0 => 0 | 1 => 2
    (decoderErrorFeasibleChannels pY WYX δ (3 / 10)).Nonempty ∧
    (globalErrorFeasibleChannels (Fin 2) pY WYX (3 / 10)).Nonempty := by
  intro pY WYX δ
  let Wcomp : DiscreteChannel (Fin 3) (Fin 2) := fun x ↦ match x with
    | 0 => PMF.pure 0 | 1 => PMF.pure 0 | 2 => PMF.pure 1
  have hj : ∀ (y : Fin 3) (k : Fin 2),
      (labelCompressedJointPMF pY WYX Wcomp (y, k)).toReal =
        match y, k with
          | 0, 0 => 1 / 4  | 0, 1 => 0
          | 1, 0 => 1 / 4  | 1, 1 => 0
          | 2, 0 => 1 / 20 | 2, 1 => 9 / 20 := by
    intro y k
    rw [toReal_labelCompressedJointPMF_apply, Fin.sum_univ_three]
    fin_cases y <;> fin_cases k <;> simp only [pY, WYX, Wcomp, PMF.ofFintype_apply, PMF.pure_apply]
      <;> (repeat rw [ENNReal.toReal_ofReal (by norm_num)]) <;> norm_num
  have hmap : IsMAPDecoder pY WYX Wcomp δ := by
    intro k y; rw [hj, hj]; fin_cases k <;> fin_cases y <;> norm_num [δ]
  have herr : classificationErrorProb pY WYX Wcomp δ ≤ 3 / 10 := by
    rw [classificationErrorProb_def, Fin.sum_univ_two, hj, hj]; norm_num [δ]
  have hmem : Wcomp ∈ decoderErrorFeasibleChannels pY WYX δ (3 / 10) := ⟨hmap, herr⟩
  exact ⟨⟨Wcomp, hmem⟩, ⟨Wcomp, by
    rw [globalErrorFeasibleChannels_eq_iUnion]; exact Set.mem_iUnion.mpr ⟨δ, hmem⟩⟩⟩

/-- Concrete non-vacuity check on the 3-label, 4-data-letter, 3-compressed-letter asymmetric-cost
setup of Section 5 (`Template.tex`, lines 538–573, Figure 4) with uniform prior $(1/3, 1/3, 1/3)$:
at $c = 1$ the cost matrix coincides with `hammingDistortion (Fin 3)`, for every $c \ge 0$ the
asymmetric-cost feasible sets are nonempty, and at $c = 2$ the deterministic compressor mapping
$x_0, x_3 \mapsto \tilde{x}_0$, $x_1 \mapsto \tilde{x}_1$, $x_2 \mapsto \tilde{x}_2$ with identity
decoder is minimum-cost optimal with exact expected cost $2/375$. -/
theorem multilabel_fin3_fin4_fin3_asymmetric_nonempty (c : ℝ) (hc : 0 ≤ c) :
    let pY : PMF (Fin 3) := PMF.ofFintype (fun _ : Fin 3 ↦ ENNReal.ofReal (1 / 3))
      (by rw [Fin.sum_univ_three]; repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num)
    let WYX : DiscreteChannel (Fin 3) (Fin 4) := fun y ↦ match y with
      | 0 => PMF.ofFintype (fun x : Fin 4 ↦ ENNReal.ofReal (match x with
          | 0 => 995 / 1000 | 1 => 1 / 1000 | 2 => 2 / 1000 | 3 => 2 / 1000))
          (by rw [Fin.sum_univ_four]; repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num)
      | 1 => PMF.ofFintype (fun x : Fin 4 ↦ ENNReal.ofReal (match x with
          | 0 => 1 / 1000 | 1 => 996 / 1000 | 2 => 1 / 1000 | 3 => 2 / 1000))
          (by rw [Fin.sum_univ_four]; repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num)
      | 2 => PMF.ofFintype (fun x : Fin 4 ↦ ENNReal.ofReal (match x with
          | 0 => 2 / 1000 | 1 => 2 / 1000 | 2 => 994 / 1000 | 3 => 2 / 1000))
          (by rw [Fin.sum_univ_four]; repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num)
    let costMat : ℝ → Fin 3 → Fin 3 → ℝ := fun c' y y' ↦ match y, y' with
      | 0, 0 => 0 | 0, 1 => c' | 0, 2 => c'
      | 1, 0 => 1 | 1, 1 => 0  | 1, 2 => 1
      | 2, 0 => 1 | 2, 1 => 1  | 2, 2 => 0
    let Wcomp : DiscreteChannel (Fin 4) (Fin 3) := fun x ↦ match x with
      | 0 => PMF.pure 0 | 1 => PMF.pure 1 | 2 => PMF.pure 2 | 3 => PMF.pure 0
    (∀ y y', 0 ≤ costMat c y y') ∧
    (costMat 1 = hammingDistortion (Fin 3)) ∧
    ((∃ δ : Fin 3 → Fin 3,
        (decoderCostFeasibleChannels pY WYX (costMat c) δ ((3 * c + 10) / 3000)).Nonempty) ∧
      (globalCostFeasibleChannels (Fin 3) pY WYX (costMat c) ((3 * c + 10) / 3000)).Nonempty) ∧
    (IsMinCostDecoder pY WYX Wcomp (costMat 2) id ∧
      classificationExpectedCost pY WYX Wcomp (costMat 2) id = 2 / 375 ∧
      (decoderCostFeasibleChannels pY WYX (costMat 2) id (2 / 375)).Nonempty ∧
      (globalCostFeasibleChannels (Fin 3) pY WYX (costMat 2) (2 / 375)).Nonempty) := by
  intro pY WYX costMat Wcomp
  have hnonneg : ∀ y y', 0 ≤ costMat c y y' := by
    intro y y'; fin_cases y <;> fin_cases y' <;> simp only [costMat] <;> linarith
  have hham : costMat 1 = hammingDistortion (Fin 3) := by
    ext y y'; rw [hammingDistortion_def]; fin_cases y <;> fin_cases y' <;> simp [costMat]
  have hj : ∀ (y : Fin 3) (k : Fin 3),
      (labelCompressedJointPMF pY WYX Wcomp (y, k)).toReal =
        match y, k with
          | 0, 0 => 997 / 3000 | 0, 1 => 1 / 3000   | 0, 2 => 2 / 3000
          | 1, 0 => 3 / 3000   | 1, 1 => 996 / 3000 | 1, 2 => 1 / 3000
          | 2, 0 => 4 / 3000   | 2, 1 => 2 / 3000   | 2, 2 => 994 / 3000 := by
    intro y k
    rw [toReal_labelCompressedJointPMF_apply, Fin.sum_univ_four]
    fin_cases y <;> fin_cases k <;> simp only [pY, WYX, Wcomp, PMF.ofFintype_apply, PMF.pure_apply]
      <;> (repeat rw [ENNReal.toReal_ofReal (by norm_num)]) <;> norm_num
  have hcost_gen : ∀ c' : ℝ,
      classificationExpectedCost pY WYX Wcomp (costMat c') id = (3 * c' + 10) / 3000 := by
    intro c'; rw [classificationExpectedCost_def, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hj, costMat, id_eq]; ring
  have hgen :
      (∃ δ : Fin 3 → Fin 3,
        (decoderCostFeasibleChannels pY WYX (costMat c) δ ((3 * c + 10) / 3000)).Nonempty) ∧
      (globalCostFeasibleChannels (Fin 3) pY WYX (costMat c) ((3 * c + 10) / 3000)).Nonempty := by
    obtain ⟨δ₀, hδ₀⟩ := exists_isMinCostDecoder pY WYX Wcomp (costMat c)
    have hle : classificationExpectedCost pY WYX Wcomp (costMat c) δ₀ ≤ (3 * c + 10) / 3000 := by
      rw [← hcost_gen c]; exact hδ₀.classificationExpectedCost_le id
    have hmem : Wcomp ∈ decoderCostFeasibleChannels pY WYX (costMat c) δ₀ ((3 * c + 10) / 3000) :=
      ⟨hδ₀, hle⟩
    exact ⟨⟨δ₀, ⟨Wcomp, hmem⟩⟩, ⟨Wcomp, by
      rw [globalCostFeasibleChannels_eq_iUnion]; exact Set.mem_iUnion.mpr ⟨δ₀, hmem⟩⟩⟩
  have hmin2 : IsMinCostDecoder pY WYX Wcomp (costMat 2) id := by
    intro k y'; rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases k <;> fin_cases y' <;> simp only [hj, costMat, id_eq] <;> norm_num
  have hcost2 : classificationExpectedCost pY WYX Wcomp (costMat 2) id = 2 / 375 := by
    rw [hcost_gen 2]; norm_num
  have hmem2 : Wcomp ∈ decoderCostFeasibleChannels pY WYX (costMat 2) id (2 / 375) :=
    ⟨hmin2, le_of_eq hcost2⟩
  exact ⟨hnonneg, hham, hgen, hmin2, hcost2, ⟨Wcomp, hmem2⟩, ⟨Wcomp, by
    rw [globalCostFeasibleChannels_eq_iUnion]; exact Set.mem_iUnion.mpr ⟨id, hmem2⟩⟩⟩

/-- Concrete non-vacuity check on the 3-label, 3-data-letter, 2-compressed-letter asymmetric-cost
setup of Section 5 (`Template.tex`, lines 581–620, Figure 5) with prior $(1/4, 1/4, 1/2)$ and
asymmetric cost $c(y_2, y_0) = c(y_2, y_1) = 1/10000$: the deterministic compressor mapping
$\{x_0, x_2\} \mapsto \tilde{x}_0$ and $x_1 \mapsto \tilde{x}_1$ with decoder
$\delta(\tilde{x}_0) = y_0$, $\delta(\tilde{x}_1) = y_1$ is minimum-cost optimal and achieves
exact expected cost $1001/20000$, inhabiting both `decoderCostFeasibleChannels` and
`globalCostFeasibleChannels`. -/
theorem multilabel_fin3_fin2_asymmetric_nonempty :
    let pY : PMF (Fin 3) := PMF.ofFintype
      (fun y : Fin 3 ↦ ENNReal.ofReal (match y with | 0 => 1 / 4 | 1 => 1 / 4 | 2 => 1 / 2))
      (by rw [Fin.sum_univ_three]; repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num)
    let WYX : DiscreteChannel (Fin 3) (Fin 3) := fun y ↦ match y with
      | 0 => PMF.ofFintype
          (fun x : Fin 3 ↦ ENNReal.ofReal (match x with | 0 => 9 / 10 | 1 => 1 / 10 | 2 => 0))
          (by rw [Fin.sum_univ_three]; repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num)
      | 1 => PMF.ofFintype
          (fun x : Fin 3 ↦ ENNReal.ofReal (match x with | 0 => 1 / 10 | 1 => 9 / 10 | 2 => 0))
          (by rw [Fin.sum_univ_three]; repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num)
      | 2 => PMF.ofFintype
          (fun x : Fin 3 ↦ ENNReal.ofReal (match x with | 0 => 1 / 20 | 1 => 1 / 20 | 2 => 9 / 10))
          (by rw [Fin.sum_univ_three]; repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num)
    let costMat : Fin 3 → Fin 3 → ℝ := fun y y' ↦ match y, y' with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
      | 2, 0 => 1 / 10000 | 2, 1 => 1 / 10000 | 2, 2 => 0
    let δ : Fin 2 → Fin 3 := fun k ↦ match k with | 0 => 0 | 1 => 1
    let Wcomp : DiscreteChannel (Fin 3) (Fin 2) := fun x ↦ match x with
      | 0 => PMF.pure 0 | 1 => PMF.pure 1 | 2 => PMF.pure 0
    IsMinCostDecoder pY WYX Wcomp costMat δ ∧
    classificationExpectedCost pY WYX Wcomp costMat δ = 1001 / 20000 ∧
    (decoderCostFeasibleChannels pY WYX costMat δ (1001 / 20000)).Nonempty ∧
    (globalCostFeasibleChannels (Fin 2) pY WYX costMat (1001 / 20000)).Nonempty := by
  intro pY WYX costMat δ Wcomp
  have hj : ∀ (y : Fin 3) (k : Fin 2),
      (labelCompressedJointPMF pY WYX Wcomp (y, k)).toReal =
        match y, k with
          | 0, 0 => 9 / 40  | 0, 1 => 1 / 40
          | 1, 0 => 1 / 40  | 1, 1 => 9 / 40
          | 2, 0 => 19 / 40 | 2, 1 => 1 / 40 := by
    intro y k
    rw [toReal_labelCompressedJointPMF_apply, Fin.sum_univ_three]
    fin_cases y <;> fin_cases k <;> simp only [pY, WYX, Wcomp, PMF.ofFintype_apply, PMF.pure_apply]
      <;> (repeat rw [ENNReal.toReal_ofReal (by norm_num)]) <;> norm_num
  have hmin : IsMinCostDecoder pY WYX Wcomp costMat δ := by
    intro k y'; rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases k <;> fin_cases y' <;> simp only [hj, costMat, δ] <;> norm_num
  have hcost : classificationExpectedCost pY WYX Wcomp costMat δ = 1001 / 20000 := by
    rw [classificationExpectedCost_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_three, hj, costMat, δ]; norm_num
  have hmem : Wcomp ∈ decoderCostFeasibleChannels pY WYX costMat δ (1001 / 20000) :=
    ⟨hmin, le_of_eq hcost⟩
  exact ⟨hmin, hcost, ⟨Wcomp, hmem⟩, ⟨Wcomp, by
    rw [globalCostFeasibleChannels_eq_iUnion]; exact Set.mem_iUnion.mpr ⟨δ, hmem⟩⟩⟩

end ErrorProbabilityOptimization

end Papers.arxiv_2211_02012

end
