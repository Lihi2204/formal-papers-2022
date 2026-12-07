module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabet Edvardsson, J Lukas K König,
   Marcus Stålhammar, "Biorthogonal Renormalization", arXiv:2212.06004 (v2),
   https://arxiv.org/abs/2212.06004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06004.BiorthogonalBasis
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.InnerProductSpace.MetricAmended
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Core Metric and Biorthogonal Definitions (`arXiv:2212.06004v2`)

Core definitions, `@[simp]` / `_def` API lemmas, and strict-positivity proofs for the
biorthogonal and basis-independent inner products, spectral projectors, `MetricAmended`
metric operators, and `G`-adjoint / `G`-self-adjoint observables in
*Biorthogonal Renormalization* (`arXiv:2212.06004v2`).

## Main declarations

* `Papers.arxiv_2212_06004.spectralProjector`,
  `Papers.arxiv_2212_06004.paperProjectorWrong`: repaired rank-one spectral projector
  `|R_n⟩⟨L_n| / ⟨L_n|R_n⟩` and the literal preprint expression `|R_n⟩⟨L_n| / ⟨R_n|L_n⟩`.
* `Papers.arxiv_2212_06004.associatedVector`,
  `Papers.arxiv_2212_06004.biorthogonalInner`,
  `Papers.arxiv_2212_06004.transitionProb`,
  `Papers.arxiv_2212_06004.metricTransitionProb`,
  `Papers.arxiv_2212_06004.biorthogonalExpectation`,
  `Papers.arxiv_2212_06004.metricExpectation`: biorthogonal and metric-amended state pairings,
  transition probabilities, and expectation values.
* `Papers.arxiv_2212_06004.weightedGramOperator`,
  `Papers.arxiv_2212_06004.basisIndepMetric`,
  `Papers.arxiv_2212_06004.inner_right_basisIndepMetric_self`,
  `Papers.arxiv_2212_06004.inner_right_basisIndepMetric_ne`,
  `Papers.arxiv_2212_06004.isStrictlyPositive_frameOp_of_span`,
  `Papers.arxiv_2212_06004.isStrictlyPositive_weightedGramOperator`,
  `Papers.arxiv_2212_06004.isStrictlyPositive_basisIndepMetric`: diagonal metric operators,
  right-eigenvector orthogonality, and strict positivity yielding
  `InnerProductSpace.MetricAmended` Hilbert spaces.
* `Papers.arxiv_2212_06004.metricInv`,
  `Papers.arxiv_2212_06004.metricAdjoint`,
  `Papers.arxiv_2212_06004.IsMetricSelfAdjoint`: `G`-adjoint `G⁻¹ ∘L Q† ∘L G` and
  `G`-self-adjointness `G ∘L Q = Q† ∘L G`.

## Source correspondence

Cites `main-IOP.tex` (`arXiv:2212.06004v2`):
* `\label{sec:boip}` (`\label{eq:overlap-condition-LR}`–`\label{eq:EVBO}`): `associatedVector`,
  `biorthogonalInner`, `transitionProb`, `biorthogonalExpectation`.
* `\label{sec:indepIP}` (`\label{eq:inner_product_def}`–`\label{eq:finalgram}`):
  `weightedGramOperator`, `spectralProjector`, `basisIndepMetric`.
* `\label{sec:opalg}` (`\label{eq:addef}`–`\label{eq:saO}`): `metricInv`, `metricAdjoint`,
  `IsMetricSelfAdjoint`.

## Formalization Notes

In `\label{sec:indepIP}` (`main-IOP.tex`, line 336), the preprint writes the spectral projector
as `P_n = |R_n⟩⟨L_n| / ⟨R_n|L_n⟩`; here `spectralProjector` uses the conjugate denominator
`⟨L_n|R_n⟩` required for idempotence `P_n^2 = P_n`, while `paperProjectorWrong` records the
literal preprint formula for counterexample verification in `BasisIndependentMetric.lean`.
-/

public section

namespace Papers.arxiv_2212_06004

open Complex ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

section CoreDefinitions

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Repaired rank-one spectral projector `P_n = |R_n⟩⟨L_n| / ⟨L_n|R_n⟩`. -/
noncomputable def spectralProjector (R L : ι → H) (n : ι) : H →L[ℂ] H :=
  (⟪L n, R n⟫_ℂ)⁻¹ • InnerProductSpace.rankOne ℂ (R n) (L n)

/-- Definitional equation for `spectralProjector`. -/
theorem spectralProjector_def (R L : ι → H) (n : ι) :
    spectralProjector R L n = (⟪L n, R n⟫_ℂ)⁻¹ • InnerProductSpace.rankOne ℂ (R n) (L n) := by
  rw [spectralProjector]

/-- Pointwise evaluation of `spectralProjector`. -/
@[simp, grind =]
theorem spectralProjector_apply (R L : ι → H) (n : ι) (x : H) :
    spectralProjector R L n x = ((⟪L n, R n⟫_ℂ)⁻¹ * ⟪L n, x⟫_ℂ) • R n := by
  rw [spectralProjector_def]
  simp [smul_smul]

/-- Literal preprint formula `|R_n⟩⟨L_n| / ⟨R_n|L_n⟩` (`main-IOP.tex`, line 336), recorded for
counterexample verification in `README.md#formalization-notes`. -/
noncomputable def paperProjectorWrong (R L : ι → H) (n : ι) : H →L[ℂ] H :=
  (⟪R n, L n⟫_ℂ)⁻¹ • InnerProductSpace.rankOne ℂ (R n) (L n)

/-- Definitional equation for `paperProjectorWrong`. -/
theorem paperProjectorWrong_def (R L : ι → H) (n : ι) :
    paperProjectorWrong R L n = (⟪R n, L n⟫_ℂ)⁻¹ • InnerProductSpace.rankOne ℂ (R n) (L n) := by
  rw [paperProjectorWrong]

/-- Pointwise evaluation of `paperProjectorWrong`. -/
@[simp, grind =]
theorem paperProjectorWrong_apply (R L : ι → H) (n : ι) (x : H) :
    paperProjectorWrong R L n x = ((⟪R n, L n⟫_ℂ)⁻¹ * ⟪L n, x⟫_ℂ) • R n := by
  rw [paperProjectorWrong_def]
  simp [smul_smul]

section Indexed

variable [Fintype ι]

/-- The associated vector `\ket{\tilde{\alpha}} = \sum_n a_n \ket{L_n}` of `\alpha` with
respect to biorthogonal dual vectors `L` (`a_n = ⟪L n, α⟫_ℂ`, Eq. `\label{eq:associated_state}`). -/
noncomputable def associatedVector (L : ι → H) (α : H) : H :=
  ∑ n, ⟪L n, α⟫_ℂ • L n

/-- Definitional equation for `associatedVector`. -/
theorem associatedVector_def (L : ι → H) (α : H) :
    associatedVector L α = ∑ n, ⟪L n, α⟫_ℂ • L n := by
  rw [associatedVector]

/-- `associatedVector` equals the action of `FiniteFrame.frameOp ℂ L`. -/
@[simp]
theorem associatedVector_eq_frameOp (L : ι → H) (α : H) :
    associatedVector L α = FiniteFrame.frameOp ℂ L α := by
  rw [associatedVector_def]
  simp [FiniteFrame.frameOp_apply]

/-- The biorthogonal inner product `(\alpha, \beta)_B = \langle \tilde{\alpha} | \beta \rangle`
(Eq. `\label{eq:alphabeta}`). -/
noncomputable def biorthogonalInner (L : ι → H) (α β : H) : ℂ :=
  ⟪associatedVector L α, β⟫_ℂ

/-- Definitional equation for `biorthogonalInner`. -/
theorem biorthogonalInner_def (L : ι → H) (α β : H) :
    biorthogonalInner L α β = ⟪associatedVector L α, β⟫_ℂ := by
  rw [biorthogonalInner]

/-- Expression of `biorthogonalInner L α β` as `⟪α, FiniteFrame.frameOp ℂ L β⟫_ℂ`. -/
@[simp]
theorem biorthogonalInner_eq_inner_frameOp (L : ι → H) (α β : H) :
    biorthogonalInner L α β = ⟪α, FiniteFrame.frameOp ℂ L β⟫_ℂ := by
  rw [biorthogonalInner_def, associatedVector_eq_frameOp,
    (FiniteFrame.isSymmetric_frameOp (𝕜 := ℂ) L).apply_clm]

/-- Transition probability `p_{\alpha \to \beta}` in the biorthogonal inner product
(Sec. `\label{sec:boip}`). -/
noncomputable def transitionProb (L : ι → H) (α β : H) : ℂ :=
  (biorthogonalInner L α β * biorthogonalInner L β α) /
    (biorthogonalInner L α α * biorthogonalInner L β β)

/-- Definitional equation for `transitionProb`. -/
theorem transitionProb_def (L : ι → H) (α β : H) :
    transitionProb L α β =
      (biorthogonalInner L α β * biorthogonalInner L β α) /
        (biorthogonalInner L α α * biorthogonalInner L β β) := by
  rw [transitionProb]

/-- Transition probability `|(α, β)_G|^2 / ((α, α)_G (β, β)_G)` in the `G`-inner product
(Sec. `\label{sec:indepIP}`, line 326). -/
noncomputable def metricTransitionProb (G : H →L[ℂ] H) (α β : H) : ℂ :=
  (⟪α, G β⟫_ℂ * ⟪β, G α⟫_ℂ) / (⟪α, G α⟫_ℂ * ⟪β, G β⟫_ℂ)

/-- Definitional equation for `metricTransitionProb`. -/
theorem metricTransitionProb_def (G : H →L[ℂ] H) (α β : H) :
    metricTransitionProb G α β =
      (⟪α, G β⟫_ℂ * ⟪β, G α⟫_ℂ) / (⟪α, G α⟫_ℂ * ⟪β, G β⟫_ℂ) := by
  rw [metricTransitionProb]

/-- `transitionProb` agrees with `metricTransitionProb` for `FiniteFrame.frameOp ℂ L`. -/
@[simp]
theorem transitionProb_eq_metricTransitionProb (L : ι → H) (α β : H) :
    transitionProb L α β = metricTransitionProb (FiniteFrame.frameOp ℂ L) α β := by
  rw [transitionProb_def, metricTransitionProb_def, biorthogonalInner_eq_inner_frameOp,
    biorthogonalInner_eq_inner_frameOp, biorthogonalInner_eq_inner_frameOp,
    biorthogonalInner_eq_inner_frameOp]

/-- Expectation value `\langle Q \rangle_G(\alpha) = \langle \alpha | G Q | \alpha \rangle /
\langle \alpha | G | \alpha \rangle` with respect to an inner-product operator `G`. -/
noncomputable def metricExpectation (G : H →L[ℂ] H) (α : H) (Q : H →L[ℂ] H) : ℂ :=
  ⟪α, G (Q α)⟫_ℂ / ⟪α, G α⟫_ℂ

/-- Definitional equation for `metricExpectation`. -/
theorem metricExpectation_def (G : H →L[ℂ] H) (α : H) (Q : H →L[ℂ] H) :
    metricExpectation G α Q = ⟪α, G (Q α)⟫_ℂ / ⟪α, G α⟫_ℂ := by
  rw [metricExpectation]

/-- Biorthogonal expectation value `\langle Q \rangle_B(\alpha)` (Eq. `\label{eq:EVBO}`). -/
noncomputable def biorthogonalExpectation (L : ι → H) (α : H) (Q : H →L[ℂ] H) : ℂ :=
  biorthogonalInner L α (Q α) / biorthogonalInner L α α

/-- Definitional equation for `biorthogonalExpectation`. -/
theorem biorthogonalExpectation_def (L : ι → H) (α : H) (Q : H →L[ℂ] H) :
    biorthogonalExpectation L α Q = biorthogonalInner L α (Q α) / biorthogonalInner L α α := by
  rw [biorthogonalExpectation]

/-- `biorthogonalExpectation` agrees with `metricExpectation` for `FiniteFrame.frameOp ℂ L`. -/
@[simp]
theorem biorthogonalExpectation_eq_metricExpectation (L : ι → H) (α : H) (Q : H →L[ℂ] H) :
    biorthogonalExpectation L α Q = metricExpectation (FiniteFrame.frameOp ℂ L) α Q := by
  rw [biorthogonalExpectation_def, metricExpectation_def, biorthogonalInner_eq_inner_frameOp,
    biorthogonalInner_eq_inner_frameOp]

/-- Diagonal metric operator `G = \sum_n g_n |L_n⟩⟨L_n|` (Eq. `\label{eq:inner_product_def}`). -/
noncomputable def weightedGramOperator (L : ι → H) (g : ι → ℂ) : H →L[ℂ] H :=
  ∑ n, g n • InnerProductSpace.rankOne ℂ (L n) (L n)

/-- Definitional equation for `weightedGramOperator`. -/
theorem weightedGramOperator_def (L : ι → H) (g : ι → ℂ) :
    weightedGramOperator L g = ∑ n, g n • InnerProductSpace.rankOne ℂ (L n) (L n) := by
  rw [weightedGramOperator]

/-- Pointwise evaluation of `weightedGramOperator`. -/
@[simp, grind =]
theorem weightedGramOperator_apply (L : ι → H) (g : ι → ℂ) (x : H) :
    weightedGramOperator L g x = ∑ n, (g n * ⟪L n, x⟫_ℂ) • L n := by
  rw [weightedGramOperator_def]
  simp [smul_smul]

/-- Inner product identity `⟪x, weightedGramOperator L g y⟫_ℂ`. -/
theorem inner_weightedGramOperator_right (L : ι → H) (g : ι → ℂ) (x y : H) :
    ⟪x, weightedGramOperator L g y⟫_ℂ = ∑ n, g n * ⟪x, L n⟫_ℂ * ⟪L n, y⟫_ℂ := by
  rw [weightedGramOperator_apply, inner_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [inner_smul_right]
  ring

/-- `weightedGramOperator L 1` coincides with `FiniteFrame.frameOp ℂ L`. -/
@[simp]
theorem weightedGramOperator_one (L : ι → H) :
    weightedGramOperator L 1 = FiniteFrame.frameOp ℂ L := by
  ext x
  simp [FiniteFrame.frameOp_apply]

/-- The basis-independent metric operator `G = \sum_n (\|R_n\|^2 / |⟨L_n|R_n⟩|^2) |L_n⟩⟨L_n|`
(Eq. `\label{eq:finalgram}`). -/
noncomputable def basisIndepMetric (R L : ι → H) : H →L[ℂ] H :=
  weightedGramOperator L fun n ↦ ((‖R n‖ ^ 2 / Complex.normSq ⟪L n, R n⟫_ℂ : ℝ) : ℂ)

/-- Definitional equation for `basisIndepMetric`. -/
theorem basisIndepMetric_def (R L : ι → H) :
    basisIndepMetric R L =
      weightedGramOperator L fun n ↦ ((‖R n‖ ^ 2 / Complex.normSq ⟪L n, R n⟫_ℂ : ℝ) : ℂ) := by
  rw [basisIndepMetric]

/-- Pointwise evaluation of `basisIndepMetric`. -/
@[simp, grind =]
theorem basisIndepMetric_apply (R L : ι → H) (x : H) :
    basisIndepMetric R L x =
      ∑ n, (((‖R n‖ ^ 2 / Complex.normSq ⟪L n, R n⟫_ℂ : ℝ) : ℂ) * ⟪L n, x⟫_ℂ) • L n := by
  rw [basisIndepMetric_def, weightedGramOperator_apply]

/-- `basisIndepMetric R L` equals `\sum_n P_n^\dagger P_n` (Sec. `\label{sec:indepIP}`). -/
theorem basisIndepMetric_eq_sum_adjoint_comp_spectralProjector [CompleteSpace H]
    (R L : ι → H) :
    basisIndepMetric R L =
      ∑ n, (spectralProjector R L n).adjoint.comp (spectralProjector R L n) := by
  ext x
  simp only [basisIndepMetric_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [spectralProjector_def, map_smulₛₗ, starRingEnd_apply, star_inv₀,
    InnerProductSpace.adjoint_rankOne]
  simp only [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
  congr 1
  have hns : (Complex.normSq ⟪L n, R n⟫_ℂ : ℂ) = star ⟪L n, R n⟫_ℂ * ⟪L n, R n⟫_ℂ := by
    rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  have hnorm : ((‖R n‖ ^ 2 : ℝ) : ℂ) = ⟪R n, R n⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hconj : ⟪R n, L n⟫_ℂ = star ⟪L n, R n⟫_ℂ := by
    rw [← starRingEnd_apply, inner_conj_symm]
  rw [Complex.ofReal_div, hnorm, hns, inner_smul_right, ← hconj]
  ring

/-- Diagonal matrix element `⟪R k, basisIndepMetric R L (R k)⟫_ℂ = ‖R k‖ ^ 2`
(`main-IOP.tex`, Eq. 345). -/
theorem inner_right_basisIndepMetric_self {R L : ι → H} (h : IsBiorthogonalPair R L) (k : ι) :
    ⟪R k, basisIndepMetric R L (R k)⟫_ℂ = ((‖R k‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [basisIndepMetric_apply, inner_sum]
  have hsingle :
      ∑ n : ι, ⟪R k, (((‖R n‖ ^ 2 / Complex.normSq ⟪L n, R n⟫_ℂ : ℝ) : ℂ) *
          ⟪L n, R k⟫_ℂ) • L n⟫_ℂ =
        ⟪R k, (((‖R k‖ ^ 2 / Complex.normSq ⟪L k, R k⟫_ℂ : ℝ) : ℂ) *
          ⟪L k, R k⟫_ℂ) • L k⟫_ℂ := by
    refine Finset.sum_eq_single k (fun n _ hnk ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
    rw [h.inner_ne hnk, mul_zero, zero_smul, inner_zero_right]
  rw [hsingle, inner_smul_right]
  have hconj : starRingEnd ℂ ⟪L k, R k⟫_ℂ = ⟪R k, L k⟫_ℂ := inner_conj_symm _ _
  have hns : (Complex.normSq ⟪L k, R k⟫_ℂ : ℂ) = ⟪L k, R k⟫_ℂ * ⟪R k, L k⟫_ℂ := by
    rw [Complex.normSq_eq_conj_mul_self, hconj, mul_comm]
  have hns_ne : (Complex.normSq ⟪L k, R k⟫_ℂ : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr (h.inner_self_ne_zero k)).ne'
  rw [Complex.ofReal_div]
  calc (((‖R k‖ ^ 2 : ℝ) : ℂ) / (Complex.normSq ⟪L k, R k⟫_ℂ : ℂ) * ⟪L k, R k⟫_ℂ) * ⟪R k, L k⟫_ℂ
      = ((‖R k‖ ^ 2 : ℝ) : ℂ) *
          ((⟪L k, R k⟫_ℂ * ⟪R k, L k⟫_ℂ) / (Complex.normSq ⟪L k, R k⟫_ℂ : ℂ)) := by ring
    _ = ((‖R k‖ ^ 2 : ℝ) : ℂ) := by rw [← hns, div_self hns_ne, mul_one]

/-- Off-diagonal orthogonality `⟪R m, basisIndepMetric R L (R k)⟫_ℂ = 0` for `m ≠ k`. -/
theorem inner_right_basisIndepMetric_ne {R L : ι → H}
    (h : IsBiorthogonalPair R L) {m k : ι} (hmk : m ≠ k) :
    ⟪R m, basisIndepMetric R L (R k)⟫_ℂ = 0 := by
  rw [basisIndepMetric_apply, inner_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [inner_smul_right]
  by_cases hnk : n = k
  · subst hnk
    rw [show ⟪R m, L n⟫_ℂ = 0 from by rw [← inner_conj_symm, h.inner_ne hmk.symm, map_zero],
      mul_zero]
  · rw [h.inner_ne hnk, mul_zero, zero_mul]

section Positivity

variable [FiniteDimensional ℂ H] [CompleteSpace H]

/-- `FiniteFrame.frameOp ℂ L` is strictly positive whenever `Submodule.span ℂ (Set.range L) = ⊤`. -/
theorem isStrictlyPositive_frameOp_of_span {L : ι → H}
    (hspan : Submodule.span ℂ (Set.range L) = ⊤) :
    IsStrictlyPositive (FiniteFrame.frameOp ℂ L) := by
  rw [ContinuousLinearMap.isStrictlyPositive_iff_isSymmetric_and_re_inner_nonneg_and_isUnit]
  refine ⟨FiniteFrame.isSymmetric_frameOp L, fun x ↦ ?_, ?_⟩
  · rw [inner_re_symm, FiniteFrame.re_inner_frameOp_self]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hinj : Function.Injective (FiniteFrame.frameOp ℂ L : H →ₗ[ℂ] H) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hre : RCLike.re ⟪FiniteFrame.frameOp ℂ L x, x⟫_ℂ = 0 := by
        simp only [ContinuousLinearMap.coe_coe] at hx
        rw [hx, inner_zero_left, map_zero]
      rw [FiniteFrame.re_inner_frameOp_self] at hre
      have hL0 : ∀ n, ⟪L n, x⟫_ℂ = 0 := fun n ↦ by
        have hsq : ‖⟪L n, x⟫_ℂ‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hre n (Finset.mem_univ n)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      refine ext_inner_right ℂ fun y ↦ ?_
      have hy : y ∈ Submodule.span ℂ (Set.range L) := hspan ▸ Submodule.mem_top
      rw [inner_zero_left]
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
      rintro _ ⟨n, rfl⟩
      rw [← inner_conj_symm, hL0 n, map_zero]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- `weightedGramOperator L g` is strictly positive whenever `span L = ⊤` and each `g n` is real
and strictly positive. -/
theorem isStrictlyPositive_weightedGramOperator {L : ι → H} {g : ι → ℂ}
    (hspan : Submodule.span ℂ (Set.range L) = ⊤)
    (hg : ∀ n, (g n).im = 0 ∧ 0 < (g n).re) :
    IsStrictlyPositive (weightedGramOperator L g) := by
  have hg_real : ∀ n, ((g n).re : ℂ) = g n := fun n ↦
    Complex.ext rfl (hg n).1.symm
  rw [ContinuousLinearMap.isStrictlyPositive_iff_isSymmetric_and_re_inner_nonneg_and_isUnit]
  have hsymm : (weightedGramOperator L g : H →ₗ[ℂ] H).IsSymmetric := by
    intro x y
    change ⟪weightedGramOperator L g x, y⟫_ℂ = ⟪x, weightedGramOperator L g y⟫_ℂ
    rw [weightedGramOperator_apply, sum_inner, inner_weightedGramOperator_right]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_left, ← hg_real n, map_mul, Complex.conj_ofReal, inner_conj_symm]
  have hquad : ∀ x, RCLike.re ⟪x, weightedGramOperator L g x⟫_ℂ =
      ∑ n, (g n).re * ‖⟪L n, x⟫_ℂ‖ ^ 2 := by
    intro x
    rw [inner_weightedGramOperator_right, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hmul : ⟪x, L n⟫_ℂ * ⟪L n, x⟫_ℂ = ((‖⟪L n, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm x (L n), Complex.conj_mul']
      norm_cast
    rw [← hg_real n, mul_assoc, hmul]
    norm_cast
  refine ⟨hsymm, fun x ↦ ?_, ?_⟩
  · rw [hquad]
    exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (hg n).2.le (sq_nonneg _)
  · rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hinj : Function.Injective (weightedGramOperator L g : H →ₗ[ℂ] H) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hre : RCLike.re ⟪x, weightedGramOperator L g x⟫_ℂ = 0 := by
        simp only [ContinuousLinearMap.coe_coe] at hx
        rw [hx, inner_zero_right, map_zero]
      rw [hquad] at hre
      have hL0 : ∀ n, ⟪L n, x⟫_ℂ = 0 := fun n ↦ by
        have hterm : (g n).re * ‖⟪L n, x⟫_ℂ‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
            mul_nonneg (hg k).2.le (sq_nonneg _)).mp hre n (Finset.mem_univ n)
        have hsq : ‖⟪L n, x⟫_ℂ‖ ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left (hg n).2.ne'
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      refine ext_inner_right ℂ fun y ↦ ?_
      have hy : y ∈ Submodule.span ℂ (Set.range L) := hspan ▸ Submodule.mem_top
      rw [inner_zero_left]
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
      rintro _ ⟨n, rfl⟩
      rw [← inner_conj_symm, hL0 n, map_zero]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- `basisIndepMetric R L` is strictly positive for every `IsBiorthogonalPair R L`. -/
theorem isStrictlyPositive_basisIndepMetric {R L : ι → H} (h : IsBiorthogonalPair R L) :
    IsStrictlyPositive (basisIndepMetric R L) := by
  refine isStrictlyPositive_weightedGramOperator h.span_left_eq_top fun n ↦ ?_
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (h.right_ne_zero n)))
    (Complex.normSq_pos.mpr (h.inner_self_ne_zero n))

end Positivity

end Indexed

section MetricAdjoint

/-- The continuous inverse `G⁻¹ : H →L[ℂ] H` of a strictly positive operator `G`. -/
noncomputable def metricInv {G : H →L[ℂ] H} (hG : IsStrictlyPositive G) : H →L[ℂ] H :=
  ↑hG.isUnit.unit⁻¹

/-- Definitional equation for `metricInv`. -/
theorem metricInv_def {G : H →L[ℂ] H} (hG : IsStrictlyPositive G) :
    metricInv hG = ↑hG.isUnit.unit⁻¹ := by
  rw [metricInv]

/-- Left inverse identity `metricInv hG ∘L G = 1`. -/
@[simp]
theorem metricInv_comp {G : H →L[ℂ] H} (hG : IsStrictlyPositive G) :
    (metricInv hG).comp G = ContinuousLinearMap.id ℂ H := by
  change metricInv hG * G = 1
  rw [metricInv_def]
  conv_lhs => rhs; rw [← hG.isUnit.unit_spec]
  exact Units.inv_mul hG.isUnit.unit

/-- Right inverse identity `G ∘L metricInv hG = 1`. -/
@[simp]
theorem comp_metricInv {G : H →L[ℂ] H} (hG : IsStrictlyPositive G) :
    G.comp (metricInv hG) = ContinuousLinearMap.id ℂ H := by
  change G * metricInv hG = 1
  rw [metricInv_def]
  conv_lhs => lhs; rw [← hG.isUnit.unit_spec]
  exact Units.mul_inv hG.isUnit.unit

/-- Pointwise left inverse `metricInv hG (G x) = x`. -/
@[simp]
theorem metricInv_apply_self {G : H →L[ℂ] H} (hG : IsStrictlyPositive G) (x : H) :
    metricInv hG (G x) = x :=
  DFunLike.congr_fun (metricInv_comp hG) x

/-- Pointwise right inverse `G (metricInv hG x) = x`. -/
@[simp]
theorem apply_metricInv_self {G : H →L[ℂ] H} (hG : IsStrictlyPositive G) (x : H) :
    G (metricInv hG x) = x :=
  DFunLike.congr_fun (comp_metricInv hG) x

/-- The `G`-adjoint `Q^\star = G^{-1} Q^\dagger G` (Eq. `\label{eq:addef}`). -/
noncomputable def metricAdjoint [CompleteSpace H] {G : H →L[ℂ] H}
    (hG : IsStrictlyPositive G) (Q : H →L[ℂ] H) : H →L[ℂ] H :=
  (metricInv hG).comp (Q.adjoint.comp G)

/-- Definitional equation for `metricAdjoint`. -/
theorem metricAdjoint_def [CompleteSpace H] {G : H →L[ℂ] H}
    (hG : IsStrictlyPositive G) (Q : H →L[ℂ] H) :
    metricAdjoint hG Q = (metricInv hG).comp (Q.adjoint.comp G) := by
  rw [metricAdjoint]

/-- Pointwise evaluation of `metricAdjoint`. -/
@[simp, grind =]
theorem metricAdjoint_apply [CompleteSpace H] {G : H →L[ℂ] H}
    (hG : IsStrictlyPositive G) (Q : H →L[ℂ] H) (x : H) :
    metricAdjoint hG Q x = metricInv hG (Q.adjoint (G x)) := by
  rw [metricAdjoint_def]
  rfl

/-- An operator `Q` is `G`-self-adjoint (pseudo-Hermitian with respect to `G`) iff
`G ∘L Q = Q† ∘L G` (Eq. `\label{eq:saO}`). -/
def IsMetricSelfAdjoint [CompleteSpace H] (G Q : H →L[ℂ] H) : Prop :=
  G.comp Q = Q.adjoint.comp G

/-- Definitional equation for `IsMetricSelfAdjoint`. -/
theorem isMetricSelfAdjoint_def [CompleteSpace H] (G Q : H →L[ℂ] H) :
    IsMetricSelfAdjoint G Q = (G.comp Q = Q.adjoint.comp G) := by
  rw [IsMetricSelfAdjoint]

/-- Characterization of `IsMetricSelfAdjoint`. -/
@[simp, grind =]
theorem isMetricSelfAdjoint_iff [CompleteSpace H] {G Q : H →L[ℂ] H} :
    IsMetricSelfAdjoint G Q ↔ G.comp Q = Q.adjoint.comp G := by
  rw [isMetricSelfAdjoint_def]

end MetricAdjoint

end CoreDefinitions

end Papers.arxiv_2212_06004

end
