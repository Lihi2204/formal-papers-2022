module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laya Ghodrati, Victor M. Panaretos,
   "Minimax Rate for Optimal Transport Regression Between Distributions", arXiv:2206.01447v1,
   https://arxiv.org/abs/2206.01447. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01447.Defs
public import Papers.arxiv_2206_01447.IsotonicEmbedding
public import Papers.arxiv_2206_01447.FrechetLSEstimator

import PaperLib.Probability.EmpiricalProcess.L2Bracketing
import Papers.arxiv_2206_01447.FanoAppendix
import Papers.arxiv_2206_01447.FrechetUpperBound
import Papers.arxiv_2206_01447.IsotonicPacking
import Papers.arxiv_2206_01447.MonotoneBracketing

/-!
# Minimax Lower Bound and Optimality for Optimal Transport Regression

Formalization of the main theorem (, Theorem 3.1) and minimax optimality
corollary (Corollary 3.2) of Section 3 of `arXiv:2206.01447v1` (lines 204–242), together with
counterexample witnesses documenting the statement notes recorded in
`Papers/arxiv_2206_01447/README.md` (`## Formalization Notes`):
1. **Product-space uniform mixture channel** (`uniformMixtureProdMeasure`,
   `isUniformMixtureChannel_prod`): realizes a uniform index $J \in \mathrm{Fin}\,M$ and
   conditional observation $(Z \mid J = j) \sim Q_j$ on $\mathrm{Fin}\,M \times \mathcal{Z}$.
2. **Isotonic and OT regression minimax lower bounds**: combines the
   $2\delta$-packing construction (`exists_isotonic_l2_packing`), the monotone $L^2$-bracketing
   entropy bound (`exists_monotone_l2BracketingCover`), the bracketing-to-KL reduction
   (`isSqrtKLCover_of_isL2BracketingCover`), Yang–Barron's mutual-information bound
   (`yang_barron_mutualInfo_le`), and generalized Fano's inequality (`generalized_fano_inequality`)
   with $\delta \asymp \epsilon \asymp N^{-1/3}$ to prove:
   - `exists_const_le_isotonicMinimaxRiskL2`:
     $\exists c > 0,\ \forall N \ge 1,\ c\,N^{-1/3} \le \mathrm{isotonicMinimaxRiskL2}\;N\;1$.
   - `exists_const_le_otMinimaxRiskL2_gaussianDirac`:
     $\exists c > 0,\ \forall N \ge 1,\ c\,N^{-1/3} \le
     \mathrm{otMinimaxRiskL2}\;(\mathrm{gaussianDiracOTLaw}\;N)$.
   - `exists_const_le_otMinimaxRiskL2Sq_gaussianDirac`:
     $\exists c > 0,\ \forall N \ge 1,\ c\,N^{-2/3} \le
     \mathrm{otMinimaxRiskL2Sq}\;(\mathrm{gaussianDiracOTLaw}\;N)$.
3. **Positive submodel minimax optimality of the Fréchet least-squares estimator**
   (`frechetLS_minimax_optimal`, `frechetLS_minimax_optimal_l2Sq`): proves positive minimax
   optimality of `diracFrechetLSEstimator` on the Gaussian-shifted Dirac submodel
   `gaussianDiracOTLaw N` (where Theorem 3.1's lower bound holds), satisfying
   `IsFrechetLSEstimator` on all Dirac sample pairs and almost surely under
   `(gaussianDiracOTLaw N).sampleLaw T₀` (alongside general existence `exists_frechetLSEstimator`
   on `unitIntervalUniform`). Literal Corollary 3.2 (`paper.tex:210–212`, `arXiv:2206.01447v1`)
   under bare `AssumptionNoise` without compact-range or higher-moment bounds
   (`paper.tex:187–192`) is formally refuted in `HeavyTailCounterexample.lean` (Case 2).
4. **Statement note witnesses** (`noiselessPointRegressorOTLaw`,
   `otMinimaxRiskL2Sq_noiselessPointRegressor_eq_zero`, `otMinimaxRiskL2Sq_one_le_quarter`):
   demonstrates why the theorem statement requires taking the submodel supremum over admissible
   laws $P$ (even on non-degenerate $\Omega = [0, 1]$), an $N^{-2/3}$ exponent for squared
   $L^2(Q)$ risk, and a positive multiplicative constant $c > 0$.

## Main declarations

- `exists_const_le_isotonicMinimaxRiskL2`: $N^{-1/3}$ minimax lower bound for $L^2$ isotonic
  regression.
- `exists_const_le_otMinimaxRiskL2_gaussianDirac`: $N^{-1/3}$ minimax lower bound for $L^2(Q)$
  optimal transport regression.
- `exists_const_le_otMinimaxRiskL2Sq_gaussianDirac`: $N^{-2/3}$ minimax lower bound for
  squared-$L^2(Q)$ optimal transport regression.
- `frechetLS_minimax_optimal`, `frechetLS_minimax_optimal_l2Sq`: positive minimax optimality of
  `diracFrechetLSEstimator` on the Gaussian-shifted Dirac submodel `gaussianDiracOTLaw N`
  (contrast the refutation of literal Corollary 3.2 under bare `AssumptionNoise` in
  `HeavyTailCounterexample.lean`).
- `noiselessPointRegressorOTLaw`, `otMinimaxRiskL2Sq_noiselessPointRegressor_eq_zero`,
  `otMinimaxRiskL2Sq_one_le_quarter`: witnesses for `## Formalization Notes` in `README.md`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2206.01447v1`), Section 3:
- Theorem  (lines 204–208, proof lines 215–242):
  `exists_const_le_isotonicMinimaxRiskL2`, `exists_const_le_otMinimaxRiskL2_gaussianDirac`,
  `exists_const_le_otMinimaxRiskL2Sq_gaussianDirac`.
- Corollary (`paper.tex:210–212`): positive submodel minimax optimality on `gaussianDiracOTLaw N`
  (`frechetLS_minimax_optimal`, `frechetLS_minimax_optimal_l2Sq`); literal Corollary 3.2 under
  bare `AssumptionNoise` (`paper.tex:187–192`) is refuted in `HeavyTailCounterexample.lean`.

## Formalization notes

See `Papers/arxiv_2206_01447/README.md` (`## Formalization Notes`) and
`HeavyTailCounterexample.lean` for details on the submodel supremum, risk exponent,
multiplicative constant, and the Case 2 refutation of literal Corollary 3.2 under bare
`AssumptionNoise` without compact-range or higher-moment bounds (`paper.tex:187–192`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2206_01447

open scoped Papers.arxiv_2206_01447

/-! ### 1. Canonical Product-Space Uniform Mixture Channel -/

section UniformChannel

variable {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Canonical joint probability measure on $\mathrm{Fin}\,M \times \mathcal{Z}$ with uniform
marginal on $\mathrm{Fin}\,M$ and conditional kernel $j \mapsto Q_j$. -/
def uniformMixtureProdMeasure {M : ℕ} (Q : Fin M → Measure 𝒵) : Measure (Fin M × 𝒵) :=
  finUniformMeasure M ⊗ₘ finIndexKernel Q

private theorem isProbabilityMeasure_uniformMixtureProdMeasure {M : ℕ} (hM : 1 ≤ M)
    {Q : Fin M → Measure 𝒵} (hQ : ∀ j, IsProbabilityMeasure (Q j)) :
    IsProbabilityMeasure (uniformMixtureProdMeasure Q) := by
  have h1 : IsProbabilityMeasure (finUniformMeasure M) := isProbabilityMeasure_finUniformMeasure hM
  have h2 : IsMarkovKernel (finIndexKernel Q) := isMarkovKernel_finIndexKernel hQ
  unfold uniformMixtureProdMeasure
  infer_instance

private theorem isUniformMixtureChannel_prod {M : ℕ} (hM : 1 ≤ M) {Q : Fin M → Measure 𝒵}
    (hQ : ∀ j, IsProbabilityMeasure (Q j)) :
    IsUniformMixtureChannel (uniformMixtureProdMeasure Q) Prod.fst Prod.snd Q where
  measurable_J := measurable_fst
  measurable_Z := measurable_snd
  isProb_Q := hQ
  prob_inter := fun j {B} hB ↦ by
    have h1 : IsProbabilityMeasure (finUniformMeasure M) :=
      isProbabilityMeasure_finUniformMeasure hM
    have h2 : IsMarkovKernel (finIndexKernel Q) := isMarkovKernel_finIndexKernel hQ
    have hset : (Prod.fst ⁻¹' ({j} : Set (Fin M)) ∩ Prod.snd ⁻¹' B : Set (Fin M × 𝒵)) =
        ({j} : Set (Fin M)) ×ˢ B := by
      ext p; simp
    rw [uniformMixtureProdMeasure, hset,
      Measure.compProd_apply ((measurableSet_singleton j).prod hB), lintegral_fintype,
      Finset.sum_eq_single j]
    · have hmk : Prod.mk j ⁻¹' (({j} : Set (Fin M)) ×ˢ B) = B := by ext z; simp
      rw [finUniformMeasure_singleton, mul_comm]
      simp [hmk]
    · intro i _ hij
      have hmk : Prod.mk i ⁻¹' (({j} : Set (Fin M)) ×ˢ B) = ∅ := by
        ext z; simp [hij]
      simp [hmk]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))

end UniformChannel

/-! ### 2. Finite Hypothesis Projection and Minimax Risk Comparison -/

section RiskComparison

private theorem l2IntervalDist_symm
    (T₁ T₂ : DomainInterval 0 1 → DomainInterval 0 1) :
    l2IntervalDist unitIntervalUniform T₁ T₂ = l2IntervalDist unitIntervalUniform T₂ T₁ := by
  simp only [l2IntervalDist_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

private theorem memLp_coe_of_mem_optimalTransportMapSet
    {T : DomainInterval 0 1 → DomainInterval 0 1}
    (hT : T ∈ optimalTransportMapSet 0 1 unitIntervalUniform) :
    MemLp (fun x : DomainInterval 0 1 ↦ (T x : ℝ)) 2 unitIntervalUniform := by
  refine MemLp.of_bound
    (continuous_subtype_val.measurable.comp
      (measurable_of_mem_optimalTransportMapSet hT)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (T x).2.1]
  exact (T x).2.2

private theorem l2IntervalDist_tri_of_mem
    {T₁ T₂ T₃ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₁ : T₁ ∈ optimalTransportMapSet 0 1 unitIntervalUniform)
    (hT₂ : T₂ ∈ optimalTransportMapSet 0 1 unitIntervalUniform)
    (hT₃ : T₃ ∈ optimalTransportMapSet 0 1 unitIntervalUniform) :
    l2IntervalDist unitIntervalUniform T₁ T₃ ≤
      l2IntervalDist unitIntervalUniform T₁ T₂ + l2IntervalDist unitIntervalUniform T₂ T₃ := by
  have h12 : MemLp (fun x : DomainInterval 0 1 ↦ (T₁ x : ℝ) - (T₂ x : ℝ)) 2
      unitIntervalUniform :=
    (memLp_coe_of_mem_optimalTransportMapSet hT₁).sub (memLp_coe_of_mem_optimalTransportMapSet hT₂)
  have h23 : MemLp (fun x : DomainInterval 0 1 ↦ (T₂ x : ℝ) - (T₃ x : ℝ)) 2
      unitIntervalUniform :=
    (memLp_coe_of_mem_optimalTransportMapSet hT₂).sub (memLp_coe_of_mem_optimalTransportMapSet hT₃)
  have hsum : (fun x : DomainInterval 0 1 ↦ (T₁ x : ℝ) - (T₂ x : ℝ)) +
      (fun x : DomainInterval 0 1 ↦ (T₂ x : ℝ) - (T₃ x : ℝ)) =
      fun x : DomainInterval 0 1 ↦ (T₁ x : ℝ) - (T₃ x : ℝ) := by
    ext x; simp
  have heq : l2IntervalDist unitIntervalUniform T₁ T₃ =
      ProbabilityTheory.l2Norm unitIntervalUniform
        ((fun x : DomainInterval 0 1 ↦ (T₁ x : ℝ) - (T₂ x : ℝ)) +
          fun x : DomainInterval 0 1 ↦ (T₂ x : ℝ) - (T₃ x : ℝ)) := by
    rw [hsum]
    rfl
  rw [heq]
  exact ProbabilityTheory.l2Norm_add_le h12 h23

private theorem l2IntervalDist_unitInterval_le_one
    (T₁ T₂ : DomainInterval 0 1 → DomainInterval 0 1) :
    l2IntervalDist unitIntervalUniform T₁ T₂ ≤ 1 := by
  rw [l2IntervalDist_def]
  refine Real.sqrt_le_one.mpr ?_
  calc ∫ x, ((T₁ x : ℝ) - (T₂ x : ℝ)) ^ 2 ∂unitIntervalUniform
      ≤ ∫ _x, (1 : ℝ) ∂unitIntervalUniform := by
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const 1)
          (Filter.Eventually.of_forall fun x ↦ ?_)
        have h1 : (0 : ℝ) ≤ (T₁ x : ℝ) := (T₁ x).2.1
        have h2 : (T₁ x : ℝ) ≤ 1 := (T₁ x).2.2
        have h3 : (0 : ℝ) ≤ (T₂ x : ℝ) := (T₂ x).2.1
        have h4 : (T₂ x : ℝ) ≤ 1 := (T₂ x).2.2
        nlinarith
    _ = 1 := by simp

private def nearestHypothesis {M : ℕ} (hM : 1 ≤ M)
    (θ : Fin M → DomainInterval 0 1 → DomainInterval 0 1)
    (T : DomainInterval 0 1 → DomainInterval 0 1) : Fin M :=
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun j ↦ l2IntervalDist unitIntervalUniform T (θ j))
  let S : Finset (Fin M) := Finset.univ.filter
    (fun j ↦ l2IntervalDist unitIntervalUniform T (θ j) = m)
  have hS : S.Nonempty := by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ l2IntervalDist unitIntervalUniform T (θ j))
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩
  S.min' hS

private theorem nearestHypothesis_eq_iff {M : ℕ} (hM : 1 ≤ M)
    (θ : Fin M → DomainInterval 0 1 → DomainInterval 0 1)
    (T : DomainInterval 0 1 → DomainInterval 0 1) (k : Fin M) :
    nearestHypothesis hM θ T = k ↔
      (∀ j : Fin M, l2IntervalDist unitIntervalUniform T (θ k) ≤
        l2IntervalDist unitIntervalUniform T (θ j)) ∧
      (∀ j : Fin M, j < k → l2IntervalDist unitIntervalUniform T (θ k) <
        l2IntervalDist unitIntervalUniform T (θ j)) := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun j ↦ l2IntervalDist unitIntervalUniform T (θ j))
  set S : Finset (Fin M) := Finset.univ.filter
    (fun j ↦ l2IntervalDist unitIntervalUniform T (θ j) = m)
  have hS : S.Nonempty := by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ l2IntervalDist unitIntervalUniform T (θ j))
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩
  have hmem_S : ∀ i : Fin M,
      i ∈ S ↔ ∀ j : Fin M, l2IntervalDist unitIntervalUniform T (θ i) ≤
        l2IntervalDist unitIntervalUniform T (θ j) := by
    intro i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, m]
    constructor
    · intro hi j
      rw [hi]
      exact Finset.inf'_le _ (Finset.mem_univ j)
    · intro hle
      exact le_antisymm
        ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ hle j)
        (Finset.inf'_le _ (Finset.mem_univ i))
  constructor
  · rintro rfl
    have hkS : S.min' hS ∈ S := Finset.min'_mem S hS
    refine ⟨(hmem_S _).mp hkS, fun j hjk ↦ ?_⟩
    have hj_not : j ∉ S := fun hjS ↦ not_le_of_gt hjk (Finset.min'_le S j hjS)
    have hle : l2IntervalDist unitIntervalUniform T (θ (S.min' hS)) ≤
        l2IntervalDist unitIntervalUniform T (θ j) :=
      (hmem_S _).mp hkS j
    refine lt_of_le_of_ne hle fun heq ↦ hj_not ?_
    rw [hmem_S]
    intro i
    rw [← heq]
    exact (hmem_S _).mp hkS i
  · rintro ⟨hle, hlt⟩
    have hkS : k ∈ S := (hmem_S k).mpr hle
    refine le_antisymm (Finset.min'_le S k hkS) ?_
    by_contra hnot
    push Not at hnot
    have hlt' := hlt (S.min' hS) hnot
    have hle' := (hmem_S (S.min' hS)).mp (Finset.min'_mem S hS) k
    linarith

private theorem measurable_nearestHypothesis_comp {α : Type*} [MeasurableSpace α]
    {M : ℕ} (hM : 1 ≤ M) (θ : Fin M → DomainInterval 0 1 → DomainInterval 0 1)
    (est : α → DomainInterval 0 1 → DomainInterval 0 1)
    (hest_l2 : ∀ T₀, Measurable fun s ↦ l2IntervalDist unitIntervalUniform (est s) T₀) :
    Measurable fun s ↦ nearestHypothesis hM θ (est s) := by
  intro A _
  rw [← Set.biUnion_preimage_singleton]
  refine MeasurableSet.biUnion (Set.to_countable A) fun k _ ↦ ?_
  have heq : (fun s ↦ nearestHypothesis hM θ (est s)) ⁻¹' {k} =
      (⋂ j : Fin M, {s | l2IntervalDist unitIntervalUniform (est s) (θ k) ≤
        l2IntervalDist unitIntervalUniform (est s) (θ j)}) ∩
      (⋂ j : Fin M, ⋂ (_ : j < k), {s | l2IntervalDist unitIntervalUniform (est s) (θ k) <
        l2IntervalDist unitIntervalUniform (est s) (θ j)}) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, nearestHypothesis_eq_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun j ↦ measurableSet_le (hest_l2 (θ k)) (hest_l2 (θ j))
  · exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (hest_l2 (θ k)) (hest_l2 (θ j))

private theorem generalMinimaxRisk_le_two_mul_isotonicMinimaxRiskL2 (N : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (θ : Fin M → DomainInterval 0 1 → DomainInterval 0 1)
    (hθ : ∀ j, θ j ∈ optimalTransportMapSet 0 1 unitIntervalUniform) :
    generalMinimaxRisk
        (fun j ↦ isotonicSampleLaw N 1 (θ j) (measurable_of_mem_optimalTransportMapSet (hθ j)))
        id (fun j₁ j₂ ↦ l2IntervalDist unitIntervalUniform (θ j₁) (θ j₂)) id ≤
      2 * isotonicMinimaxRiskL2 N 1 := by
  let Q := unitIntervalUniform
  let 𝒯 := optimalTransportMapSet 0 1 Q
  let Tconst : DomainInterval 0 1 → DomainInterval 0 1 :=
    fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hTconst : Tconst ∈ 𝒯 := by
    refine ⟨fun _ _ _ ↦ le_rfl, Filter.Eventually.of_forall fun x ↦ ?_⟩
    have hfun : extendIntervalMap Tconst = fun _ ↦ (0 : ℝ) := by
      ext u; simp [extendIntervalMap_def, Tconst]
    rw [hfun]
    exact ⟨(differentiableAt_const _).differentiableWithinAt, by simp⟩
  have hbdd_iso : ∀ est' : (Fin N → DomainInterval 0 1 × ℝ) →
      DomainInterval 0 1 → DomainInterval 0 1,
      BddAbove {E : ℝ | ∃ T₀ : 𝒯,
        E = ∫ s, l2IntervalDist Q (est' s) T₀.1 ∂(isotonicSampleLaw N 1 T₀.1
          (measurable_of_mem_optimalTransportMapSet T₀.2))} := by
    intro est'
    refine ⟨1, ?_⟩
    rintro _ ⟨T₀, rfl⟩
    calc ∫ s, l2IntervalDist Q (est' s) T₀.1 ∂(isotonicSampleLaw N 1 T₀.1
          (measurable_of_mem_optimalTransportMapSet T₀.2))
        ≤ ∫ _s, (1 : ℝ) ∂(isotonicSampleLaw N 1 T₀.1
          (measurable_of_mem_optimalTransportMapSet T₀.2)) :=
          integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ l2IntervalDist_nonneg _ _ _)
            (integrable_const 1)
            (Filter.Eventually.of_forall fun s ↦ l2IntervalDist_unitInterval_le_one _ _)
      _ = 1 := by simp
  have hle_half : (1 / 2 : ℝ) * generalMinimaxRisk
        (fun j ↦ isotonicSampleLaw N 1 (θ j) (measurable_of_mem_optimalTransportMapSet (hθ j)))
        id (fun j₁ j₂ ↦ l2IntervalDist unitIntervalUniform (θ j₁) (θ j₂)) id ≤
      isotonicMinimaxRiskL2 N 1 := by
    refine le_csInf ?_ ?_
    · refine ⟨sSup {E : ℝ | ∃ T₀ : 𝒯,
          E = ∫ s, l2IntervalDist Q Tconst T₀.1 ∂(isotonicSampleLaw N 1 T₀.1
            (measurable_of_mem_optimalTransportMapSet T₀.2))},
        fun _ ↦ Tconst, fun _ ↦ hTconst, fun _ ↦ measurable_const, fun _ ↦ measurable_const, rfl⟩
    · rintro R ⟨est, hest_mem, _, hest_l2, rfl⟩
      let estFin : (Fin N → DomainInterval 0 1 × ℝ) → Fin M :=
        fun s ↦ nearestHypothesis hM θ (est s)
      have hestFin_meas : Measurable estFin :=
        measurable_nearestHypothesis_comp hM θ est hest_l2
      have hpoint : ∀ (s : Fin N → DomainInterval 0 1 × ℝ) (j : Fin M),
          l2IntervalDist unitIntervalUniform (θ (estFin s)) (θ j) ≤
            2 * l2IntervalDist unitIntervalUniform (est s) (θ j) := by
        intro s j
        have htri := l2IntervalDist_tri_of_mem (hθ (estFin s)) (hest_mem s) (hθ j)
        have hmin := (nearestHypothesis_eq_iff hM θ (est s) (estFin s)).mp rfl |>.1 j
        rw [l2IntervalDist_symm (θ (estFin s)) (est s)] at htri
        linarith
      have hbdd_fin : BddAbove {E : ℝ | ∃ j : Fin M,
          E = ∫ s, id (l2IntervalDist unitIntervalUniform (θ (estFin s)) (θ j))
            ∂(isotonicSampleLaw N 1 (θ j) (measurable_of_mem_optimalTransportMapSet (hθ j)))} :=
        (Set.finite_range fun j : Fin M ↦
          ∫ s, id (l2IntervalDist unitIntervalUniform (θ (estFin s)) (θ j))
            ∂(isotonicSampleLaw N 1 (θ j)
              (measurable_of_mem_optimalTransportMapSet (hθ j)))).bddAbove.mono
          (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)
      have hgen_le : generalMinimaxRisk
          (fun j ↦ isotonicSampleLaw N 1 (θ j) (measurable_of_mem_optimalTransportMapSet (hθ j)))
          id (fun j₁ j₂ ↦ l2IntervalDist unitIntervalUniform (θ j₁) (θ j₂)) id ≤
          sSup {E : ℝ | ∃ j : Fin M,
            E = ∫ s, id (l2IntervalDist unitIntervalUniform (θ (estFin s)) (θ j))
              ∂(isotonicSampleLaw N 1 (θ j)
                (measurable_of_mem_optimalTransportMapSet (hθ j)))} := by
        refine csInf_le ?_ ?_
        · refine ⟨0, ?_⟩
          rintro R' ⟨est', _, _, rfl⟩
          have hne : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
          exact (integral_nonneg fun _ ↦ l2IntervalDist_nonneg _ _ _).trans
            (le_csSup ((Set.finite_range fun j : Fin M ↦
              ∫ s, id (l2IntervalDist unitIntervalUniform (θ (est' s)) (θ j))
                ∂(isotonicSampleLaw N 1 (θ j)
                  (measurable_of_mem_optimalTransportMapSet (hθ j)))).bddAbove.mono
              (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)) ⟨⟨0, by omega⟩, rfl⟩)
        · refine ⟨estFin, hestFin_meas, fun j ↦ ?_, rfl⟩
          refine Integrable.of_bound
            ((measurable_of_countable
              (fun i ↦ l2IntervalDist unitIntervalUniform (θ i) (θ j))).comp
              hestFin_meas).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun s ↦ ?_)
          dsimp only [id_eq]
          rw [Real.norm_of_nonneg (l2IntervalDist_nonneg _ _ _)]
          exact l2IntervalDist_unitInterval_le_one _ _
      have hsup_le : sSup {E : ℝ | ∃ j : Fin M,
            E = ∫ s, id (l2IntervalDist unitIntervalUniform (θ (estFin s)) (θ j))
              ∂(isotonicSampleLaw N 1 (θ j) (measurable_of_mem_optimalTransportMapSet (hθ j)))} ≤
          2 * sSup {E : ℝ | ∃ T₀ : 𝒯,
            E = ∫ s, l2IntervalDist Q (est s) T₀.1 ∂(isotonicSampleLaw N 1 T₀.1
              (measurable_of_mem_optimalTransportMapSet T₀.2))} := by
        have hne : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
        refine csSup_le ⟨_, ⟨⟨0, by omega⟩, rfl⟩⟩ ?_
        rintro _ ⟨j, rfl⟩
        have hint_le : ∫ s, l2IntervalDist unitIntervalUniform (θ (estFin s)) (θ j)
              ∂(isotonicSampleLaw N 1 (θ j) (measurable_of_mem_optimalTransportMapSet (hθ j))) ≤
            2 * ∫ s, l2IntervalDist Q (est s) (θ j)
              ∂(isotonicSampleLaw N 1 (θ j) (measurable_of_mem_optimalTransportMapSet (hθ j))) := by
          rw [← integral_const_mul]
          refine integral_mono
            (Integrable.of_bound
              ((measurable_of_countable
                (fun i ↦ l2IntervalDist unitIntervalUniform (θ i) (θ j))).comp
                hestFin_meas).aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun s ↦ by
                rw [Real.norm_of_nonneg (l2IntervalDist_nonneg _ _ _)]
                exact l2IntervalDist_unitInterval_le_one _ _))
            ((Integrable.of_bound (hest_l2 (θ j)).aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun s ↦ by
                rw [Real.norm_of_nonneg (l2IntervalDist_nonneg _ _ _)]
                exact l2IntervalDist_unitInterval_le_one _ _)).const_mul 2)
            (fun s ↦ hpoint s j)
        exact hint_le.trans (mul_le_mul_of_nonneg_left
          (le_csSup (hbdd_iso est) ⟨⟨θ j, hθ j⟩, rfl⟩) (by norm_num))
      linarith
  linarith

end RiskComparison

/-! ### 3. Main Theorem and Minimax Optimality Corollary -/

section MainTheorem

/-- **Isotonic regression $L^2(\mathrm{Unif}([0, 1]))$ minimax lower bound (lines 232–240)**:
there exists a universal constant $c > 0$ such that for all sample sizes $N \ge 1$, the minimax
$L^2(\mathrm{Unif}([0, 1]))$ risk of Gaussian isotonic regression with unit noise variance is at
least $c\,N^{-1/3}$. -/
theorem exists_const_le_isotonicMinimaxRiskL2 :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ}, 1 ≤ N →
      c * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ isotonicMinimaxRiskL2 N 1 := by
  obtain ⟨c_pack, hc_pack, hpack⟩ := exists_isotonic_l2_packing
  obtain ⟨K, hK, hbrack⟩ := exists_monotone_l2BracketingCover
  let B_const : ℝ := 1 / 8 + K + Real.log 2
  let A : ℕ := Nat.ceil (2 * B_const / Real.log 2) + 1
  have hA_pos : 1 ≤ A := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_bound : 2 * B_const ≤ (A : ℝ) * Real.log 2 := by
    have h1 : 2 * B_const / Real.log 2 ≤ (A : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ A))
    exact (div_le_iff₀ hlog2_pos).mp h1
  refine ⟨c_pack / (8 * (A : ℝ)), by positivity, fun {N} hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let rN : ℝ := (N : ℝ) ^ (1 / 3 : ℝ)
  have hrN_pos : 0 < rN := Real.rpow_pos_of_pos hN_pos _
  have hrN_ge_one : 1 ≤ rN :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  let s : ℕ := Nat.ceil rN
  have hs_ge_one : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have : rN ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrN_le_s : rN ≤ (s : ℝ) := Nat.le_ceil rN
  have hs_le_two_rN : (s : ℝ) ≤ 2 * rN := by
    have hlt : (s : ℝ) < rN + 1 := Nat.ceil_lt_add_one hrN_pos.le
    linarith
  let k : ℕ := A * s
  have hk_ge_one : 1 ≤ k := Nat.mul_pos (by omega) (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let η : ℝ := 1 / (s : ℝ)
  have hη_pos : 0 < η := one_div_pos.mpr hs_pos
  have hη_le_one : η ≤ 1 := (div_le_one hs_pos).mpr (by exact_mod_cast hs_ge_one)
  obtain ⟨θ, hθ_mem, hθ_sep⟩ := hpack hk_ge_one
  obtain ⟨ℬ, hℬ_meas, hℬ_cov, hℬ_log⟩ := hbrack hη_pos hη_le_one
  let hT_meas : ∀ j : Fin (2 ^ k), Measurable (θ j) :=
    fun j ↦ measurable_of_mem_optimalTransportMapSet (hθ_mem j)
  have hℬ_sub : ProbabilityTheory.IsL2BracketingCover unitIntervalUniform η
      (Set.range fun j x ↦ (θ j x : ℝ)) ℬ := by
    refine hℬ_cov.mono_set ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨θ j, hθ_mem j, rfl⟩
  obtain ⟨C, hC_card, hC_cov⟩ :=
    isSqrtKLCover_of_isL2BracketingCover N one_ne_zero θ hT_meas hη_pos.le hℬ_meas hℬ_sub
  let Q : Fin (2 ^ k) → Measure (Fin N → DomainInterval 0 1 × ℝ) :=
    fun j ↦ isotonicSampleLaw N 1 (θ j) (hT_meas j)
  have hM_ge_two : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge_one
  let Pch := uniformMixtureProdMeasure Q
  have hPch : IsProbabilityMeasure Pch :=
    isProbabilityMeasure_uniformMixtureProdMeasure (by omega) (fun _ ↦ inferInstance)
  have hch : IsUniformMixtureChannel Pch Prod.fst Prod.snd Q :=
    isUniformMixtureChannel_prod (by omega) (fun _ ↦ inferInstance)
  have hfano := generalized_fano_inequality hM_ge_two hch id
    (fun j₁ j₂ ↦ l2IntervalDist unitIntervalUniform (θ j₁) (θ j₂))
    (fun j₁ j₂ ↦ l2IntervalDist_nonneg unitIntervalUniform (θ j₁) (θ j₂))
    (fun j₁ j₂ ↦ l2IntervalDist_symm (θ j₁) (θ j₂))
    (fun j₁ j₂ j₃ ↦ l2IntervalDist_tri_of_mem (hθ_mem j₁) (hθ_mem j₂) (hθ_mem j₃))
    (fun _ ↦ measurable_of_countable _)
    (δ := c_pack / (k : ℝ)) (by positivity)
    (fun j₁ j₂ hne ↦ hθ_sep j₁ j₂ hne)
    (Φ := id) monotone_id (fun _ ht ↦ ht)
  dsimp only [id_eq] at hfano
  have hyb := yang_barron_mutualInfo_le (by omega) hch
    (ε := Real.sqrt ((N : ℝ) / (8 * ((1 : ℝ≥0) : ℝ))) * η) (by positivity) hC_cov
  have hlogC : Real.log (C.card : ℝ) ≤ K / η := by
    rcases eq_or_ne C.card 0 with h0 | hne
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · exact (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
        (by exact_mod_cast hC_card)).trans hℬ_log
  have hsq_eps : (Real.sqrt ((N : ℝ) / (8 * ((1 : ℝ≥0) : ℝ))) * η) ^ 2 ≤ (1 / 8) * (s : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hη_sq : η ^ 2 ≤ rN ^ (-2 : ℝ) := by
      have h2 : η ≤ rN⁻¹ := by
        dsimp only [η]
        rw [one_div]
        exact inv_anti₀ hrN_pos hrN_le_s
      calc η ^ 2 ≤ (rN⁻¹) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg hη_pos.le, abs_of_nonneg (inv_nonneg.mpr hrN_pos.le)]; exact h2)
        _ = rN ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hrN_pos.le, Real.rpow_two]
            ring
    have hrN_pow : (N : ℝ) * rN ^ (-2 : ℝ) = rN := by
      dsimp only [rN]
      rw [← Real.rpow_mul hN_pos.le]
      have hN1 : (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one (N : ℝ)).symm
      calc (N : ℝ) * (N : ℝ) ^ ((1 / 3 : ℝ) * (-2 : ℝ))
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((1 / 3 : ℝ) * (-2 : ℝ)) := by nth_rw 1 [hN1]
        _ = (N : ℝ) ^ ((1 : ℝ) + (1 / 3 : ℝ) * (-2 : ℝ)) :=
            (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ (1 / 3 : ℝ) := by norm_num
    calc ((N : ℝ) / (8 * ((1 : ℝ≥0) : ℝ))) * η ^ 2
        ≤ ((N : ℝ) / 8) * rN ^ (-2 : ℝ) := by
          simp only [NNReal.coe_one, mul_one]
          exact mul_le_mul_of_nonneg_left hη_sq (by positivity)
      _ = (1 / 8) * ((N : ℝ) * rN ^ (-2 : ℝ)) := by ring
      _ = (1 / 8) * rN := by rw [hrN_pow]
      _ ≤ (1 / 8) * (s : ℝ) := by linarith
  have hK_div : K / η = K * (s : ℝ) := by
    dsimp only [η]
    rw [div_div_eq_mul_div, div_one]
  have hlog2_le : Real.log 2 ≤ Real.log 2 * (s : ℝ) :=
    le_mul_of_one_le_right hlog2_pos.le (by exact_mod_cast hs_ge_one)
  have hnum_le : (mutualInfoRV Prod.snd Prod.fst Pch).toReal + Real.log 2 ≤
      B_const * (s : ℝ) := by
    dsimp only [B_const]
    linarith
  have hlogM : Real.log ((2 ^ k : ℕ) : ℝ) = (A : ℝ) * Real.log 2 * (s : ℝ) := by
    push_cast [k]
    rw [Real.log_pow]
    push_cast
    ring
  have hdenom_pos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by
    rw [hlogM]; positivity
  have hfrac_le : ((mutualInfoRV Prod.snd Prod.fst Pch).toReal + Real.log 2) /
      Real.log ((2 ^ k : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hdenom_pos, hlogM]
    have h1 : B_const * (s : ℝ) ≤ ((A : ℝ) * Real.log 2) * (s : ℝ) * (1 / 2) := by
      have : 2 * B_const * (s : ℝ) ≤ (A : ℝ) * Real.log 2 * (s : ℝ) :=
        mul_le_mul_of_nonneg_right hA_bound hs_pos.le
      linarith
    linarith
  have hk_upper : (k : ℝ) ≤ 2 * (A : ℝ) * rN := by
    push_cast [k]
    have hA_nonneg : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    calc (A : ℝ) * (s : ℝ) ≤ (A : ℝ) * (2 * rN) :=
          mul_le_mul_of_nonneg_left hs_le_two_rN hA_nonneg
      _ = 2 * (A : ℝ) * rN := by ring
  have hrN_inv : rN⁻¹ = (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    (Real.rpow_neg hN_pos.le (1 / 3 : ℝ)).symm
  have hrate : c_pack / (4 * (A : ℝ)) * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      (c_pack / (k : ℝ)) * (1 - ((mutualInfoRV Prod.snd Prod.fst Pch).toReal + Real.log 2) /
        Real.log ((2 ^ k : ℕ) : ℝ)) := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - ((mutualInfoRV Prod.snd Prod.fst Pch).toReal + Real.log 2) /
        Real.log ((2 ^ k : ℕ) : ℝ) := by linarith
    have hk_inv : (2 * (A : ℝ) * rN)⁻¹ ≤ (k : ℝ)⁻¹ :=
      inv_anti₀ hk_pos hk_upper
    calc c_pack / (4 * (A : ℝ)) * (N : ℝ) ^ (-(1 / 3 : ℝ))
        = (c_pack * (2 * (A : ℝ) * rN)⁻¹) * (1 / 2) := by
          rw [← hrN_inv, mul_inv, mul_inv]
          ring
      _ ≤ (c_pack * (k : ℝ)⁻¹) *
            (1 - ((mutualInfoRV Prod.snd Prod.fst Pch).toReal + Real.log 2) /
              Real.log ((2 ^ k : ℕ) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk_inv hc_pack.le) hhalf (by norm_num)
            (by positivity)
      _ = (c_pack / (k : ℝ)) * (1 - ((mutualInfoRV Prod.snd Prod.fst Pch).toReal + Real.log 2) /
            Real.log ((2 ^ k : ℕ) : ℝ)) := by
          rw [← div_eq_mul_inv]
  have hcomb := hrate.trans (hfano.trans (generalMinimaxRisk_le_two_mul_isotonicMinimaxRiskL2 N
    (by omega) θ hθ_mem))
  have hdiv2 : c_pack / (8 * (A : ℝ)) * (N : ℝ) ^ (-(1 / 3 : ℝ)) =
      (1 / 2) * (c_pack / (4 * (A : ℝ)) * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
  linarith

/-- **Theorem 3.1 (, $L^2(Q)$ minimax lower bound)**: there exists a
universal constant $c > 0$ such that for all sample sizes $N \ge 1$, the $L^2(Q)$ minimax risk
of optimal transport distributional regression on the Gaussian-shifted Dirac submodel
`gaussianDiracOTLaw N` satisfies
$$c\,N^{-1/3} \le \inf_{\hat{T}_N} \sup_{T_0 \in \mathcal{T}}
  \mathbb{E}_{T_0}\big[\|\hat{T}_N - T_0\|_{L^2(Q)}\big].$$ -/
theorem exists_const_le_otMinimaxRiskL2_gaussianDirac :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ}, 1 ≤ N →
      c * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ otMinimaxRiskL2 (gaussianDiracOTLaw N) := by
  obtain ⟨c, hc, hiso⟩ := exists_const_le_isotonicMinimaxRiskL2
  exact ⟨c, hc, fun hN ↦ (hiso hN).trans (isotonicMinimaxRiskL2_le_otMinimaxRiskL2 _)⟩

private lemma bddAbove_gaussianDirac_l2Risk (N : ℕ)
    (est : (Fin N → RegressorSpace 0 1 × ResponseSpace) →
      DomainInterval 0 1 → DomainInterval 0 1) :
    let M := gaussianDiracOTLaw N
    let Q := avgRegressorMeasure M.regressorLaw
    BddAbove {E : ℝ | ∃ T₀ : optimalTransportMapSet 0 1 Q,
      E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ∂(M.sampleLaw T₀)} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨T₀, rfl⟩
  let M := gaussianDiracOTLaw N
  have hQ : avgRegressorMeasure M.regressorLaw = unitIntervalUniform :=
    avgRegressorMeasure_diracUniformRegressorLaw
  have := M.isProb_sampleLaw T₀
  calc ∫ sample, l2IntervalDist (avgRegressorMeasure M.regressorLaw) (est sample) T₀.1
        ∂(M.sampleLaw T₀)
      ≤ ∫ _sample, (1 : ℝ) ∂(M.sampleLaw T₀) :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ l2IntervalDist_nonneg _ _ _)
          (integrable_const 1)
          (Filter.Eventually.of_forall fun s ↦
            (congrArg (fun q ↦ l2IntervalDist q (est s) T₀.1) hQ).trans_le
              (l2IntervalDist_unitInterval_le_one _ _))
    _ = 1 := by simp

private lemma bddAbove_gaussianDirac_l2SqRisk (N : ℕ)
    (est : (Fin N → RegressorSpace 0 1 × ResponseSpace) →
      DomainInterval 0 1 → DomainInterval 0 1) :
    let M := gaussianDiracOTLaw N
    let Q := avgRegressorMeasure M.regressorLaw
    BddAbove {E : ℝ | ∃ T₀ : optimalTransportMapSet 0 1 Q,
      E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨T₀, rfl⟩
  let M := gaussianDiracOTLaw N
  let Q := avgRegressorMeasure M.regressorLaw
  have hQ : Q = unitIntervalUniform := avgRegressorMeasure_diracUniformRegressorLaw
  have := M.isProb_sampleLaw T₀
  calc ∫ sample, l2IntervalDist Q (est sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)
      ≤ ∫ _sample, (1 : ℝ) ∂(M.sampleLaw T₀) :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const 1)
          (Filter.Eventually.of_forall fun s ↦ by
            have h1 : 0 ≤ l2IntervalDist Q (est s) T₀.1 := l2IntervalDist_nonneg _ _ _
            have h2 : l2IntervalDist Q (est s) T₀.1 ≤ 1 := by
              rw [hQ]; exact l2IntervalDist_unitInterval_le_one _ _
            nlinarith)
    _ = 1 := by simp

private def zeroIntervalMap : DomainInterval 0 1 → DomainInterval 0 1 :=
  fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩

private lemma zeroIntervalMap_mem_optimalTransportMapSet (N : ℕ) :
    zeroIntervalMap ∈
      optimalTransportMapSet 0 1 (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw) := by
  have hQ : avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw = unitIntervalUniform :=
    avgRegressorMeasure_diracUniformRegressorLaw
  rw [hQ]
  exact mem_optimalTransportMapSet_unitIntervalUniform_iff.mpr fun _ _ _ ↦ le_rfl

private theorem sq_otMinimaxRiskL2_le_otMinimaxRiskL2Sq_gaussianDirac (N : ℕ) :
    otMinimaxRiskL2 (gaussianDiracOTLaw N) ^ 2 ≤ otMinimaxRiskL2Sq (gaussianDiracOTLaw N) := by
  let M := gaussianDiracOTLaw N
  let Q := avgRegressorMeasure M.regressorLaw
  let 𝒯 := optimalTransportMapSet 0 1 Q
  have hQ : Q = unitIntervalUniform := avgRegressorMeasure_diracUniformRegressorLaw
  have hdist_le_one : ∀ (T₁ T₂ : DomainInterval 0 1 → DomainInterval 0 1),
      l2IntervalDist Q T₁ T₂ ≤ 1 := by
    intro T₁ T₂
    rw [hQ]
    exact l2IntervalDist_unitInterval_le_one T₁ T₂
  have hTconst : zeroIntervalMap ∈ 𝒯 := zeroIntervalMap_mem_optimalTransportMapSet N
  have hbdd_l2 := bddAbove_gaussianDirac_l2Risk N
  have hbdd_sq := bddAbove_gaussianDirac_l2SqRisk N
  have hrisk_nonneg : 0 ≤ otMinimaxRiskL2 M := by
    refine le_csInf ?_ ?_
    · refine ⟨sSup {E : ℝ | ∃ T₀ : 𝒯,
          E = ∫ sample, l2IntervalDist Q zeroIntervalMap T₀.1 ∂(M.sampleLaw T₀)},
        fun _ ↦ zeroIntervalMap, fun _ ↦ hTconst, fun _ ↦ measurable_const,
        fun _ ↦ measurable_const, rfl⟩
    · rintro R ⟨est, _, _, _, rfl⟩
      exact (integral_nonneg fun _ ↦ l2IntervalDist_nonneg _ _ _).trans
        (le_csSup (hbdd_l2 est) ⟨⟨zeroIntervalMap, hTconst⟩, rfl⟩)
  refine le_csInf ?_ ?_
  · refine ⟨sSup {E : ℝ | ∃ T₀ : 𝒯,
        E = ∫ sample, l2IntervalDist Q zeroIntervalMap T₀.1 ^ 2 ∂(M.sampleLaw T₀)},
      fun _ ↦ zeroIntervalMap, fun _ ↦ hTconst, fun _ ↦ measurable_const,
      fun _ ↦ measurable_const, rfl⟩
  · rintro R ⟨est, hest_mem, hest_meas, hest_l2, rfl⟩
    let R₁ : ℝ := sSup {E : ℝ | ∃ T₀ : 𝒯,
      E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ∂(M.sampleLaw T₀)}
    have hR₁_ge : otMinimaxRiskL2 M ≤ R₁ :=
      csInf_le ⟨0, by
        rintro R' ⟨est', _, _, _, rfl⟩
        exact (integral_nonneg fun _ ↦ l2IntervalDist_nonneg _ _ _).trans
          (le_csSup (hbdd_l2 est') ⟨⟨zeroIntervalMap, hTconst⟩, rfl⟩)⟩
        ⟨est, hest_mem, hest_meas, hest_l2, rfl⟩
    have hR₁_sq_le : R₁ ^ 2 ≤ sSup {E : ℝ | ∃ T₀ : 𝒯,
        E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)} := by
      have hne_set : {E : ℝ | ∃ T₀ : 𝒯,
          E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ∂(M.sampleLaw T₀)}.Nonempty :=
        ⟨_, ⟨zeroIntervalMap, hTconst⟩, rfl⟩
      have hR₁_nonneg : 0 ≤ R₁ := hrisk_nonneg.trans hR₁_ge
      have hsqrt_le : R₁ ≤ Real.sqrt (sSup {E : ℝ | ∃ T₀ : 𝒯,
          E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)}) := by
        refine csSup_le hne_set ?_
        rintro _ ⟨T₀, rfl⟩
        have := M.isProb_sampleLaw T₀
        let X : (Fin N → RegressorSpace 0 1 × ResponseSpace) → ℝ :=
          fun s ↦ l2IntervalDist Q (est s) T₀.1
        have hX_int : Integrable X (M.sampleLaw T₀) :=
          Integrable.of_bound (hest_l2 T₀.1).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun s ↦ by
              rw [Real.norm_of_nonneg (l2IntervalDist_nonneg _ _ _)]
              exact hdist_le_one _ _)
        have hX2_int : Integrable (fun s ↦ X s ^ 2) (M.sampleLaw T₀) :=
          Integrable.of_bound ((hest_l2 T₀.1).pow_const 2).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun s ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have h1 := l2IntervalDist_nonneg Q (est s) T₀.1
              have h2 := hdist_le_one (est s) T₀.1
              nlinarith)
        let m : ℝ := ∫ s, X s ∂(M.sampleLaw T₀)
        have hjensen : m ^ 2 ≤ ∫ s, X s ^ 2 ∂(M.sampleLaw T₀) := by
          have hvar_nn : 0 ≤ ∫ s, (X s - m) ^ 2 ∂(M.sampleLaw T₀) :=
            integral_nonneg fun _ ↦ sq_nonneg _
          have hexp : (fun s ↦ (X s - m) ^ 2) = fun s ↦ (X s ^ 2 - 2 * m * X s) + m ^ 2 := by
            ext s; ring
          have hsub_int : Integrable (fun s ↦ X s ^ 2 - 2 * m * X s) (M.sampleLaw T₀) :=
            hX2_int.sub (hX_int.const_mul (2 * m))
          rw [hexp, integral_add hsub_int (integrable_const _),
            integral_sub hX2_int (hX_int.const_mul (2 * m)), integral_const_mul,
            integral_const] at hvar_nn
          simp only [probReal_univ, one_smul] at hvar_nn
          change 0 ≤ (∫ s, X s ^ 2 ∂M.sampleLaw T₀) - 2 * m * m + m ^ 2 at hvar_nn
          linarith
        have hle_sup : ∫ s, X s ^ 2 ∂(M.sampleLaw T₀) ≤
            sSup {E : ℝ | ∃ T₀ : 𝒯,
              E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)} :=
          le_csSup (hbdd_sq est) ⟨T₀, rfl⟩
        calc m ≤ Real.sqrt (m ^ 2) := by
              dsimp only [m]
              exact (Real.sqrt_sq (integral_nonneg fun _ ↦ l2IntervalDist_nonneg _ _ _)).symm.le
          _ ≤ Real.sqrt (sSup {E : ℝ | ∃ T₀ : 𝒯,
              E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)}) :=
              Real.sqrt_le_sqrt (hjensen.trans hle_sup)
      calc R₁ ^ 2 ≤ (Real.sqrt (sSup {E : ℝ | ∃ T₀ : 𝒯,
              E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)})) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg hR₁_nonneg, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact hsqrt_le)
        _ = sSup {E : ℝ | ∃ T₀ : 𝒯,
              E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)} :=
            Real.sq_sqrt ((integral_nonneg fun _ ↦ sq_nonneg _).trans
              (le_csSup (hbdd_sq est) ⟨⟨zeroIntervalMap, hTconst⟩, rfl⟩))
    exact (sq_le_sq.mpr (by
      rw [abs_of_nonneg hrisk_nonneg, abs_of_nonneg (hrisk_nonneg.trans hR₁_ge)]
      exact hR₁_ge)).trans hR₁_sq_le

/-- **Theorem 3.1 (, squared-$L^2(Q)$ minimax lower bound)**: there exists a
universal constant $c > 0$ such that for all sample sizes $N \ge 1$, the squared-$L^2(Q)$
minimax risk of optimal transport distributional regression on `gaussianDiracOTLaw N` satisfies
$$c\,N^{-2/3} \le \inf_{\hat{T}_N} \sup_{T_0 \in \mathcal{T}}
  \mathbb{E}_{T_0}\big[\|\hat{T}_N - T_0\|_{L^2(Q)}^2\big].$$ -/
theorem exists_const_le_otMinimaxRiskL2Sq_gaussianDirac :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ}, 1 ≤ N →
      c * (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ otMinimaxRiskL2Sq (gaussianDiracOTLaw N) := by
  obtain ⟨c₁, hc₁, hlower⟩ := exists_const_le_otMinimaxRiskL2_gaussianDirac
  refine ⟨c₁ ^ 2, sq_pos_of_pos hc₁, fun {N} hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hN_pos.le]
    norm_num
  calc c₁ ^ 2 * (N : ℝ) ^ (-(2 / 3 : ℝ))
      = (c₁ * (N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by rw [mul_pow, hpow]
    _ ≤ otMinimaxRiskL2 (gaussianDiracOTLaw N) ^ 2 :=
        sq_le_sq.mpr (by
          have h1 : 0 ≤ c₁ * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
          have h2 : 0 ≤ otMinimaxRiskL2 (gaussianDiracOTLaw N) :=
            h1.trans (hlower hN)
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
          exact hlower hN)
    _ ≤ otMinimaxRiskL2Sq (gaussianDiracOTLaw N) :=
        sq_otMinimaxRiskL2_le_otMinimaxRiskL2Sq_gaussianDirac N

/-- **Positive submodel minimax optimality of the Fréchet least-squares estimator ($L^2(Q)$)**:
proves positive minimax optimality of `diracFrechetLSEstimator N` on the Gaussian-shifted Dirac
submodel `gaussianDiracOTLaw N` (where Theorem 3.1's lower bound holds): it is measurable, lies
in $\mathcal{T}$, satisfies `IsFrechetLSEstimator` on all Dirac sample pairs and almost surely
under `(gaussianDiracOTLaw N).sampleLaw T₀` (alongside general existence `exists_frechetLSEstimator`
on `unitIntervalUniform`), and attains the optimal $N^{-1/3}$ $L^2(Q)$ minimax rate. Literal
Corollary 3.2 (`paper.tex:210–212`, `arXiv:2206.01447v1`) under bare `AssumptionNoise` without
compact-range or higher-moment bounds (`paper.tex:187–192`) is formally refuted in
`HeavyTailCounterexample.lean` (Case 2). -/
theorem frechetLS_minimax_optimal :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ N sample, diracFrechetLSEstimator N sample ∈
        optimalTransportMapSet 0 1 (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)) ∧
      (∀ N x, Measurable fun sample ↦ diracFrechetLSEstimator N sample x) ∧
      (∀ N T₀, ∀ᵐ sample ∂((gaussianDiracOTLaw N).sampleLaw T₀),
        @IsFrechetLSEstimator 0 1 N
          (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
          (fun i ↦ (sample i).1) (fun i ↦ (sample i).2)
          (diracFrechetLSEstimator N sample)) ∧
      ∀ {N : ℕ}, 1 ≤ N →
        c * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ otMinimaxRiskL2 (gaussianDiracOTLaw N) ∧
        otMinimaxRiskL2 (gaussianDiracOTLaw N) ≤
          sSup {E : ℝ | ∃ T₀ : optimalTransportMapSet 0 1
              (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw),
            E = ∫ sample, l2IntervalDist
              (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
              (diracFrechetLSEstimator N sample) T₀.1
              ∂((gaussianDiracOTLaw N).sampleLaw T₀)} ∧
        sSup {E : ℝ | ∃ T₀ : optimalTransportMapSet 0 1
            (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw),
          E = ∫ sample, l2IntervalDist
            (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
            (diracFrechetLSEstimator N sample) T₀.1
            ∂((gaussianDiracOTLaw N).sampleLaw T₀)} ≤
          C * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨c, hc, hlower⟩ := exists_const_le_otMinimaxRiskL2_gaussianDirac
  obtain ⟨C, hC, hupper⟩ := diracFrechetLSEstimator_l2Risk_le
  refine ⟨c, C, hc, hC, diracFrechetLSEstimator_mem, diracFrechetLSEstimator_measurable,
    diracFrechetLSEstimator_ae_isFrechetLSEstimator, fun {N} hN ↦ ⟨hlower hN, ?_, ?_⟩⟩
  · refine csInf_le ?_ ?_
    · refine ⟨0, ?_⟩
      rintro R' ⟨est', _, _, _, rfl⟩
      exact (integral_nonneg fun _ ↦ l2IntervalDist_nonneg _ _ _).trans
        (le_csSup (bddAbove_gaussianDirac_l2Risk N est')
          ⟨⟨zeroIntervalMap, zeroIntervalMap_mem_optimalTransportMapSet N⟩, rfl⟩)
    · exact ⟨diracFrechetLSEstimator N, diracFrechetLSEstimator_mem N,
        diracFrechetLSEstimator_measurable N, diracFrechetLSEstimator_l2_measurable N, rfl⟩
  · refine csSup_le ⟨_, ⟨zeroIntervalMap, zeroIntervalMap_mem_optimalTransportMapSet N⟩, rfl⟩ ?_
    rintro _ ⟨T₀, rfl⟩
    exact hupper hN T₀

/-- **Positive submodel minimax optimality of the Fréchet least-squares estimator
(squared-$L^2(Q)$)**: proves positive minimax optimality of `diracFrechetLSEstimator N` on the
Gaussian-shifted Dirac submodel `gaussianDiracOTLaw N` (where Theorem 3.1's lower bound holds),
attaining the optimal $N^{-2/3}$ squared-$L^2(Q)$ minimax rate (alongside general existence
`exists_frechetLSEstimator` on `unitIntervalUniform`). Literal Corollary 3.2
(`paper.tex:210–212`, `arXiv:2206.01447v1`) under bare `AssumptionNoise` without compact-range or
higher-moment bounds (`paper.tex:187–192`) is formally refuted in `HeavyTailCounterexample.lean`
(Case 2). -/
theorem frechetLS_minimax_optimal_l2Sq :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {N : ℕ}, 1 ≤ N →
        c * (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ otMinimaxRiskL2Sq (gaussianDiracOTLaw N) ∧
        otMinimaxRiskL2Sq (gaussianDiracOTLaw N) ≤
          sSup {E : ℝ | ∃ T₀ : optimalTransportMapSet 0 1
              (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw),
            E = ∫ sample, l2IntervalDist
              (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
              (diracFrechetLSEstimator N sample) T₀.1 ^ 2
              ∂((gaussianDiracOTLaw N).sampleLaw T₀)} ∧
        sSup {E : ℝ | ∃ T₀ : optimalTransportMapSet 0 1
            (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw),
          E = ∫ sample, l2IntervalDist
            (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
            (diracFrechetLSEstimator N sample) T₀.1 ^ 2
            ∂((gaussianDiracOTLaw N).sampleLaw T₀)} ≤
          C * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨c, hc, hlower⟩ := exists_const_le_otMinimaxRiskL2Sq_gaussianDirac
  obtain ⟨C, hC, hupper⟩ := diracFrechetLSEstimator_l2SqRisk_le
  refine ⟨c, C, hc, hC, fun {N} hN ↦ ⟨hlower hN, ?_, ?_⟩⟩
  · refine csInf_le ?_ ?_
    · refine ⟨0, ?_⟩
      rintro R' ⟨est', _, _, _, rfl⟩
      exact (integral_nonneg fun _ ↦ sq_nonneg _).trans
        (le_csSup (bddAbove_gaussianDirac_l2SqRisk N est')
          ⟨⟨zeroIntervalMap, zeroIntervalMap_mem_optimalTransportMapSet N⟩, rfl⟩)
    · exact ⟨diracFrechetLSEstimator N, diracFrechetLSEstimator_mem N,
        diracFrechetLSEstimator_measurable N, diracFrechetLSEstimator_l2_measurable N, rfl⟩
  · refine csSup_le ⟨_, ⟨zeroIntervalMap, zeroIntervalMap_mem_optimalTransportMapSet N⟩, rfl⟩ ?_
    rintro _ ⟨T₀, rfl⟩
    exact hupper hN T₀

end MainTheorem

/-! ### 4. Witnesses for Formalization Notes -/

section FormalizationNoteWitnesses

private def halfPt : DomainInterval 0 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩

private def clamp01 (x : ℝ) : DomainInterval 0 1 :=
  ⟨max 0 (min 1 x), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩

private lemma measurable_clamp01 : Measurable clamp01 :=
  (measurable_const.max (measurable_const.min measurable_id)).subtype_mk

private lemma clamp01_coe_self (y : DomainInterval 0 1) : clamp01 (y : ℝ) = y := by
  ext
  dsimp only [clamp01]
  rw [min_eq_right y.2.2, max_eq_right y.2.1]

private lemma const_mem_optimalTransportMapSet (Q : Measure (DomainInterval 0 1))
    (c : DomainInterval 0 1) :
    (fun _ : DomainInterval 0 1 ↦ c) ∈ optimalTransportMapSet 0 1 Q := by
  refine ⟨fun _ _ _ ↦ le_rfl, Filter.Eventually.of_forall fun _ ↦ ?_⟩
  have hfun : extendIntervalMap (fun _ : DomainInterval 0 1 ↦ c) = fun _ ↦ (c : ℝ) := by
    ext u
    simp [extendIntervalMap_def]
  rw [hfun]
  exact ⟨(differentiableAt_const _).differentiableWithinAt, by simp⟩

private def noiselessNoise (N : ℕ) : AssumptionNoise 0 1 N Unit where
  prob := Measure.dirac ()
  isProb := MeasureTheory.Measure.dirac.isProbabilityMeasure
  errMap := fun _ _ x ↦ (x : ℝ)
  mono := fun _ _ _ _ hxy ↦ Subtype.coe_le_coe.mpr hxy
  measurable_uncurry := fun _ ↦ continuous_subtype_val.measurable.comp measurable_snd
  indep := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    let f₀ : DomainInterval 0 1 → ℝ := fun x ↦ (x : ℝ)
    by_cases hall : ∀ i ∈ S, f₀ ∈ sets i
    · have hinter : (⋂ i ∈ S, (fun (_ : Unit) ↦ f₀) ⁻¹' sets i) = Set.univ := by
        ext u
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
        exact hall
      have hprod : ∏ i ∈ S, Measure.dirac () ((fun (_ : Unit) ↦ f₀) ⁻¹' sets i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hpre : (fun (_ : Unit) ↦ f₀) ⁻¹' sets i = Set.univ := by
          ext u; simp [hall i hi]
        rw [hpre, measure_univ]
      rw [hinter, measure_univ, hprod]
    · push Not at hall
      obtain ⟨i₀, hi₀S, hxi₀⟩ := hall
      have hinter : (⋂ i ∈ S, (fun (_ : Unit) ↦ f₀) ⁻¹' sets i) = ∅ := by
        ext u
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hxi₀ (h i₀ hi₀S)
      have hzero : Measure.dirac () ((fun (_ : Unit) ↦ f₀) ⁻¹' sets i₀) = 0 := by
        have hpre : (fun (_ : Unit) ↦ f₀) ⁻¹' sets i₀ = ∅ := by
          ext u; simp [hxi₀]
        rw [hpre, measure_empty]
      rw [hinter, measure_empty, Finset.prod_eq_zero hi₀S hzero]
  identDistrib := fun _ _ ↦ rfl
  unbiased := fun _ ↦ Filter.Eventually.of_forall fun x hx ↦ by simp

private lemma pi_dirac_eq_dirac {α : Type*} [MeasurableSpace α] (N : ℕ) (a : α) :
    Measure.pi (fun _ : Fin N ↦ Measure.dirac a) = Measure.dirac (fun _ : Fin N ↦ a) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  by_cases hall : ∀ i : Fin N, a ∈ s i
  · have hmem : (fun _ : Fin N ↦ a) ∈ Set.univ.pi s := Set.mem_univ_pi.mpr hall
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    simp only [hmem, Set.indicator_of_mem, Pi.one_apply]
    refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
    rw [Measure.dirac_apply' _ (hs i)]
    simp [hall i]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hnmem : (fun _ : Fin N ↦ a) ∉ Set.univ.pi s := fun h ↦ hi₀ (h i₀ (Set.mem_univ _))
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    simp only [hnmem, not_false_eq_true, Set.indicator_of_notMem]
    refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
    rw [Measure.dirac_apply' _ (hs i₀)]
    simp [hi₀]

/-- Admissible noiseless point-mass regressor model on the non-degenerate interval
$\Omega = [0, 1]$ with $P_M = \delta_{\delta_{1/2}}$ (so $Q = \delta_{1/2}$) and identity error
maps $T_{\epsilon_i}(x) = x$. -/
def noiselessPointRegressorOTLaw (N : ℕ) : OTRegressionLaw 0 1 N where
  hab := zero_le_one
  regressorLaw := Measure.dirac (diracRegressor halfPt)
  isProb_regressorLaw := MeasureTheory.Measure.dirac.isProbabilityMeasure
  Ω₀ := Unit
  instMeas_Ω₀ := inferInstance
  noise := noiselessNoise N
  domains := fun T₀ ↦
    { hab := zero_le_one
      pairLaw := Measure.dirac (diracRegressor halfPt, diracResponse (T₀.1 halfPt : ℝ))
      isProb_pairLaw := MeasureTheory.Measure.dirac.isProbabilityMeasure
      sampleLaw := Measure.dirac fun _ ↦ (diracRegressor halfPt, diracResponse (T₀.1 halfPt : ℝ))
      sampleLaw_eq := (pi_dirac_eq_dirac N
        (diracRegressor halfPt, diracResponse (T₀.1 halfPt : ℝ))).symm }
  sampleLaw_eq := fun T₀ ↦ by
    dsimp only
    let F : (Fin N → RegressorSpace 0 1) × Unit →
        Fin N → RegressorSpace 0 1 × ResponseSpace :=
      fun p i ↦ (p.1 i, pushforwardMonotoneError ((noiselessNoise N).mono i p.2)
        (pushforwardRegressor T₀.2 (p.1 i)))
    have hF : Measurable F := measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        (((noiselessNoise N).measurable_pushforwardMonotoneError i).comp
          (measurable_snd.prodMk ((measurable_pushforwardRegressor T₀.2).comp
            ((measurable_pi_apply i).comp measurable_fst))))
    rw [pi_dirac_eq_dirac N (diracRegressor halfPt)]
    change Measure.dirac (fun _ : Fin N ↦
        (diracRegressor halfPt, diracResponse (T₀.1 halfPt : ℝ))) =
      Measure.map F ((Measure.dirac (fun _ : Fin N ↦ diracRegressor halfPt)).prod
        (Measure.dirac ()))
    rw [Measure.dirac_prod_dirac, Measure.map_dirac' hF]
    congr 1
    funext i
    refine Prod.ext rfl ?_
    dsimp only [F]
    rw [pushforwardRegressor_dirac T₀.2 halfPt, pushforwardMonotoneError_dirac]
    rfl

/-- **Formalization note witness 1 (submodel supremum requirement)**: on the admissible
noiseless point-regressor model `noiselessPointRegressorOTLaw N` on the non-degenerate interval
$\Omega = [0, 1]$, the minimax risk vanishes identically ($0 < N^{-1/3}$ for all $N \ge 1$),
confirming that the lower bound requires taking a supremum over admissible models $P$ (or
restricting to a submodel such as `gaussianDiracOTLaw N`). -/
theorem otMinimaxRiskL2Sq_noiselessPointRegressor_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    otMinimaxRiskL2Sq (noiselessPointRegressorOTLaw N) = 0 ∧
      otMinimaxRiskL2Sq (noiselessPointRegressorOTLaw N) < (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  let M := noiselessPointRegressorOTLaw N
  let Q := avgRegressorMeasure M.regressorLaw
  let 𝒯 := optimalTransportMapSet 0 1 Q
  have hQ : Q = Measure.dirac halfPt := by
    ext A hA
    change avgRegressorMeasure (Measure.dirac (diracRegressor halfPt)) A = Measure.dirac halfPt A
    have hm : Measurable fun μ : RegressorSpace 0 1 ↦
        ((μ : ProbabilityMeasure (DomainInterval 0 1)) : Measure (DomainInterval 0 1)) A :=
      (Measure.measurable_coe hA).comp
        (measurable_subtype_coe.comp TauCeti.WassersteinSpace.measurable_toProbabilityMeasure)
    rw [avgRegressorMeasure_apply _ hA, lintegral_dirac' (diracRegressor halfPt) hm]
    simp [coe_diracRegressor]
  let est_pt : (Fin N → RegressorSpace 0 1 × ResponseSpace) →
      DomainInterval 0 1 → DomainInterval 0 1 :=
    fun sample _ ↦ clamp01 (diracUnembedSample N sample ⟨0, hN⟩).2
  have hest_mem : ∀ sample, est_pt sample ∈ 𝒯 := fun sample ↦
    const_mem_optimalTransportMapSet Q _
  have hest_meas : ∀ x, Measurable fun sample ↦ est_pt sample x := fun _ ↦
    measurable_clamp01.comp
      (measurable_snd.comp
        ((measurable_pi_apply (⟨0, hN⟩ : Fin N)).comp (measurable_diracUnembedSample N)))
  have hl2_dirac : ∀ T₁ T₂ : DomainInterval 0 1 → DomainInterval 0 1,
      l2IntervalDist Q T₁ T₂ = √(((T₁ halfPt : ℝ) - (T₂ halfPt : ℝ)) ^ 2) := fun T₁ T₂ ↦ by
    rw [hQ, l2IntervalDist_def, integral_dirac]
  have hest_l2 : ∀ T₀ : DomainInterval 0 1 → DomainInterval 0 1,
      Measurable fun sample ↦ l2IntervalDist Q (est_pt sample) T₀ := fun T₀ ↦ by
    simp_rw [hl2_dirac]
    exact (((continuous_subtype_val.measurable.comp (hest_meas halfPt)).sub
      measurable_const).pow_const 2).sqrt
  have hdist_sq_le_one : ∀ T₁ T₂ : DomainInterval 0 1 → DomainInterval 0 1,
      l2IntervalDist Q T₁ T₂ ^ 2 ≤ 1 := fun T₁ T₂ ↦ by
    rw [hl2_dirac, Real.sq_sqrt (sq_nonneg _)]
    have h1 : (0 : ℝ) ≤ (T₁ halfPt : ℝ) := (T₁ halfPt).2.1
    have h2 : (T₁ halfPt : ℝ) ≤ 1 := (T₁ halfPt).2.2
    have h3 : (0 : ℝ) ≤ (T₂ halfPt : ℝ) := (T₂ halfPt).2.1
    have h4 : (T₂ halfPt : ℝ) ≤ 1 := (T₂ halfPt).2.2
    nlinarith
  have hbdd : ∀ est : (Fin N → RegressorSpace 0 1 × ResponseSpace) →
      DomainInterval 0 1 → DomainInterval 0 1,
      BddAbove {E : ℝ | ∃ T₀ : 𝒯,
        E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)} := by
    intro est
    refine ⟨1, ?_⟩
    rintro _ ⟨T₀, rfl⟩
    have := M.isProb_sampleLaw T₀
    calc ∫ sample, l2IntervalDist Q (est sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)
        ≤ ∫ _sample, (1 : ℝ) ∂(M.sampleLaw T₀) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const 1) (Filter.Eventually.of_forall fun s ↦ hdist_sq_le_one _ _)
      _ = 1 := by simp
  let T_wit : 𝒯 := ⟨fun _ ↦ halfPt, const_mem_optimalTransportMapSet Q halfPt⟩
  have hint_pt_zero : ∀ T₀ : 𝒯,
      ∫ sample, l2IntervalDist Q (est_pt sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀) = 0 := by
    intro T₀
    let s₀ : Fin N → RegressorSpace 0 1 × ResponseSpace :=
      fun _ ↦ (diracRegressor halfPt, diracResponse (T₀.1 halfPt : ℝ))
    have hs₀_eq : s₀ = diracSampleEmbed N (fun _ ↦ (halfPt, (T₀.1 halfPt : ℝ))) := rfl
    have hsample_eq : M.sampleLaw T₀ = Measure.dirac s₀ := rfl
    have hsm : StronglyMeasurable fun sample ↦ l2IntervalDist Q (est_pt sample) T₀.1 ^ 2 :=
      ((hest_l2 T₀.1).pow_const 2).stronglyMeasurable
    rw [hsample_eq, integral_dirac' _ s₀ hsm, hl2_dirac, Real.sq_sqrt (sq_nonneg _)]
    have hest_at : est_pt s₀ halfPt = T₀.1 halfPt := by
      dsimp only [est_pt]
      rw [hs₀_eq, diracUnembedSample_diracSampleEmbed]
      exact clamp01_coe_self (T₀.1 halfPt)
    rw [hest_at, sub_self, zero_pow two_ne_zero]
  let S_risk : Set ℝ := {R : ℝ | ∃ est : (Fin N → RegressorSpace 0 1 × ResponseSpace) →
      DomainInterval 0 1 → DomainInterval 0 1,
    (∀ sample, est sample ∈ 𝒯) ∧
    (∀ x, Measurable fun sample ↦ est sample x) ∧
    (∀ T₀, Measurable fun sample ↦ l2IntervalDist Q (est sample) T₀) ∧
    R = sSup {E : ℝ | ∃ T₀ : 𝒯,
      E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)}}
  have hmem_pt :
      sSup {E : ℝ | ∃ T₀ : 𝒯,
        E = ∫ sample, l2IntervalDist Q (est_pt sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)} ∈ S_risk :=
    ⟨est_pt, hest_mem, hest_meas, hest_l2, rfl⟩
  have hsup_pt :
      sSup {E : ℝ | ∃ T₀ : 𝒯,
        E = ∫ sample, l2IntervalDist Q (est_pt sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)} = 0 := by
    refine le_antisymm (csSup_le ⟨_, ⟨T_wit, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨T₀, rfl⟩
      exact (hint_pt_zero T₀).le
    · exact (hint_pt_zero T_wit).ge.trans (le_csSup (hbdd est_pt) ⟨T_wit, rfl⟩)
  have hnonneg_mem : ∀ R ∈ S_risk, 0 ≤ R := by
    rintro R ⟨est, _, _, _, rfl⟩
    exact (integral_nonneg fun _ ↦ sq_nonneg _).trans (le_csSup (hbdd est) ⟨T_wit, rfl⟩)
  have hrisk_zero : otMinimaxRiskL2Sq M = 0 :=
    le_antisymm ((csInf_le ⟨0, hnonneg_mem⟩ hmem_pt).trans_eq hsup_pt)
      (le_csInf ⟨_, hmem_pt⟩ hnonneg_mem)
  refine ⟨hrisk_zero, ?_⟩
  rw [hrisk_zero]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _

/-- **Formalization note witness 2 (multiplicative constant at $N = 1$)**: at $N = 1$ on
`gaussianDiracOTLaw 1`, the constant midpoint estimator $\hat{T}_1 \equiv 1/2$ achieves worst-case
squared-$L^2(Q)$ risk at most $1/4 < 1 = 1^{-1/3}$, showing that a positive universal constant
$c > 0$ is necessary. -/
theorem otMinimaxRiskL2Sq_one_le_quarter :
    otMinimaxRiskL2Sq (gaussianDiracOTLaw 1) ≤ 1 / 4 ∧
      otMinimaxRiskL2Sq (gaussianDiracOTLaw 1) < (1 : ℝ) ^ (-(1 / 3 : ℝ)) := by
  let M := gaussianDiracOTLaw 1
  let Q := avgRegressorMeasure M.regressorLaw
  let 𝒯 := optimalTransportMapSet 0 1 Q
  have hQ : Q = unitIntervalUniform := avgRegressorMeasure_diracUniformRegressorLaw
  let Thalf : DomainInterval 0 1 → DomainInterval 0 1 := fun _ ↦ halfPt
  have hThalf : Thalf ∈ 𝒯 := const_mem_optimalTransportMapSet Q halfPt
  have hle_quarter : otMinimaxRiskL2Sq M ≤ 1 / 4 := by
    refine csInf_le_of_le ?_ ⟨fun _ ↦ Thalf, fun _ ↦ hThalf, fun _ ↦ measurable_const,
      fun _ ↦ measurable_const, rfl⟩ ?_
    · refine ⟨0, ?_⟩
      rintro R' ⟨est', _, _, _, rfl⟩
      exact (integral_nonneg fun _ ↦ sq_nonneg _).trans
        (le_csSup (bddAbove_gaussianDirac_l2SqRisk 1 est') ⟨⟨Thalf, hThalf⟩, rfl⟩)
    · have hne_sq : {E : ℝ | ∃ T₀ : 𝒯,
          E = ∫ sample, l2IntervalDist Q Thalf T₀.1 ^ 2 ∂(M.sampleLaw T₀)}.Nonempty :=
        ⟨_, ⟨Thalf, hThalf⟩, rfl⟩
      refine csSup_le hne_sq ?_
      rintro _ ⟨T₀, rfl⟩
      have := M.isProb_sampleLaw T₀
      have hdist_sq : l2IntervalDist Q Thalf T₀.1 ^ 2 ≤ 1 / 4 := by
        rw [hQ, l2IntervalDist_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        calc ∫ x, ((Thalf x : ℝ) - (T₀.1 x : ℝ)) ^ 2 ∂unitIntervalUniform
            ≤ ∫ _x, (1 / 4 : ℝ) ∂unitIntervalUniform := by
              refine integral_mono_of_nonneg
                (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
                (integrable_const _)
                (Filter.Eventually.of_forall fun x ↦ ?_)
              have h1 : (0 : ℝ) ≤ (T₀.1 x : ℝ) := (T₀.1 x).2.1
              have h2 : (T₀.1 x : ℝ) ≤ 1 := (T₀.1 x).2.2
              have hhalf : (Thalf x : ℝ) = 1 / 2 := rfl
              dsimp only
              rw [hhalf]
              nlinarith
          _ = 1 / 4 := by simp
      calc ∫ sample, l2IntervalDist Q Thalf T₀.1 ^ 2 ∂(M.sampleLaw T₀)
          ≤ ∫ _sample, (1 / 4 : ℝ) ∂(M.sampleLaw T₀) :=
            integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
              (integrable_const _)
              (Filter.Eventually.of_forall fun _ ↦ hdist_sq)
        _ = 1 / 4 := by simp
  refine ⟨hle_quarter, ?_⟩
  rw [Real.one_rpow]
  linarith

end FormalizationNoteWitnesses

end Papers.arxiv_2206_01447
