module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.ChaoticExpansion

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Pseudo-Chaotic Expansions and the Vanishing Poisson Measure

Formalizes Section 3 through Corollary 3.10 of Hillairet and Réveillac, *On the chaotic expansion
for counting processes* (`arXiv:2209.01972`), under standard Lean axioms:

- Full-space and truncated pseudo-chaotic expansions (`HasPseudoChaoticExpansion`,
  `HasPseudoChaoticExpansionTM`) and the sets $\mathcal{P}$ (`pseudoChaoticSet`) and
  $\mathcal{P}^{T,M}$ (`pseudoChaoticSetTM`).
- Vanishing Poisson density $L^{T,M}$ (`vanishingDensity`), its chaotic expansion and iterated
  Malliavin derivatives (`tendsto_eLpNorm_vanishingDensity`, `iterDiff_vanishingDensity`), and
  the vanishing Poisson probability measure $\mathbb{Q}^{T,M}$ (`vanishingMeasure`).
- Vanishing $\mathbb{Q}^{T,M}$-expectation on $\mathcal{P}^{T,M}$
  (`integral_vanishingMeasure_eq_zero_of_hasPseudoChaoticExpansionTM`), alternating chaos-kernel
  sum identity (`hasSum_chaosKernel_vanishingDensity`), and bounded-intensity counting processes
  (`boundedCountingTM`, `hasSum_chaosKernel_boundedCountingTM`).

## Main declarations

- `Papers.«arxiv-2209.01972».HasPseudoChaoticExpansion`,
  `Papers.«arxiv-2209.01972».HasPseudoChaoticExpansionTM`,
  `Papers.«arxiv-2209.01972».hasPseudoChaoticExpansionTM_of_memLp`,
  `Papers.«arxiv-2209.01972».pseudoChaoticSet`, `Papers.«arxiv-2209.01972».pseudoChaoticSetTM`.
- `Papers.«arxiv-2209.01972».vanishingDensity`,
  `Papers.«arxiv-2209.01972».vanishingDensity_eq_stochasticExpTM`,
  `Papers.«arxiv-2209.01972».tendsto_eLpNorm_vanishingDensity`,
  `Papers.«arxiv-2209.01972».tendsto_eLpNorm_vanishingDensity_wienerItoInt`,
  `Papers.«arxiv-2209.01972».integral_vanishingDensity`,
  `Papers.«arxiv-2209.01972».memL2TM_vanishingDensity`,
  `Papers.«arxiv-2209.01972».iterDiff_vanishingDensity`,
  `Papers.«arxiv-2209.01972».vanishingMeasure`,
  `Papers.«arxiv-2209.01972».instIsProbabilityMeasureVanishingMeasure`,
  `Papers.«arxiv-2209.01972».integral_vanishingMeasure_eq`,
  `Papers.«arxiv-2209.01972».lintegral_canonN_TM_vanishingMeasure_eq_zero`.
- `Papers.«arxiv-2209.01972».integral_vanishingDensity_mul_factorialIntTM_eq_zero`,
  `Papers.«arxiv-2209.01972».integral_vanishingMeasure_eq_zero_of_hasPseudoChaoticExpansionTM`,
  `Papers.«arxiv-2209.01972».hasSum_chaosKernel_rectMeasureTM_vanishingDensity`,
  `Papers.«arxiv-2209.01972».hasSum_chaosKernel_vanishingDensity`.
- `Papers.«arxiv-2209.01972».boundedCountingTM`,
  `Papers.«arxiv-2209.01972».boundedCountingTM_eq_tsum_pts`,
  `Papers.«arxiv-2209.01972».measurable_boundedCountingTM`,
  `Papers.«arxiv-2209.01972».memLp_boundedCountingTM_two`,
  `Papers.«arxiv-2209.01972».memL2TM_boundedCountingTM`,
  `Papers.«arxiv-2209.01972».tendsto_eLpNorm_boundedCountingTM`,
  `Papers.«arxiv-2209.01972».hasSum_chaosKernel_rectMeasureTM_boundedCountingTM`,
  `Papers.«arxiv-2209.01972».hasSum_chaosKernel_boundedCountingTM_of_memL2TM`,
  `Papers.«arxiv-2209.01972».hasSum_chaosKernel_boundedCountingTM`.

## Source correspondence

- `main.tex` (`\label{section:pseudochaotic}`):
  - `\label{eq:pseudo}`, `\label{eq:definitionpseudochaotic}`, `\label{eq:psueudochaoticTM}`,
    `\label{eq:setofpseudo}` (`main.tex:407-445`): `HasPseudoChaoticExpansion`,
    `HasPseudoChaoticExpansionTM`, `hasPseudoChaoticExpansionTM_of_memLp`,
    `pseudoChaoticSet`, `pseudoChaoticSetTM`.
  - `\label{definition:truncatedstuffbis}`, `\label{eq:L}`, `\label{eq:derivL}`
    (`main.tex:452-473`): `vanishingDensity`, `vanishingDensity_eq_stochasticExpTM`,
    `tendsto_eLpNorm_vanishingDensity`, `integral_vanishingDensity`, `iterDiff_vanishingDensity`,
    `vanishingMeasure`, `integral_vanishingMeasure_eq`,
    `lintegral_canonN_TM_vanishingMeasure_eq_zero`.
  - `\label{prop:degatsQTM}` & `\label{th:countingexpectation}` (`main.tex:495-515`):
    `integral_vanishingDensity_mul_factorialIntTM_eq_zero`,
    `integral_vanishingMeasure_eq_zero_of_hasPseudoChaoticExpansionTM`,
    `hasSum_chaosKernel_rectMeasureTM_vanishingDensity`, `hasSum_chaosKernel_vanishingDensity`.
  - `\label{eq:counting}`, `\label{eq:chaostemp}`, `\label{cor:expectcounting}`
    (`main.tex:533-561`): `boundedCountingTM`, `boundedCountingTM_eq_tsum_pts`,
    `memL2TM_boundedCountingTM`, `tendsto_eLpNorm_boundedCountingTM`,
    `hasSum_chaosKernel_rectMeasureTM_boundedCountingTM`, `hasSum_chaosKernel_boundedCountingTM`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Pseudo-Chaotic Expansions -/

/-- Pseudo-chaotic expansion of $F \in L^2(\mathbb{P})$ with respect to $N$:
$F = \sum_{j=1}^{+\infty} \frac{1}{j!} \int_{\Delta_j} g_j(x) N(dx)$ in $L^2(\mathbb{P})$. -/
def HasPseudoChaoticExpansion (F : ConfigX → ℝ) (g : ∀ j : ℕ, (Fin j → SpaceX) → ℝ) : Prop :=
  Measurable F ∧ MemLp F 2 poissonP ∧
    (∀ j, 1 ≤ j → IsSymmetricFun (g j) ∧ Measurable (g j) ∧
      MemLp (g j) 2 (spaceMeasure j) ∧ MemLp (factorialInt j (g j)) 2 poissonP) ∧
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F ω -
      ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * factorialInt j (g j) ω) 2 poissonP)
      atTop (𝓝 0)
@[simp, grind =] theorem hasPseudoChaoticExpansion_iff (F : ConfigX → ℝ)
    (g : ∀ j : ℕ, (Fin j → SpaceX) → ℝ) : HasPseudoChaoticExpansion F g ↔
      Measurable F ∧ MemLp F 2 poissonP ∧
        (∀ j, 1 ≤ j → IsSymmetricFun (g j) ∧ Measurable (g j) ∧
          MemLp (g j) 2 (spaceMeasure j) ∧ MemLp (factorialInt j (g j)) 2 poissonP) ∧
        Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F ω -
          ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * factorialInt j (g j) ω) 2 poissonP)
          atTop (𝓝 0) := Iff.rfl

/-- Pseudo-chaotic expansion of $F \in L^{2,T,M}(\Omega)$ with respect to $N^{T,M}$:
$F = \sum_{j=1}^{+\infty} \frac{1}{j!} \int_{\Delta_j^{T,M}} g_j(x) N(dx)$ in $L^2(\mathbb{P})$. -/
def HasPseudoChaoticExpansionTM (T M : ℝ≥0) (F : ConfigX → ℝ)
    (g : ∀ j : ℕ, (Fin j → SpaceX) → ℝ) : Prop :=
  MemL2TM T M F ∧
    (∀ j, 1 ≤ j → IsSymmetricFun (g j) ∧ Measurable (g j) ∧
      MemLp (g j) 2 (rectMeasureTM T M j)) ∧
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F ω -
      ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * factorialIntTM T M j (g j) ω) 2 poissonP)
      atTop (𝓝 0)
@[simp, grind =] theorem hasPseudoChaoticExpansionTM_iff (T M : ℝ≥0) (F : ConfigX → ℝ)
    (g : ∀ j : ℕ, (Fin j → SpaceX) → ℝ) : HasPseudoChaoticExpansionTM T M F g ↔
      MemL2TM T M F ∧
        (∀ j, 1 ≤ j → IsSymmetricFun (g j) ∧ Measurable (g j) ∧
          MemLp (g j) 2 (rectMeasureTM T M j)) ∧
        Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F ω -
          ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * factorialIntTM T M j (g j) ω) 2 poissonP)
          atTop (𝓝 0) := Iff.rfl

private lemma ae_eq_zero_of_integral_sq_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) (h0 : (∫ x, (f x) ^ 2 ∂μ) = 0) : f =ᵐ[μ] 0 :=
  ((integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    hf.integrable_sq).mp h0).mono fun _ hx ↦ sq_eq_zero_iff.mp hx

/-- Any $F \in L^2(\mathbb{P})$ admitting an $L^2(\mathbb{P})$-convergent expansion in
`factorialIntTM T M j (g j)` belongs to $L^{2,T,M}(\Omega)$ and satisfies
`HasPseudoChaoticExpansionTM T M F g`. -/
theorem hasPseudoChaoticExpansionTM_of_memLp (T M : ℝ≥0) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP) {g : ∀ j : ℕ, (Fin j → SpaceX) → ℝ}
    (hg_prop : ∀ j, 1 ≤ j → IsSymmetricFun (g j) ∧ Measurable (g j) ∧
      MemLp (g j) 2 (rectMeasureTM T M j))
    (hconv : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F ω -
      ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * factorialIntTM T M j (g j) ω) 2 poissonP)
      atTop (𝓝 0)) : HasPseudoChaoticExpansionTM T M F g := by
  let S (N : ℕ) (ω : ConfigX) : ℝ :=
    ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * factorialIntTM T M j (g j) ω
  have hS_meas : ∀ N, Measurable (S N) := fun N ↦ Finset.measurable_sum _ fun j hj ↦
    measurable_const.mul (measurable_factorialIntTM T M j (hg_prop j (Finset.mem_Icc.mp hj).1).2.1)
  have hS_lp : ∀ N, MemLp (S N) 2 poissonP := fun N ↦ memLp_finsetSum _ fun j hj ↦
    (memLp_factorialIntTM_two T M j (hg_prop j (Finset.mem_Icc.mp hj).1).2.1
      (hg_prop j (Finset.mem_Icc.mp hj).1).2.2).const_mul _
  have hS_win : ∀ N ω, S N (ω.window (rectTM T M)) = S N ω := fun N ω ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [factorialIntTM_window]
  have hae_int : ∀ k : ℕ,
      wienerItoIntTM T M k (chaosKernel k F) =ᵐ[poissonP] wienerItoInt k (chaosKernel k F) := by
    intro k
    let ψ : (Fin k → SpaceX) → ℝ := truncKernel T M k (chaosKernel k F)
    let φ : (Fin k → SpaceX) → ℝ := fun x ↦ chaosKernel k F x - ψ x
    have hψ_symm := isSymmetricFun_truncKernel T M k (isSymmetricFun_chaosKernel k F)
    have hψ_meas := measurable_truncKernel T M k (measurable_chaosKernel k hF)
    have hψ_lp : MemLp ψ 2 (spaceMeasure k) := by
      dsimp only [ψ]; rw [truncKernel_def]
      exact MemLp.indicator (measurableSet_rectBox T M k).nullMeasurableSet
        (memLp_chaosKernel_two k hF hF2)
    have hφ_symm : IsSymmetricFun φ := isSymmetricFun_iff.mpr fun σ x ↦ by
      dsimp only [φ, ψ]; rw [(isSymmetricFun_iff.mp (isSymmetricFun_chaosKernel k F)) σ x,
        (isSymmetricFun_iff.mp hψ_symm) σ x]
    have hφ_meas : Measurable φ := (measurable_chaosKernel k hF).sub hψ_meas
    have hφ_lp : MemLp φ 2 (spaceMeasure k) := (memLp_chaosKernel_two k hF hF2).sub hψ_lp
    have hz : ∀ N : ℕ, (∫ ω, S N ω * wienerItoInt k φ ω ∂poissonP) = 0 := fun N ↦ by
      rw [← generalized_malliavin_ibp_chaosKernel k hφ_symm hφ_meas hφ_lp (hS_meas N) (hS_lp N)]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ rectBox T M k
      · simp [φ, ψ, truncKernel_apply, hx]
      · have hx' : ∃ i, x i ∉ rectTM T M := by simpa [mem_rectBox_iff] using hx
        refine mul_eq_zero_of_right _ (by rw [chaosKernel_apply]; simp_rw [
          iterDiff_eq_zero_of_window_invariant (hS_win N) x hx']; simp)
    have ht := tendsto_integral_mul_of_eLpNorm_two hS_lp hF2
      (by refine hconv.congr fun N ↦ ?_; rw [← eLpNorm_neg]
          exact eLpNorm_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [S, Pi.neg_apply]))
      (fun _ ↦ memLp_wienerItoInt_two k hφ_symm hφ_meas hφ_lp)
      (memLp_wienerItoInt_two k hφ_symm hφ_meas hφ_lp) (by simp)
    simp_rw [hz] at ht
    have hφ_ae0 : φ =ᵐ[spaceMeasure k] 0 := ae_eq_zero_of_integral_sq_eq_zero hφ_lp (by
      rw [← show (∫ x, φ x * chaosKernel k F x ∂spaceMeasure k) = 0 from by
        rw [generalized_malliavin_ibp_chaosKernel k hφ_symm hφ_meas hφ_lp hF hF2]
        exact tendsto_nhds_unique ht tendsto_const_nhds]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ rectBox T M k <;> simp [φ, ψ, truncKernel_apply, hx, sq])
    have hAB_ae : ∀ n : ℕ,
        wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) k (chaosKernel k F) =ᵐ[poissonP]
          wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) k ψ := fun n ↦ by
      have hφ_rect := memLp_rectMeasureTM_of_spaceMeasure (n : ℝ≥0) (n : ℝ≥0) k hφ_lp
      filter_upwards [wienerItoIntTM_sub_ae (n : ℝ≥0) (n : ℝ≥0) k
        ((memLp_rectMeasureTM_of_spaceMeasure _ _ k
          (memLp_chaosKernel_two k hF hF2)).integrable one_le_two)
        ((memLp_rectMeasureTM_of_spaceMeasure _ _ k hψ_lp).integrable one_le_two),
        ae_eq_zero_of_integral_sq_eq_zero (memLp_wienerItoIntTM_two _ _ k hφ_meas hφ_rect) (by
          rw [integral_sq_wienerItoIntTM _ _ k hφ_symm hφ_meas hφ_rect,
            show (∫ x, (φ x) ^ 2 ∂rectMeasureTM (n : ℝ≥0) (n : ℝ≥0) k) = 0 from by
              refine integral_eq_zero_of_ae ?_; rw [rectMeasureTM_eq_restrict_rectBox]
              filter_upwards [ae_restrict_of_ae hφ_ae0] with x hx; simp [hx], mul_zero])]
        with ω h1 h2
      exact sub_eq_zero.mp (h1.symm.trans h2)
    filter_upwards [ae_tendsto_wienerItoIntTM k (isSymmetricFun_chaosKernel k F)
        (measurable_chaosKernel k hF) (memLp_chaosKernel_two k hF hF2),
      ae_tendsto_wienerItoIntTM k hψ_symm hψ_meas hψ_lp,
      ae_all_iff.mpr hAB_ae] with ω htF htψ heq_n
    rw [← tendsto_nhds_unique htψ (htF.congr fun n ↦ heq_n n),
      wienerItoInt_eq_wienerItoIntTM_of_support k
        (truncKernel_eq_zero_of_notMem T M k (chaosKernel k F)) ω, wienerItoIntTM_truncKernel_eq]
  refine ⟨?_, hg_prop, hconv⟩; rw [MemL2TM_def]
  refine ⟨hF, hF2, fun j ↦ chaosKernel j F, fun j _ ↦ ⟨isSymmetricFun_chaosKernel j F,
    measurable_chaosKernel j hF,
    memLp_rectMeasureTM_of_spaceMeasure T M j (memLp_chaosKernel_two j hF hF2)⟩, ?_⟩
  refine (chaotic_expansion_L2 hF hF2).congr fun N ↦ eLpNorm_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hae_int] with ω hω
  congr 1; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]

/-- The set $\mathcal{P}$ of random variables in $L^2(\mathbb{P})$ admitting a pseudo-chaotic
expansion with respect to $N$. -/
def pseudoChaoticSet : Set (ConfigX → ℝ) := {F | ∃ g, HasPseudoChaoticExpansion F g}
@[simp, grind =] theorem mem_pseudoChaoticSet_iff (F : ConfigX → ℝ) :
    F ∈ pseudoChaoticSet ↔ ∃ g, HasPseudoChaoticExpansion F g := Iff.rfl

/-- The set $\mathcal{P}^{T,M}$ of random variables in $L^{2,T,M}(\Omega)$ admitting a
pseudo-chaotic expansion with respect to $N^{T,M}$. -/
def pseudoChaoticSetTM (T M : ℝ≥0) : Set (ConfigX → ℝ) :=
  {F | ∃ g, HasPseudoChaoticExpansionTM T M F g}
@[simp, grind =] theorem mem_pseudoChaoticSetTM_iff (T M : ℝ≥0) (F : ConfigX → ℝ) :
    F ∈ pseudoChaoticSetTM T M ↔ ∃ g, HasPseudoChaoticExpansionTM T M F g := Iff.rfl

/-! ### 2. Vanishing Poisson Density $L^{T,M}$ and Measure $\mathbb{Q}^{T,M}$ -/

private abbrev negRectInd (T M : ℝ≥0) (z : SpaceX) : ℝ :=
  - (rectTM T M).indicator (1 : SpaceX → ℝ) z
private lemma measurable_negRectInd (T M : ℝ≥0) : Measurable (negRectInd T M) :=
  (measurable_const.indicator (measurableSet_rectTM T M)).neg
private lemma memLp_negRectInd_two (T M : ℝ≥0) : MemLp (negRectInd T M) 2 lebesgueX := by
  rw [show negRectInd T M = (rectTM T M).indicator (fun _ ↦ (-1 : ℝ)) from funext fun z ↦ by
    by_cases hz : z ∈ rectTM T M <;> simp [negRectInd, hz],
    memLp_indicator_iff_restrict (measurableSet_rectTM T M).nullMeasurableSet]
  have := instIsFiniteMeasureRectRestrict T M; exact memLp_const (-1 : ℝ)
private lemma tensorPow_negRectInd_eq_zero (T M : ℝ≥0) (j : ℕ) (x : Fin j → SpaceX)
    (hx : ∃ i, x i ∉ rectTM T M) : tensorPow (negRectInd T M) j x = 0 :=
  let ⟨i, hi⟩ := hx; tensorPow_apply _ _ _ ▸ Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp [negRectInd, hi])
private lemma memLp_tensorPow_negRectInd (T M : ℝ≥0) (j : ℕ) :
    MemLp (tensorPow (negRectInd T M) j) 2 (rectMeasureTM T M j) :=
  MemLp.of_bound (measurable_tensorPow (measurable_negRectInd T M) j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : ∀ i : Fin j, x i ∈ rectTM T M
      · rw [Real.norm_eq_abs, tensorPow_apply, Finset.abs_prod,
          Finset.prod_eq_one fun i _ ↦ by simp [negRectInd, hx i]]
      · push Not at hx; rw [tensorPow_negRectInd_eq_zero T M j x hx, norm_zero]; norm_num)

private lemma canonN_rectTM_eq_zero_iff (T M : ℝ≥0) (ω : ConfigX) :
    canonN ω (rectTM T M) = 0 ↔ ω.pts ∩ rectTM T M = ∅ := by
  rw [canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M), ENat.toENNReal_eq_zero,
    Set.encard_eq_zero]

/-- Vanishing Poisson Radon–Nikodym density
$L^{T,M}(\omega) := \exp(MT)\,\mathbf{1}_{\{N([0,T]\times[0,M])(\omega) = 0\}}$. -/
def vanishingDensity (T M : ℝ≥0) (ω : ConfigX) : ℝ :=
  Real.exp ((T : ℝ) * (M : ℝ)) * if canonN ω (rectTM T M) = 0 then 1 else 0
@[simp, grind =] theorem vanishingDensity_apply (T M : ℝ≥0) (ω : ConfigX) :
    vanishingDensity T M ω =
      Real.exp ((T : ℝ) * (M : ℝ)) * if canonN ω (rectTM T M) = 0 then 1 else 0 := (rfl)
theorem vanishingDensity_nonneg (T M : ℝ≥0) (ω : ConfigX) : 0 ≤ vanishingDensity T M ω :=
  vanishingDensity_apply T M ω ▸ mul_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num)
theorem vanishingDensity_le (T M : ℝ≥0) (ω : ConfigX) :
    vanishingDensity T M ω ≤ Real.exp ((T : ℝ) * (M : ℝ)) := by
  by_cases h : canonN ω (rectTM T M) = 0 <;> simp [vanishingDensity_apply, h, (Real.exp_pos _).le]
theorem vanishingDensity_eq_zero_of_ne_zero {T M : ℝ≥0} {ω : ConfigX}
    (h : canonN ω (rectTM T M) ≠ 0) : vanishingDensity T M ω = 0 :=
  vanishingDensity_apply T M ω ▸ by simp [h]
theorem vanishingDensity_window (T M : ℝ≥0) (ω : ConfigX) :
    vanishingDensity T M (ω.window (rectTM T M)) = vanishingDensity T M ω := by
  rw [vanishingDensity_apply, vanishingDensity_apply, canonN_def, canonN_def,
    PointConfig.toMeasure_window ω (measurableSet_rectTM T M), Measure.restrict_apply_self]
@[fun_prop] theorem measurable_vanishingDensity (T M : ℝ≥0) :
    Measurable (vanishingDensity T M) := by
  let S : Set ConfigX := {ω | canonN ω (rectTM T M) = 0}
  have hSm : MeasurableSet S := measurableSet_eq_fun
    ((Measure.measurable_coe (measurableSet_rectTM T M)).comp measurable_canonN) measurable_const
  rw [show vanishingDensity T M = S.indicator (fun _ ↦ Real.exp ((T : ℝ) * (M : ℝ))) from
    funext fun ω ↦ by by_cases h : ω ∈ S <;>
      [have h0 : canonN ω (rectTM T M) = 0 := h; have h0 : canonN ω (rectTM T M) ≠ 0 := h] <;>
      simp [vanishingDensity_apply, h, h0]]
  exact measurable_const.indicator hSm
theorem memLp_vanishingDensity_two (T M : ℝ≥0) : MemLp (vanishingDensity T M) 2 poissonP :=
  MemLp.of_bound (measurable_vanishingDensity T M).aestronglyMeasurable
    (Real.exp ((T : ℝ) * (M : ℝ))) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (vanishingDensity_nonneg T M ω)]; exact vanishingDensity_le T M ω)

/-- Identification of $L^{T,M}$ with $\mathcal{E}^{T,M}(-\mathbf{1}_{[0,T]\times[0,M]})$. -/
theorem vanishingDensity_eq_stochasticExpTM (T M : ℝ≥0) (ω : ConfigX) :
    vanishingDensity T M ω =
      stochasticExpTM T M (fun z ↦ - (rectTM T M).indicator (1 : SpaceX → ℝ) z) ω := by
  have hint_eq : (∫ z in rectTM T M, negRectInd T M z ∂lebesgueX) = - ((T : ℝ) * (M : ℝ)) := by
    rw [setIntegral_congr_fun (measurableSet_rectTM T M) (f := negRectInd T M)
      (g := fun _ ↦ (-1 : ℝ)) fun z hz ↦ by simp [negRectInd, hz],
      setIntegral_const, smul_eq_mul, measureReal_def, lebesgueX_rectTM T M,
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]; ring
  let S : Finset SpaceX := (ω.finite_inter (isBounded_rectTM T M)).toFinset
  have hS_iff : S = ∅ ↔ canonN ω (rectTM T M) = 0 := by simp [S, canonN_rectTM_eq_zero_iff]
  have hprod : (∏ z ∈ S, (1 + negRectInd T M z)) =
      if canonN ω (rectTM T M) = 0 then 1 else 0 := by
    by_cases h0 : canonN ω (rectTM T M) = 0
    · simp [h0, hS_iff.mpr h0]
    · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr (mt hS_iff.mp h0)
      have hzR : z ∈ rectTM T M := ((ω.finite_inter (isBounded_rectTM T M)).mem_toFinset.mp hz).2
      simp only [h0, ↓reduceIte]; exact Finset.prod_eq_zero hz (by simp [negRectInd, hzR])
  rw [vanishingDensity_apply, stochasticExpTM_apply]
  dsimp only [negRectInd] at hint_eq hprod; rw [hint_eq, neg_neg, hprod]

/-- **$L^2(\mathbb{P})$ chaotic expansion of $L^{T,M}$** in terms of `wienerItoIntTM`. -/
theorem tendsto_eLpNorm_vanishingDensity (T M : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ vanishingDensity T M ω - (1 +
      ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
        wienerItoIntTM T M j
          (tensorPow (fun z ↦ - (rectTM T M).indicator (1 : SpaceX → ℝ) z) j) ω)) 2 poissonP)
      atTop (𝓝 0) := by
  have hh_bdd : ∃ C : ℝ, ∀ z, |negRectInd T M z| ≤ C := ⟨1, fun z ↦ by
    dsimp only [negRectInd]; rw [abs_neg]; by_cases hz : z ∈ rectTM T M <;> simp [hz]⟩
  refine (tendsto_eLpNorm_stochasticExpTM T M (measurable_negRectInd T M) hh_bdd).congr fun N ↦ ?_
  rw [← eLpNorm_neg]
  exact eLpNorm_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    simp only [Pi.neg_apply, ← vanishingDensity_eq_stochasticExpTM T M ω, neg_sub])

/-- **$L^2(\mathbb{P})$ chaotic expansion of $L^{T,M}$** in terms of full-space `wienerItoInt`. -/
theorem tendsto_eLpNorm_vanishingDensity_wienerItoInt (T M : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ vanishingDensity T M ω - (1 +
      ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
        wienerItoInt j
          (tensorPow (fun z ↦ - (rectTM T M).indicator (1 : SpaceX → ℝ) z) j) ω)) 2 poissonP)
      atTop (𝓝 0) := by
  refine (tendsto_eLpNorm_vanishingDensity T M).congr fun N ↦ eLpNorm_congr_ae
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; congr 1; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [wienerItoInt_eq_wienerItoIntTM_of_support j (tensorPow_negRectInd_eq_zero T M j) ω]

/-- Unit expectation $\mathbb{E}[L^{T,M}] = 1$. -/
theorem integral_vanishingDensity (T M : ℝ≥0) :
    (∫ ω, vanishingDensity T M ω ∂poissonP) = 1 := by
  let A (N : ℕ) (ω : ConfigX) : ℝ := 1 + ∑ j ∈ Finset.Icc 1 N,
    (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow (negRectInd T M) j) ω
  have ht := tendsto_integral_mul_of_eLpNorm_two (B := A)
    (fun _ ↦ memLp_const (1 : ℝ)) (memLp_const (1 : ℝ)) (by simp)
    (fun N ↦ (memLp_const 1).add (memLp_finsetSum _ fun j _ ↦
      (memLp_wienerItoIntTM_two T M j (measurable_tensorPow (measurable_negRectInd T M) j)
        (memLp_tensorPow_negRectInd T M j)).const_mul _))
    (memLp_vanishingDensity_two T M) (by
      refine (tendsto_eLpNorm_vanishingDensity T M).congr fun N ↦ ?_; rw [← eLpNorm_neg]
      exact eLpNorm_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [A, Pi.neg_apply]))
  simp_rw [one_mul, show ∀ N : ℕ, (∫ ω, A N ω ∂poissonP) = 1 from fun N ↦ by
    have hint_j : ∀ j ∈ Finset.Icc 1 N, Integrable (fun ω ↦
        (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (tensorPow (negRectInd T M) j) ω)
        poissonP := fun j _ ↦
      (integrable_wienerItoIntTM T M j (measurable_tensorPow (measurable_negRectInd T M) j)
        ((memLp_tensorPow_negRectInd T M j).integrable one_le_two)).const_mul _
    rw [integral_add (integrable_const 1) (integrable_finsetSum _ hint_j), integral_const,
      integral_finsetSum _ hint_j, Finset.sum_eq_zero fun j hj ↦ by
        rw [integral_const_mul, integral_wienerItoIntTM_eq_zero T M (Finset.mem_Icc.mp hj).1
          (measurable_tensorPow (measurable_negRectInd T M) j)
          ((memLp_tensorPow_negRectInd T M j).integrable one_le_two), mul_zero]]; simp] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds
theorem memL2TM_vanishingDensity (T M : ℝ≥0) : MemL2TM T M (vanishingDensity T M) :=
  memL2TM_of_window_measurable (measurable_vanishingDensity T M)
    (memLp_vanishingDensity_two T M) (vanishingDensity_window T M)

private lemma canonN_ne_zero_of_mem {T M : ℝ≥0} {ω : ConfigX} {z : SpaceX}
    (hzω : z ∈ ω.pts) (hzR : z ∈ rectTM T M) : canonN ω (rectTM T M) ≠ 0 := by
  rw [canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M), ne_eq, ENat.toENNReal_eq_zero]
  exact Set.encard_ne_zero.mpr ⟨z, hzω, hzR⟩

/-- **Iterated Malliavin derivative of $L^{T,M}$**:
$D^j_x L^{T,M}(\omega) = L^{T,M}(\omega) \prod_{i=1}^j (-\mathbf{1}_{[0,T]\times[0,M]}(x_i))$. -/
theorem iterDiff_vanishingDensity (T M : ℝ≥0) (j : ℕ) (x : Fin j → SpaceX) (ω : ConfigX) :
    iterDiff x (vanishingDensity T M) ω =
      vanishingDensity T M ω *
        ∏ i : Fin j, (- (rectTM T M).indicator (1 : SpaceX → ℝ) (x i)) := by
  by_cases hnot : ∃ i : Fin j, x i ∉ rectTM T M
  · rw [iterDiff_eq_zero_of_window_invariant (vanishingDensity_window T M) x hnot ω]
    rcases hnot with ⟨i, hi⟩; rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · push Not at hnot
    rw [show (∏ i : Fin j, (- (rectTM T M).indicator (1 : SpaceX → ℝ) (x i))) = (-1 : ℝ) ^ j by
      simp_rw [show ∀ i : Fin j, (- (rectTM T M).indicator (1 : SpaceX → ℝ) (x i)) = (-1 : ℝ) from
        fun i ↦ by simp [Set.indicator_of_mem (hnot i)],
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    by_cases h0 : canonN ω (rectTM T M) = 0
    · rw [iterDiff_eq_sum_powerset, Finset.sum_eq_single ∅]
      · simp [addFinset_empty, mul_comm]
      · intro J _ hJ; obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
        rw [vanishingDensity_eq_zero_of_ne_zero (canonN_ne_zero_of_mem (by
          simp only [addFinset_def, PointConfig.pts_union, Set.mem_union, Finset.coe_image,
            Set.mem_image, Finset.mem_coe]; exact Or.inr ⟨i, hi, rfl⟩) (hnot i)), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ ∅))
    · obtain ⟨z, hzω, hzR⟩ := Set.nonempty_iff_ne_empty.mpr
        (mt (canonN_rectTM_eq_zero_iff T M ω).mpr h0)
      rw [vanishingDensity_eq_zero_of_ne_zero h0, zero_mul, iterDiff_eq_sum_powerset]
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      rw [vanishingDensity_eq_zero_of_ne_zero (canonN_ne_zero_of_mem (by
        simp only [addFinset_def, PointConfig.pts_union, Set.mem_union]; exact Or.inl hzω) hzR),
        mul_zero]

private lemma measurable_ofReal_vanishingDensity (T M : ℝ≥0) :
    Measurable (fun ω ↦ ENNReal.ofReal (vanishingDensity T M ω)) :=
  ENNReal.measurable_ofReal.comp (measurable_vanishingDensity T M)

/-- The vanishing Poisson probability measure $\mathbb{Q}^{T,M}$ on `ConfigX` defined by
$\frac{d\mathbb{Q}^{T,M}}{d\mathbb{P}} = L^{T,M}$. -/
def vanishingMeasure (T M : ℝ≥0) : Measure ConfigX :=
  poissonP.withDensity (fun ω ↦ ENNReal.ofReal (vanishingDensity T M ω))
lemma vanishingMeasure_def (T M : ℝ≥0) : vanishingMeasure T M =
    poissonP.withDensity (fun ω ↦ ENNReal.ofReal (vanishingDensity T M ω)) := (rfl)
instance instIsProbabilityMeasureVanishingMeasure (T M : ℝ≥0) :
    IsProbabilityMeasure (vanishingMeasure T M) :=
  ⟨by rw [vanishingMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal
          ((memLp_vanishingDensity_two T M).integrable one_le_two)
          (Filter.Eventually.of_forall (vanishingDensity_nonneg T M)),
        integral_vanishingDensity T M, ENNReal.ofReal_one]⟩
theorem integrable_vanishingMeasure_iff (T M : ℝ≥0) {F : ConfigX → ℝ} :
    Integrable F (vanishingMeasure T M) ↔
      Integrable (fun ω ↦ vanishingDensity T M ω * F ω) poissonP := by
  rw [vanishingMeasure_def, integrable_withDensity_iff
    (measurable_ofReal_vanishingDensity T M)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (vanishingDensity_nonneg T M _), mul_comm]
theorem integrable_vanishingMeasure_of_integrable (T M : ℝ≥0) {F : ConfigX → ℝ}
    (hF : Integrable F poissonP) : Integrable F (vanishingMeasure T M) :=
  (integrable_vanishingMeasure_iff T M).mpr (hF.bdd_mul
    (measurable_vanishingDensity T M).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (vanishingDensity_nonneg T M ω)]; exact vanishingDensity_le T M ω))

/-- Expectation under $\mathbb{Q}^{T,M}$:
$\mathbb{E}^{\mathbb{Q}^{T,M}}[F] = \mathbb{E}[L^{T,M} F]$. -/
theorem integral_vanishingMeasure_eq (T M : ℝ≥0) (F : ConfigX → ℝ) :
    (∫ ω, F ω ∂vanishingMeasure T M) =
      ∫ ω, vanishingDensity T M ω * F ω ∂poissonP := by
  rw [vanishingMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_vanishingDensity T M)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (vanishingDensity_nonneg T M ω)]
theorem ae_canonN_rectTM_vanishingMeasure_eq_zero (T M : ℝ≥0) :
    ∀ᵐ ω ∂vanishingMeasure T M, canonN ω (rectTM T M) = 0 := by
  have hSm : MeasurableSet {ω | canonN ω (rectTM T M) ≠ 0} := (measurableSet_eq_fun
    ((Measure.measurable_coe (measurableSet_rectTM T M)).comp measurable_canonN)
    measurable_const).compl
  rw [ae_iff, vanishingMeasure_def, withDensity_apply _ hSm]
  exact setLIntegral_eq_zero hSm fun ω hω ↦ by
    rw [vanishingDensity_eq_zero_of_ne_zero hω, ENNReal.ofReal_zero]; rfl

/-- Vanishing intensity of $N^{T,M}$ under $\mathbb{Q}^{T,M}$:
$\mathbb{E}^{\mathbb{Q}^{T,M}}[N(A \cap ([0,T]\times[0,M]))] = 0$. -/
theorem lintegral_canonN_TM_vanishingMeasure_eq_zero (T M : ℝ≥0) (A : Set SpaceX) :
    (∫⁻ ω, canonN ω (A ∩ rectTM T M) ∂vanishingMeasure T M) = 0 :=
  lintegral_eq_zero_of_ae_eq_zero ((ae_canonN_rectTM_vanishingMeasure_eq_zero T M).mono
    fun _ hω ↦ le_antisymm ((measure_mono Set.inter_subset_right).trans hω.le) zero_le)

/-! ### 3. Vanishing Expectation on $\mathcal{P}^{T,M}$ -/

theorem vanishingDensity_mul_factorialIntTM_eq_zero (T M : ℝ≥0) {j : ℕ} (hj : 1 ≤ j)
    (g : (Fin j → SpaceX) → ℝ) (ω : ConfigX) :
    vanishingDensity T M ω * factorialIntTM T M j g ω = 0 := by
  by_cases h0 : canonN ω (rectTM T M) = 0
  · rw [factorialIntTM_eq_zero_of_disjoint hj g ((canonN_rectTM_eq_zero_iff T M ω).mp h0),
      mul_zero]
  · rw [vanishingDensity_eq_zero_of_ne_zero h0, zero_mul]

/-- Orthogonality of $L^{T,M}$ to every truncated factorial multiple integral of order $j \ge 1$. -/
theorem integral_vanishingDensity_mul_factorialIntTM_eq_zero (T M : ℝ≥0) {j : ℕ} (hj : 1 ≤ j)
    (g : (Fin j → SpaceX) → ℝ) :
    (∫ ω, vanishingDensity T M ω * factorialIntTM T M j g ω ∂poissonP) = 0 := by
  simp_rw [vanishingDensity_mul_factorialIntTM_eq_zero T M hj g]; exact integral_zero _ _

/-- **Vanishing $\mathbb{Q}^{T,M}$-expectation on $\mathcal{P}^{T,M}$**: if
$F \in \mathcal{P}^{T,M}$, then $\mathbb{E}^{\mathbb{Q}^{T,M}}[F] = \mathbb{E}[L^{T,M} F] = 0$. -/
theorem integral_vanishingMeasure_eq_zero_of_hasPseudoChaoticExpansionTM (T M : ℝ≥0)
    {F : ConfigX → ℝ} {g : ∀ j : ℕ, (Fin j → SpaceX) → ℝ}
    (hF : HasPseudoChaoticExpansionTM T M F g) :
    (∫ ω, F ω ∂vanishingMeasure T M) = 0 ∧
      (∫ ω, vanishingDensity T M ω * F ω ∂poissonP) = 0 := by
  rcases hF with ⟨hF_mem, hg_prop, hconv⟩; rw [MemL2TM_def] at hF_mem
  let S (N : ℕ) (ω : ConfigX) : ℝ :=
    ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * factorialIntTM T M j (g j) ω
  have ht := tendsto_integral_mul_of_eLpNorm_two (B := S)
    (fun _ ↦ memLp_vanishingDensity_two T M) (memLp_vanishingDensity_two T M) (by simp)
    (fun N ↦ memLp_finsetSum _ fun j hj ↦
      (memLp_factorialIntTM_two T M j (hg_prop j (Finset.mem_Icc.mp hj).1).2.1
        (hg_prop j (Finset.mem_Icc.mp hj).1).2.2).const_mul _)
    hF_mem.2.1 (by
      refine hconv.congr fun N ↦ ?_; rw [← eLpNorm_neg]
      exact eLpNorm_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [S, Pi.neg_apply]))
  simp_rw [show ∀ N : ℕ, (∫ ω, vanishingDensity T M ω * S N ω ∂poissonP) = 0 from fun N ↦ by
    rw [show (fun ω ↦ vanishingDensity T M ω * S N ω) = fun _ ↦ 0 from funext fun ω ↦ by
      dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [← mul_assoc, mul_comm (vanishingDensity T M ω), mul_assoc,
        vanishingDensity_mul_factorialIntTM_eq_zero T M (Finset.mem_Icc.mp hj).1 (g j), mul_zero],
      integral_zero]] at ht
  have heq := tendsto_nhds_unique ht tendsto_const_nhds
  exact ⟨(integral_vanishingMeasure_eq T M F).trans heq, heq⟩
theorem integral_vanishingMeasure_eq_zero_of_mem_pseudoChaoticSetTM (T M : ℝ≥0)
    {F : ConfigX → ℝ} (hF : F ∈ pseudoChaoticSetTM T M) :
    (∫ ω, F ω ∂vanishingMeasure T M) = 0 :=
  let ⟨_, hg⟩ := hF; (integral_vanishingMeasure_eq_zero_of_hasPseudoChaoticExpansionTM T M hg).1

/-! ### 4. Alternating Chaos-Kernel Sum Identity -/

theorem integrable_chaosKernel_rectMeasureTM (T M : ℝ≥0) (j : ℕ) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    Integrable (chaosKernel j F) (rectMeasureTM T M j) :=
  (memLp_rectMeasureTM_of_spaceMeasure T M j (memLp_chaosKernel_two j hF hF2)).integrable one_le_two
theorem integrable_chaosKernel_of_memL2TM (T M : ℝ≥0) {F : ConfigX → ℝ}
    (hF_mem : MemL2TM T M F) {j : ℕ} (hj : 1 ≤ j) :
    Integrable (chaosKernel j F) (spaceMeasure j) ∧
      (∫ x, chaosKernel j F x ∂spaceMeasure j) = ∫ x, chaosKernel j F x ∂rectMeasureTM T M j := by
  have hF_mem' := hF_mem; rw [MemL2TM_def] at hF_mem'
  have hint_rect := integrable_chaosKernel_rectMeasureTM T M j hF_mem'.1 hF_mem'.2.1
  rw [rectMeasureTM_eq_restrict_rectBox] at hint_rect
  have hae : (rectBox T M j).indicator (chaosKernel j F) =ᵐ[spaceMeasure j] chaosKernel j F := by
    filter_upwards [chaosKernel_ae_eq_zero_of_memL2TM hF_mem hj] with x hx
    by_cases hbox : x ∈ rectBox T M j
    · rw [Set.indicator_of_mem hbox]
    · rw [Set.indicator_of_notMem hbox, hx (by simpa [mem_rectBox_iff] using hbox)]
  refine ⟨((integrable_indicator_iff (measurableSet_rectBox T M j)).mpr hint_rect).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_indicator (measurableSet_rectBox T M j),
    rectMeasureTM_eq_restrict_rectBox]

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, f j) = ∑ m ∈ Finset.range N, f (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Finset.sum_range_succ]

private lemma summable_of_comp_div_two {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf : Summable f) :
    Summable (fun n : ℕ ↦ f (n / 2)) := by
  refine summable_of_sum_le (fun n ↦ hf_nn (n / 2)) (c := 2 * ∑' k, f k) fun s ↦ ?_
  let M : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range (2 * M) := fun m hm ↦ by
    rw [Finset.mem_range]; have hle : m ≤ s.sup id := Finset.le_sup (f := id) hm; omega
  have hrange : ∀ K : ℕ, (∑ m ∈ Finset.range (2 * K), f (m / 2)) =
      2 * ∑ k ∈ Finset.range K, f k := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) = (2 * K + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ,
        show (2 * K + 1) / 2 = K by omega, show (2 * K) / 2 = K by omega]; ring
  calc ∑ m ∈ s, f (m / 2)
      ≤ ∑ m ∈ Finset.range (2 * M), f (m / 2) := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun m _ _ ↦ hf_nn (m / 2)
    _ = 2 * ∑ k ∈ Finset.range M, f k := hrange M
    _ ≤ 2 * ∑' k, f k := mul_le_mul_of_nonneg_left
        (hf.sum_le_tsum (Finset.range M) fun k _ ↦ hf_nn k) (by norm_num)

private lemma norm_sq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by simp [hx, sq])

private lemma summable_chaosKernel_rectMeasureTM_term (T M : ℝ≥0) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    Summable (fun m : ℕ ↦
      ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) F x ∂rectMeasureTM T M (m + 1)) := by
  let R : ℝ := max ((T : ℝ) * (M : ℝ)) 1
  let CF : ℝ := max (∫ ω, (F ω) ^ 2 ∂poissonP) 1
  let C : ℝ := CF * R
  have hR_ge : 1 ≤ R := le_max_right _ _
  have hC_ge : 1 ≤ C := one_le_mul_of_one_le_of_one_le (le_max_right _ _) hR_ge
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦
      C * (R ^ ((m + 1) / 2) / (((m + 1) / 2).factorial : ℝ)))
    (((summable_nat_add_iff 1).mpr (summable_of_comp_div_two (fun _ ↦ by positivity)
      (Real.summable_pow_div_factorial R))).mul_left C) fun m ↦ ?_
  let k : ℕ := m + 1; let n : ℕ := k / 2
  have h1_lp : MemLp (fun _ : Fin k → SpaceX ↦ (1 : ℝ)) 2 (rectMeasureTM T M k) := memLp_const 1
  have hck_lp : MemLp (chaosKernel k F) 2 (rectMeasureTM T M k) :=
    memLp_rectMeasureTM_of_spaceMeasure T M k (memLp_chaosKernel_two k hF hF2)
  have hu1_sq : ‖h1_lp.toLp _‖ ^ 2 = ((T : ℝ) * (M : ℝ)) ^ k := by
    rw [norm_sq_toLp h1_lp, show (∫ x : Fin k → SpaceX, (1 : ℝ) ^ 2 ∂rectMeasureTM T M k) =
        ∫ x, ∏ _ : Fin k, (1 : ℝ) ∂rectMeasureTM T M k by simp,
      integral_rectMeasureTM_prod T M k (fun _ ↦ (1 : ℝ)), setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def, lebesgueX_rectTM T M, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal]
  have huck_sq : ‖hck_lp.toLp _‖ ^ 2 ≤ (k.factorial : ℝ) * CF := by
    rw [norm_sq_toLp hck_lp, rectMeasureTM_eq_restrict_rectBox]
    exact (setIntegral_le_integral (memLp_chaosKernel_two k hF hF2).integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
      ((integral_sq_chaosKernel_le k hF hF2).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg k.factorial)))
  have hcs : |∫ x, chaosKernel k F x ∂rectMeasureTM T M k| ^ 2 ≤
      ((T : ℝ) * (M : ℝ)) ^ k * ((k.factorial : ℝ) * CF) := by
    rw [show (∫ x, chaosKernel k F x ∂rectMeasureTM T M k) =
        ⟪h1_lp.toLp _, hck_lp.toLp _⟫_ℝ from by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [h1_lp.coeFn_toLp, hck_lp.coeFn_toLp] with x h1 h2
      simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2, mul_one]]
    exact ((pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq
      (mul_pow _ _ 2)).trans (mul_le_mul hu1_sq.le huck_sq (sq_nonneg _) (by positivity))
  have hfac_le : (n.factorial : ℝ) ^ 2 ≤ (k.factorial : ℝ) := by
    have hid := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    rw [Nat.two_mul, Nat.add_sub_cancel, ← Nat.two_mul] at hid
    exact_mod_cast (show n.factorial ^ 2 ≤ k.factorial by
      nlinarith [Nat.choose_pos (by omega : n ≤ 2 * n), Nat.factorial_le (by omega : 2 * n ≤ k)])
  have hpow_le : ((T : ℝ) * (M : ℝ)) ^ k ≤ R * (R ^ 2) ^ n :=
    ((pow_le_pow_left₀ (by positivity) (le_max_left _ _) k).trans
      (pow_le_pow_right₀ hR_ge (by omega : k ≤ 2 * n + 1))).trans_eq (by rw [pow_succ', pow_mul])
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos hk_pos, mul_pow, div_pow, one_pow]
  calc (1 / (k.factorial : ℝ) ^ 2) * |∫ x, chaosKernel k F x ∂rectMeasureTM T M k| ^ 2
      ≤ (1 / (k.factorial : ℝ) ^ 2) * (((T : ℝ) * (M : ℝ)) ^ k * ((k.factorial : ℝ) * CF)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = CF * (((T : ℝ) * (M : ℝ)) ^ k / (k.factorial : ℝ)) := by
        have hk0 : (k.factorial : ℝ) ≠ 0 := hk_pos.ne'; field_simp
    _ ≤ CF * ((R * (R ^ 2) ^ n) / (n.factorial : ℝ) ^ 2) := mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) hpow_le
          (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) 2) hfac_le) (by positivity)
    _ ≤ C ^ 2 * ((R ^ 2) ^ n / (n.factorial : ℝ) ^ 2) := by
        have hC_eq : C * ((R ^ 2) ^ n / (n.factorial : ℝ) ^ 2) =
            CF * ((R * (R ^ 2) ^ n) / (n.factorial : ℝ) ^ 2) := by simp only [C]; ring
        rw [← hC_eq]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = (C * (R ^ n / (n.factorial : ℝ))) ^ 2 := by
        simp only [C, mul_pow, div_pow]; ring

/-- **Alternating chaos-kernel sum identity on $([0, T] \times [0, M])^j$**: for any
$F \in L^2(\mathbb{P})$,
$\sum_{j=1}^{+\infty} \frac{(-1)^j}{j!} \int_{([0,T]\times[0,M])^j} \mathbb{E}[D^j_x F]\,dx
= \mathbb{E}[F(L^{T,M} - 1)]$. -/
theorem hasSum_chaosKernel_rectMeasureTM_vanishingDensity (T M : ℝ≥0) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) F x ∂rectMeasureTM T M (m + 1))
      (∫ ω, F ω * (vanishingDensity T M ω - 1) ∂poissonP) := by
  rw [(summable_chaosKernel_rectMeasureTM_term T M hF hF2).hasSum_iff_tendsto_nat]
  have hterm : ∀ j : ℕ, ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        (∫ x : Fin j → SpaceX, chaosKernel j F x ∂rectMeasureTM T M j) =
      ∫ ω, F ω * ((1 / (j.factorial : ℝ)) *
        wienerItoIntTM T M j (tensorPow (negRectInd T M) j) ω) ∂poissonP := fun j ↦ by
    have hibp := generalized_malliavin_ibp_chaosKernel j
      (isSymmetricFun_tensorPow (negRectInd T M) j)
      (measurable_tensorPow (measurable_negRectInd T M) j)
      (memLp_tensorPow_two (measurable_negRectInd T M) (memLp_negRectInd_two T M) j).1 hF hF2
    have hlhs : (∫ x, tensorPow (negRectInd T M) j x * chaosKernel j F x ∂spaceMeasure j) =
        (-1 : ℝ) ^ j * ∫ x, chaosKernel j F x ∂rectMeasureTM T M j := by
      rw [show (fun x ↦ tensorPow (negRectInd T M) j x * chaosKernel j F x) =
          (rectBox T M j).indicator (fun x ↦ (-1 : ℝ) ^ j * chaosKernel j F x) from
        funext fun x ↦ by
          by_cases hx : x ∈ rectBox T M j
          · rw [Set.indicator_of_mem hx, tensorPow_apply]
            simp_rw [show ∀ i : Fin j, negRectInd T M (x i) = -1 from fun i ↦ by
              simp [negRectInd, Set.indicator_of_mem ((mem_rectBox_iff.mp hx) i)],
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          · rw [Set.indicator_of_notMem hx,
              tensorPow_negRectInd_eq_zero T M j x (by simpa [mem_rectBox_iff] using hx), zero_mul],
        integral_indicator (measurableSet_rectBox T M j), ← rectMeasureTM_eq_restrict_rectBox,
        integral_const_mul]
    rw [show ((-1 : ℝ) ^ j / (j.factorial : ℝ)) * (∫ x, chaosKernel j F x ∂rectMeasureTM T M j) =
        (1 / (j.factorial : ℝ)) * ((-1 : ℝ) ^ j * ∫ x, chaosKernel j F x ∂rectMeasureTM T M j) by
          ring,
      hlhs.symm.trans hibp, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [wienerItoInt_eq_wienerItoIntTM_of_support j (tensorPow_negRectInd_eq_zero T M j) ω]; ring
  let B (N : ℕ) (ω : ConfigX) : ℝ :=
    (1 + ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
      wienerItoIntTM T M j (tensorPow (negRectInd T M) j) ω) - 1
  simp_rw [show ∀ N : ℕ,
      (∑ m ∈ Finset.range N, ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) F x ∂rectMeasureTM T M (m + 1)) =
      ∫ ω, F ω * B N ω ∂poissonP from fun N ↦ by
    simp_rw [hterm]
    rw [← integral_finsetSum _ fun m _ ↦ (show Integrable (fun ω ↦ F ω *
        ((1 / ((m + 1).factorial : ℝ)) *
          wienerItoIntTM T M (m + 1) (tensorPow (negRectInd T M) (m + 1)) ω)) poissonP from
      hF2.integrable_mul ((memLp_wienerItoIntTM_two T M (m + 1)
        (measurable_tensorPow (measurable_negRectInd T M) _)
        (memLp_tensorPow_negRectInd T M (m + 1))).const_mul _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [B]; rw [add_sub_cancel_left, Finset.mul_sum, sum_Icc_one_eq_sum_range]]
  refine tendsto_integral_mul_of_eLpNorm_two (fun _ ↦ hF2) hF2 (by simp)
    (fun N ↦ ((memLp_const 1).add (memLp_finsetSum _ fun j _ ↦
      (memLp_wienerItoIntTM_two T M j (measurable_tensorPow (measurable_negRectInd T M) j)
        (memLp_tensorPow_negRectInd T M j)).const_mul _)).sub (memLp_const 1))
    ((memLp_vanishingDensity_two T M).sub (memLp_const 1))
    (by refine (tendsto_eLpNorm_vanishingDensity T M).congr fun N ↦ ?_; rw [← eLpNorm_neg]
        exact eLpNorm_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          simp only [Pi.neg_apply, B]; ring))

/-- **Theorem 3.8 (Alternating chaos-kernel sum identity on $\mathbb{X}^j$)**: for any
$F \in L^{2,T,M}(\Omega)$,
$\sum_{j=1}^{+\infty} \frac{(-1)^j}{j!} \int_{\mathbb{X}^j} \mathbb{E}[D^j_x F]\,dx
= \mathbb{E}[F(L^{T,M} - 1)]$. -/
theorem hasSum_chaosKernel_vanishingDensity (T M : ℝ≥0) {F : ConfigX → ℝ}
    (hF_mem : MemL2TM T M F) :
    HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) F x ∂spaceMeasure (m + 1))
      (∫ ω, F ω * (vanishingDensity T M ω - 1) ∂poissonP) := by
  have hF_mem' := hF_mem; rw [MemL2TM_def] at hF_mem'
  exact (hasSum_chaosKernel_rectMeasureTM_vanishingDensity T M hF_mem'.1 hF_mem'.2.1).congr_fun
    fun m ↦ by
      congr 1; exact (integrable_chaosKernel_of_memL2TM T M hF_mem (by omega : 1 ≤ m + 1)).2

/-! ### 5. Bounded-Intensity Counting Processes -/

/-- Counting process
$H_T(\omega) = \int_{(0,T]\times[0,M]} \mathbf{1}_{\{\theta \le \lambda_s(\omega)\}} N(ds, d\theta)$
on $[0, T] \times [0, M]$ obtained by Poisson imbedding with intensity $\lambda$. -/
def boundedCountingTM (T M : ℝ≥0) (lam : ℝ≥0 → ConfigX → ℝ) (ω : ConfigX) : ℝ :=
  ∑' x : (ω.pts ∩ rectTM T M : Set SpaceX),
    if (0 : ℝ≥0) < x.1.1 ∧ (x.1.2 : ℝ) ≤ lam x.1.1 ω then 1 else 0
@[simp, grind =] theorem boundedCountingTM_apply (T M : ℝ≥0) (lam : ℝ≥0 → ConfigX → ℝ)
    (ω : ConfigX) : boundedCountingTM T M lam ω = ∑' x : (ω.pts ∩ rectTM T M : Set SpaceX),
      if (0 : ℝ≥0) < x.1.1 ∧ (x.1.2 : ℝ) ≤ lam x.1.1 ω then 1 else 0 := (rfl)
theorem boundedCountingTM_nonneg (T M : ℝ≥0) (lam : ℝ≥0 → ConfigX → ℝ) (ω : ConfigX) :
    0 ≤ boundedCountingTM T M lam ω :=
  boundedCountingTM_apply T M lam ω ▸ tsum_nonneg fun _ ↦ by split_ifs <;> norm_num
theorem boundedCountingTM_le_canonN (T M : ℝ≥0) (lam : ℝ≥0 → ConfigX → ℝ) (ω : ConfigX) :
    boundedCountingTM T M lam ω ≤ (canonN ω (rectTM T M)).toReal := by
  classical
  have hfin := ω.finite_inter (isBounded_rectTM T M)
  have := hfin.to_subtype; have := Fintype.ofFinite (ω.pts ∩ rectTM T M : Set SpaceX)
  rw [boundedCountingTM_apply, tsum_fintype, canonN_def,
    ω.toMeasure_apply (measurableSet_rectTM T M), hfin.encard_eq_coe_toFinset_card,
    ENat.toENNReal_coe, ENNReal.toReal_natCast]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ by split_ifs <;> norm_num).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Set.toFinset_card,
    Nat.cast_inj]; congr 1; ext z; simp
theorem vanishingDensity_mul_boundedCountingTM_eq_zero (T M : ℝ≥0)
    (lam : ℝ≥0 → ConfigX → ℝ) (ω : ConfigX) :
    vanishingDensity T M ω * boundedCountingTM T M lam ω = 0 := by
  by_cases h0 : canonN ω (rectTM T M) = 0
  · have hle := boundedCountingTM_le_canonN T M lam ω; rw [h0, ENNReal.toReal_zero] at hle
    rw [le_antisymm hle (boundedCountingTM_nonneg T M lam ω), mul_zero]
  · rw [vanishingDensity_eq_zero_of_ne_zero h0, zero_mul]

/-- Equivalence between `boundedCountingTM T M lam ω` and the full-mark Poisson imbedding sum
whenever $\lambda_s(\omega) \le M$ for $0 < s \le T$. -/
theorem boundedCountingTM_eq_tsum_pts (T M : ℝ≥0) {lam : ℝ≥0 → ConfigX → ℝ} {ω : ConfigX}
    (hbound : ∀ s : ℝ≥0, 0 < s → s ≤ T → lam s ω ≤ (M : ℝ)) :
    boundedCountingTM T M lam ω =
      ∑' x : ω.pts, if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ T ∧ (x.1.2 : ℝ) ≤ lam x.1.1 ω
        then 1 else 0 := by
  rw [boundedCountingTM_apply,
    tsum_subtype (ω.pts ∩ rectTM T M) (fun x : SpaceX ↦
      if (0 : ℝ≥0) < x.1 ∧ (x.2 : ℝ) ≤ lam x.1 ω then (1 : ℝ) else 0),
    tsum_subtype ω.pts (fun x : SpaceX ↦
      if (0 : ℝ≥0) < x.1 ∧ x.1 ≤ T ∧ (x.2 : ℝ) ≤ lam x.1 ω then (1 : ℝ) else 0)]
  refine tsum_congr fun x ↦ ?_
  by_cases hxω : x ∈ ω.pts
  · by_cases hxR : x ∈ rectTM T M
    · have hxT : x.1 ≤ T := (mem_rectTM_iff.mp hxR).1
      simp only [Set.indicator_of_mem (Set.mem_inter hxω hxR), Set.indicator_of_mem hxω]
      exact if_congr ⟨fun h ↦ ⟨h.1, hxT, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩ rfl rfl
    · rw [Set.indicator_of_notMem (by simp [hxR]), Set.indicator_of_mem hxω, ite_eq_right]
      rintro ⟨h0, hxT, hlam⟩
      exact hxR (mem_rectTM_iff.mpr ⟨hxT, NNReal.coe_le_coe.mp (hlam.trans (hbound x.1 h0 hxT))⟩)
  · simp [hxω]

@[fun_prop] theorem measurable_boundedCountingTM (T M : ℝ≥0) {lam : ℝ≥0 → ConfigX → ℝ}
    (hlam : Measurable (Function.uncurry lam)) :
    Measurable (boundedCountingTM T M lam) := by
  let g : ConfigX × SpaceX → ℝ≥0∞ := fun p ↦
    if (0 : ℝ≥0) < p.2.1 ∧ (p.2.2 : ℝ) ≤ lam p.2.1 p.1 then 1 else 0
  rw [show boundedCountingTM T M lam =
      fun ω ↦ (∑' y : (ω.pts ∩ rectTM T M : Set SpaceX), g (ω, y.1)).toReal from funext fun ω ↦ by
    classical
    have := (ω.finite_inter (isBounded_rectTM T M)).to_subtype
    have := Fintype.ofFinite (ω.pts ∩ rectTM T M : Set SpaceX)
    rw [boundedCountingTM_apply, tsum_fintype, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ by dsimp only [g]; split_ifs <;> simp)]
    exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [g]; split_ifs <;> simp]
  exact ENNReal.measurable_toReal.comp ((measurable_tsum_window_prod (isBounded_rectTM T M)
    (measurableSet_rectTM T M) (Measurable.ite
      ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le (measurable_coe_nnreal_real.comp (measurable_snd.comp measurable_snd))
          (hlam.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))))
      measurable_const measurable_const)).comp (measurable_id.prodMk measurable_id))
theorem memLp_boundedCountingTM_two (T M : ℝ≥0) {lam : ℝ≥0 → ConfigX → ℝ}
    (hlam : Measurable (Function.uncurry lam)) :
    MemLp (boundedCountingTM T M lam) 2 poissonP := by
  refine (memLp_factorialIntTM_two T M 1 (φ := fun _ ↦ (1 : ℝ)) measurable_const
    (memLp_const 1)).mono' (measurable_boundedCountingTM T M hlam).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (boundedCountingTM_nonneg T M lam ω)]
  refine (boundedCountingTM_le_canonN T M lam ω).trans_eq ?_; classical
  have hfin := ω.finite_inter (isBounded_rectTM T M)
  have := hfin.to_subtype; have := (finite_distinctTuples_rectTM T M 1 ω).to_subtype
  have := Fintype.ofFinite (distinctTuples 1 (ω.pts ∩ rectTM T M))
  let e : distinctTuples 1 (ω.pts ∩ rectTM T M) ≃ hfin.toFinset :=
    { toFun := fun x ↦ ⟨x.1 0, hfin.mem_toFinset.mpr ((mem_distinctTuples_iff.mp x.2).2 ⟨0, rfl⟩)⟩
      invFun := fun y ↦ ⟨fun _ ↦ y.1, mem_distinctTuples_iff.mpr
        ⟨fun i j _ ↦ Subsingleton.elim i j, fun _ ⟨_, hz⟩ ↦ hz ▸ hfin.mem_toFinset.mp y.2⟩⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0])
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M),
    hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    factorialIntTM_def, e.tsum_eq (fun _ ↦ (1 : ℝ)), tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
theorem boundedCountingTM_window (T M : ℝ≥0) {lam : ℝ≥0 → ConfigX → ℝ}
    (hwin : ∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (rectTM T M)) = lam s ω)
    (ω : ConfigX) :
    boundedCountingTM T M lam (ω.window (rectTM T M)) = boundedCountingTM T M lam ω := by
  let e : ((ω.window (rectTM T M)).pts ∩ rectTM T M : Set SpaceX) ≃
      (ω.pts ∩ rectTM T M : Set SpaceX) := Equiv.subtypeEquivRight fun z ↦ by
    rw [PointConfig.pts_window, Set.inter_assoc, Set.inter_self]
  rw [boundedCountingTM_apply, boundedCountingTM_apply, ← e.tsum_eq]
  exact tsum_congr fun x ↦ by
    simp only [e, Equiv.subtypeEquivRight_apply, hwin x.1.1 (mem_rectTM_iff.mp x.2.2).1 ω]; rfl
theorem memL2TM_boundedCountingTM (T M : ℝ≥0) {lam : ℝ≥0 → ConfigX → ℝ}
    (hlam : Measurable (Function.uncurry lam))
    (hwin : ∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (rectTM T M)) = lam s ω) :
    MemL2TM T M (boundedCountingTM T M lam) :=
  memL2TM_of_window_measurable (measurable_boundedCountingTM T M hlam)
    (memLp_boundedCountingTM_two T M hlam) (boundedCountingTM_window T M hwin)

/-- **$L^2(\mathbb{P})$ chaotic expansion of $H_T$** (`\label{eq:chaostemp}`):
$H_T = \mathbb{E}[H_T] + \sum_{j=1}^{+\infty} \frac{1}{j!} I_j(f_j^{H_T})$. -/
theorem tendsto_eLpNorm_boundedCountingTM (T M : ℝ≥0) {lam : ℝ≥0 → ConfigX → ℝ}
    (hlam : Measurable (Function.uncurry lam)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ boundedCountingTM T M lam ω -
      ((∫ η, boundedCountingTM T M lam η ∂poissonP) +
        ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
          wienerItoInt j (chaosKernel j (boundedCountingTM T M lam)) ω)) 2 poissonP)
      atTop (𝓝 0) :=
  chaotic_expansion_L2 (measurable_boundedCountingTM T M hlam)
    (memLp_boundedCountingTM_two T M hlam)

private lemma integral_boundedCountingTM_mul_vanishingDensity_sub_one (T M : ℝ≥0)
    (lam : ℝ≥0 → ConfigX → ℝ) :
    (∫ ω, boundedCountingTM T M lam ω * (vanishingDensity T M ω - 1) ∂poissonP) =
      - ∫ ω, boundedCountingTM T M lam ω ∂poissonP := by
  rw [← integral_neg]; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h0 := vanishingDensity_mul_boundedCountingTM_eq_zero T M lam ω; linear_combination h0

/-- Alternating chaos-kernel sum identity on $([0, T] \times [0, M])^j$ for `boundedCountingTM`,
holding without additional adaptedness assumptions on $\lambda$. -/
theorem hasSum_chaosKernel_rectMeasureTM_boundedCountingTM (T M : ℝ≥0)
    {lam : ℝ≥0 → ConfigX → ℝ} (hlam : Measurable (Function.uncurry lam)) :
    HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ∫ x : Fin (m + 1) → SpaceX,
          chaosKernel (m + 1) (boundedCountingTM T M lam) x ∂rectMeasureTM T M (m + 1))
      (- ∫ ω, boundedCountingTM T M lam ω ∂poissonP) := by
  rw [← integral_boundedCountingTM_mul_vanishingDensity_sub_one]
  exact hasSum_chaosKernel_rectMeasureTM_vanishingDensity T M
    (measurable_boundedCountingTM T M hlam) (memLp_boundedCountingTM_two T M hlam)

/-- **Corollary 3.10** (under $H_T \in L^{2,T,M}(\Omega)$):
$\sum_{j=1}^{+\infty} \frac{(-1)^j}{j!} \int_{\mathbb{X}^j} \mathbb{E}[D^j_x H_T]\,dx
= -\mathbb{E}[H_T]$. -/
theorem hasSum_chaosKernel_boundedCountingTM_of_memL2TM (T M : ℝ≥0)
    {lam : ℝ≥0 → ConfigX → ℝ} (hH_mem : MemL2TM T M (boundedCountingTM T M lam)) :
    HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ∫ x : Fin (m + 1) → SpaceX,
          chaosKernel (m + 1) (boundedCountingTM T M lam) x ∂spaceMeasure (m + 1))
      (- ∫ ω, boundedCountingTM T M lam ω ∂poissonP) := by
  rw [← integral_boundedCountingTM_mul_vanishingDensity_sub_one]
  exact hasSum_chaosKernel_vanishingDensity T M hH_mem

/-- **Corollary 3.10** (under `rectTM T M`-window adaptedness of $\lambda$ for $s \le T$):
$\sum_{j=1}^{+\infty} \frac{(-1)^j}{j!} \int_{\mathbb{X}^j} \mathbb{E}[D^j_x H_T]\,dx
= -\mathbb{E}[H_T]$. -/
theorem hasSum_chaosKernel_boundedCountingTM (T M : ℝ≥0) {lam : ℝ≥0 → ConfigX → ℝ}
    (hlam : Measurable (Function.uncurry lam))
    (hwin : ∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (rectTM T M)) = lam s ω) :
    HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ∫ x : Fin (m + 1) → SpaceX,
          chaosKernel (m + 1) (boundedCountingTM T M lam) x ∂spaceMeasure (m + 1))
      (- ∫ ω, boundedCountingTM T M lam ω ∂poissonP) :=
  hasSum_chaosKernel_boundedCountingTM_of_memL2TM T M (memL2TM_boundedCountingTM T M hlam hwin)

end Papers.arxiv_2209_01972
