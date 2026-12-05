module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jianbin Yang,
   "Approximation Theory of Wavelet Frame Based Image Restoration", arXiv:2208.10416,
   https://arxiv.org/abs/2208.10416, DOI: https://doi.org/10.1016/j.acha.2024.101712. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_10416.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Notation
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Topology.MetricSpace.Cover

/-!
# Concentration Bounds, Empirical Error Stability, and Restoration Probability Bound

Probabilistic concentration bounds, prediction error Lipschitz stability, uniform covering-number
ratio inequality, and high-probability $\ell_2$ restoration error bounds for Jian-Feng Cai,
Jae Kyu Choi, and Jianbin Yang,
*Approximation Theory of Wavelet Frame Based Image Restoration* (`arXiv:2208.10416`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_10416.uniformPowersetProb`, `Papers.arxiv_2208_10416.uniformSubsetProb`:
  uniform probability over $m$-element subsets of a finite set and of `Grid N`.
* `Papers.arxiv_2208_10416.HypothesisSpaceNoData`,
  `Papers.arxiv_2208_10416.HypothesisSpaceUnion`: sample-independent wavelet-box hypothesis space
  and union of sample-dependent hypothesis spaces across all $m$-subsets.
* `Papers.arxiv_2208_10416.bernstein_ratio_tail_iid`,
  `Papers.arxiv_2208_10416.bernstein_ratio_tail_withoutReplacement`: ratio Bernstein tail
  inequality (`Lemma 2`) for i.i.d. and finite-population without-replacement sampling.
* `Papers.arxiv_2208_10416.lemma4_subsetError`, `Papers.arxiv_2208_10416.lemma4_fullError`:
  $\ell_\infty$-Lipschitz continuity of empirical and full-grid mean squared prediction errors
  (`Lemma 4`).
* `Papers.arxiv_2208_10416.prop2_ratio_prob_bound`: uniform covering-net ratio probability
  inequality (`Proposition 2`).
* `Papers.arxiv_2208_10416.remark2_fullError_prob_bound`,
  `Papers.arxiv_2208_10416.theorem1_prob_bound_of_mem_set`,
  `Papers.arxiv_2208_10416.theorem1_prob_bound`,
  `Papers.arxiv_2208_10416.theorem1_prob_bound_union`,
  `Papers.arxiv_2208_10416.theorem1_prob_bound_exact`: forward-model (`Remark 2.2`) and image
  (`Theorem 1`) high-probability $\ell_2$ restoration error bounds.

## Source correspondence

* `FrameApproximation_ArXiv.tex` (`arXiv:2208.10416`):
  - `Theorem 1` (`\label{Th1}`, lines 803–808) and `Remark 2.2` (lines 810–815).
  - `Lemma 2` (`\label{Lemma2}`, lines 1106–1111).
  - `Lemma 4` (`\label{Lemma4}`, lines 1122–1138).
  - `Proposition 2` (`\label{Prop2}`, lines 1142–1205) and proof of `Theorem 1` (lines 1209–1247).

## Formalization Notes

* In `\label{HypothesisSpace}` (line 784), $\mathscr{M}$ includes the sample-dependent constraint
  $\frac{1}{|\boldsymbol{\Lambda}|}\sum_{\mathbf{k} \in \boldsymbol{\Lambda}}
  |(\mathbf{A}\mathbf{u})[\mathbf{k}] - \mathbf{g}[\mathbf{k}]|^2 \le \eta^2$, whereas
  `Proposition 2` (`\label{Prop2}`, lines 1149–1168) fixes a deterministic covering net prior to
  drawing the random $m$-subset $\boldsymbol{\Lambda}$ (and `Theorem 4` relaxes $\mathscr{M}$ to
  the sample-independent set $\widetilde{\mathscr{M}}$). We provide `Theorem 1` for arbitrary
  deterministic supersets $S \subseteq [0, M]^{\boldsymbol{\Omega}}$
  (`theorem1_prob_bound_of_mem_set`), specialized both to the sample-independent wavelet-box space
  `HypothesisSpaceNoData` (`theorem1_prob_bound`, `theorem1_prob_bound_exact`) and to the union
  `HypothesisSpaceUnion` over all $m$-subsets (`theorem1_prob_bound_union`).
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2208_10416

/-! ### 1. Uniform Subset Probability and Sample-Independent Hypothesis Spaces -/

/-- Uniform probability of an event over all $m$-element subsets of a finite type `ι`. -/
noncomputable def uniformPowersetProb (ι : Type*) [Fintype ι] (m : ℕ)
    (P : Finset ι → Prop) : ℝ := by
  classical
  exact ((((Finset.univ : Finset ι).powersetCard m).filter P).card : ℝ) /
    (((Finset.univ : Finset ι).powersetCard m).card : ℝ)

theorem uniformPowersetProb_def (ι : Type*) [Fintype ι] (m : ℕ)
    (P : Finset ι → Prop) [DecidablePred P] :
    uniformPowersetProb ι m P =
      ((((Finset.univ : Finset ι).powersetCard m).filter P).card : ℝ) /
        (((Finset.univ : Finset ι).powersetCard m).card : ℝ) := by
  unfold uniformPowersetProb; rw [Finset.filter_congr_decidable]

/-- Uniform probability over all $m$-element subsets $\boldsymbol{\Lambda} \subseteq
\boldsymbol{\Omega}$ of `Grid N`. -/
noncomputable def uniformSubsetProb (N m : ℕ) (P : Finset (Grid N) → Prop) : ℝ :=
  uniformPowersetProb (Grid N) m P

theorem uniformSubsetProb_def (N m : ℕ) (P : Finset (Grid N) → Prop) [DecidablePred P] :
    uniformSubsetProb N m P =
      ((((Finset.univ : Finset (Grid N)).powersetCard m).filter P).card : ℝ) /
        (((Finset.univ : Finset (Grid N)).powersetCard m).card : ℝ) :=
  uniformPowersetProb_def (Grid N) m P

theorem uniformSubsetProb_nonneg (N m : ℕ) (P : Finset (Grid N) → Prop) :
    0 ≤ uniformSubsetProb N m P := by
  classical
  rw [uniformSubsetProb_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem uniformSubsetProb_le_one (N m : ℕ) (P : Finset (Grid N) → Prop) :
    uniformSubsetProb N m P ≤ 1 := by
  classical
  rw [uniformSubsetProb_def]
  rcases Nat.eq_zero_or_pos ((Finset.univ : Finset (Grid N)).powersetCard m).card with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr (Finset.card_filter_le _ _))

theorem uniformSubsetProb_mono {N m : ℕ} {P Q : Finset (Grid N) → Prop}
    (hPQ : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m, P Λ → Q Λ) :
    uniformSubsetProb N m P ≤ uniformSubsetProb N m Q := by
  classical
  rw [uniformSubsetProb_def, uniformSubsetProb_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun Λ hΛ ↦ ?_))
    (Nat.cast_nonneg _)
  rw [Finset.mem_filter] at hΛ ⊢; exact ⟨hΛ.1, hPQ Λ hΛ.1 hΛ.2⟩

theorem uniformSubsetProb_mono_forall {N m : ℕ} {P Q : Finset (Grid N) → Prop}
    (hPQ : ∀ Λ, P Λ → Q Λ) : uniformSubsetProb N m P ≤ uniformSubsetProb N m Q :=
  uniformSubsetProb_mono fun Λ _ ↦ hPQ Λ

theorem uniformSubsetProb_compl {N m : ℕ} (hm : m ≤ N ^ 2) (P : Finset (Grid N) → Prop) :
    uniformSubsetProb N m P = 1 - uniformSubsetProb N m (fun Λ ↦ ¬ P Λ) := by
  classical
  rw [uniformSubsetProb_def, uniformSubsetProb_def]
  set U := (Finset.univ : Finset (Grid N)).powersetCard m
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    rw [show U.card = (N ^ 2).choose m by simp [U, sq]]; exact Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hcast : ((U.filter P).card : ℝ) + ((U.filter fun Λ ↦ ¬ P Λ).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := U) P
  rw [← div_self hU_pos.ne', ← sub_div, ← hcast]; ring

private lemma uniformSubsetProb_exists_mem_le_sum {α : Type*} {N m : ℕ} (F : Finset α)
    (P : α → Finset (Grid N) → Prop) :
    uniformSubsetProb N m (fun Λ ↦ ∃ a ∈ F, P a Λ) ≤ ∑ a ∈ F, uniformSubsetProb N m (P a) := by
  classical
  rw [uniformSubsetProb_def]; simp only [uniformSubsetProb_def, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set U := (Finset.univ : Finset (Grid N)).powersetCard m
  have hsub : U.filter (fun Λ ↦ ∃ a ∈ F, P a Λ) ⊆ F.biUnion (fun a ↦ U.filter (P a)) := by
    intro Λ hΛ; rw [Finset.mem_filter] at hΛ; rcases hΛ.2 with ⟨a, ha, hPa⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hΛ.1, hPa⟩⟩
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)

/-- Sample-independent wavelet-regularity and box hypothesis space
$\{ \mathbf{u} \in [0, M]^{\boldsymbol{\Omega}} :
\|\boldsymbol{\lambda} \cdot \mathbf{W}\mathbf{u}\|_1 \le
\|\boldsymbol{\lambda} \cdot \mathbf{W}\mathbf{f}\|_1 \}$. -/
def HypothesisSpaceNoData {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (lam : ℕ → BandIdx r → Grid N → ℝ) (f : Grid N → ℝ) (M : ℝ) : Set (Grid N → ℝ) :=
  {u | weightedWaveletL1Norm a L lam u ≤ weightedWaveletL1Norm a L lam f ∧
    ∀ k : Grid N, u k ∈ Set.Icc 0 M}

@[simp, grind =]
theorem mem_hypothesisSpaceNoData_iff {r N : ℕ} {a : BandIdx r → Filter2D} {L : ℕ}
    {lam : ℕ → BandIdx r → Grid N → ℝ} {f : Grid N → ℝ} {M : ℝ} {u : Grid N → ℝ} :
    u ∈ HypothesisSpaceNoData a L lam f M ↔
      weightedWaveletL1Norm a L lam u ≤ weightedWaveletL1Norm a L lam f ∧
        ∀ k : Grid N, u k ∈ Set.Icc 0 M := Iff.rfl

/-- Evaluating `HypothesisSpace` on the empty observation set recovers `HypothesisSpaceNoData`
identically. -/
theorem hypothesisSpace_empty_eq_noData {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (lam : ℕ → BandIdx r → Grid N → ℝ) (A : Matrix (Grid N) (Grid N) ℝ)
    (f g : Grid N → ℝ) (M η : ℝ) :
    HypothesisSpace a L lam A ∅ f g M η = HypothesisSpaceNoData a L lam f M := by
  ext u; simp [sq_nonneg]

theorem hypothesisSpace_subset_noData {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (lam : ℕ → BandIdx r → Grid N → ℝ) (A : Matrix (Grid N) (Grid N) ℝ)
    (Λ : Finset (Grid N)) (f g : Grid N → ℝ) (M η : ℝ) :
    HypothesisSpace a L lam A Λ f g M η ⊆ HypothesisSpaceNoData a L lam f M := fun _ hu ↦ by
  rw [mem_hypothesisSpace_iff, mem_feasibleSet_iff] at hu; exact ⟨hu.1, hu.2.1⟩

/-- Union of sample-dependent hypothesis spaces over all $m$-element subsets of `Grid N`. -/
def HypothesisSpaceUnion {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (lam : ℕ → BandIdx r → Grid N → ℝ) (A : Matrix (Grid N) (Grid N) ℝ) (m : ℕ)
    (f : Grid N → ℝ) (g : Finset (Grid N) → Grid N → ℝ) (M η : ℝ) : Set (Grid N → ℝ) :=
  ⋃ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
    HypothesisSpace a L lam A Λ f (g Λ) M η

@[simp, grind =]
theorem mem_hypothesisSpaceUnion_iff {r N : ℕ} {a : BandIdx r → Filter2D} {L : ℕ}
    {lam : ℕ → BandIdx r → Grid N → ℝ} {A : Matrix (Grid N) (Grid N) ℝ} {m : ℕ}
    {f : Grid N → ℝ} {g : Finset (Grid N) → Grid N → ℝ} {M η : ℝ} {u : Grid N → ℝ} :
    u ∈ HypothesisSpaceUnion a L lam A m f g M η ↔
      ∃ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
        u ∈ HypothesisSpace a L lam A Λ f (g Λ) M η := by
  simp only [HypothesisSpaceUnion, Set.mem_iUnion, exists_prop]

theorem hypothesisSpaceUnion_subset_noData {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (lam : ℕ → BandIdx r → Grid N → ℝ) (A : Matrix (Grid N) (Grid N) ℝ) (m : ℕ)
    (f : Grid N → ℝ) (g : Finset (Grid N) → Grid N → ℝ) (M η : ℝ) :
    HypothesisSpaceUnion a L lam A m f g M η ⊆ HypothesisSpaceNoData a L lam f M := fun _ hu ↦ by
  rcases mem_hypothesisSpaceUnion_iff.mp hu with ⟨Λ, _, hΛ⟩
  exact hypothesisSpace_subset_noData a L lam A Λ f (g Λ) M η hΛ

/-- Any subset of $[0, M]^{\boldsymbol{\Omega}}$ has finite $\ell_\infty$ covering number at
every positive radius. -/
theorem coveringNum_ne_top_of_mem_box {N : ℕ} {M r : ℝ} (_hM : 0 ≤ M) (hr : 0 < r)
    {S : Set (Grid N → ℝ)} (hS : ∀ u ∈ S, ∀ k : Grid N, u k ∈ Set.Icc 0 M) :
    coveringNum S r ≠ ⊤ := by
  rw [coveringNum_def]
  have hbox : IsCompact (Set.pi Set.univ fun _ : Grid N ↦ Set.Icc (0 : ℝ) M) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : S ⊆ Set.pi Set.univ fun _ : Grid N ↦ Set.Icc (0 : ℝ) M := fun u hu k _ ↦ hS u hu k
  have hr_ne : Real.toNNReal r ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  obtain ⟨C, hCS, hCfin, hCcov⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded hr_ne (hbox.totallyBounded.subset hsub)
  exact ne_top_of_le_ne_top hCfin.encard_lt_top.ne
    (Metric.IsCover.coveringNumber_le_encard hCS hCcov)

/-! ### 2. Bernstein Ratio Tail Bounds (i.i.d. and Without Replacement) -/

private lemma bernstein_ratio_rate_ge {m μ₀ ε γ B c v : ℝ}
    (hm : 0 < m) (hμ₀ : 0 ≤ μ₀) (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hB : 0 < B) (hc : 0 < c) (hv0 : 0 ≤ v) (hv : v ≤ m * c * μ₀) :
    let t := m * γ * Real.sqrt ε * Real.sqrt (μ₀ + ε)
    3 * γ ^ 2 * m * ε / (6 * c + 2 * B) ≤ t ^ 2 / (2 * (v + B * t / 3)) := by
  intro t; have hμε : 0 < μ₀ + ε := by linarith
  have hsq_t : t ^ 2 = m ^ 2 * γ ^ 2 * ε * (μ₀ + ε) := by
    dsimp [t]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hμε.le]
  have hprod_le : γ * Real.sqrt ε * Real.sqrt (μ₀ + ε) ≤ μ₀ + ε := by
    have hsqrt_le : Real.sqrt ε ≤ Real.sqrt (μ₀ + ε) := Real.sqrt_le_sqrt (by linarith)
    calc γ * Real.sqrt ε * Real.sqrt (μ₀ + ε)
        ≤ 1 * Real.sqrt (μ₀ + ε) * Real.sqrt (μ₀ + ε) := by gcongr
      _ = μ₀ + ε := by rw [one_mul, ← sq, Real.sq_sqrt hμε.le]
  have hden_le : 2 * (v + B * t / 3) ≤ m * ((6 * c + 2 * B) / 3) * (μ₀ + ε) := by
    have hv_le : v ≤ m * c * (μ₀ + ε) := hv.trans (by nlinarith [mul_pos hm hc])
    have hBt_le : B * t ≤ B * m * (μ₀ + ε) :=
      (by dsimp [t]; ring_nf : B * t = B * m * (γ * Real.sqrt ε * Real.sqrt (μ₀ + ε))) ▸
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    linarith
  have h6c2B : 0 < 6 * c + 2 * B := by positivity
  calc 3 * γ ^ 2 * m * ε / (6 * c + 2 * B)
      = (m ^ 2 * γ ^ 2 * ε * (μ₀ + ε)) / (m * ((6 * c + 2 * B) / 3) * (μ₀ + ε)) := by
          field_simp [hm.ne', hμε.ne', h6c2B.ne']
    _ ≤ (m ^ 2 * γ ^ 2 * ε * (μ₀ + ε)) / (2 * (v + B * t / 3)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    _ = t ^ 2 / (2 * (v + B * t / 3)) := by rw [hsq_t]

/-- Ratio probability inequality derived from Bennett/Bernstein concentration for mutually
independent bounded random variables. -/
theorem bernstein_ratio_tail_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ}
    (hind : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    {μ₀ B c ε γ : ℝ} (hμ₀ : 0 ≤ μ₀) (hB : 0 < B) (hc : 0 < c)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = μ₀)
    (hbnd : ∀ i, ∀ᵐ ω ∂μ, |X i ω - μ₀| ≤ B)
    (hsq : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ c * μ₀)
    (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    μ.real {ω | (μ₀ - (m : ℝ)⁻¹ * ∑ i : Fin m, X i ω) / Real.sqrt (μ₀ + ε) >
        γ * Real.sqrt ε} ≤
      Real.exp (-(3 * γ ^ 2 * (m : ℝ) * ε) / (6 * c + 2 * B)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [measureReal_le_one]
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hsqrt_pos : 0 < Real.sqrt (μ₀ + ε) := Real.sqrt_pos.mpr (by linarith)
  let Y : Fin m → Ω → ℝ := fun i ω ↦ μ₀ - X i ω
  have hY_indep : iIndepFun Y μ := hind.comp (fun _ x ↦ μ₀ - x) (fun _ ↦ by fun_prop)
  have hY_memLp : ∀ i : Fin m, MemLp (Y i) 2 μ := fun i ↦
    MemLp.of_bound ((aemeasurable_const.sub (hmeas i)).aestronglyMeasurable) B <| by
      filter_upwards [hbnd i] with ω hω; simpa [Y, Real.norm_eq_abs, abs_sub_comm] using hω
  have hX_memLp : ∀ i : Fin m, MemLp (X i) 2 μ := fun i ↦
    ((memLp_const μ₀ (μ := μ) (p := 2)).sub (hY_memLp i)).ae_eq
      (Filter.Eventually.of_forall fun ω ↦ by dsimp [Y]; ring)
  have hY_mean : ∀ i : Fin m, μ[Y i] = 0 := fun i ↦ by
    simp [Y, integral_sub (integrable_const μ₀) ((hX_memLp i).integrable one_le_two), hmean i]
  have hY_le : ∀ i : Fin m, ∀ᵐ ω ∂μ, Y i ω ≤ B := fun i ↦ by
    filter_upwards [hbnd i] with ω hω
    exact (le_abs_self _).trans (by simpa [abs_sub_comm] using hω)
  have hY_var : ∀ i : Fin m, ∫ ω, Y i ω ^ 2 ∂μ ≤ c * μ₀ := fun i ↦ by
    have hXi_int := (hX_memLp i).integrable one_le_two; have hXi2_int := (hX_memLp i).integrable_sq
    have hcalc : ∫ ω, Y i ω ^ 2 ∂μ = (∫ ω, X i ω ^ 2 ∂μ) - μ₀ ^ 2 := by
      rw [show (fun ω ↦ Y i ω ^ 2) =
          ((fun ω ↦ X i ω ^ 2) - fun ω ↦ 2 * μ₀ * X i ω) + fun _ ↦ μ₀ ^ 2 by ext; dsimp [Y]; ring,
        integral_add' (hXi2_int.sub (hXi_int.const_mul (2 * μ₀))) (integrable_const (μ₀ ^ 2)),
        integral_sub' hXi2_int (hXi_int.const_mul (2 * μ₀)), integral_const_mul, hmean i]
      simp; ring
    nlinarith [hcalc, hsq i, sq_nonneg μ₀]
  set t : ℝ := (m : ℝ) * γ * Real.sqrt ε * Real.sqrt (μ₀ + ε); have ht_pos : 0 < t := by positivity
  have hevent : {ω | (μ₀ - (m : ℝ)⁻¹ * ∑ i : Fin m, X i ω) / Real.sqrt (μ₀ + ε) > γ * Real.sqrt ε}
      ⊆ {ω | t ≤ ∑ i : Fin m, Y i ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 := mul_lt_mul_of_pos_left ((lt_div_iff₀ hsqrt_pos).mp hω) hm
    have h2 : ∑ i : Fin m, Y i ω = (m : ℝ) * μ₀ - ∑ i : Fin m, X i ω := by
      simp [Y, Finset.sum_sub_distrib]
    have hm_inv : (m : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m, X i ω) = ∑ i : Fin m, X i ω := by
      field_simp [hm.ne']
    dsimp [t]; linarith
  set v : ℝ := ∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, Y i ω ^ 2 ∂μ
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_le : v ≤ (m : ℝ) * c * μ₀ :=
    (Finset.sum_le_sum fun i _ ↦ hY_var i).trans_eq (by simp [mul_assoc])
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · exact (measureReal_mono hevent).trans <| by
      rw [hY_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        (s := Finset.univ) (fun i _ ↦ hY_memLp i) hv0.symm ht_pos]; positivity
  · refine (measureReal_mono hevent).trans <|
      (hY_indep.measureReal_sum_ge_le_exp_bennettRate (fun i _ ↦ hY_memLp i)
        (fun i _ ↦ hY_mean i) (fun i _ ↦ hY_le i) hB hv_pos ht_pos.le).trans <|
      (exp_neg_bennettRate_le_exp_neg_bernstein hB hv_pos ht_pos.le).trans <| Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact bernstein_ratio_rate_ge hm hμ₀ hε hγ0 hγ1 hB hc hv_nonneg hv_le

private lemma exists_perm_map_eq_of_card_eq {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hcard : S₁.card = S₂.card) : ∃ τ : Equiv.Perm (Fin n), S₁.map τ.toEmbedding = S₂ := by
  classical
  let e₁ : {x : Fin n // x ∈ S₁} ≃ {x : Fin n // x ∈ S₂} := Finset.equivOfCardEq hcard
  let e₂ : {x : Fin n // x ∉ S₁} ≃ {x : Fin n // x ∉ S₂} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hcard])
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨τ, ?_⟩; ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]; constructor
  · rintro ⟨a, ha, rfl⟩
    change Equiv.sumCompl (· ∈ S₂) (Equiv.sumCongr e₁ e₂ ((Equiv.sumCompl (· ∈ S₁)).symm a)) ∈ S₂
    rw [Equiv.sumCompl_symm_apply_of_pos ha]; exact (e₁ ⟨a, ha⟩).2
  · intro hx; let a := e₁.symm ⟨x, hx⟩; refine ⟨a.1, a.2, ?_⟩
    change Equiv.sumCompl (· ∈ S₂) (Equiv.sumCongr e₁ e₂ ((Equiv.sumCompl (· ∈ S₁)).symm a.1)) = x
    rw [Equiv.sumCompl_symm_apply_of_pos a.2]; simp [a]

private lemma perm_avg_eq_powersetCard_avg {n m : ℕ} (hm : m ≤ n) (F : Finset (Fin n) → ℝ) :
    (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        F (Finset.univ.map ((Fin.castLEEmb hm).trans π.toEmbedding)) =
      (((Finset.univ : Finset (Fin n)).powersetCard m).card : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, F S := by
  classical
  let Φ : Equiv.Perm (Fin n) → Finset (Fin n) :=
    fun π ↦ Finset.univ.map ((Fin.castLEEmb hm).trans π.toEmbedding)
  set U := (Finset.univ : Finset (Fin n)).powersetCard m
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), Φ π ∈ U := fun _ _ ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [Φ]⟩
  have hS₀ : Φ 1 ∈ U := hmaps 1 (Finset.mem_univ _)
  set k : ℕ := ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ Φ π = Φ 1).card
  have hΦ_mul : ∀ σ π : Equiv.Perm (Fin n), Φ (σ * π) = (Φ π).map σ.toEmbedding := fun σ π ↦ by
    ext x; simp only [Φ, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨_, ⟨a, rfl⟩, ha⟩, fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨a, ha⟩⟩
  have hfib : ∀ S ∈ U,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ Φ π = S).card = k := by
    intro S hS
    obtain ⟨τ, hτ⟩ := exists_perm_map_eq_of_card_eq
      ((Finset.mem_powersetCard.mp hS₀).2.trans (Finset.mem_powersetCard.mp hS).2.symm)
    symm; refine Finset.card_bij (fun π _ ↦ τ * π) ?_ (fun _ _ _ _ ↦ mul_left_cancel) ?_
    · intro π hπ; rw [Finset.mem_filter] at hπ ⊢
      exact ⟨Finset.mem_univ _, by rw [hΦ_mul, hπ.2, hτ]⟩
    · intro π hπ; rw [Finset.mem_filter] at hπ
      refine ⟨τ⁻¹ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [hΦ_mul, hπ.2, ← hτ]; ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ by simpa [← hax] using ha,
        fun hx ↦ ⟨τ x, ⟨x, hx, rfl⟩, by simp⟩⟩
  have hsum_F : ∑ π : Equiv.Perm (Fin n), F (Φ π) = (k : ℝ) * ∑ S ∈ U, F S := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ by
      rw [Finset.sum_congr rfl (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]),
        Finset.sum_const, hfib S hS, nsmul_eq_mul]
  have hsum_one : (Nat.factorial n : ℝ) = (k : ℝ) * (U.card : ℝ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.sum_congr rfl hfib,
      Finset.sum_const, smul_eq_mul, mul_comm] at h1; exact_mod_cast h1
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    rw [show U.card = n.choose m by simp [U]]; exact Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hk_ne : (k : ℝ) ≠ 0 := fun hk0 ↦ by rw [hk0, zero_mul] at hsum_one; linarith
  change (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), F (Φ π) =
    (U.card : ℝ)⁻¹ * ∑ S ∈ U, F S
  rw [hsum_F, hsum_one]; field_simp [hk_ne, hU_pos.ne']

/-- Finite-population without-replacement Bernstein ratio tail inequality for uniform $m$-subset
sampling, proved via Hoeffding's finite-population convex comparison and Bennett's MGF bound. -/
theorem bernstein_ratio_tail_withoutReplacement {ι : Type*} [Fintype ι]
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ Fintype.card ι) (g : ι → ℝ) {μ₀ B c ε γ : ℝ}
    (hμ₀_eq : μ₀ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, g i) (hμ₀ : 0 ≤ μ₀) (hB : 0 < B)
    (hc : 0 < c) (hbnd : ∀ i : ι, |g i - μ₀| ≤ B)
    (hsq : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, g i ^ 2 ≤ c * μ₀)
    (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    uniformPowersetProb ι m
        (fun Λ ↦ (μ₀ - (m : ℝ)⁻¹ * ∑ i ∈ Λ, g i) / Real.sqrt (μ₀ + ε) > γ * Real.sqrt ε) ≤
      Real.exp (-(3 * γ ^ 2 * (m : ℝ) * ε) / (6 * c + 2 * B)) := by
  classical
  rw [uniformPowersetProb_def]
  set n := Fintype.card ι
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hm1.trans hm2)
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hsqrt_pos : 0 < Real.sqrt (μ₀ + ε) := Real.sqrt_pos.mpr (by linarith)
  let e₀ : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let Y : Fin n → ℝ := fun j ↦ μ₀ - g (e₀ j)
  have hsum_g : ∑ j : Fin n, g (e₀ j) = ∑ i : ι, g i := Equiv.sum_comp e₀ g
  have hsum_g2 : ∑ j : Fin n, g (e₀ j) ^ 2 = ∑ i : ι, g i ^ 2 :=
    Equiv.sum_comp e₀ fun i ↦ g i ^ 2
  have hY_sum : ∑ j : Fin n, Y j = 0 := by
    rw [show ∑ j : Fin n, Y j = (n : ℝ) * μ₀ - ∑ i : ι, g i by
      simp [Y, Finset.sum_sub_distrib, hsum_g], hμ₀_eq]; field_simp [hn.ne']; ring
  have hY_le : ∀ j : Fin n, Y j ≤ B := fun j ↦
    (le_abs_self _).trans (by simpa [abs_sub_comm] using hbnd (e₀ j))
  set v_avg : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, Y j ^ 2
  have hv_avg_le : v_avg ≤ c * μ₀ := by
    have hid : ∑ j : Fin n, Y j ^ 2 =
        (∑ i : ι, g i ^ 2) - 2 * μ₀ * (∑ i : ι, g i) + (n : ℝ) * μ₀ ^ 2 := by
      rw [Finset.sum_congr rfl (fun j _ ↦ show Y j ^ 2 = g (e₀ j) ^ 2 - 2 * μ₀ * g (e₀ j) + μ₀ ^ 2
        by dsimp [Y]; ring)]
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_g2, hsum_g]
    have hsum_gi : ∑ i : ι, g i = (n : ℝ) * μ₀ := by rw [hμ₀_eq]; field_simp [hn.ne']
    have hv_eq : v_avg = (n : ℝ)⁻¹ * (∑ i : ι, g i ^ 2) - μ₀ ^ 2 := by
      dsimp [v_avg]; rw [hid, hsum_gi]; field_simp [hn.ne']; ring
    nlinarith [hsq, sq_nonneg μ₀]
  set v : ℝ := (m : ℝ) * v_avg
  set t : ℝ := (m : ℝ) * γ * Real.sqrt ε * Real.sqrt (μ₀ + ε); have ht_pos : 0 < t := by positivity
  let mapE : Finset (Fin n) ↪ Finset ι := (Finset.mapEmbedding e₀.toEmbedding).toEmbedding
  have hpow_map : (Finset.univ : Finset ι).powersetCard m =
      ((Finset.univ : Finset (Fin n)).powersetCard m).map mapE := by
    rw [show (Finset.univ : Finset ι) = (Finset.univ : Finset (Fin n)).map e₀.toEmbedding by
      ext x; simp, Finset.powersetCard_map]
  set U_fin := (Finset.univ : Finset (Fin n)).powersetCard m
  let badPred : Finset (Fin n) → Prop := fun S ↦ t ≤ ∑ j ∈ S, Y j
  have hfilter_le :
      ((((Finset.univ : Finset ι).powersetCard m).filter fun Λ ↦
          (μ₀ - (m : ℝ)⁻¹ * ∑ i ∈ Λ, g i) / Real.sqrt (μ₀ + ε) > γ * Real.sqrt ε).card : ℝ) /
        (((Finset.univ : Finset ι).powersetCard m).card : ℝ) ≤
      (U_fin.card : ℝ)⁻¹ * ∑ S ∈ U_fin, (if badPred S then (1 : ℝ) else 0) := by
    rw [hpow_map, Finset.card_map, Finset.filter_map, Finset.card_map, div_eq_inv_mul]
    gcongr; rw [Finset.sum_boole]
    refine Nat.cast_le.mpr (Finset.card_le_card fun S hS ↦ ?_)
    rw [Finset.mem_filter] at hS ⊢; refine ⟨hS.1, ?_⟩
    have hcardS : S.card = m := (Finset.mem_powersetCard.mp hS.1).2
    have h1 : γ * Real.sqrt ε * Real.sqrt (μ₀ + ε) < μ₀ - (m : ℝ)⁻¹ * ∑ j ∈ S, g (e₀ j) := by
      simpa [mapE, Finset.sum_map] using (lt_div_iff₀ hsqrt_pos).mp hS.2
    have hsumY : ∑ j ∈ S, Y j = (m : ℝ) * μ₀ - ∑ j ∈ S, g (e₀ j) := by
      simp [Y, Finset.sum_sub_distrib, hcardS]
    have h3 := mul_lt_mul_of_pos_left h1 hm
    have hm_inv : (m : ℝ) * ((m : ℝ)⁻¹ * ∑ j ∈ S, g (e₀ j)) = ∑ j ∈ S, g (e₀ j) := by
      field_simp [hm.ne']
    dsimp [badPred, t]; linarith
  have hv_avg_nonneg : 0 ≤ v_avg :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hv_nonneg : 0 ≤ v := by positivity
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have hY_zero : ∀ j : Fin n, Y j = 0 := by
      have hsum0 : ∑ j : Fin n, Y j ^ 2 = 0 :=
        (mul_eq_zero.mp (show v_avg = 0 by nlinarith)).resolve_left (inv_ne_zero hn.ne')
      exact fun j ↦ sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (Y i)).mp hsum0 j (Finset.mem_univ j)
    have hnone : ∑ S ∈ U_fin, (if badPred S then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun S _ ↦ ite_eq_right_iff.mpr fun hbad ↦ by
        dsimp [badPred] at hbad; simp [hY_zero] at hbad; linarith
    exact hfilter_le.trans (by rw [hnone, mul_zero]; positivity)
  set u : ℝ := B * t / v; have hu_pos : 0 < u := by positivity
  set lam : ℝ := Real.log (1 + u) / B
  have hlam : 0 ≤ lam := div_nonneg (Real.log_nonneg (by linarith)) hB.le
  have hchernoff :
      (U_fin.card : ℝ)⁻¹ * ∑ S ∈ U_fin, (if badPred S then (1 : ℝ) else 0) ≤
        Real.exp (-lam * t) *
          ((U_fin.card : ℝ)⁻¹ * ∑ S ∈ U_fin, Real.exp (lam * ∑ j ∈ S, Y j)) := by
    rw [← mul_assoc, mul_comm (Real.exp (-lam * t)), mul_assoc]; gcongr; rw [Finset.mul_sum]
    gcongr with S _hS; split_ifs with hbad
    · rw [← Real.exp_add]; exact Real.one_le_exp (by dsimp [badPred] at hbad; nlinarith)
    · positivity
  have hperm_eq : (U_fin.card : ℝ)⁻¹ * ∑ S ∈ U_fin, Real.exp (lam * ∑ j ∈ S, Y j) =
      (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        Real.exp (lam * ∑ k : Fin m, Y (π (Fin.castLEEmb hm2 k))) := by
    rw [← perm_avg_eq_powersetCard_avg hm2 (fun S ↦ Real.exp (lam * ∑ j ∈ S, Y j))]
    exact congrArg _ (Finset.sum_congr rfl fun π _ ↦ by rw [Finset.sum_map]; rfl)
  have hhoeff : (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        Real.exp (lam * ∑ k : Fin m, Y (π (Fin.castLEEmb hm2 k))) ≤
      ((n : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Fin n, Real.exp (lam * ∑ k : Fin m, Y (σ k)) :=
    hoeffding_withoutReplacement_le_withReplacement_sum_univ
      (convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ lam)) (Fin.castLEEmb hm2) Y
  have hwith_rep : ((n : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Fin n, Real.exp (lam * ∑ k : Fin m, Y (σ k)) =
      ((n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (lam * Y j)) ^ m := by
    rw [show ∑ σ : Fin m → Fin n, Real.exp (lam * ∑ k : Fin m, Y (σ k)) =
        (∑ j : Fin n, Real.exp (lam * Y j)) ^ m by
      calc ∑ σ : Fin m → Fin n, Real.exp (lam * ∑ k : Fin m, Y (σ k))
          = ∑ σ : Fin m → Fin n, ∏ k : Fin m, Real.exp (lam * Y (σ k)) :=
            Finset.sum_congr rfl fun σ _ ↦ by rw [Finset.mul_sum, Real.exp_sum]
        _ = ∏ _k : Fin m, ∑ j : Fin n, Real.exp (lam * Y j) :=
            (Fintype.prod_sum fun (_ : Fin m) (j : Fin n) ↦ Real.exp (lam * Y j)).symm
        _ = (∑ j : Fin n, Real.exp (lam * Y j)) ^ m := by simp, ← inv_pow, ← mul_pow]
  have hsingle_mgf : (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (lam * Y j) ≤
      Real.exp ((bennettPhi (lam * B) / B ^ 2) * v_avg) := by
    set kB : ℝ := bennettPhi (lam * B) / B ^ 2
    calc (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (lam * Y j)
        ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, (1 + lam * Y j + kB * Y j ^ 2) := by
          gcongr with j _; exact exp_mul_le_one_add_mul_add_bennettPhi hB hlam (hY_le j)
      _ = 1 + kB * v_avg := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, ← Finset.mul_sum, hY_sum, mul_zero, add_zero]
          dsimp [v_avg]; field_simp [hn.ne']
      _ ≤ Real.exp (kB * v_avg) := by linarith [Real.add_one_le_exp (kB * v_avg)]
  have hpow_mgf : ((n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (lam * Y j)) ^ m ≤
      Real.exp ((v / B ^ 2) * bennettPhi (lam * B)) :=
    (pow_le_pow_left₀ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
      hsingle_mgf m).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; dsimp [v]; ring)
  have hrate_eq : Real.exp (-lam * t) * Real.exp ((v / B ^ 2) * bennettPhi (lam * B)) =
      Real.exp (-(v / B ^ 2) * bennettRate u) := by
    rw [← Real.exp_add]; congr 1
    have htb : lam * B = Real.log (1 + u) := div_mul_cancel₀ _ hB.ne'
    have hte : lam * t = (v / B ^ 2) * (Real.log (1 + u) * u) := by
      dsimp [lam, u]; field_simp [hB.ne', hv_pos.ne']
    rw [htb, neg_mul, hte, ← mul_sub_bennettPhi_log_one_add (u := u) (by linarith)]; ring
  have hmgf_bound :
      (U_fin.card : ℝ)⁻¹ * ∑ S ∈ U_fin, Real.exp (lam * ∑ j ∈ S, Y j) ≤
        Real.exp ((v / B ^ 2) * bennettPhi (lam * B)) := by
    rw [hperm_eq]; exact hhoeff.trans (by rw [hwith_rep]; exact hpow_mgf)
  have hv_le : v ≤ (m : ℝ) * c * μ₀ := by
    dsimp [v]; exact (mul_le_mul_of_nonneg_left hv_avg_le hm.le).trans_eq (by ring)
  refine hfilter_le.trans (hchernoff.trans <|
    ((mul_le_mul_of_nonneg_left hmgf_bound (Real.exp_pos _).le).trans_eq hrate_eq).trans <|
    (exp_neg_bennettRate_le_exp_neg_bernstein hB hv_pos ht_pos.le).trans <| Real.exp_le_exp.mpr ?_)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact bernstein_ratio_rate_ge hm hμ₀ hε hγ0 hγ1 hB hc hv_nonneg hv_le

/-! ### 3. Lipschitz Stability of Full and Empirical Prediction Errors -/

/-- Lipschitz bound on the empirical mean squared prediction error over any nonempty observation
subset $\boldsymbol{\Lambda} \subseteq \boldsymbol{\Omega}$. -/
theorem lemma4_subsetError {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ)
    {Λ : Finset (Grid N)} (hΛ : Λ.Nonempty) {M : ℝ} {f u₁ u₂ : Grid N → ℝ}
    (hf : ∀ k : Grid N, f k ∈ Set.Icc 0 M) (hu₁ : ∀ k : Grid N, u₁ k ∈ Set.Icc 0 M)
    (hu₂ : ∀ k : Grid N, u₂ k ∈ Set.Icc 0 M) :
    |subsetError A Λ f u₁ - subsetError A Λ f u₂| ≤
      2 * matLinfOpNorm A ^ 2 * M * gridLinfNorm (u₁ - u₂) := by
  obtain ⟨k₀, hk₀⟩ := hΛ
  have hM : 0 ≤ M := (hf k₀).1.trans (hf k₀).2
  have hcard_pos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k₀, hk₀⟩)
  have hw_le : gridLinfNorm (u₁ + u₂ - (2 : ℝ) • f) ≤ 2 * M := by
    rw [gridLinfNorm_le_iff (by positivity)]; intro k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_le]
    constructor <;> linarith [(hu₁ k).1, (hu₁ k).2, (hu₂ k).1, (hu₂ k).2, (hf k).1, (hf k).2]
  have hAw_le : gridLinfNorm (A *ᵥ (u₁ + u₂ - (2 : ℝ) • f)) ≤ 2 * matLinfOpNorm A * M :=
    (gridLinfNorm_mulVec_le A _).trans
      ((mul_le_mul_of_nonneg_left hw_le (matLinfOpNorm_nonneg A)).trans_eq (by ring))
  have hterm : ∀ k : Grid N,
      |((A *ᵥ u₁) k - (A *ᵥ f) k) ^ 2 - ((A *ᵥ u₂) k - (A *ᵥ f) k) ^ 2| ≤
        2 * matLinfOpNorm A ^ 2 * M * gridLinfNorm (u₁ - u₂) := fun k ↦ by
    rw [show ((A *ᵥ u₁) k - (A *ᵥ f) k) ^ 2 - ((A *ᵥ u₂) k - (A *ᵥ f) k) ^ 2 =
        (A *ᵥ (u₁ + u₂ - (2 : ℝ) • f)) k * (A *ᵥ (u₁ - u₂)) k by
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring, abs_mul]
    calc |(A *ᵥ (u₁ + u₂ - (2 : ℝ) • f)) k| * |(A *ᵥ (u₁ - u₂)) k|
        ≤ gridLinfNorm (A *ᵥ (u₁ + u₂ - (2 : ℝ) • f)) * gridLinfNorm (A *ᵥ (u₁ - u₂)) :=
          mul_le_mul (abs_apply_le_gridLinfNorm _ k) (abs_apply_le_gridLinfNorm _ k)
            (abs_nonneg _) (gridLinfNorm_nonneg _)
      _ ≤ (2 * matLinfOpNorm A * M) * (matLinfOpNorm A * gridLinfNorm (u₁ - u₂)) :=
          mul_le_mul hAw_le (gridLinfNorm_mulVec_le A (u₁ - u₂)) (gridLinfNorm_nonneg _)
            (mul_nonneg (mul_nonneg (by positivity) (matLinfOpNorm_nonneg A)) hM)
      _ = 2 * matLinfOpNorm A ^ 2 * M * gridLinfNorm (u₁ - u₂) := by ring
  rw [subsetError_def, subsetError_def, ← sub_div, abs_div, abs_of_pos hcard_pos,
    ← Finset.sum_sub_distrib, div_le_iff₀ hcard_pos]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by simp [mul_comm]))

/-- Lipschitz bound on the full-grid mean squared prediction error on
$[0, M]^{\boldsymbol{\Omega}}$. -/
theorem lemma4_fullError {N : ℕ} (hN : 1 ≤ N) (A : Matrix (Grid N) (Grid N) ℝ) {M : ℝ}
    {f u₁ u₂ : Grid N → ℝ} (hf : ∀ k : Grid N, f k ∈ Set.Icc 0 M)
    (hu₁ : ∀ k : Grid N, u₁ k ∈ Set.Icc 0 M) (hu₂ : ∀ k : Grid N, u₂ k ∈ Set.Icc 0 M) :
    |fullError A f u₁ - fullError A f u₂| ≤
      2 * matLinfOpNorm A ^ 2 * M * gridLinfNorm (u₁ - u₂) := by
  have hfull_eq : ∀ u : Grid N → ℝ, fullError A f u = subsetError A Finset.univ f u := fun u ↦ by
    rw [fullError_def, gridL2NormSq_def, subsetError_def]; simp [sq]
  rw [hfull_eq u₁, hfull_eq u₂]
  exact lemma4_subsetError A ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩ hf hu₁ hu₂

/-! ### 4. Uniform Ratio Probability Inequality over Hypothesis Spaces -/

/-- Uniform ratio probability inequality for bounded hypothesis spaces in terms of the
$\ell_\infty$ covering number. -/
theorem prop2_ratio_prob_bound {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    {A : Matrix (Grid N) (Grid N) ℝ} {M ε γ : ℝ}
    (hM : 0 < M) (hA : 0 < matLinfOpNorm A) (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {f : Grid N → ℝ} (hf : ∀ k : Grid N, f k ∈ Set.Icc 0 M)
    {S : Set (Grid N → ℝ)} (hS : ∀ u ∈ S, ∀ k : Grid N, u k ∈ Set.Icc 0 M) :
    uniformSubsetProb N m
        (fun Λ ↦ ∃ u ∈ S,
          (fullError A f u - subsetError A Λ f u) / Real.sqrt (fullError A f u + ε) >
            4 * γ * Real.sqrt ε) ≤
      ((coveringNum S (γ * ε / (2 * matLinfOpNorm A ^ 2 * M)) : ℝ≥0∞)).toReal *
        Real.exp (-(3 * γ ^ 2 * (m : ℝ) * ε) / (8 * matLinfOpNorm A ^ 2 * M ^ 2)) := by
  classical
  set r : ℝ := γ * ε / (2 * matLinfOpNorm A ^ 2 * M); have hr_pos : 0 < r := by positivity
  have hcov_ne_top : coveringNum S r ≠ ⊤ := coveringNum_ne_top_of_mem_box hM.le hr_pos hS
  rw [coveringNum_def] at hcov_ne_top
  obtain ⟨C, hCS, hCfin, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber hcov_ne_top
  let F : Finset (Grid N → ℝ) := hCfin.toFinset
  have hF_card : (F.card : ℝ) = ((coveringNum S r : ℝ≥0∞)).toReal := by
    rw [coveringNum_def, ← hCcard,
      show C.encard = (F.card : ℕ∞) by simpa [F] using hCfin.encard_eq_coe_toFinset_card,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
  have hcover_event : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      (∃ u ∈ S, (fullError A f u - subsetError A Λ f u) / Real.sqrt (fullError A f u + ε) >
        4 * γ * Real.sqrt ε) →
      ∃ u₀ ∈ F, (fullError A f u₀ - subsetError A Λ f u₀) / Real.sqrt (fullError A f u₀ + ε) >
        γ * Real.sqrt ε := by
    intro Λ hΛ ⟨u, huS, hu_bad⟩
    have hΛ_ne : Λ.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hΛ).2]; omega)
    have hcov_sub := Metric.isCover_iff_subset_iUnion_closedBall.mp hCcov huS
    simp only [Set.mem_iUnion, Metric.mem_closedBall] at hcov_sub
    obtain ⟨u₀, hu₀C, hdist⟩ := hcov_sub; have hu₀S : u₀ ∈ S := hCS hu₀C
    have hnorm_diff : gridLinfNorm (u - u₀) ≤ r := by
      rw [gridLinfNorm_def, ← dist_eq_norm]; simpa [Real.coe_toNNReal r hr_pos.le] using hdist
    have h2Mr : 2 * matLinfOpNorm A ^ 2 * M * r = γ * ε := by dsimp [r]; field_simp [hA.ne', hM.ne']
    have hE_diff : |fullError A f u - fullError A f u₀| ≤ γ * ε :=
      (lemma4_fullError hN A hf (hS u huS) (hS u₀ hu₀S)).trans
        ((mul_le_mul_of_nonneg_left hnorm_diff (by positivity)).trans_eq h2Mr)
    have hEL_diff : |subsetError A Λ f u - subsetError A Λ f u₀| ≤ γ * ε :=
      (lemma4_subsetError A hΛ_ne hf (hS u huS) (hS u₀ hu₀S)).trans
        ((mul_le_mul_of_nonneg_left hnorm_diff (by positivity)).trans_eq h2Mr)
    have hEu_nn := fullError_nonneg A f u; have hEu₀_nn := fullError_nonneg A f u₀
    have hsqrt_u_pos : 0 < Real.sqrt (fullError A f u + ε) := Real.sqrt_pos.mpr (by linarith)
    have hsqrt_u₀_pos : 0 < Real.sqrt (fullError A f u₀ + ε) := Real.sqrt_pos.mpr (by linarith)
    have hε_le_sqrt : γ * ε ≤ γ * Real.sqrt ε * Real.sqrt (fullError A f u + ε) := by
      have hsq_le : Real.sqrt ε ≤ Real.sqrt (fullError A f u + ε) :=
        Real.sqrt_le_sqrt (by linarith)
      calc γ * ε = γ * Real.sqrt ε * Real.sqrt ε := by rw [mul_assoc, ← sq, Real.sq_sqrt hε.le]
        _ ≤ γ * Real.sqrt ε * Real.sqrt (fullError A f u + ε) := by gcongr
    have hsqrt_u₀_le : Real.sqrt (fullError A f u₀ + ε) ≤ 2 * Real.sqrt (fullError A f u + ε) := by
      have h4 : fullError A f u₀ + ε ≤ 4 * (fullError A f u + ε) := by
        have := (abs_le.mp hE_diff).1; nlinarith
      exact (Real.sqrt_le_sqrt h4).trans_eq (by rw [Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
    have hnum_gt := (lt_div_iff₀ hsqrt_u_pos).mp hu_bad
    refine ⟨u₀, hCfin.mem_toFinset.mpr hu₀C, (lt_div_iff₀ hsqrt_u₀_pos).mpr ?_⟩
    have hE_low := (abs_le.mp hE_diff).2; have hEL_low := (abs_le.mp hEL_diff).1
    calc γ * Real.sqrt ε * Real.sqrt (fullError A f u₀ + ε)
        ≤ γ * Real.sqrt ε * (2 * Real.sqrt (fullError A f u + ε)) := by gcongr
      _ = 4 * γ * Real.sqrt ε * Real.sqrt (fullError A f u + ε) -
            2 * (γ * Real.sqrt ε * Real.sqrt (fullError A f u + ε)) := by ring
      _ < (fullError A f u - subsetError A Λ f u) - 2 * (γ * ε) := by linarith
      _ ≤ fullError A f u₀ - subsetError A Λ f u₀ := by linarith
  have hcenter_tail : ∀ u₀ ∈ F,
      uniformSubsetProb N m
          (fun Λ ↦ (fullError A f u₀ - subsetError A Λ f u₀) / Real.sqrt (fullError A f u₀ + ε) >
            γ * Real.sqrt ε) ≤
        Real.exp (-(3 * γ ^ 2 * (m : ℝ) * ε) / (8 * matLinfOpNorm A ^ 2 * M ^ 2)) := by
    intro u₀ hu₀F; have hu₀S : u₀ ∈ S := hCS (hCfin.mem_toFinset.mp hu₀F)
    let ξ : Grid N → ℝ := fun k ↦ ((A *ᵥ u₀) k - (A *ᵥ f) k) ^ 2
    set B : ℝ := matLinfOpNorm A ^ 2 * M ^ 2; have hB_pos : 0 < B := by positivity
    have hξ_le : ∀ k : Grid N, ξ k ≤ B := fun k ↦ by
      have huf_box : gridLinfNorm (u₀ - f) ≤ M := by
        rw [gridLinfNorm_le_iff hM.le]; intro n; simp only [Pi.sub_apply, abs_le]
        constructor <;> linarith [(hS u₀ hu₀S n).1, (hS u₀ hu₀S n).2, (hf n).1, (hf n).2]
      have hAuf : |(A *ᵥ (u₀ - f)) k| ≤ matLinfOpNorm A * M :=
        (abs_apply_le_gridLinfNorm _ k).trans ((gridLinfNorm_mulVec_le A (u₀ - f)).trans
          (mul_le_mul_of_nonneg_left huf_box (matLinfOpNorm_nonneg A)))
      dsimp [ξ, B]
      rw [show (A *ᵥ u₀) k - (A *ᵥ f) k = (A *ᵥ (u₀ - f)) k by simp [Matrix.mulVec_sub], ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hAuf 2).trans_eq (by ring)
    set μ₀ : ℝ := fullError A f u₀
    have hcard_grid : (Fintype.card (Grid N) : ℝ) = (N ^ 2 : ℝ) := by exact_mod_cast card_grid N
    have hμ₀_eq : μ₀ = (Fintype.card (Grid N) : ℝ)⁻¹ * ∑ k : Grid N, ξ k := by
      dsimp [μ₀, ξ]; rw [fullError_def, gridL2NormSq_def, hcard_grid, div_eq_inv_mul]; congr 2
    have hμ₀_le : μ₀ ≤ B := by
      have hN2_pos : (0 : ℝ) < (N ^ 2 : ℝ) := by positivity
      rw [hμ₀_eq, hcard_grid]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hξ_le k)
        (by positivity)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, card_grid,
          nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ hN2_pos.ne'])
    have hbnd : ∀ k : Grid N, |ξ k - μ₀| ≤ B := fun k ↦
      abs_le.mpr ⟨by linarith [sq_nonneg ((A *ᵥ u₀) k - (A *ᵥ f) k)],
        by linarith [hξ_le k, fullError_nonneg A f u₀]⟩
    have hsq : (Fintype.card (Grid N) : ℝ)⁻¹ * ∑ k : Grid N, ξ k ^ 2 ≤ B * μ₀ := by
      rw [hμ₀_eq, ← mul_assoc, mul_comm B, mul_assoc]
      refine mul_le_mul_of_nonneg_left (by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hξ_le k) (sq_nonneg _)) (by positivity)
    have htail := bernstein_ratio_tail_withoutReplacement hm1 (by rwa [card_grid]) ξ
      hμ₀_eq (fullError_nonneg A f u₀) hB_pos hB_pos hbnd hsq hε hγ0 hγ1.le
    have hprob_le :
        uniformSubsetProb N m (fun Λ ↦ (fullError A f u₀ - subsetError A Λ f u₀) /
            Real.sqrt (fullError A f u₀ + ε) > γ * Real.sqrt ε) ≤
          uniformPowersetProb (Grid N) m
            (fun Λ ↦ (μ₀ - (m : ℝ)⁻¹ * ∑ k ∈ Λ, ξ k) / Real.sqrt (μ₀ + ε) > γ * Real.sqrt ε) := by
      change uniformSubsetProb N m _ ≤ uniformSubsetProb N m _
      refine uniformSubsetProb_mono fun Λ hΛ hgt ↦ ?_
      have hΛ_card : (Λ.card : ℝ) = (m : ℝ) := by exact_mod_cast (Finset.mem_powersetCard.mp hΛ).2
      rwa [← show subsetError A Λ f u₀ = (m : ℝ)⁻¹ * ∑ k ∈ Λ, ξ k by
        rw [subsetError_def, hΛ_card, div_eq_inv_mul]]
    exact (hprob_le.trans htail).trans_eq (by congr 1; dsimp [B]; ring)
  exact (uniformSubsetProb_mono hcover_event).trans <|
    (uniformSubsetProb_exists_mem_le_sum F _).trans <|
    (Finset.sum_le_sum hcenter_tail).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hF_card])

/-! ### 5. High-Probability Restoration Error Bound -/

private lemma matLinfOpNorm_pos_of_minSingularValue_pos {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Grid N) (Grid N) ℝ} (hσ : 0 < matMinSingularValue A) : 0 < matLinfOpNorm A := by
  let k₀ : Grid N := (⟨0, by omega⟩, ⟨0, by omega⟩); let u₀ : Grid N → ℝ := Pi.single k₀ 1
  have hu₀_l2 : gridL2NormSq u₀ = 1 := by
    rw [gridL2NormSq_def, Finset.sum_eq_single k₀ (fun _ _ hk ↦ by simp [u₀, hk])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp [u₀]
  have hAu₀_pos : 0 < gridL2NormSq (A *ᵥ u₀) := by
    have h := sq_matMinSingularValue_mul_gridL2NormSq_le A u₀
    rw [hu₀_l2, mul_one] at h; exact lt_of_lt_of_le (sq_pos_of_pos hσ) h
  have hAu₀_linf_pos : 0 < gridLinfNorm (A *ᵥ u₀) := by
    by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (gridLinfNorm_nonneg _)
    have hall : ∀ k : Grid N, (A *ᵥ u₀) k = 0 := fun k ↦
      abs_nonpos_iff.mp (by simpa [h0] using abs_apply_le_gridLinfNorm (A *ᵥ u₀) k)
    rw [gridL2NormSq_def] at hAu₀_pos; simp [hall] at hAu₀_pos
  have hu₀_linf_le : gridLinfNorm u₀ ≤ 1 := by
    rw [gridLinfNorm_le_iff zero_le_one]; intro k; by_cases hk : k = k₀ <;> simp [u₀, hk]
  nlinarith [gridLinfNorm_mulVec_le A u₀, matLinfOpNorm_nonneg A]

/-- High-probability bound on the forward-model prediction error
$\mathcal{E}(\mathbf{u}^{\boldsymbol{\Lambda}}) \le \sigma_{\min}^2 \varepsilon +
\frac{16}{3}\eta^2$ over any deterministic superset $S \subseteq [0, M]^{\boldsymbol{\Omega}}$. -/
theorem remark2_fullError_prob_bound_of_mem_set {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m)
    (hm2 : m ≤ N ^ 2) {A : Matrix (Grid N) (Grid N) ℝ} {σMin CInf M η ε : ℝ}
    (hA1 : AssumptionA1 A σMin CInf) (hM : 0 < M) (hε : 0 < ε)
    {f : Grid N → ℝ} {g uStar : Finset (Grid N) → Grid N → ℝ}
    (hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      f ∈ FeasibleSet A Λ (g Λ) M η)
    (hu_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      uStar Λ ∈ FeasibleSet A Λ (g Λ) M η)
    {S : Set (Grid N → ℝ)} (hS_box : ∀ u ∈ S, ∀ k : Grid N, u k ∈ Set.Icc 0 M)
    (hu_mem : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m, uStar Λ ∈ S) :
    1 - ((coveringNum S (σMin ^ 2 * ε / (12 * CInf ^ 2 * M)) : ℝ≥0∞)).toReal *
        Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2)) ≤
      uniformSubsetProb N m (fun Λ ↦
        fullError A f (uStar Λ) ≤ σMin ^ 2 * ε + (16 / 3 : ℝ) * η ^ 2) := by
  rcases assumptionA1_iff A σMin CInf |>.mp hA1 with ⟨hσ_pos, hσ_le, hCInf_ge⟩
  have hA_pos : 0 < matLinfOpNorm A :=
    matLinfOpNorm_pos_of_minSingularValue_pos hN (lt_of_lt_of_le hσ_pos hσ_le)
  have hCInf_pos : 0 < CInf := lt_of_lt_of_le hA_pos hCInf_ge
  obtain ⟨Λ₀, hΛ₀⟩ : ((Finset.univ : Finset (Grid N)).powersetCard m).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa [sq] using hm2)
  have hf_box : ∀ k : Grid N, f k ∈ Set.Icc 0 M := (mem_feasibleSet_iff.mp (hf_feas Λ₀ hΛ₀)).1
  set ε' : ℝ := σMin ^ 2 * ε; have hε'_pos : 0 < ε' := by positivity
  set γ : ℝ := Real.sqrt 2 / 8
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hprop2 := prop2_ratio_prob_bound hN hm1 hm2 hM hA_pos hε'_pos hγ0 hγ1 hf_box hS_box
  have hgood_imp : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      ¬ (∃ u ∈ S, (fullError A f u - subsetError A Λ f u) / Real.sqrt (fullError A f u + ε') >
        4 * γ * Real.sqrt ε') →
      fullError A f (uStar Λ) ≤ ε' + (16 / 3 : ℝ) * η ^ 2 := by
    intro Λ hΛ hnot_bad; push Not at hnot_bad
    set E : ℝ := fullError A f (uStar Λ); have hE_nn := fullError_nonneg A f (uStar Λ)
    have hdiff_le : E - subsetError A Λ f (uStar Λ) ≤ 4 * γ * Real.sqrt ε' * Real.sqrt (E + ε') :=
      (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))).mp (hnot_bad (uStar Λ) (hu_mem Λ hΛ))
    have hEL_le : subsetError A Λ f (uStar Λ) ≤ 4 * η ^ 2 := by
      have hfL := (mem_feasibleSet_iff.mp (hf_feas Λ hΛ)).2
      have huL := (mem_feasibleSet_iff.mp (hu_feas Λ hΛ)).2
      have hcard_pos : (0 : ℝ) < (Λ.card : ℝ) := by
        rw [(Finset.mem_powersetCard.mp hΛ).2]; exact Nat.cast_pos.mpr hm1
      rw [subsetError_def]
      have hsum_le : ∑ k ∈ Λ, ((A *ᵥ uStar Λ) k - (A *ᵥ f) k) ^ 2 ≤
          2 * (∑ k ∈ Λ, ((A *ᵥ uStar Λ) k - g Λ k) ^ 2) +
            2 * (∑ k ∈ Λ, ((A *ᵥ f) k - g Λ k) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ ↦ by
          nlinarith [sq_nonneg (((A *ᵥ uStar Λ) k - g Λ k) + ((A *ᵥ f) k - g Λ k))]
      calc (∑ k ∈ Λ, ((A *ᵥ uStar Λ) k - (A *ᵥ f) k) ^ 2) / (Λ.card : ℝ)
          ≤ (2 * (∑ k ∈ Λ, ((A *ᵥ uStar Λ) k - g Λ k) ^ 2) +
              2 * (∑ k ∈ Λ, ((A *ᵥ f) k - g Λ k) ^ 2)) / (Λ.card : ℝ) := by gcongr
        _ = 2 * ((∑ k ∈ Λ, ((A *ᵥ uStar Λ) k - g Λ k) ^ 2) / (Λ.card : ℝ)) +
              2 * ((∑ k ∈ Λ, ((A *ᵥ f) k - g Λ k) ^ 2) / (Λ.card : ℝ)) := by ring
        _ ≤ 2 * η ^ 2 + 2 * η ^ 2 := by gcongr
        _ = 4 * η ^ 2 := by ring
    have hamgm : 4 * γ * Real.sqrt ε' * Real.sqrt (E + ε') ≤
        (1 / 4 : ℝ) * E + (3 / 4 : ℝ) * ε' := by
      rw [show 4 * γ = Real.sqrt 2 / 2 by dsimp [γ]; ring]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [show (Real.sqrt 2 / 2 * Real.sqrt ε' * Real.sqrt (E + ε')) ^ 2 =
        (1 / 2 : ℝ) * ε' * (E + ε') by
          rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hε'_pos.le,
            Real.sq_sqrt (by linarith)]; ring]
      nlinarith [sq_nonneg ((1 / 4 : ℝ) * (E + ε') - (1 / 2 : ℝ) * ε')]
    linarith
  set r₁ : ℝ := σMin ^ 2 * ε / (12 * CInf ^ 2 * M)
  set r₀ : ℝ := γ * ε' / (2 * matLinfOpNorm A ^ 2 * M); have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_le_r₀ : r₁ ≤ r₀ := by
    have hsqrt2_ge : (4 : ℝ) / 3 ≤ Real.sqrt 2 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h8sqrt2 : (1 : ℝ) ≤ 6 * γ := by dsimp [γ]; linarith
    have h12 : 2 * matLinfOpNorm A ^ 2 * M ≤ 12 * γ * CInf ^ 2 * M := by
      calc 2 * matLinfOpNorm A ^ 2 * M ≤ 2 * CInf ^ 2 * M := by gcongr
        _ = 1 * (2 * CInf ^ 2 * M) := by ring
        _ ≤ (6 * γ) * (2 * CInf ^ 2 * M) := by gcongr
        _ = 12 * γ * CInf ^ 2 * M := by ring
    dsimp [r₁, r₀, ε']; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left h12 (by positivity)).trans_eq (by ring)
  have hcov_mono : ((coveringNum S r₀ : ℝ≥0∞)).toReal ≤ ((coveringNum S r₁ : ℝ≥0∞)).toReal := by
    have hne₁ : (coveringNum S r₁ : ℝ≥0∞) ≠ ⊤ := by
      rw [ne_eq, ENat.toENNReal_eq_top]; exact coveringNum_ne_top_of_mem_box hM.le hr₁_pos hS_box
    apply ENNReal.toReal_mono hne₁; rw [ENat.toENNReal_le, coveringNum_def, coveringNum_def]
    exact Metric.coveringNumber_anti (Real.toNNReal_mono hr₁_le_r₀)
  have hexp_mono : Real.exp (-(3 * γ ^ 2 * (m : ℝ) * ε') / (8 * matLinfOpNorm A ^ 2 * M ^ 2)) ≤
      Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2)) := by
    apply Real.exp_le_exp.mpr; rw [neg_div, neg_div, neg_le_neg_iff]
    rw [show γ ^ 2 = (1 / 32 : ℝ) by dsimp [γ]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      show 3 * (1 / 32 : ℝ) * (m : ℝ) * ε' / (8 * matLinfOpNorm A ^ 2 * M ^ 2) =
        (3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * matLinfOpNorm A ^ 2 * M ^ 2) by dsimp [ε']; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  have hprod_le : ((coveringNum S r₀ : ℝ≥0∞)).toReal *
      Real.exp (-(3 * γ ^ 2 * (m : ℝ) * ε') / (8 * matLinfOpNorm A ^ 2 * M ^ 2)) ≤
    ((coveringNum S r₁ : ℝ≥0∞)).toReal *
      Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2)) := by gcongr
  have hcompl := uniformSubsetProb_compl hm2
    (fun Λ ↦ ∃ u ∈ S, (fullError A f u - subsetError A Λ f u) / Real.sqrt (fullError A f u + ε') >
      4 * γ * Real.sqrt ε')
  refine (?_ : 1 - _ ≤ uniformSubsetProb N m (fun Λ ↦ ¬ ∃ u ∈ S, _)).trans
    (uniformSubsetProb_mono hgood_imp)
  linarith [hprop2.trans hprod_le]

/-- High-probability bound on the forward-model prediction error
$\frac{1}{|\boldsymbol{\Omega}|}\|\mathbf{A}\mathbf{u}^{\boldsymbol{\Lambda}} -
\mathbf{A}\mathbf{f}\|_{\ell_2(\boldsymbol{\Omega})}^2 \le
\sigma_{\min}^2 \varepsilon + \frac{16}{3}\eta^2$ in terms of `HypothesisSpaceNoData`. -/
theorem remark2_fullError_prob_bound {r N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    {a : BandIdx r → Filter2D} {L : ℕ} {lam : ℕ → BandIdx r → Grid N → ℝ}
    {A : Matrix (Grid N) (Grid N) ℝ} {σMin CInf M η ε : ℝ}
    (hA1 : AssumptionA1 A σMin CInf) (hM : 0 < M) (hε : 0 < ε)
    {f : Grid N → ℝ} {g uStar : Finset (Grid N) → Grid N → ℝ}
    (hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      f ∈ FeasibleSet A Λ (g Λ) M η)
    (huStar : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      IsWaveletFrameMinimizer a L lam A Λ (g Λ) M η (uStar Λ)) :
    1 - ((coveringNum (HypothesisSpaceNoData a L lam f M)
          (σMin ^ 2 * ε / (12 * CInf ^ 2 * M)) : ℝ≥0∞)).toReal *
        Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2)) ≤
      uniformSubsetProb N m (fun Λ ↦
        fullError A f (uStar Λ) ≤ σMin ^ 2 * ε + (16 / 3 : ℝ) * η ^ 2) :=
  remark2_fullError_prob_bound_of_mem_set hN hm1 hm2 hA1 hM hε hf_feas
    (fun Λ hΛ ↦ (isWaveletFrameMinimizer_iff.mp (huStar Λ hΛ)).1)
    (fun _u hu ↦ (mem_hypothesisSpaceNoData_iff.mp hu).2)
    (fun Λ hΛ ↦ hypothesisSpace_subset_noData a L lam A Λ f (g Λ) M η
      (mem_hypothesisSpace_of_minimizer (hf_feas Λ hΛ) (huStar Λ hΛ)))

/-- Master high-probability restoration $\ell_2$ error bound for any deterministic subset
$S \subseteq [0, M]^{\boldsymbol{\Omega}}$ containing the restoration minimizers across all
$m$-element subsets. -/
theorem theorem1_prob_bound_of_mem_set {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    {A : Matrix (Grid N) (Grid N) ℝ} {σMin CInf M η ε : ℝ}
    (hA1 : AssumptionA1 A σMin CInf) (hM : 0 < M) (hε : 0 < ε)
    {f : Grid N → ℝ} {g uStar : Finset (Grid N) → Grid N → ℝ}
    (hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      f ∈ FeasibleSet A Λ (g Λ) M η)
    (hu_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      uStar Λ ∈ FeasibleSet A Λ (g Λ) M η)
    {S : Set (Grid N → ℝ)} (hS_box : ∀ u ∈ S, ∀ k : Grid N, u k ∈ Set.Icc 0 M)
    (hu_mem : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m, uStar Λ ∈ S) :
    1 - ((coveringNum S (σMin ^ 2 * ε / (12 * CInf ^ 2 * M)) : ℝ≥0∞)).toReal *
        Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2)) ≤
      uniformSubsetProb N m (fun Λ ↦
        gridL2NormSq (uStar Λ - f) / (N ^ 2 : ℝ) ≤
          ε + (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2) := by
  rcases assumptionA1_iff A σMin CInf |>.mp hA1 with ⟨hσ_pos, hσ_le, _⟩
  refine (remark2_fullError_prob_bound_of_mem_set hN hm1 hm2 hA1 hM hε
    hf_feas hu_feas hS_box hu_mem).trans (uniformSubsetProb_mono fun Λ _ hE_bound ↦ ?_)
  have hcoerc : σMin ^ 2 * gridL2NormSq (uStar Λ - f) ≤ gridL2NormSq (A *ᵥ uStar Λ - A *ᵥ f) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ_pos.le hσ_le 2)
      (gridL2NormSq_nonneg _)).trans
      ((sq_matMinSingularValue_mul_gridL2NormSq_le A (uStar Λ - f)).trans_eq
        (by rw [Matrix.mulVec_sub]))
  have hcoerc_div : gridL2NormSq (uStar Λ - f) / (N ^ 2 : ℝ) ≤
      fullError A f (uStar Λ) / σMin ^ 2 := by
    rw [fullError_def, le_div_iff₀ (sq_pos_of_pos hσ_pos), mul_comm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcoerc (by positivity)
  calc gridL2NormSq (uStar Λ - f) / (N ^ 2 : ℝ)
      ≤ fullError A f (uStar Λ) / σMin ^ 2 := hcoerc_div
    _ ≤ (σMin ^ 2 * ε + (16 / 3 : ℝ) * η ^ 2) / σMin ^ 2 := by gcongr
    _ = ε + (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2 := by
        rw [zpow_neg, zpow_two]; field_simp [hσ_pos.ne']

/-- High-probability restoration $\ell_2$ error bound in terms of the covering number of
`HypothesisSpaceNoData`. -/
theorem theorem1_prob_bound {r N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    {a : BandIdx r → Filter2D} {L : ℕ} {lam : ℕ → BandIdx r → Grid N → ℝ}
    {A : Matrix (Grid N) (Grid N) ℝ} {σMin CInf M η ε : ℝ}
    (hA1 : AssumptionA1 A σMin CInf) (hM : 0 < M) (hε : 0 < ε)
    {f : Grid N → ℝ} {g uStar : Finset (Grid N) → Grid N → ℝ}
    (hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      f ∈ FeasibleSet A Λ (g Λ) M η)
    (huStar : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      IsWaveletFrameMinimizer a L lam A Λ (g Λ) M η (uStar Λ)) :
    1 - ((coveringNum (HypothesisSpaceNoData a L lam f M)
          (σMin ^ 2 * ε / (12 * CInf ^ 2 * M)) : ℝ≥0∞)).toReal *
        Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2)) ≤
      uniformSubsetProb N m (fun Λ ↦
        gridL2NormSq (uStar Λ - f) / (N ^ 2 : ℝ) ≤
          ε + (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2) :=
  theorem1_prob_bound_of_mem_set hN hm1 hm2 hA1 hM hε hf_feas
    (fun Λ hΛ ↦ (isWaveletFrameMinimizer_iff.mp (huStar Λ hΛ)).1)
    (fun _u hu ↦ (mem_hypothesisSpaceNoData_iff.mp hu).2)
    (fun Λ hΛ ↦ hypothesisSpace_subset_noData a L lam A Λ f (g Λ) M η
      (mem_hypothesisSpace_of_minimizer (hf_feas Λ hΛ) (huStar Λ hΛ)))

/-- High-probability restoration $\ell_2$ error bound in terms of the covering number of
`HypothesisSpaceUnion`. -/
theorem theorem1_prob_bound_union {r N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    {a : BandIdx r → Filter2D} {L : ℕ} {lam : ℕ → BandIdx r → Grid N → ℝ}
    {A : Matrix (Grid N) (Grid N) ℝ} {σMin CInf M η ε : ℝ}
    (hA1 : AssumptionA1 A σMin CInf) (hM : 0 < M) (hε : 0 < ε)
    {f : Grid N → ℝ} {g uStar : Finset (Grid N) → Grid N → ℝ}
    (hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      f ∈ FeasibleSet A Λ (g Λ) M η)
    (huStar : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      IsWaveletFrameMinimizer a L lam A Λ (g Λ) M η (uStar Λ)) :
    1 - ((coveringNum (HypothesisSpaceUnion a L lam A m f g M η)
          (σMin ^ 2 * ε / (12 * CInf ^ 2 * M)) : ℝ≥0∞)).toReal *
        Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2)) ≤
      uniformSubsetProb N m (fun Λ ↦
        gridL2NormSq (uStar Λ - f) / (N ^ 2 : ℝ) ≤
          ε + (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2) :=
  theorem1_prob_bound_of_mem_set hN hm1 hm2 hA1 hM hε hf_feas
    (fun Λ hΛ ↦ (isWaveletFrameMinimizer_iff.mp (huStar Λ hΛ)).1)
    (fun _u hu ↦ (mem_hypothesisSpaceNoData_iff.mp
      (hypothesisSpaceUnion_subset_noData a L lam A m f g M η hu)).2)
    (fun Λ hΛ ↦ mem_hypothesisSpaceUnion_iff.mpr
      ⟨Λ, hΛ, mem_hypothesisSpace_of_minimizer (hf_feas Λ hΛ) (huStar Λ hΛ)⟩)

/-- Exact specialization of the high-probability restoration bound using
$\sigma_{\min}(\mathbf{A})$ and $\|\mathbf{A}\|_\infty$ directly. -/
theorem theorem1_prob_bound_exact {r N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    {a : BandIdx r → Filter2D} {L : ℕ} {lam : ℕ → BandIdx r → Grid N → ℝ}
    {A : Matrix (Grid N) (Grid N) ℝ} (hσ : 0 < matMinSingularValue A)
    {M η ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    {f : Grid N → ℝ} {g uStar : Finset (Grid N) → Grid N → ℝ}
    (hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      f ∈ FeasibleSet A Λ (g Λ) M η)
    (huStar : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      IsWaveletFrameMinimizer a L lam A Λ (g Λ) M η (uStar Λ)) :
    1 - ((coveringNum (HypothesisSpaceNoData a L lam f M)
          (matMinSingularValue A ^ 2 * ε / (12 * matLinfOpNorm A ^ 2 * M)) : ℝ≥0∞)).toReal *
        Real.exp (-(3 * (m : ℝ) * matMinSingularValue A ^ 2 * ε) /
          (256 * matLinfOpNorm A ^ 2 * M ^ 2)) ≤
      uniformSubsetProb N m (fun Λ ↦
        gridL2NormSq (uStar Λ - f) / (N ^ 2 : ℝ) ≤
          ε + (16 / 3 : ℝ) * matMinSingularValue A ^ (-2 : ℤ) * η ^ 2) :=
  theorem1_prob_bound hN hm1 hm2
    (assumptionA1_iff A _ _ |>.mpr ⟨hσ, le_rfl, le_rfl⟩) hM hε hf_feas huStar

end Papers.arxiv_2208_10416
