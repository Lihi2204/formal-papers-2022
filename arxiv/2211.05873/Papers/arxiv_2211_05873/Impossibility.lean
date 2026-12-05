module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadaf Ul Zuhra, Samir M. Perlaza, H.
   Vincent Poor, Mikael Skoglund, "Information-Energy Regions in the Finite Block-Length Regime
   with Finite Channel Inputs", arXiv:2211.05873 (v1), https://arxiv.org/abs/2211.05873.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2211_05873.SystemModel

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Impossibility Bounds for Finite Block-Length Simultaneous Information and Energy Transmission

Formalization of Section 3 (,
`SIETjournalv10_nocolor.tex`, `arXiv:2211.05873v1`) under standard
Lean axioms: MAP decoding optimality, pairwise Gaussian tail error bounds, DEP bounds, multinomial
and Stirling–Robbins entropy rate bounds, EOP/energy thresholds, and explicit counterexamples.

## Main declarations & Source correspondence (`Papers.arxiv_2211_05873`)

- MAP & pairwise error: `farthestNeighbor`, `mapPartitionSet`, `mapPartitionCode`,
  `avgDEP_mapPartitionCode_le`, `two_mul_gaussianQ_le_codewordDEP_add`.
- DEP: `impossibleDEP_of_M_le_two`,
  `impossibleDEP_of_two_le_M`, `exists_counterexample_impossibleDEP_three_le_M`.
- Multinomial & Stirling–Robbins:
  `infoRate_le_logb_multinomial_and_card`, `infoRate_eq_logb_multinomial_iff`,
  `exists_counterexample_infoRate_strict_lt_multinomial`,
  `exists_counterexample_uniform_type_strict_lt_logb_card`, `infoRate_le_entropy_stirling`,
  `infoRate_le_entropy_stirling_of_pos`.
- EOP & energy: `eop_impossibility_bound`,
  `eop_impossibility_homogeneous`, `eop_impossibility_homogeneous_eq_iff`,
  `exists_counterexample_eop_homogeneous_strict`, `energyLevels`, `energyLevelCount`,
  `energy_bound_of_delta_lt`, `energy_bound_of_strictMono_of_delta_lt`,
  `exists_counterexample_lemmaBnew_at_equality`.

## Formalization Notes

1. : `(M - 1)` fails for `M ≥ 3`.
2. : equality with multinomial or `log_2 L` fails in general.
3. : code definition gives `θ ≤ δ`, not `δ = 1_{e_𝒞 < B}`.
4. : `B ≤ ē_j` requires `δ < (∑_{k ≤ j} y_k) / M`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2211_05873

/-! ### Farthest neighbor in a constellation -/

/-- A symbol in `X \ {x}` maximizing distance `‖x - y‖` from `x`, defaulting to `x` if
`X.erase x` is empty. -/
def farthestNeighbor (X : Finset ℂ) (x : ℂ) : ℂ :=
  let _ := Classical.decEq ℂ
  if h : (X.erase x).Nonempty then
    (Finset.exists_max_image (X.erase x) (fun y ↦ ‖x - y‖) h).choose else x

/-- Definitional unfolding of `farthestNeighbor`. -/
theorem farthestNeighbor_def (X : Finset ℂ) (x : ℂ) :
    farthestNeighbor X x = let _ := Classical.decEq ℂ
      if h : (X.erase x).Nonempty then
        (Finset.exists_max_image (X.erase x) (fun y ↦ ‖x - y‖) h).choose else x := rfl

/-- When `x ∈ X`, `farthestNeighbor X x` belongs to `X`. -/
theorem farthestNeighbor_mem (X : Finset ℂ) {x : ℂ} (hx : x ∈ X) :
    farthestNeighbor X x ∈ X := by
  classical
  rw [farthestNeighbor_def]; dsimp only; split_ifs with h
  · exact Finset.erase_subset x X
      (Finset.exists_max_image (X.erase x) (fun y ↦ ‖x - y‖) h).choose_spec.1
  · exact hx

/-- For any `x, y ∈ X`, the distance `‖x - y‖` is at most `‖x - farthestNeighbor X x‖`. -/
theorem norm_sub_le_norm_sub_farthestNeighbor (X : Finset ℂ) {x y : ℂ} (hx : x ∈ X) (hy : y ∈ X) :
    ‖x - y‖ ≤ ‖x - farthestNeighbor X x‖ := by
  classical
  by_cases hyx : y = x
  · subst hyx; simp
  · have hy_er : y ∈ X.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
    have hne : (X.erase x).Nonempty := ⟨y, hy_er⟩
    rw [farthestNeighbor_def]; dsimp only; split_ifs with h'
    · exact (Finset.exists_max_image (X.erase x) (fun z ↦ ‖x - z‖) h').choose_spec.2 y hy_er
    · exact False.elim (h' (by simpa using hne))

/-- When `x ∈ X` and `2 ≤ X.card`, `farthestNeighbor X x ≠ x`. -/
theorem farthestNeighbor_ne (X : Finset ℂ) {x : ℂ} (hx : x ∈ X) (hX : 2 ≤ X.card) :
    farthestNeighbor X x ≠ x := by
  classical
  have hne : (X.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega)
  rw [farthestNeighbor_def]; dsimp only; split_ifs with h'
  · exact (Finset.mem_erase.mp
      (Finset.exists_max_image (X.erase x) (fun y ↦ ‖x - y‖) h').choose_spec.1).1
  · exact False.elim (h' (by simpa using hne))

private lemma farthestNeighbor_eq_of_erase_singleton (X : Finset ℂ) {x y : ℂ}
    (her : let _ := Classical.decEq ℂ; X.erase x = {y}) : farthestNeighbor X x = y := by
  classical
  have her' : X.erase x = {y} := by simpa using her
  have hne : (X.erase x).Nonempty := by rw [her']; exact Finset.singleton_nonempty y
  rw [farthestNeighbor_def]; dsimp only; split_ifs with h'
  · exact Finset.mem_singleton.mp
      (her' ▸ (Finset.exists_max_image (X.erase x) (fun z ↦ ‖x - z‖) h').choose_spec.1)
  · exact False.elim (h' (by simpa using hne))

/-! ### MAP decoding partition, MAP optimality, and pairwise Gaussian tail bound -/

/-- Tie-broken minimum-distance MAP decoding region for message `i`: `y` minimizes
`∑ m, ‖y m - C.codeword j m‖ ^ 2` over `j : Fin C.M`, and `i` is the smallest minimizer. -/
def mapPartitionSet (C : NmCode) (i : Fin C.M) : Set (Fin C.n → ℂ) :=
  {y | y ∈ mapDecodingSet C i ∧ ∀ j : Fin C.M, j < i →
    ∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2 < ∑ m : Fin C.n, ‖y m - C.codeword j m‖ ^ 2}

/-- Definitional unfolding of `mapPartitionSet`. -/
theorem mapPartitionSet_def (C : NmCode) (i : Fin C.M) :
    mapPartitionSet C i = {y | y ∈ mapDecodingSet C i ∧ ∀ j : Fin C.M, j < i →
      ∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2 <
        ∑ m : Fin C.n, ‖y m - C.codeword j m‖ ^ 2} := rfl

/-- Membership characterization for `mapPartitionSet`. -/
@[simp, grind =]
theorem mem_mapPartitionSet (C : NmCode) (i : Fin C.M) (y : Fin C.n → ℂ) :
    y ∈ mapPartitionSet C i ↔
      (∀ i' : Fin C.M, ∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2 ≤
        ∑ m : Fin C.n, ‖y m - C.codeword i' m‖ ^ 2) ∧
      ∀ j : Fin C.M, j < i → ∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2 <
        ∑ m : Fin C.n, ‖y m - C.codeword j m‖ ^ 2 := Iff.rfl

/-- Every `mapPartitionSet C i` is contained in `mapDecodingSet C i`. -/
theorem mapPartitionSet_subset_mapDecodingSet (C : NmCode) (i : Fin C.M) :
    mapPartitionSet C i ⊆ mapDecodingSet C i := fun _ hy ↦ hy.1

/-- Every `mapPartitionSet C i` is measurable. -/
theorem measurableSet_mapPartitionSet (C : NmCode) (i : Fin C.M) :
    MeasurableSet (mapPartitionSet C i) := by
  rw [show mapPartitionSet C i = mapDecodingSet C i ∩ ⋂ (j : Fin C.M) (_ : j < i),
      {y : Fin C.n → ℂ | ∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2 <
        ∑ m : Fin C.n, ‖y m - C.codeword j m‖ ^ 2} by ext y; simp]
  exact (measurableSet_mapDecodingSet C i).inter (MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt (by fun_prop) (by fun_prop))

/-- Distinct `mapPartitionSet`s are pairwise disjoint. -/
theorem disjoint_mapPartitionSet (C : NmCode) {i j : Fin C.M} (hij : i ≠ j) :
    Disjoint (mapPartitionSet C i) (mapPartitionSet C j) := by
  rw [Set.disjoint_left]; intro y hyi hyj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · linarith [(mem_mapPartitionSet C i y).mp hyi |>.1 j,
      (mem_mapPartitionSet C j y).mp hyj |>.2 i hlt]
  · exact hij heq
  · linarith [(mem_mapPartitionSet C j y).mp hyj |>.1 i,
      (mem_mapPartitionSet C i y).mp hyi |>.2 j hgt]

/-- The `mapPartitionSet`s cover `Fin C.n → ℂ`. -/
theorem iUnion_mapPartitionSet (C : NmCode) : ⋃ i : Fin C.M, mapPartitionSet C i = Set.univ := by
  ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  classical
  have : Nonempty (Fin C.M) := ⟨⟨0, C.M_pos⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin C.M))
    (fun j ↦ ∑ m : Fin C.n, ‖y m - C.codeword j m‖ ^ 2) Finset.univ_nonempty
  let S : Finset (Fin C.M) := Finset.univ.filter fun j : Fin C.M ↦ y ∈ mapDecodingSet C j
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i' ↦
    hi₀ i' (Finset.mem_univ _)⟩⟩
  refine ⟨S.min' hS, (mem_mapPartitionSet C (S.min' hS) y).mpr
    ⟨(Finset.mem_filter.mp (S.min'_mem hS)).2, fun j hj ↦ ?_⟩⟩
  have hj_not : j ∉ S := fun hjS ↦ (not_le_of_gt hj) (S.min'_le j hjS)
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_mapDecodingSet] at hj_not
  push Not at hj_not; obtain ⟨i', hi'⟩ := hj_not
  linarith [(Finset.mem_filter.mp (S.min'_mem hS)).2 i']

/-- Replacing the decoding regions of `C` with the tie-broken MAP partition `mapPartitionSet C`. -/
def mapPartitionCode (C : NmCode) : NmCode where
  n := C.n; n_pos := C.n_pos; M := C.M; M_pos := C.M_pos; X := C.X; P := C.P; P_pos := C.P_pos
  codeword := C.codeword; codeword_mem := C.codeword_mem
  codeword_injective := C.codeword_injective; codeword_norm_le := C.codeword_norm_le
  decodingSet := mapPartitionSet C; decodingSet_measurable := measurableSet_mapPartitionSet C
  decodingSet_disjoint := fun _ _ hij ↦ disjoint_mapPartitionSet C hij

/-- Block length of `mapPartitionCode C`. -/
@[simp, grind =] theorem mapPartitionCode_n (C : NmCode) : (mapPartitionCode C).n = C.n := rfl
/-- Codebook size of `mapPartitionCode C`. -/
@[simp, grind =] theorem mapPartitionCode_M (C : NmCode) : (mapPartitionCode C).M = C.M := rfl
/-- Input alphabet of `mapPartitionCode C`. -/
@[simp, grind =] theorem mapPartitionCode_X (C : NmCode) : (mapPartitionCode C).X = C.X := rfl
/-- Peak-amplitude bound of `mapPartitionCode C`. -/
@[simp, grind =] theorem mapPartitionCode_P (C : NmCode) : (mapPartitionCode C).P = C.P := rfl
/-- Codewords of `mapPartitionCode C`. -/
@[simp, grind =] theorem mapPartitionCode_codeword (C : NmCode) :
    (mapPartitionCode C).codeword = C.codeword := rfl
/-- Decoding regions of `mapPartitionCode C`. -/
@[simp, grind =] theorem mapPartitionCode_decodingSet (C : NmCode) :
    (mapPartitionCode C).decodingSet = mapPartitionSet C := rfl

/-- On `mapPartitionSet C i`, the channel likelihood of codeword `i` dominates every `j`. -/
theorem channelPDFReal_le_of_mem_mapPartitionSet (C : NmCode) {σ : ℝ} (hσ : 0 < σ)
    {i : Fin C.M} {y : Fin C.n → ℂ} (hy : y ∈ mapPartitionSet C i) (j : Fin C.M) :
    channelPDFReal C.n σ (C.codeword j) y ≤ channelPDFReal C.n σ (C.codeword i) y := by
  rw [channelPDFReal_def, channelPDFReal_def]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg ((mem_mapPartitionSet C i y).mp hy |>.1 j)) (sq_pos_of_pos hσ).le)) (by positivity)

private lemma integrable_sum_of_mem {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℂ) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun y ↦ ∑ i ∈ s, f i y) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℂ) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ y, ∑ i ∈ s, f i y = ∑ i ∈ s, ∫ y, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_of_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma setIntegral_channelPDFReal_eq_measureReal (C : NmCode) {σ : ℝ} (hσ : 0 < σ)
    (i : Fin C.M) {s : Set (Fin C.n → ℂ)} (hs : MeasurableSet s) :
    ∫ y in s, channelPDFReal C.n σ (C.codeword i) y = (channelMeasure C σ i).real s := by
  rw [measureReal_def, show (channelMeasure C σ i) s =
      ∫⁻ y in s, ENNReal.ofReal (channelPDFReal C.n σ (C.codeword i) y) by
        rw [channelMeasure_eq_withDensity C hσ i, withDensity_apply _ hs],
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y ↦ (channelPDFReal_pos C.n hσ _ _).le)
      (measurable_channelPDFReal C.n σ (C.codeword i)).aestronglyMeasurable]

private lemma integrable_channelPDFReal (C : NmCode) {σ : ℝ} (hσ : 0 < σ) (i : Fin C.M) :
    Integrable (channelPDFReal C.n σ (C.codeword i)) volume := by
  have hlint : ∫⁻ y, ENNReal.ofReal (channelPDFReal C.n σ (C.codeword i) y) = 1 := by
    have h1 := (isProbabilityMeasure_channelMeasure C σ i).measure_univ
    rwa [channelMeasure_eq_withDensity C hσ i, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h1
  refine ⟨(measurable_channelPDFReal C.n σ (C.codeword i)).aestronglyMeasurable, ?_⟩
  change ∫⁻ y, ‖channelPDFReal C.n σ (C.codeword i) y‖ₑ < ⊤
  rw [show (fun y ↦ ‖channelPDFReal C.n σ (C.codeword i) y‖ₑ) =
      fun y ↦ ENNReal.ofReal (channelPDFReal C.n σ (C.codeword i) y) from
    funext fun y ↦ Real.eNorm_of_nonneg (channelPDFReal_pos C.n hσ _ _).le, hlint]
  exact ENNReal.one_lt_top

private lemma avgDEP_eq_one_sub_sum_integral (C : NmCode) {σ : ℝ} (hσ : 0 < σ) : avgDEP C σ =
    1 - (∑ i : Fin C.M, ∫ y in C.decodingSet i, channelPDFReal C.n σ (C.codeword i) y) / C.M := by
  rw [avgDEP_def]; simp_rw [codewordDEP_eq_one_sub_setIntegral C hσ, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, sub_div,
    div_self (Nat.cast_ne_zero.mpr C.M_pos.ne' : (C.M : ℝ) ≠ 0)]

private lemma avgDEP_mapPartitionCode_eq_one_sub (C : NmCode) {σ : ℝ} (hσ : 0 < σ) :
    avgDEP (mapPartitionCode C) σ = 1 - (∑ i : Fin C.M,
      ∫ y in mapPartitionSet C i, channelPDFReal C.n σ (C.codeword i) y) / C.M :=
  avgDEP_eq_one_sub_sum_integral (mapPartitionCode C) hσ

private lemma sum_indicator_mapPartitionSet_eq (C : NmCode) (σ : ℝ) {i₀ : Fin C.M}
    {y : Fin C.n → ℂ} (hi₀ : y ∈ mapPartitionSet C i₀) :
    ∑ i : Fin C.M, (mapPartitionSet C i).indicator (channelPDFReal C.n σ (C.codeword i)) y =
      channelPDFReal C.n σ (C.codeword i₀) y :=
  (Finset.sum_eq_single i₀ (fun _ _ hne ↦ Set.indicator_of_notMem
      (fun hi ↦ Set.disjoint_left.mp (disjoint_mapPartitionSet C hne) hi hi₀) _)
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀)))).trans (Set.indicator_of_mem hi₀ _)

private lemma sum_integral_mapPartitionSet (C : NmCode) {σ : ℝ} (hσ : 0 < σ) :
    ∑ i : Fin C.M, ∫ y in mapPartitionSet C i, channelPDFReal C.n σ (C.codeword i) y =
      ∫ y, ∑ i : Fin C.M,
        (mapPartitionSet C i).indicator (channelPDFReal C.n σ (C.codeword i)) y := by
  simp_rw [← MeasureTheory.integral_indicator (measurableSet_mapPartitionSet C _)]
  exact (integral_finset_sum' Finset.univ fun i _ ↦
    (integrable_channelPDFReal C hσ i).indicator (measurableSet_mapPartitionSet C i)).symm

/-- MAP optimality: the tie-broken minimum-distance partition `mapPartitionCode C` achieves the
minimum average decoding error probability among all decoding partitions for `C`. -/
theorem avgDEP_mapPartitionCode_le (C : NmCode) {σ : ℝ} (hσ : 0 < σ) :
    avgDEP (mapPartitionCode C) σ ≤ avgDEP C σ := by
  rw [avgDEP_mapPartitionCode_eq_one_sub C hσ, avgDEP_eq_one_sub_sum_integral C hσ]
  refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg C.M)) 1
  let fP : Fin C.M → (Fin C.n → ℂ) → ℝ :=
    fun i ↦ (mapPartitionSet C i).indicator (channelPDFReal C.n σ (C.codeword i))
  let fD : Fin C.M → (Fin C.n → ℂ) → ℝ :=
    fun i ↦ (C.decodingSet i).indicator (channelPDFReal C.n σ (C.codeword i))
  have hint_P : ∀ i, Integrable (fP i) volume :=
    fun i ↦ (integrable_channelPDFReal C hσ i).indicator (measurableSet_mapPartitionSet C i)
  have hint_D : ∀ i, Integrable (fD i) volume :=
    fun i ↦ (integrable_channelPDFReal C hσ i).indicator (C.decodingSet_measurable i)
  rw [show ∑ i : Fin C.M, ∫ y in C.decodingSet i, channelPDFReal C.n σ (C.codeword i) y =
      ∫ y, ∑ i : Fin C.M, fD i y by
        simp_rw [fD, ← MeasureTheory.integral_indicator (C.decodingSet_measurable _)]
        exact (integral_finset_sum' Finset.univ fun i _ ↦ hint_D i).symm,
    sum_integral_mapPartitionSet C hσ]
  refine MeasureTheory.integral_mono (integrable_sum_of_mem _ fun i _ ↦ hint_D i)
    (integrable_sum_of_mem _ fun i _ ↦ hint_P i) fun y ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp ((iUnion_mapPartitionSet C).symm ▸ Set.mem_univ y)
  change _ ≤ ∑ i : Fin C.M, fP i y; rw [sum_indicator_mapPartitionSet_eq C σ hi₀]
  by_cases hD : ∃ k : Fin C.M, y ∈ C.decodingSet k
  · obtain ⟨k, hk⟩ := hD
    rw [Finset.sum_eq_single k (fun i _ hne ↦ Set.indicator_of_notMem
        (fun hi ↦ Set.disjoint_left.mp (C.decodingSet_disjoint hne) hi hk) _)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ k))), Set.indicator_of_mem hk]
    exact channelPDFReal_le_of_mem_mapPartitionSet C hσ hi₀ k
  · push Not at hD; rw [Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hD i) _]
    exact (channelPDFReal_pos C.n hσ _ _).le

private lemma avgDEP_mapPartitionCode_le_one_sub_inv (C : NmCode) {σ : ℝ} (hσ : 0 < σ) :
    avgDEP (mapPartitionCode C) σ ≤ 1 - (C.M : ℝ)⁻¹ := by
  rw [avgDEP_mapPartitionCode_eq_one_sub C hσ]; refine sub_le_sub_left ?_ 1
  have hM_pos : (0 : ℝ) < C.M := Nat.cast_pos.mpr C.M_pos
  rw [← one_div, div_le_div_iff_of_pos_right hM_pos]
  have hsum_all : (C.M : ℝ) = ∑ j : Fin C.M, ∫ y, channelPDFReal C.n σ (C.codeword j) y := by
    simp [fun j ↦ show ∫ y, channelPDFReal C.n σ (C.codeword j) y = 1 by
      rw [← setIntegral_univ, setIntegral_channelPDFReal_eq_measureReal C hσ j MeasurableSet.univ,
        probReal_univ]]
  have hle_int : ∫ y, ∑ j : Fin C.M, channelPDFReal C.n σ (C.codeword j) y ≤ (C.M : ℝ) *
      ∫ y, ∑ i : Fin C.M,
        (mapPartitionSet C i).indicator (channelPDFReal C.n σ (C.codeword i)) y := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono
      (integrable_sum_of_mem _ fun j _ ↦ integrable_channelPDFReal C hσ j)
      ((integrable_sum_of_mem _ fun i _ ↦ (integrable_channelPDFReal C hσ i).indicator
        (measurableSet_mapPartitionSet C i)).const_mul (C.M : ℝ)) fun y ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp ((iUnion_mapPartitionSet C).symm ▸ Set.mem_univ y)
    rw [sum_indicator_mapPartitionSet_eq C σ hi₀]
    exact (Finset.sum_le_sum fun j _ ↦
      channelPDFReal_le_of_mem_mapPartitionSet C hσ hi₀ j).trans_eq (by simp)
  rw [← (integral_finset_sum' Finset.univ fun j _ ↦ integrable_channelPDFReal C hσ j).symm,
    ← hsum_all, ← sum_integral_mapPartitionSet C hσ] at hle_int; nlinarith

private lemma complex_norm_sq_sub_eq (w q : ℂ) :
    ‖w + q‖ ^ 2 - ‖w‖ ^ 2 = 2 * (star q * w).re + ‖q‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [hnorm (w + q), hnorm w, hnorm q, Complex.add_re, Complex.add_im,
    show (star q * w).re = q.re * w.re + q.im * w.im by simp [Complex.mul_re]]; ring

private lemma properComplexGaussianMeasure_halfspace_eq_gaussianQ {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (u q : Fin n → ℂ) (hq : 0 < ∑ m : Fin n, ‖q m‖ ^ 2) :
    (properComplexGaussianMeasure u (channelCov n σ)).real
        {y : Fin n → ℂ | (star q ⬝ᵥ u).re + (∑ m : Fin n, ‖q m‖ ^ 2) / 2 < (star q ⬝ᵥ y).re} =
      ProbabilityTheory.gaussianQ (Real.sqrt ((∑ m : Fin n, ‖q m‖ ^ 2) / (2 * σ ^ 2))) := by
  let f : (Fin n → ℂ) → ℝ := fun y ↦ (star q ⬝ᵥ y).re
  have hf_meas : Measurable f := by
    change Measurable fun y : Fin n → ℂ ↦ (∑ m : Fin n, star (q m) * y m).re; fun_prop
  let d2 : ℝ := ∑ m : Fin n, ‖q m‖ ^ 2; have hd2_pos : 0 < d2 := hq
  rw [show {y : Fin n → ℂ | (star q ⬝ᵥ u).re + d2 / 2 < (star q ⬝ᵥ y).re} =
      f ⁻¹' Set.Ioi ((star q ⬝ᵥ u).re + d2 / 2) from rfl,
    ← MeasureTheory.map_measureReal_apply hf_meas measurableSet_Ioi,
    map_re_dotProduct_properComplexGaussianMeasure u q (channelCov_posSemidef n σ)]
  have hquad : (star q ⬝ᵥ (channelCov n σ) *ᵥ q).re / 2 = σ ^ 2 * d2 / 2 := by
    rw [channelCov_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul, show (star q ⬝ᵥ q).re = d2 by
        rw [dotProduct, Complex.re_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Pi.star_apply, Complex.star_def]
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]]
  let v : ℝ≥0 := ((star q ⬝ᵥ (channelCov n σ) *ᵥ q).re / 2).toNNReal
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hv_pos : (0 : ℝ) < v := by
      dsimp only [v]; rw [hquad, Real.coe_toNNReal _ (by positivity)]; positivity
    rw [h0] at hv_pos; simp at hv_pos
  have hv_coe : (v : ℝ) = σ ^ 2 * d2 / 2 := by
    dsimp only [v]; rw [hquad, Real.coe_toNNReal _ (by positivity)]
  change (gaussianReal (star q ⬝ᵥ u).re v).real (Set.Ioi ((star q ⬝ᵥ u).re + d2 / 2)) =
    ProbabilityTheory.gaussianQ (Real.sqrt (d2 / (2 * σ ^ 2)))
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ hv_ne,
    show ((star q ⬝ᵥ u).re - ((star q ⬝ᵥ u).re + d2 / 2)) / Real.sqrt (v : ℝ) =
      -Real.sqrt (d2 / (2 * σ ^ 2)) by
      rw [sub_add_cancel_left, neg_div, hv_coe]; congr 1
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (d2 / 2) / Real.sqrt (σ ^ 2 * d2 / 2)), div_pow,
        Real.sq_sqrt (by positivity)]; field_simp [pow_ne_zero 2 hσ.ne', hd2_pos.ne'],
    ← ProbabilityTheory.gaussianQ_eq_cdf_neg]

/-- Pairwise Gaussian tail lower bound on the sum of any two codeword decoding error probabilities
for distinct messages `i ≠ j` in any `NmCode`. -/
theorem two_mul_gaussianQ_le_codewordDEP_add (C : NmCode) {σ : ℝ} (hσ : 0 < σ)
    {i j : Fin C.M} (hij : i ≠ j) :
    2 * ProbabilityTheory.gaussianQ
        (Real.sqrt ((∑ m : Fin C.n, ‖C.codeword i m - C.codeword j m‖ ^ 2) / (2 * σ ^ 2))) ≤
      codewordDEP C σ i + codewordDEP C σ j := by
  let q : Fin C.n → ℂ := fun m ↦ C.codeword i m - C.codeword j m
  let d2 : ℝ := ∑ m : Fin C.n, ‖q m‖ ^ 2
  have hd2_pos : 0 < d2 := by
    by_contra hle; push Not at hle
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _)).mp
      (le_antisymm hle (Finset.sum_nonneg fun m _ ↦ sq_nonneg _))
    exact hij (C.codeword_injective (funext fun m ↦ sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (h0 m (Finset.mem_univ m))))))
  let H : Set (Fin C.n → ℂ) :=
    {y | ∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2 ≤ ∑ m : Fin C.n, ‖y m - C.codeword j m‖ ^ 2}
  have hH_meas : MeasurableSet H := measurableSet_le (by fun_prop) (by fun_prop)
  let f : Fin C.M → (Fin C.n → ℂ) → ℝ := fun k y ↦ channelPDFReal C.n σ (C.codeword k) y
  have hdiff_i : ∀ y : Fin C.n → ℂ, (∑ m : Fin C.n, ‖y m - C.codeword j m‖ ^ 2) -
      (∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2) =
        2 * (star q ⬝ᵥ y).re - 2 * (star q ⬝ᵥ C.codeword i).re + d2 := fun y ↦ by
    rw [← Finset.sum_sub_distrib]
    simp_rw [fun m ↦ show ‖y m - C.codeword j m‖ ^ 2 - ‖y m - C.codeword i m‖ ^ 2 =
        2 * (star (q m) * y m).re - 2 * (star (q m) * C.codeword i m).re + ‖q m‖ ^ 2 by
      rw [show y m - C.codeword j m = (y m - C.codeword i m) + q m by dsimp [q]; ring,
        complex_norm_sq_sub_eq, mul_sub, Complex.sub_re]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, dotProduct, Complex.re_sum]
    rfl
  have hdiff_j : ∀ y : Fin C.n → ℂ, (∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2) -
      (∑ m : Fin C.n, ‖y m - C.codeword j m‖ ^ 2) =
        -2 * (star q ⬝ᵥ y).re + 2 * (star q ⬝ᵥ C.codeword j).re + d2 := fun y ↦ by
    rw [← Finset.sum_sub_distrib]
    simp_rw [fun m ↦ show ‖y m - C.codeword i m‖ ^ 2 - ‖y m - C.codeword j m‖ ^ 2 =
        -2 * (star (q m) * y m).re + 2 * (star (q m) * C.codeword j m).re + ‖q m‖ ^ 2 by
      rw [show y m - C.codeword i m = (y m - C.codeword j m) + (-q m) by dsimp [q]; ring,
        complex_norm_sq_sub_eq, norm_neg]
      simp only [star_neg, neg_mul, mul_sub, Complex.neg_re, Complex.sub_re]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct, Complex.re_sum]; simp [d2]
  have hm_i : (channelMeasure C σ i).real Hᶜ =
      ProbabilityTheory.gaussianQ (Real.sqrt (d2 / (2 * σ ^ 2))) := by
    rw [channelMeasure_def, show Hᶜ = {y : Fin C.n → ℂ |
        (star (-q) ⬝ᵥ C.codeword i).re + d2 / 2 < (star (-q) ⬝ᵥ y).re} by
      ext y; have h1 := hdiff_i y
      change ¬ (∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2 ≤
          ∑ m : Fin C.n, ‖y m - C.codeword j m‖ ^ 2) ↔
        (star (-q) ⬝ᵥ C.codeword i).re + d2 / 2 < (star (-q) ⬝ᵥ y).re
      rw [not_le, show (star (-q) ⬝ᵥ y).re = -(star q ⬝ᵥ y).re by simp [dotProduct, Complex.re_sum],
        show (star (-q) ⬝ᵥ C.codeword i).re = -(star q ⬝ᵥ C.codeword i).re by
          simp [dotProduct, Complex.re_sum]]
      constructor <;> intro h <;> linarith]
    simpa [d2] using properComplexGaussianMeasure_halfspace_eq_gaussianQ hσ (C.codeword i) (-q)
      (by simpa [d2] using hd2_pos)
  have hm_j : ProbabilityTheory.gaussianQ (Real.sqrt (d2 / (2 * σ ^ 2))) ≤
      (channelMeasure C σ j).real H := by
    have hq_j := properComplexGaussianMeasure_halfspace_eq_gaussianQ hσ (C.codeword j) q hd2_pos
    rw [← channelMeasure_def] at hq_j
    exact hq_j ▸ measureReal_mono (fun y hy ↦ by
      change (star q ⬝ᵥ C.codeword j).re + d2 / 2 < (star q ⬝ᵥ y).re at hy
      change ∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2 ≤
        ∑ m : Fin C.n, ‖y m - C.codeword j m‖ ^ 2; linarith [hdiff_j y]) (measure_ne_top _ _)
  have hpt : ∀ y : Fin C.n → ℂ, (Hᶜ).indicator (f i) y + H.indicator (f j) y ≤
      (C.decodingSet i)ᶜ.indicator (f i) y + (C.decodingSet j)ᶜ.indicator (f j) y := fun y ↦ by
    have hfi_nn : 0 ≤ f i y := (channelPDFReal_pos C.n hσ _ _).le
    have hfj_nn : 0 ≤ f j y := (channelPDFReal_pos C.n hσ _ _).le
    have h_to_f : ∀ a b : Fin C.M, ∑ m : Fin C.n, ‖y m - C.codeword a m‖ ^ 2 ≤
        ∑ m : Fin C.n, ‖y m - C.codeword b m‖ ^ 2 → f b y ≤ f a y := fun a b hle ↦ by
      dsimp only [f]; rw [channelPDFReal_def, channelPDFReal_def]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg hle) (sq_pos_of_pos hσ).le)) (by positivity)
    by_cases hyH : y ∈ H
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyH), Set.indicator_of_mem hyH,
        zero_add]
      by_cases hyDj : y ∈ C.decodingSet j
      · have hyDi : y ∉ C.decodingSet i :=
          fun h ↦ Set.disjoint_left.mp (C.decodingSet_disjoint hij) h hyDj
        rw [Set.indicator_of_mem (Set.mem_compl hyDi),
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyDj), add_zero]
        exact h_to_f i j hyH
      · have h0 : 0 ≤ (C.decodingSet i)ᶜ.indicator (f i) y :=
          Set.indicator_nonneg (fun _ _ ↦ hfi_nn) _
        rw [Set.indicator_of_mem (Set.mem_compl hyDj)]; linarith
    · rw [Set.indicator_of_mem (Set.mem_compl hyH), Set.indicator_of_notMem hyH, add_zero]
      by_cases hyDi : y ∈ C.decodingSet i
      · have hyDj : y ∉ C.decodingSet j :=
          fun h ↦ Set.disjoint_left.mp (C.decodingSet_disjoint hij) hyDi h
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyDi),
          Set.indicator_of_mem (Set.mem_compl hyDj), zero_add]
        exact h_to_f j i (lt_of_not_ge hyH).le
      · have h0 : 0 ≤ (C.decodingSet j)ᶜ.indicator (f j) y :=
          Set.indicator_nonneg (fun _ _ ↦ hfj_nn) _
        rw [Set.indicator_of_mem (Set.mem_compl hyDi)]; linarith
  have hint_le := MeasureTheory.integral_mono
    (((integrable_channelPDFReal C hσ i).indicator hH_meas.compl).add
      ((integrable_channelPDFReal C hσ j).indicator hH_meas))
    (((integrable_channelPDFReal C hσ i).indicator (C.decodingSet_measurable i).compl).add
      ((integrable_channelPDFReal C hσ j).indicator (C.decodingSet_measurable j).compl)) hpt
  simp only [Pi.add_apply] at hint_le
  rw [MeasureTheory.integral_add ((integrable_channelPDFReal C hσ i).indicator hH_meas.compl)
      ((integrable_channelPDFReal C hσ j).indicator hH_meas),
    MeasureTheory.integral_add
      ((integrable_channelPDFReal C hσ i).indicator (C.decodingSet_measurable i).compl)
      ((integrable_channelPDFReal C hσ j).indicator (C.decodingSet_measurable j).compl),
    MeasureTheory.integral_indicator hH_meas.compl, MeasureTheory.integral_indicator hH_meas,
    MeasureTheory.integral_indicator (C.decodingSet_measurable i).compl,
    MeasureTheory.integral_indicator (C.decodingSet_measurable j).compl,
    setIntegral_channelPDFReal_eq_measureReal C hσ i hH_meas.compl,
    setIntegral_channelPDFReal_eq_measureReal C hσ j hH_meas,
    setIntegral_channelPDFReal_eq_measureReal C hσ i (C.decodingSet_measurable i).compl,
    setIntegral_channelPDFReal_eq_measureReal C hσ j (C.decodingSet_measurable j).compl,
    ← codewordDEP_eq_measureReal_compl, ← codewordDEP_eq_measureReal_compl] at hint_le
  change 2 * ProbabilityTheory.gaussianQ (Real.sqrt (d2 / (2 * σ ^ 2))) ≤
    codewordDEP C σ i + codewordDEP C σ j; linarith

/-! ### Private code-construction helpers for counterexamples -/

private def mkEmptyNmCode (n : ℕ) (hn : 0 < n) (M : ℕ) (hM : 0 < M) (X : Finset ℂ) (P : ℝ)
    (hP : 0 < P) (u : Fin M → Fin n → ℂ) (hmem : ∀ i m, u i m ∈ X)
    (hinj : Function.Injective u) (hnorm : ∀ i m, ‖u i m‖ ≤ P) : NmCode where
  n := n; n_pos := hn; M := M; M_pos := hM; X := X; P := P; P_pos := hP; codeword := u
  codeword_mem := hmem; codeword_injective := hinj; codeword_norm_le := hnorm
  decodingSet := fun _ ↦ ∅; decodingSet_measurable := fun _ ↦ MeasurableSet.empty
  decodingSet_disjoint := fun _ _ _ ↦ Set.disjoint_empty _

private lemma avgEOP_zero_of_nonneg (C : NmCode) {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    avgEOP C k₁ k₂ 0 = 0 := by
  classical
  rw [avgEOP_eq_sum_ite]; simp [ite_eq_right (not_lt.mpr (codewordEnergy_nonneg C hk₁ hk₂ _))]

private lemma zero_lt_avgDEP_of_two_le_M (C : NmCode) (hM : 2 ≤ C.M) {σ : ℝ} (hσ : 0 < σ) :
    0 < avgDEP C σ := by
  let i₀ : Fin C.M := ⟨0, by omega⟩
  let i₁ : Fin C.M := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  have hpair := two_mul_gaussianQ_le_codewordDEP_add C hσ hi01
  have hQ_pos := ProbabilityTheory.gaussianQ_pos
    (Real.sqrt ((∑ m : Fin C.n, ‖C.codeword i₀ m - C.codeword i₁ m‖ ^ 2) / (2 * σ ^ 2)))
  have hle_sum : codewordDEP C σ i₀ + codewordDEP C σ i₁ ≤ ∑ i : Fin C.M, codewordDEP C σ i := by
    rw [← Finset.sum_pair hi01]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ codewordDEP_nonneg C σ i
  rw [avgDEP_def]
  exact div_pos (by linarith) (Nat.cast_pos.mpr C.M_pos)

private lemma avgDEP_mapPartitionCode_lt_one_of_two_le_M (C : NmCode) (hM : 2 ≤ C.M) {σ : ℝ}
    (hσ : 0 < σ) : avgDEP (mapPartitionCode C) σ < 1 := by
  have hM_pos : (0 : ℝ) < C.M := Nat.cast_pos.mpr (by omega)
  linarith [avgDEP_mapPartitionCode_le_one_sub_inv C hσ, inv_pos.mpr hM_pos]

private def mkDefaultNmEDCode (nm : NmCode) (B δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (heop : avgEOP nm 1 1 B ≤ δ) : NmEDCode where
  toNmCode := nm; σ := 1; σ_pos := one_pos; k₁ := 1; k₁_pos := one_pos; k₂ := 1; k₂_pos := one_pos
  ε := avgDEP nm 1; ε_nonneg := avgDEP_nonneg nm 1; ε_le_one := avgDEP_le_one nm 1; B := B; δ := δ
  δ_nonneg := hδ0; δ_le_one := hδ1; avgDEP_le := le_rfl; avgEOP_le := heop

private lemma mkDefaultNmEDCode_eps_bounds (nm0 : NmCode) (hM : 2 ≤ nm0.M) (B δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (heop : avgEOP (mapPartitionCode nm0) 1 1 B ≤ δ) :
    0 < (mkDefaultNmEDCode (mapPartitionCode nm0) B δ hδ0 hδ1 heop).ε ∧
      (mkDefaultNmEDCode (mapPartitionCode nm0) B δ hδ0 hδ1 heop).ε < 1 :=
  ⟨zero_lt_avgDEP_of_two_le_M (mapPartitionCode nm0) hM one_pos,
    avgDEP_mapPartitionCode_lt_one_of_two_le_M nm0 hM one_pos⟩

private def mkZeroEOPNmEDCode (nm0 : NmCode) : NmEDCode :=
  mkDefaultNmEDCode (mapPartitionCode nm0) 0 0 le_rfl zero_le_one
    (avgEOP_zero_of_nonneg (mapPartitionCode nm0) zero_le_one zero_le_one).le

private lemma isConstantComposition_of_const_count (C : NmCode) (c : ℂ → ℕ)
    (hc : ∀ i : Fin C.M, ∀ x ∈ C.X, codewordCount C i x = c x) :
    IsConstantComposition C ∧ ∀ x ∈ C.X, codeTypeReal C x = (c x : ℝ) / C.n := by
  have hCC : IsConstantComposition C := fun i x hx ↦ by
    rw [codewordTypeReal_def, codeTypeReal_def]
    simp_rw [codewordTypeReal_def, hc _ x hx, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr C.M_pos.ne')).symm
  exact ⟨hCC, fun x hx ↦ by
    rw [← hCC ⟨0, C.M_pos⟩ x hx, codewordTypeReal_def, hc ⟨0, C.M_pos⟩ x hx]⟩

/-! ### Decoding error probability impossibility bounds and `M ≥ 3` erratum -/

private lemma sum_norm_sub_sq_le_sum_farthestNeighbor {C : NmCode}
    (hCC : IsConstantComposition C) (i j : Fin C.M) :
    ∑ m : Fin C.n, ‖C.codeword i m - C.codeword j m‖ ^ 2 ≤
      ∑ x ∈ C.X, (C.n : ℝ) * codeTypeReal C x * ‖x - farthestNeighbor C.X x‖ ^ 2 := by
  refine (Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_farthestNeighbor C.X (C.codeword_mem i m)
      (C.codeword_mem j m)) 2).trans_eq ?_
  classical
  rw [Finset.sum_congr rfl fun m _ ↦ show ‖C.codeword i m - farthestNeighbor C.X
      (C.codeword i m)‖ ^ 2 = ∑ x ∈ C.X, if C.codeword i m = x then
        ‖x - farthestNeighbor C.X x‖ ^ 2 else 0 by simp [C.codeword_mem i m], Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [natCast_mul_codeTypeReal_eq_codewordCount hCC i x, codewordCount_eq_sum_ite, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp

private lemma gaussianQ_farthestNeighbor_le_pair (C : NmCode) {σ : ℝ} (hσ : 0 < σ)
    (hCC : IsConstantComposition C) {i j : Fin C.M} (hij : i ≠ j) :
    2 * ProbabilityTheory.gaussianQ (Real.sqrt ((∑ x ∈ C.X,
        (C.n : ℝ) * codeTypeReal C x * ‖x - farthestNeighbor C.X x‖ ^ 2) / (2 * σ ^ 2))) ≤
      codewordDEP C σ i + codewordDEP C σ j := by
  have hQ := ProbabilityTheory.antitone_gaussianQ (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (sum_norm_sub_sq_le_sum_farthestNeighbor hCC i j) (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2)))
  linarith [two_mul_gaussianQ_le_codewordDEP_add C hσ hij]

/-- Exact DEP lower bound for constant-composition codes with `C.M ≤ 2`. -/
theorem impossibleDEP_of_M_le_two (C : NmEDCode) (hM : C.M ≤ 2)
    (hCC : IsConstantComposition C.toNmCode) :
    (C.M - 1 : ℝ) * ProbabilityTheory.gaussianQ (Real.sqrt ((∑ x ∈ C.X,
        (C.n : ℝ) * codeTypeReal C.toNmCode x * ‖x - farthestNeighbor C.X x‖ ^ 2) /
      (2 * C.σ ^ 2))) ≤ C.ε := by
  have hM_pos := C.M_pos
  rcases (by omega : C.M = 1 ∨ C.M = 2) with h1 | h2
  · rw [h1]; simp [C.ε_nonneg]
  · have hpair := gaussianQ_farthestNeighbor_le_pair C.toNmCode C.σ_pos hCC
      (fun h ↦ absurd (congrArg Fin.val h) (by norm_num) :
        (⟨0, by omega⟩ : Fin C.M) ≠ ⟨1, by omega⟩)
    have hsum : codewordDEP C.toNmCode C.σ ⟨0, by omega⟩ +
        codewordDEP C.toNmCode C.σ ⟨1, by omega⟩ = 2 * avgDEP C.toNmCode C.σ := by
      rw [avgDEP_def, show ∑ i : Fin C.M, codewordDEP C.toNmCode C.σ i =
        codewordDEP C.toNmCode C.σ ⟨0, by omega⟩ + codewordDEP C.toNmCode C.σ ⟨1, by omega⟩ by
          let e : Fin 2 ≃ Fin C.M := finCongr h2.symm; rw [← e.sum_comp, Fin.sum_univ_two]; rfl,
        show (C.M : ℝ) = 2 by exact_mod_cast h2]; ring
    rw [h2]; norm_num; exact (by linarith : ProbabilityTheory.gaussianQ _ ≤
      avgDEP C.toNmCode C.σ).trans C.avgDEP_le

/-- Repaired DEP lower bound for constant-composition codes with `2 ≤ C.M` (without the
unsound `(M - 1)` multiplier). -/
theorem impossibleDEP_of_two_le_M (C : NmEDCode) (hM : 2 ≤ C.M)
    (hCC : IsConstantComposition C.toNmCode) :
    ProbabilityTheory.gaussianQ (Real.sqrt ((∑ x ∈ C.X, (C.n : ℝ) * codeTypeReal C.toNmCode x *
        ‖x - farthestNeighbor C.X x‖ ^ 2) / (2 * C.σ ^ 2))) ≤ C.ε := by
  let _ : NeZero C.M := ⟨C.M_pos.ne'⟩
  let Qval : ℝ := ProbabilityTheory.gaussianQ (Real.sqrt ((∑ x ∈ C.X,
    (C.n : ℝ) * codeTypeReal C.toNmCode x * ‖x - farthestNeighbor C.X x‖ ^ 2) / (2 * C.σ ^ 2)))
  have h1_ne : (1 : Fin C.M) ≠ 0 := fun h ↦ by
    have hmod : 1 % C.M = 0 % C.M := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hmod; omega
  have hsum_le : ∑ i : Fin C.M, (2 * Qval) ≤
      ∑ i : Fin C.M, (codewordDEP C.toNmCode C.σ i + codewordDEP C.toNmCode C.σ (i + 1)) :=
    Finset.sum_le_sum fun i _ ↦ gaussianQ_farthestNeighbor_le_pair C.toNmCode C.σ_pos hCC
      (fun h ↦ h1_ne (by simpa using h.symm))
  have hshift : ∑ i : Fin C.M, codewordDEP C.toNmCode C.σ (i + 1) =
      ∑ i : Fin C.M, codewordDEP C.toNmCode C.σ i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin C.M)) (fun i ↦ codewordDEP C.toNmCode C.σ i)
  rw [Finset.sum_add_distrib, hshift, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
  exact (show Qval ≤ avgDEP C.toNmCode C.σ by
    rw [avgDEP_def, le_div_iff₀ (Nat.cast_pos.mpr C.M_pos)]; linarith).trans C.avgDEP_le

private def ce3Codewords : Fin 3 → Fin 3 → ℂ
  | 0 => ![(1 / 10 : ℂ), 0, 0]
  | 1 => ![0, (1 / 10 : ℂ), 0]
  | 2 => ![0, 0, (1 / 10 : ℂ)]

/-- Erratum counterexample for `M ≥ 3`: a constant-composition `M = 3, n = 3` MAP-decoded code
over `{0, 1/10}` has `0 < ε ≤ 2/3 < 1` and `ε < (M - 1) * Q(√0.015)`. -/
theorem exists_counterexample_impossibleDEP_three_le_M :
    ∃ C : NmEDCode, 2 ≤ C.n ∧ 3 ≤ C.M ∧ 0 < C.ε ∧ C.ε < 1 ∧
      IsConstantComposition C.toNmCode ∧
      C.ε < (C.M - 1 : ℝ) * ProbabilityTheory.gaussianQ (Real.sqrt ((∑ x ∈ C.X,
        (C.n : ℝ) * codeTypeReal C.toNmCode x * ‖x - farthestNeighbor C.X x‖ ^ 2) /
          (2 * C.σ ^ 2))) := by
  let nm0 := mkEmptyNmCode 3 (by norm_num) 3 (by norm_num) {(0 : ℂ), (1 / 10 : ℂ)} 1 one_pos
    ce3Codewords (fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [ce3Codewords])
    (fun i j hij ↦ by
      have h0 := congrArg (fun f : Fin 3 → ℂ ↦ (f 0).re) hij
      have h1 := congrArg (fun f : Fin 3 → ℂ ↦ (f 1).re) hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [ce3Codewords] at h0 h1))
    (fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [ce3Codewords] <;> norm_num)
  let nm := mapPartitionCode nm0
  have hne01 : (0 : ℂ) ≠ 1 / 10 := by norm_num
  let c : ℂ → ℕ := fun x ↦ if x = 0 then 2 else 1
  obtain ⟨hCC, htp⟩ := isConstantComposition_of_const_count nm c fun i x hx ↦ by
    classical
    change (Finset.univ.filter fun m : Fin 3 ↦ ce3Codewords i m = x).card = c x
    rw [Finset.card_filter, Fin.sum_univ_three]
    change x ∈ ({(0 : ℂ), (1 / 10 : ℂ)} : Finset ℂ) at hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · fin_cases i <;> simp [ce3Codewords, c]
    · rw [Finset.mem_singleton.mp hx1]; fin_cases i <;> simp [ce3Codewords, c]
  have hp0 : codeTypeReal nm 0 = 2 / 3 := by
    rw [htp 0 (by simp [nm, nm0, mkEmptyNmCode])]; norm_num [c, nm, nm0, mkEmptyNmCode]
  have hp1 : codeTypeReal nm (1 / 10) = 1 / 3 := by
    rw [htp (1 / 10) (by simp [nm, nm0, mkEmptyNmCode])]
    norm_num [c, hne01.symm, nm, nm0, mkEmptyNmCode]
  have hfn0 : farthestNeighbor nm.X 0 = 1 / 10 :=
    farthestNeighbor_eq_of_erase_singleton nm.X (by
      change ({(0 : ℂ), (1 / 10 : ℂ)} : Finset ℂ).erase 0 = {1 / 10}
      ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hne, hz⟩ ↦ hz.resolve_left hne, fun hz ↦ ⟨hz ▸ hne01.symm, Or.inr hz⟩⟩)
  have hfn1 : farthestNeighbor nm.X (1 / 10) = 0 :=
    farthestNeighbor_eq_of_erase_singleton nm.X (by
      change ({(0 : ℂ), (1 / 10 : ℂ)} : Finset ℂ).erase (1 / 10) = {0}
      ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hne, hz⟩ ↦ hz.resolve_right hne, fun hz ↦ ⟨hz ▸ hne01, Or.inl hz⟩⟩)
  have hsum_dist : (∑ x ∈ nm.X, (nm.n : ℝ) * codeTypeReal nm x *
      ‖x - farthestNeighbor nm.X x‖ ^ 2) / (2 * (1 : ℝ) ^ 2) = 3 / 200 := by
    rw [show nm.X = {(0 : ℂ), (1 / 10 : ℂ)} from rfl, Finset.sum_pair hne01,
      show (nm.n : ℝ) = 3 by rfl]
    change (3 * codeTypeReal nm 0 * ‖(0 : ℂ) - farthestNeighbor nm.X 0‖ ^ 2 +
      3 * codeTypeReal nm (1 / 10) *
        ‖(1 / 10 : ℂ) - farthestNeighbor nm.X (1 / 10)‖ ^ 2) / (2 * 1 ^ 2) = 3 / 200
    rw [hfn0, hfn1, hp0, hp1]; norm_num
  have hQ_gt : (3 : ℝ) / 8 < ProbabilityTheory.gaussianQ (Real.sqrt (3 / 200)) := by
    rw [ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral]
    have hsqrt_lt : Real.sqrt (3 / 200) < 1 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrt_nn : 0 ≤ Real.sqrt (3 / 200) := Real.sqrt_nonneg _
    have hint_le : ∫ u in (0 : ℝ)..Real.sqrt (3 / 200), Real.exp (-u ^ 2 / 2) ≤
        Real.sqrt (3 / 200) :=
      (intervalIntegral.integral_mono_on hsqrt_nn
        (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
        fun u _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])).trans_eq (by simp)
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..Real.sqrt (3 / 200), Real.exp (-u ^ 2 / 2) :=
      intervalIntegral.integral_nonneg hsqrt_nn fun u _ ↦ (Real.exp_pos _).le
    have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 := by
      have hpos : 0 < Real.sqrt (2 * Real.pi) := by positivity
      have h2pi_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
        rw [Real.lt_sqrt zero_le_two]; linarith [Real.pi_gt_three]
      nlinarith [inv_mul_cancel₀ hpos.ne', inv_pos.mpr hpos]
    nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))]
  have havg_le : avgDEP nm 1 ≤ 2 / 3 := by
    have h1 := avgDEP_mapPartitionCode_le_one_sub_inv nm0 one_pos
    change avgDEP nm 1 ≤ 1 - (3 : ℝ)⁻¹ at h1; linarith
  let C := mkZeroEOPNmEDCode nm0
  obtain ⟨hε0, hε1⟩ := mkDefaultNmEDCode_eps_bounds nm0 (by decide) _ _ _ _ _
  refine ⟨C, by decide, by decide, hε0, hε1, hCC, ?_⟩
  rw [show (∑ x ∈ C.X, (C.n : ℝ) * codeTypeReal C.toNmCode x *
      ‖x - farthestNeighbor C.X x‖ ^ 2) / (2 * C.σ ^ 2) = 3 / 200 by
        change (∑ x ∈ nm.X, (nm.n : ℝ) * codeTypeReal nm x *
          ‖x - farthestNeighbor nm.X x‖ ^ 2) / (2 * (1 : ℝ) ^ 2) = 3 / 200
        exact hsum_dist,
    show (C.M : ℝ) = 3 from rfl]
  change avgDEP nm 1 < _; linarith

/-! ### Constant-composition rate bounds and Lemma 3.2 errata -/

/-- For a constant-composition code, `Nat.floor (n * P_𝒞(x)) = codewordCount C i x`. -/
theorem nat_floor_mul_codeTypeReal_eq_codewordCount {C : NmCode} (hCC : IsConstantComposition C)
    (i : Fin C.M) (x : ℂ) :
    Nat.floor ((C.n : ℝ) * codeTypeReal C x) = codewordCount C i x := by
  rw [natCast_mul_codeTypeReal_eq_codewordCount hCC i x, Nat.floor_natCast]

/-- Constant-composition rate upper bound: `infoRate C ≤ (log_2 (multinomial ...)) / n ≤ log_2 L`.
-/
theorem infoRate_le_logb_multinomial_and_card (C : NmEDCode)
    (hCC : IsConstantComposition C.toNmCode) :
    infoRate C.toNmCode ≤
        Real.logb 2 (Nat.multinomial Finset.univ
          (fun x : ↥C.X ↦ codewordCount C.toNmCode ⟨0, C.M_pos⟩ x.1)) / C.n ∧
      Real.logb 2 (Nat.multinomial Finset.univ
          (fun x : ↥C.X ↦ codewordCount C.toNmCode ⟨0, C.M_pos⟩ x.1)) / C.n ≤
        Real.logb 2 C.X.card := by
  let k : ↥C.X → ℕ := fun x ↦ codewordCount C.toNmCode ⟨0, C.M_pos⟩ x.1
  have hk : ∑ x : ↥C.X, k x = C.n := by
    simpa [k, ← Finset.sum_coe_sort C.X] using sum_codewordCount C.toNmCode ⟨0, C.M_pos⟩
  have hn_pos : (0 : ℝ) < C.n := Nat.cast_pos.mpr C.n_pos
  have hle_mult : C.M ≤ Nat.multinomial Finset.univ k := card_le_typeClassFinset hCC
  have hmult_le_pow : Nat.multinomial Finset.univ k ≤ C.X.card ^ C.n := by
    rw [← card_typeClassFinset_eq_multinomial C.n C.X k hk]
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
      Finset.card_le_univ (typeClassFinset C.n C.X k)
  refine ⟨?_, ?_⟩
  · rw [infoRate_def]
    exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num)
      (Nat.cast_pos.mpr C.M_pos) (by exact_mod_cast hle_mult)) hn_pos.le
  · have hlog : Real.logb 2 (Nat.multinomial Finset.univ k : ℝ) ≤
        Real.logb 2 ((C.X.card : ℝ) ^ C.n) := Real.logb_le_logb_of_le (by norm_num)
      (Nat.cast_pos.mpr (lt_of_lt_of_le C.M_pos hle_mult)) (by exact_mod_cast hmult_le_pow)
    rw [Real.logb_pow] at hlog; exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-- The multinomial rate bound holds with equality if and only if the codebook saturates its
constant-composition type class. -/
theorem infoRate_eq_logb_multinomial_iff (C : NmEDCode) (hCC : IsConstantComposition C.toNmCode) :
    infoRate C.toNmCode =
        Real.logb 2 (Nat.multinomial Finset.univ
          (fun x : ↥C.X ↦ codewordCount C.toNmCode ⟨0, C.M_pos⟩ x.1)) / C.n ↔
      C.M = Nat.multinomial Finset.univ
        (fun x : ↥C.X ↦ codewordCount C.toNmCode ⟨0, C.M_pos⟩ x.1) := by
  let k : ↥C.X → ℕ := fun x ↦ codewordCount C.toNmCode ⟨0, C.M_pos⟩ x.1
  have hn_pos : (0 : ℝ) < C.n := Nat.cast_pos.mpr C.n_pos
  have hmult_pos : (0 : ℝ) < Nat.multinomial Finset.univ k :=
    Nat.cast_pos.mpr (lt_of_lt_of_le C.M_pos (card_le_typeClassFinset hCC))
  constructor
  · intro heq; rw [infoRate_def, div_eq_div_iff hn_pos.ne' hn_pos.ne'] at heq
    exact Nat.cast_injective ((Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr C.M_pos)) (Set.mem_Ioi.mpr hmult_pos)
      (mul_right_cancel₀ hn_pos.ne' heq))
  · intro heq
    rw [infoRate_def, show (C.M : ℝ) = Nat.multinomial Finset.univ k by exact_mod_cast heq]

/-- Equality in `infoRate` when `C.M` equals the multinomial type-class cardinality. -/
theorem infoRate_eq_logb_multinomial_of_card_eq (C : NmEDCode)
    (hCC : IsConstantComposition C.toNmCode) (hM : C.M = Nat.multinomial Finset.univ
      (fun x : ↥C.X ↦ codewordCount C.toNmCode ⟨0, C.M_pos⟩ x.1)) :
    infoRate C.toNmCode = Real.logb 2 (Nat.multinomial Finset.univ
      (fun x : ↥C.X ↦ codewordCount C.toNmCode ⟨0, C.M_pos⟩ x.1)) / C.n :=
  (infoRate_eq_logb_multinomial_iff C hCC).mpr hM

private lemma multinomial_two_two_eq_six {a b : ℂ} (hab : a ≠ b) (k : ↥({a, b} : Finset ℂ) → ℕ)
    (hk1 : k ⟨a, Finset.mem_insert_self a {b}⟩ = 2)
    (hk2 : k ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ = 2) :
    Nat.multinomial Finset.univ k = 6 := by
  let pa : ↥({a, b} : Finset ℂ) := ⟨a, Finset.mem_insert_self a {b}⟩
  let pb : ↥({a, b} : Finset ℂ) := ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  have hpab : pa ≠ pb := fun h ↦ hab (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset ↥({a, b} : Finset ℂ)) = {pa, pb} := by
    ext ⟨z, hz⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (Finset.mem_insert.mp hz).imp (fun h ↦ Subtype.ext h)
      (fun h ↦ Subtype.ext (Finset.mem_singleton.mp h))
  have hspec := Nat.multinomial_spec Finset.univ k
  have h4 : Nat.factorial 4 = 24 := by decide
  rw [huniv, Finset.sum_pair hpab, Finset.prod_pair hpab, hk1, hk2,
    show Nat.factorial 2 = 2 by decide, h4] at hspec
  rw [huniv]; omega

private def subTypeCodewords : Fin 2 → Fin 4 → ℂ
  | 0 => ![0, 0, 1, 1]
  | 1 => ![1, 1, 0, 0]

/-- Erratum counterexample for the equality claim in `R(𝒞) = (log_2 (n! / ∏ (n P_𝒞(x))!)) / n`:
a constant-composition sub-codebook (`n = 4, M = 2, X = {0, 1}`, composition `(2, 2)`, `0 < ε < 1`)
has strictly smaller information rate `1/4 < (log_2 6) / 4`. -/
theorem exists_counterexample_infoRate_strict_lt_multinomial :
    ∃ C : NmEDCode, 2 ≤ C.n ∧ 2 ≤ C.M ∧ 0 < C.ε ∧ C.ε < 1 ∧
      IsConstantComposition C.toNmCode ∧
      infoRate C.toNmCode <
        Real.logb 2 (Nat.multinomial Finset.univ
          (fun x : ↥C.X ↦ codewordCount C.toNmCode ⟨0, C.M_pos⟩ x.1)) / C.n := by
  let nm0 := mkEmptyNmCode 4 (by norm_num) 2 (by norm_num) {(0 : ℂ), (1 : ℂ)} 1
    one_pos subTypeCodewords (fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [subTypeCodewords])
    (fun i j hij ↦ by
      have h0 := congrArg (fun f : Fin 4 → ℂ ↦ (f 0).re) hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [subTypeCodewords] at h0))
    (fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [subTypeCodewords])
  let nm := mapPartitionCode nm0
  have hc2 : ∀ i : Fin 2, ∀ x ∈ ({(0 : ℂ), (1 : ℂ)} : Finset ℂ), codewordCount nm i x = 2 := by
    intro i x hx; classical
    change (Finset.univ.filter fun m : Fin 4 ↦ subTypeCodewords i m = x).card = 2
    rw [Finset.card_filter, Fin.sum_univ_four]
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · fin_cases i <;> simp [subTypeCodewords]
    · rw [Finset.mem_singleton.mp hx1]; fin_cases i <;> simp [subTypeCodewords]
  obtain ⟨hCC, _⟩ := isConstantComposition_of_const_count nm (fun _ ↦ 2) hc2
  have hmult := multinomial_two_two_eq_six (zero_ne_one : (0 : ℂ) ≠ 1)
    (fun x : ↥({(0 : ℂ), (1 : ℂ)} : Finset ℂ) ↦ codewordCount nm ⟨0, nm.M_pos⟩ x.1)
    (hc2 0 0 (by simp)) (hc2 0 1 (by simp))
  let C := mkZeroEOPNmEDCode nm0
  obtain ⟨hε0, hε1⟩ := mkDefaultNmEDCode_eps_bounds nm0 (by decide) _ _ _ _ _
  refine ⟨C, by decide, by decide, hε0, hε1, hCC, ?_⟩
  rw [infoRate_def, show (C.M : ℝ) = 2 from rfl, show (C.n : ℝ) = 4 from rfl,
    show (Nat.multinomial Finset.univ
      (fun x : ↥C.X ↦ codewordCount C.toNmCode ⟨0, C.M_pos⟩ x.1) : ℝ) = 6 by exact_mod_cast hmult]
  exact div_lt_div_of_pos_right (Real.strictMonoOn_logb (by norm_num)
    (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)) (by norm_num)

private def full6Codewords : Fin 6 → Fin 4 → ℂ
  | 0 => ![2, 2, -1, -1]
  | 1 => ![2, -1, 2, -1]
  | 2 => ![2, -1, -1, 2]
  | 3 => ![-1, 2, 2, -1]
  | 4 => ![-1, 2, -1, 2]
  | 5 => ![-1, -1, 2, 2]

/-- Erratum counterexample for uniform-type equality in `R(𝒞) ≤ log_2 L`: a constant-composition
code with `n = 4, M = 6, X = {2, -1}` and `0 < ε < 1` has uniform average type `1 / 2 = 1 / L` and
saturates its type class, yet `infoRate C = (log_2 6) / 4 < log_2 2`. -/
theorem exists_counterexample_uniform_type_strict_lt_logb_card :
    ∃ C : NmEDCode, 2 ≤ C.n ∧ 2 ≤ C.M ∧ 0 < C.ε ∧ C.ε < 1 ∧
      IsConstantComposition C.toNmCode ∧
      (∀ x ∈ C.X, codeTypeReal C.toNmCode x = (C.X.card : ℝ)⁻¹) ∧
      C.M = Nat.multinomial Finset.univ
        (fun x : ↥C.X ↦ codewordCount C.toNmCode ⟨0, C.M_pos⟩ x.1) ∧
      infoRate C.toNmCode < Real.logb 2 C.X.card := by
  let nm0 := mkEmptyNmCode 4 (by norm_num) 6 (by norm_num) {(2 : ℂ), (-1 : ℂ)} 2 (by norm_num)
    full6Codewords
    (fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [full6Codewords])
    (fun i j hij ↦ by
      have h0 := congrArg (fun f : Fin 4 → ℂ ↦ (f 0).re) hij
      have h1 := congrArg (fun f : Fin 4 → ℂ ↦ (f 1).re) hij
      have h2 := congrArg (fun f : Fin 4 → ℂ ↦ (f 2).re) hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | (exfalso; simp [full6Codewords] at h0 h1 h2; linarith))
    (fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [full6Codewords])
  let nm := mapPartitionCode nm0
  have hne2m1 : (2 : ℂ) ≠ -1 := fun h ↦ by have := congrArg Complex.re h; norm_num at this
  have hc2 : ∀ i : Fin 6, ∀ x ∈ ({(2 : ℂ), (-1 : ℂ)} : Finset ℂ), codewordCount nm i x = 2 := by
    intro i x hx; classical
    change (Finset.univ.filter fun m : Fin 4 ↦ full6Codewords i m = x).card = 2
    rw [Finset.card_filter, Fin.sum_univ_four]
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · fin_cases i <;> simp [full6Codewords] <;> norm_num
    · rw [Finset.mem_singleton.mp hx1]; fin_cases i <;> simp [full6Codewords] <;> norm_num
  obtain ⟨hCC, htp⟩ := isConstantComposition_of_const_count nm (fun _ ↦ 2) hc2
  have hcardX : nm.X.card = 2 := by
    change ({(2 : ℂ), (-1 : ℂ)} : Finset ℂ).card = 2; rw [Finset.card_pair hne2m1]
  have hmult := multinomial_two_two_eq_six hne2m1
    (fun x : ↥({(2 : ℂ), (-1 : ℂ)} : Finset ℂ) ↦ codewordCount nm ⟨0, nm.M_pos⟩ x.1)
    (hc2 0 2 (by simp)) (hc2 0 (-1) (by simp))
  let C := mkZeroEOPNmEDCode nm0
  obtain ⟨hε0, hε1⟩ := mkDefaultNmEDCode_eps_bounds nm0 (by decide) _ _ _ _ _
  refine ⟨C, by decide, by decide, hε0, hε1, hCC, fun x hx ↦ by
      change codeTypeReal nm x = (nm.X.card : ℝ)⁻¹
      rw [htp x hx, hcardX]; norm_num [nm, nm0, mkEmptyNmCode],
    hmult.symm, ?_⟩
  rw [infoRate_def, show C.M = 6 from rfl, show C.n = 4 from rfl, show C.X.card = 2 from hcardX]
  push_cast
  have hlt16 : Real.logb 2 (6 : ℝ) < Real.logb 2 ((2 : ℝ) ^ 4) := Real.strictMonoOn_logb
    (by norm_num) (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlt16
  push_cast at hlt16; rw [Real.logb_self_eq_one (by norm_num)]; linarith

/-! ### Stirling–Robbins entropy rate bound -/

/-- Expression of `InformationTheory.pmfEntropyBase 2 (codeTypePMF C)` as a negative sum over
`codeTypeSupport C`. -/
theorem pmfEntropyBase_codeTypePMF_eq_neg_sum_support (C : NmCode) :
    InformationTheory.pmfEntropyBase 2 (codeTypePMF C) =
      -(∑ x ∈ codeTypeSupport C, codeTypeReal C x * Real.logb 2 (codeTypeReal C x)) := by
  rw [InformationTheory.pmfEntropyBase_def]
  simp only [toReal_codeTypePMF, Real.negMulLog_def, neg_mul]
  rw [Finset.sum_coe_sort C.X (fun y ↦ -(codeTypeReal C y * Real.log (codeTypeReal C y))),
    Finset.sum_neg_distrib, neg_div]; congr 1
  rw [show ∑ x ∈ C.X, codeTypeReal C x * Real.log (codeTypeReal C x) =
      ∑ x ∈ codeTypeSupport C, codeTypeReal C x * Real.log (codeTypeReal C x) from
    (Finset.sum_subset (codeTypeSupport_subset C) fun x hx hnot ↦ by
      rw [mem_codeTypeSupport] at hnot; push Not at hnot
      simp [le_antisymm (hnot hx) (codeTypeReal_nonneg C x)]).symm,
    Finset.sum_div]; push_cast
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← Real.log_div_log, mul_div_assoc]

/-- Expression of `InformationTheory.pmfEntropyBase 2 (codeTypePMF C)` as a negative sum over
`C.X`. -/
theorem pmfEntropyBase_codeTypePMF_eq_neg_sum (C : NmCode) :
    InformationTheory.pmfEntropyBase 2 (codeTypePMF C) =
      -(∑ x ∈ C.X, codeTypeReal C x * Real.logb 2 (codeTypeReal C x)) := by
  rw [pmfEntropyBase_codeTypePMF_eq_neg_sum_support]; congr 1
  refine Finset.sum_subset (codeTypeSupport_subset C) fun x hx hnot ↦ ?_
  rw [mem_codeTypeSupport] at hnot; push Not at hnot
  simp [le_antisymm (hnot hx) (codeTypeReal_nonneg C x)]

/-- Repaired Stirling–Robbins entropy rate bound for any constant-composition code, restricting
all symbol sums and the symbol count to the positive-weight support `codeTypeSupport C.toNmCode`. -/
theorem infoRate_le_entropy_stirling (C : NmEDCode) (hCC : IsConstantComposition C.toNmCode) :
    infoRate C.toNmCode ≤
      InformationTheory.pmfEntropyBase 2 (codeTypePMF C.toNmCode) + (1 / (C.n : ℝ) ^ 2) *
          (1 / 12 - ∑ x ∈ codeTypeSupport C.toNmCode, 1 / (12 * codeTypeReal C.toNmCode x + 1)) +
        (1 / (C.n : ℝ)) * (Real.logb 2 (Real.sqrt (2 * Real.pi)) - ∑ x ∈ codeTypeSupport C.toNmCode,
          Real.logb 2 (Real.sqrt (2 * Real.pi * codeTypeReal C.toNmCode x))) -
        (Real.logb 2 C.n / C.n) * (((codeTypeSupport C.toNmCode).card : ℝ) - 1) / 2 := by
  let S := codeTypeSupport C.toNmCode
  have hn_pos : (0 : ℝ) < C.n := Nat.cast_pos.mpr C.n_pos
  have hS_ne : S.Nonempty := codeTypeSupport_nonempty C.toNmCode
  have hS_card : 1 ≤ S.card := hS_ne.card_pos
  by_cases hS1 : S.card = 1
  · obtain ⟨x₀, hx₀S⟩ := Finset.card_eq_one.mp hS1
    have hp_one : codeTypeReal C.toNmCode x₀ = 1 := by
      have hs := sum_codeTypeReal_support C.toNmCode
      change ∑ x ∈ S, codeTypeReal C.toNmCode x = 1 at hs; rwa [hx₀S, Finset.sum_singleton] at hs
    have hcw_const : ∀ i : Fin C.M, ∀ m : Fin C.n, C.codeword i m = x₀ := fun i m ↦ by
      classical
      have heq := natCast_mul_codeTypeReal_eq_codewordCount hCC i x₀; rw [hp_one, mul_one] at heq
      have hcard : (Finset.univ.filter fun m' : Fin C.n ↦ C.codeword i m' = x₀).card = C.n := by
        rw [← codewordCount_def]; exact Nat.cast_injective heq.symm
      have huniv := Finset.eq_univ_of_card _ (hcard.trans (Fintype.card_fin C.n).symm)
      have hm : m ∈ Finset.univ.filter fun m' : Fin C.n ↦ C.codeword i m' = x₀ := by
        rw [huniv]; exact Finset.mem_univ m
      exact (Finset.mem_filter.mp hm).2
    have hM1 : C.M = 1 := by
      by_contra hMne; have h2 : 2 ≤ C.M := by have := C.M_pos; omega
      exact (fun h ↦ absurd (congrArg Fin.val h) (by norm_num) :
        (⟨0, by omega⟩ : Fin C.M) ≠ ⟨1, by omega⟩) (C.codeword_injective (funext fun m ↦
          (hcw_const ⟨0, by omega⟩ m).trans (hcw_const ⟨1, by omega⟩ m).symm))
    change infoRate C.toNmCode ≤ InformationTheory.pmfEntropyBase 2 (codeTypePMF C.toNmCode) +
      (1 / (C.n : ℝ) ^ 2) * (1 / 12 - ∑ x ∈ S, 1 / (12 * codeTypeReal C.toNmCode x + 1)) +
      (1 / (C.n : ℝ)) * (Real.logb 2 (Real.sqrt (2 * Real.pi)) -
        ∑ x ∈ S, Real.logb 2 (Real.sqrt (2 * Real.pi * codeTypeReal C.toNmCode x))) -
      (Real.logb 2 C.n / C.n) * ((S.card : ℝ) - 1) / 2
    rw [show infoRate C.toNmCode = 0 by rw [infoRate_def, hM1]; simp,
      show InformationTheory.pmfEntropyBase 2 (codeTypePMF C.toNmCode) = 0 by
        rw [pmfEntropyBase_codeTypePMF_eq_neg_sum_support]
        change -(∑ x ∈ S, codeTypeReal C.toNmCode x * Real.logb 2 (codeTypeReal C.toNmCode x)) = 0
        rw [hx₀S, Finset.sum_singleton, hp_one, Real.logb_one, mul_zero, neg_zero],
      hx₀S]; simp only [Finset.sum_singleton, hp_one, mul_one, sub_self, mul_zero, add_zero,
        Finset.card_singleton, Nat.cast_one]; norm_num
  · have hS2 : 2 ≤ S.card := by omega
    let k : ℂ → ℕ := fun x ↦ codewordCount C.toNmCode ⟨0, C.M_pos⟩ x
    have hk_eq : ∀ x : ℂ, (k x : ℝ) = (C.n : ℝ) * codeTypeReal C.toNmCode x :=
      fun x ↦ (natCast_mul_codeTypeReal_eq_codewordCount hCC ⟨0, C.M_pos⟩ x).symm
    have hk_pos : ∀ x ∈ S, 1 ≤ k x := fun x hx ↦ Nat.succ_le_of_lt (Nat.cast_pos.mp (by
      rw [hk_eq x]; exact mul_pos hn_pos ((mem_codeTypeSupport C.toNmCode x).mp hx).2))
    have hk_zero : ∀ x ∈ C.X, x ∉ S → k x = 0 := fun x hx hnot ↦ by
      rw [mem_codeTypeSupport] at hnot; push Not at hnot
      exact Nat.cast_injective (by
        rw [hk_eq x, le_antisymm (hnot hx) (codeTypeReal_nonneg C.toNmCode x), mul_zero,
          Nat.cast_zero])
    have hM_mul_le : (C.M : ℝ) * (∏ x ∈ S, ((k x).factorial : ℝ)) ≤ (C.n.factorial : ℝ) := by
      have hmult_spec := Nat.multinomial_spec Finset.univ (fun x : ↥C.X ↦ k x.1)
      rw [show ∑ x : ↥C.X, k x.1 = C.n by
        simpa [k, ← Finset.sum_coe_sort C.X] using sum_codewordCount C.toNmCode ⟨0, C.M_pos⟩,
        mul_comm] at hmult_spec
      have hprod_eq : ∏ x : ↥C.X, (k x.1).factorial = ∏ x ∈ S, (k x).factorial := by
        rw [Finset.prod_coe_sort C.X (fun x ↦ (k x).factorial)]
        exact (Finset.prod_subset (codeTypeSupport_subset C.toNmCode) fun x hx hnot ↦ by
          rw [hk_zero x hx hnot, Nat.factorial_zero]).symm
      exact_mod_cast (show C.M * ∏ x ∈ S, (k x).factorial ≤ C.n.factorial by
        rw [← hprod_eq, ← hmult_spec]; exact Nat.mul_le_mul_right _ (card_le_typeClassFinset hCC))
    have hlog_ineq : Real.log C.M ≤
        Real.log (C.n.factorial : ℝ) - ∑ x ∈ S, Real.log ((k x).factorial : ℝ) := by
      have hlog := Real.log_le_log (mul_pos (Nat.cast_pos.mpr C.M_pos)
        (Finset.prod_pos fun x _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))) hM_mul_le
      rw [Real.log_mul (Nat.cast_pos.mpr C.M_pos).ne' (Finset.prod_pos fun x _ ↦
        Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
        Real.log_prod fun x _ ↦ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'] at hlog; linarith
    have hsum_supp : ∑ x ∈ S, codeTypeReal C.toNmCode x = 1 := sum_codeTypeReal_support C.toNmCode
    have hsum_k_log : ∑ x ∈ S, Real.log ((k x).factorial : ℝ) = (C.n : ℝ) * Real.log C.n +
        (C.n : ℝ) * ∑ x ∈ S, codeTypeReal C.toNmCode x * Real.log (codeTypeReal C.toNmCode x) -
          C.n + ∑ x ∈ S, Real.log (2 * Real.pi * ((C.n : ℝ) * codeTypeReal C.toNmCode x)) / 2 +
          ∑ x ∈ S, Real.robbinsRem (k x) := by
      rw [Finset.sum_congr rfl (fun x _ ↦ show Real.log ((k x).factorial : ℝ) =
          (C.n : ℝ) * codeTypeReal C.toNmCode x * Real.log ((C.n : ℝ) * codeTypeReal C.toNmCode x) -
            (C.n : ℝ) * codeTypeReal C.toNmCode x +
            Real.log (2 * Real.pi * ((C.n : ℝ) * codeTypeReal C.toNmCode x)) / 2 +
            Real.robbinsRem (k x) by rw [Real.robbinsRem_def (k x), hk_eq x]; ring)]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [show ∑ x ∈ S, (C.n : ℝ) * codeTypeReal C.toNmCode x = C.n by
          rw [← Finset.mul_sum, hsum_supp, mul_one],
        Finset.sum_congr rfl (fun x hx ↦ show (C.n : ℝ) * codeTypeReal C.toNmCode x *
            Real.log ((C.n : ℝ) * codeTypeReal C.toNmCode x) = (C.n : ℝ) * Real.log C.n *
              codeTypeReal C.toNmCode x + (C.n : ℝ) * (codeTypeReal C.toNmCode x *
              Real.log (codeTypeReal C.toNmCode x)) by
          rw [Real.log_mul hn_pos.ne' ((mem_codeTypeSupport C.toNmCode x).mp hx).2.ne']; ring),
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_supp, mul_one]
    have hsqrt_diff : Real.log (2 * Real.pi * C.n) / 2 -
          ∑ x ∈ S, Real.log (2 * Real.pi * ((C.n : ℝ) * codeTypeReal C.toNmCode x)) / 2 =
        (Real.log (Real.sqrt (2 * Real.pi)) -
          ∑ x ∈ S, Real.log (Real.sqrt (2 * Real.pi * codeTypeReal C.toNmCode x))) -
          Real.log C.n * (((S.card : ℝ) - 1) / 2) := by
      rw [show Real.log (2 * Real.pi * C.n) / 2 =
          Real.log (Real.sqrt (2 * Real.pi)) + Real.log C.n / 2 by
          rw [Real.log_mul (by positivity) hn_pos.ne', Real.log_sqrt (by positivity)]; ring,
        Finset.sum_congr rfl (fun x hx ↦ show Real.log (2 * Real.pi * ((C.n : ℝ) *
            codeTypeReal C.toNmCode x)) / 2 =
            Real.log (Real.sqrt (2 * Real.pi * codeTypeReal C.toNmCode x)) + Real.log C.n / 2 by
          have hp_pos := ((mem_codeTypeSupport C.toNmCode x).mp hx).2
          rw [show 2 * Real.pi * ((C.n : ℝ) * codeTypeReal C.toNmCode x) =
              (2 * Real.pi * codeTypeReal C.toNmCode x) * C.n by ring,
            Real.log_mul (by positivity) hn_pos.ne', Real.log_sqrt (by positivity)]; ring),
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hrem_lt : Real.robbinsRem C.n - ∑ x ∈ S, Real.robbinsRem (k x) <
        (1 / (C.n : ℝ)) * (1 / 12 - ∑ x ∈ S, 1 / (12 * codeTypeReal C.toNmCode x + 1)) := by
      have hn_robb := Real.robbinsRem_lt_one_div_twelve_mul C.n_pos
      have hk_robb := Finset.sum_lt_sum_of_nonempty hS_ne fun x hx ↦
        Real.one_div_twelve_mul_add_one_lt_robbinsRem (hk_pos x hx)
      have hsum_den : (1 / (C.n : ℝ)) * ∑ x ∈ S, 1 / (12 * codeTypeReal C.toNmCode x + 1) ≤
          ∑ x ∈ S, 1 / (12 * (k x : ℝ) + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
        have hp_nn := codeTypeReal_nonneg C.toNmCode x
        have hn1 : (1 : ℝ) ≤ C.n := by exact_mod_cast C.n_pos
        rw [one_div_mul_one_div, hk_eq x]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      rw [mul_sub, show (1 / (C.n : ℝ)) * (1 / 12) = 1 / (12 * (C.n : ℝ)) by ring]; linarith
    have hlogM_nat : Real.log C.M ≤
        -(C.n : ℝ) * ∑ x ∈ S, codeTypeReal C.toNmCode x * Real.log (codeTypeReal C.toNmCode x) +
          (1 / (C.n : ℝ)) * (1 / 12 - ∑ x ∈ S, 1 / (12 * codeTypeReal C.toNmCode x + 1)) +
          (Real.log (Real.sqrt (2 * Real.pi)) -
            ∑ x ∈ S, Real.log (Real.sqrt (2 * Real.pi * codeTypeReal C.toNmCode x))) -
          Real.log C.n * (((S.card : ℝ) - 1) / 2) := by
      have hfac := Real.robbinsRem_def C.n
      rw [show Real.log (C.n.factorial : ℝ) = (C.n : ℝ) * Real.log C.n - C.n +
          Real.log (2 * Real.pi * C.n) / 2 + Real.robbinsRem C.n by linarith,
        hsum_k_log] at hlog_ineq; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt_one : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
    let A : ℝ := 1 / 12 - ∑ x ∈ S, 1 / (12 * codeTypeReal C.toNmCode x + 1)
    have hA_neg : A < 0 := by
      have hsum_ge : (S.card : ℝ) * (1 / 13) ≤ ∑ x ∈ S, 1 / (12 * codeTypeReal C.toNmCode x + 1) :=
        (by simp : (S.card : ℝ) * (1 / 13) = ∑ _x ∈ S, (1 / 13 : ℝ)).trans_le
          (Finset.sum_le_sum fun x _ ↦ one_div_le_one_div_of_le
            (by have := codeTypeReal_nonneg C.toNmCode x; positivity)
            (by linarith [codeTypeReal_le_one C.toNmCode x]))
      have hS2R : (2 : ℝ) ≤ S.card := by exact_mod_cast hS2
      dsimp only [A]; linarith
    have hrem_le : (1 / (C.n : ℝ) ^ 2) * (A / Real.log 2) ≤ (1 / (C.n : ℝ) ^ 2) * A :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hlog2_pos).mpr (by nlinarith)) (by positivity)
    have hdiv_log : Real.log C.M / ((C.n : ℝ) * Real.log 2) ≤
        (-(∑ x ∈ S, codeTypeReal C.toNmCode x * Real.log (codeTypeReal C.toNmCode x)) /
            Real.log 2) + (1 / (C.n : ℝ) ^ 2) * (A / Real.log 2) + (1 / (C.n : ℝ)) *
          ((Real.log (Real.sqrt (2 * Real.pi)) -
            ∑ x ∈ S, Real.log (Real.sqrt (2 * Real.pi * codeTypeReal C.toNmCode x))) /
            Real.log 2) - (Real.logb 2 C.n / C.n) * ((S.card : ℝ) - 1) / 2 := by
      rw [← Real.log_div_log]
      refine (div_le_div_of_nonneg_right hlogM_nat (mul_pos hn_pos hlog2_pos).le).trans_eq ?_
      dsimp only [A]; field_simp [hn_pos.ne', hlog2_pos.ne']
    change infoRate C.toNmCode ≤ InformationTheory.pmfEntropyBase 2 (codeTypePMF C.toNmCode) +
      (1 / (C.n : ℝ) ^ 2) * A + (1 / (C.n : ℝ)) * (Real.logb 2 (Real.sqrt (2 * Real.pi)) -
        ∑ x ∈ S, Real.logb 2 (Real.sqrt (2 * Real.pi * codeTypeReal C.toNmCode x))) -
      (Real.logb 2 C.n / C.n) * ((S.card : ℝ) - 1) / 2
    rw [show infoRate C.toNmCode = Real.log C.M / ((C.n : ℝ) * Real.log 2) by
        rw [infoRate_def, ← Real.log_div_log, div_div, mul_comm (Real.log 2)],
      show InformationTheory.pmfEntropyBase 2 (codeTypePMF C.toNmCode) = -(∑ x ∈ S,
          codeTypeReal C.toNmCode x * Real.log (codeTypeReal C.toNmCode x)) / Real.log 2 by
        rw [pmfEntropyBase_codeTypePMF_eq_neg_sum_support]
        change -(∑ x ∈ S, codeTypeReal C.toNmCode x * Real.logb 2 (codeTypeReal C.toNmCode x)) = _
        simp_rw [← Real.log_div_log, ← mul_div_assoc, ← Finset.sum_div, neg_div],
      show Real.logb 2 (Real.sqrt (2 * Real.pi)) - ∑ x ∈ S, Real.logb 2 (Real.sqrt
          (2 * Real.pi * codeTypeReal C.toNmCode x)) = (Real.log (Real.sqrt (2 * Real.pi)) -
          ∑ x ∈ S, Real.log (Real.sqrt (2 * Real.pi * codeTypeReal C.toNmCode x))) / Real.log 2 by
        simp_rw [← Real.log_div_log, sub_div, Finset.sum_div]]; linarith

/-- Corollary of `infoRate_le_entropy_stirling` over the full alphabet `C.X` when every symbol has
strictly positive weight `0 < codeTypeReal C.toNmCode x`. -/
theorem infoRate_le_entropy_stirling_of_pos (C : NmEDCode)
    (hCC : IsConstantComposition C.toNmCode) (hpos : ∀ x ∈ C.X, 0 < codeTypeReal C.toNmCode x) :
    infoRate C.toNmCode ≤
      InformationTheory.pmfEntropyBase 2 (codeTypePMF C.toNmCode) + (1 / (C.n : ℝ) ^ 2) *
          (1 / 12 - ∑ x ∈ C.X, 1 / (12 * codeTypeReal C.toNmCode x + 1)) +
        (1 / (C.n : ℝ)) * (Real.logb 2 (Real.sqrt (2 * Real.pi)) - ∑ x ∈ C.X,
          Real.logb 2 (Real.sqrt (2 * Real.pi * codeTypeReal C.toNmCode x))) -
        (Real.logb 2 C.n / C.n) * ((C.X.card : ℝ) - 1) / 2 := by
  simpa only [show codeTypeSupport C.toNmCode = C.X by
    ext x; rw [mem_codeTypeSupport]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hpos x h⟩⟩] using
    infoRate_le_entropy_stirling C hCC

/-! ### Energy outage probability and energy rate bounds -/

/-- General EOP impossibility lower bound: `(1 / M) ∑ i, 1_{e_i < B} ≤ δ`. -/
theorem eop_impossibility_bound (C : NmEDCode)
    [DecidablePred fun i : Fin C.M ↦ codewordEnergy C.toNmCode C.k₁ C.k₂ i < C.B] :
    (∑ i : Fin C.M, if codewordEnergy C.toNmCode C.k₁ C.k₂ i < C.B then (1 : ℝ) else 0) / C.M ≤
      C.δ := by rw [← avgEOP_eq_sum_ite]; exact C.avgEOP_le

/-- Repaired EOP impossibility bound for constant-composition codes: `1_{e_𝒞 < B} ≤ δ`. -/
theorem eop_impossibility_homogeneous (C : NmEDCode) (hCC : IsConstantComposition C.toNmCode)
    [Decidable (codeEnergy C.toNmCode C.k₁ C.k₂ < C.B)] :
    (if codeEnergy C.toNmCode C.k₁ C.k₂ < C.B then (1 : ℝ) else 0) ≤ C.δ :=
  (avgEOP_of_isConstantComposition hCC C.k₁ C.k₂ C.B).symm ▸ C.avgEOP_le

/-- Equality in `eop_impossibility_homogeneous` holds if and only if `avgEOP = δ`. -/
theorem eop_impossibility_homogeneous_eq_iff (C : NmEDCode) (hCC : IsConstantComposition C.toNmCode)
    [Decidable (codeEnergy C.toNmCode C.k₁ C.k₂ < C.B)] :
    C.δ = (if codeEnergy C.toNmCode C.k₁ C.k₂ < C.B then (1 : ℝ) else 0) ↔
      avgEOP C.toNmCode C.k₁ C.k₂ C.B = C.δ := by
  rw [avgEOP_of_isConstantComposition hCC C.k₁ C.k₂ C.B, eq_comm]

private def homogCodewords : Fin 2 → Fin 2 → ℂ
  | 0 => ![1, -1]
  | 1 => ![-1, 1]

/-- Erratum counterexample for the equality claim in `δ = 1_{e_𝒞 < B}`: a constant-composition code
with `n = 2, M = 2`, `0 < ε < 1`, `e_𝒞 ≥ B`, and `δ = 1/2` satisfies
`0 = 1_{e_𝒞 < B} < 1/2 = δ`. -/
theorem exists_counterexample_eop_homogeneous_strict :
    ∃ C : NmEDCode, 2 ≤ C.n ∧ 2 ≤ C.M ∧ 0 < C.ε ∧ C.ε < 1 ∧
      IsConstantComposition C.toNmCode ∧ C.δ = 1 / 2 ∧
      C.B ≤ codeEnergy C.toNmCode C.k₁ C.k₂ ∧
      (if codeEnergy C.toNmCode C.k₁ C.k₂ < C.B then (1 : ℝ) else 0) < C.δ := by
  let nm0 := mkEmptyNmCode 2 (by norm_num) 2 (by norm_num) {(1 : ℂ), (-1 : ℂ)} 1
    one_pos homogCodewords (fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [homogCodewords])
    (fun i j hij ↦ by
      have h0 := congrArg (fun f : Fin 2 → ℂ ↦ (f 0).re) hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | (exfalso; simp [homogCodewords] at h0; linarith))
    (fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [homogCodewords])
  let nm := mapPartitionCode nm0
  obtain ⟨hCC, _⟩ := isConstantComposition_of_const_count nm (fun _ ↦ 1) fun i x hx ↦ by
    classical
    change (Finset.univ.filter fun m : Fin 2 ↦ homogCodewords i m = x).card = 1
    rw [Finset.card_filter, Fin.sum_univ_two]
    change x ∈ ({(1 : ℂ), (-1 : ℂ)} : Finset ℂ) at hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · fin_cases i <;> simp [homogCodewords] <;> norm_num
    · rw [Finset.mem_singleton.mp hx1]; fin_cases i <;> simp [homogCodewords] <;> norm_num
  have he_val : codeEnergy nm 1 1 = 4 := by
    rw [← codewordEnergy_eq_codeEnergy_of_isConstantComposition hCC 1 1 ⟨0, nm.M_pos⟩,
      codewordEnergy_def]
    change 1 * (∑ m : Fin 2, ‖homogCodewords 0 m‖ ^ 2) +
      1 * (∑ m : Fin 2, ‖homogCodewords 0 m‖ ^ 4) = 4
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [homogCodewords]; norm_num
  have heop0 : avgEOP nm 1 1 1 = 0 := by
    classical
    rw [avgEOP_of_isConstantComposition hCC 1 1 1, he_val]; exact ite_eq_right (by norm_num)
  let C := mkDefaultNmEDCode nm 1 (1 / 2) (by norm_num) (by norm_num)
    (heop0.le.trans (by norm_num))
  obtain ⟨hε0, hε1⟩ := mkDefaultNmEDCode_eps_bounds nm0 (by decide) _ _ _ _ _
  refine ⟨C, le_rfl, le_rfl, hε0, hε1, hCC, rfl, ?_, ?_⟩
  · change (1 : ℝ) ≤ codeEnergy nm 1 1; rw [he_val]; norm_num
  · change (if codeEnergy nm 1 1 < 1 then (1 : ℝ) else 0) < 1 / 2
    rw [he_val, ite_eq_right (by norm_num)]; norm_num

/-! ### Sorted energy levels and Lemma 3.6 -/

/-- Strictly increasing list of distinct codeword energy levels `ē_0 < ē_1 < ... < ē_{M'-1}`
occurring in `C`. -/
def energyLevels (C : NmEDCode) : List ℝ :=
  let _ := Classical.decEq ℝ; let _ := Classical.decRel (· ≤ · : ℝ → ℝ → Prop)
  (Finset.univ.image fun i : Fin C.M ↦ codewordEnergy C.toNmCode C.k₁ C.k₂ i).sort (· ≤ ·)

/-- Definitional unfolding of `energyLevels`. -/
theorem energyLevels_def (C : NmEDCode) : energyLevels C =
    let _ := Classical.decEq ℝ; let _ := Classical.decRel (· ≤ · : ℝ → ℝ → Prop)
    (Finset.univ.image fun i : Fin C.M ↦
      codewordEnergy C.toNmCode C.k₁ C.k₂ i).sort (· ≤ ·) := rfl

/-- Membership characterization for `energyLevels C`. -/
@[simp, grind =]
theorem mem_energyLevels_iff (C : NmEDCode) (e : ℝ) :
    e ∈ energyLevels C ↔ ∃ i : Fin C.M, codewordEnergy C.toNmCode C.k₁ C.k₂ i = e := by
  classical
  rw [energyLevels_def]
  change e ∈ (Finset.univ.image fun i : Fin C.M ↦
    codewordEnergy C.toNmCode C.k₁ C.k₂ i).sort (· ≤ ·) ↔ _
  rw [Finset.mem_sort, Finset.mem_image]; simp

/-- The sorted energy levels list `energyLevels C` is pairwise strictly increasing. -/
theorem pairwise_lt_energyLevels (C : NmEDCode) : (energyLevels C).Pairwise (· < ·) := by
  classical
  rw [energyLevels_def]; exact (Finset.sortedLT_sort _).pairwise

/-- Strict monotonicity of indexing into `energyLevels C`. -/
theorem energyLevels_strictMono (C : NmEDCode) {j₁ j₂ : Fin (energyLevels C).length}
    (h : j₁ < j₂) : (energyLevels C)[j₁] < (energyLevels C)[j₂] :=
  (pairwise_lt_energyLevels C).rel_get_of_lt h

/-- Injectivity of indexing into `energyLevels C`. -/
theorem energyLevels_getElem_injective (C : NmEDCode) :
    Function.Injective (fun j : Fin (energyLevels C).length ↦ (energyLevels C)[j]) := fun _ _ h ↦
  lt_trichotomy _ _ |>.elim (fun hlt ↦ False.elim ((energyLevels_strictMono C hlt).ne h))
    (fun heq ↦ heq.elim id fun hgt ↦ False.elim ((energyLevels_strictMono C hgt).ne h.symm))

/-- The number of distinct energy levels `(energyLevels C).length` is strictly positive. -/
theorem energyLevels_length_pos (C : NmEDCode) : 0 < (energyLevels C).length := by
  classical
  rw [energyLevels_def]
  change 0 < ((Finset.univ.image fun i : Fin C.M ↦
    codewordEnergy C.toNmCode C.k₁ C.k₂ i).sort (· ≤ ·)).length
  rw [Finset.length_sort]; have : Nonempty (Fin C.M) := ⟨⟨0, C.M_pos⟩⟩
  exact Finset.card_pos.mpr (Finset.univ_nonempty.image _)

/-- The number of distinct energy levels `(energyLevels C).length` is at most `C.M`. -/
theorem energyLevels_length_le (C : NmEDCode) : (energyLevels C).length ≤ C.M := by
  classical
  rw [energyLevels_def]
  change ((Finset.univ.image fun i : Fin C.M ↦
    codewordEnergy C.toNmCode C.k₁ C.k₂ i).sort (· ≤ ·)).length ≤ C.M
  rw [Finset.length_sort]; exact Finset.card_image_le.trans_eq (Fintype.card_fin C.M)

/-- Every codeword's energy appears in `energyLevels C` at some index `j`. -/
theorem exists_energyLevels_get_eq (C : NmEDCode) (i : Fin C.M) :
    ∃ j : Fin (energyLevels C).length,
      (energyLevels C)[j] = codewordEnergy C.toNmCode C.k₁ C.k₂ i := by
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp ((mem_energyLevels_iff C _).mpr ⟨i, rfl⟩)
  exact ⟨⟨j, hj⟩, hj_eq⟩

/-- Number `y_j` of codewords carrying energy `(energyLevels C)[j]`. -/
def energyLevelCount (C : NmEDCode) (j : Fin (energyLevels C).length) : ℕ :=
  let _ := Classical.decEq ℝ
  (Finset.univ.filter fun i : Fin C.M ↦
    codewordEnergy C.toNmCode C.k₁ C.k₂ i = (energyLevels C)[j]).card

/-- Definitional unfolding of `energyLevelCount`. -/
theorem energyLevelCount_def (C : NmEDCode) (j : Fin (energyLevels C).length) :
    energyLevelCount C j = let _ := Classical.decEq ℝ
      (Finset.univ.filter fun i : Fin C.M ↦
        codewordEnergy C.toNmCode C.k₁ C.k₂ i = (energyLevels C)[j]).card := rfl

/-- Every distinct energy level has at least one codeword realizing it. -/
theorem energyLevelCount_pos (C : NmEDCode) (j : Fin (energyLevels C).length) :
    0 < energyLevelCount C j := by
  classical
  obtain ⟨i, hi⟩ := (mem_energyLevels_iff C _).mp (List.getElem_mem j.isLt)
  rw [energyLevelCount_def]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- Sum of codeword counts `y_j` across all distinct energy levels equals `C.M`. -/
theorem sum_energyLevelCount (C : NmEDCode) :
    ∑ j : Fin (energyLevels C).length, energyLevelCount C j = C.M := by
  classical
  simp_rw [show ∀ j : Fin (energyLevels C).length, energyLevelCount C j =
      (Finset.univ.filter fun i : Fin C.M ↦
        codewordEnergy C.toNmCode C.k₁ C.k₂ i = (energyLevels C)[j]).card from fun _ ↦ rfl]
  rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ by
    change Disjoint _ _; rw [Finset.disjoint_filter]
    exact fun i _ h1 h2 ↦ hne (energyLevels_getElem_injective C (h1.symm.trans h2))),
    show (Finset.univ : Finset (Fin (energyLevels C).length)).biUnion (fun j ↦
      Finset.univ.filter fun i : Fin C.M ↦
        codewordEnergy C.toNmCode C.k₁ C.k₂ i = (energyLevels C)[j]) = Finset.univ by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      obtain ⟨j, hj⟩ := exists_energyLevels_get_eq C i; exact ⟨j, hj.symm⟩, Finset.card_fin]

/-- Repaired upper bound on the energy transmission threshold `B`: if
`C.δ < (∑ k ≤ j, y_k) / C.M`, then `C.B ≤ (energyLevels C)[j]`. -/
theorem energy_bound_of_delta_lt (C : NmEDCode) (j : Fin (energyLevels C).length)
    (hδ : C.δ < (∑ k ∈ Finset.Iic j, (energyLevelCount C k : ℝ)) / C.M) :
    C.B ≤ (energyLevels C)[j] := by
  by_contra hlt; push Not at hlt; classical
  let S := Finset.univ.filter fun i : Fin C.M ↦ codewordEnergy C.toNmCode C.k₁ C.k₂ i < C.B
  let T := (Finset.Iic j).biUnion fun k ↦
    Finset.univ.filter fun i : Fin C.M ↦ codewordEnergy C.toNmCode C.k₁ C.k₂ i = (energyLevels C)[k]
  have hTS : T ⊆ S := fun i hiT ↦ by
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hiT
    rw [Finset.mem_filter] at hik ⊢; refine ⟨Finset.mem_univ _, hik.2 ▸ ?_⟩
    exact (eq_or_lt_of_le (Finset.mem_Iic.mp hk)).elim (· ▸ hlt)
      fun hkl ↦ (energyLevels_strictMono C hkl).trans hlt
  have hT_card : T.card = ∑ k ∈ Finset.Iic j, energyLevelCount C k := by
    dsimp only [T]
    exact Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ by
      change Disjoint _ _; rw [Finset.disjoint_filter]
      exact fun i _ h1 h2 ↦ hne (energyLevels_getElem_injective C (h1.symm.trans h2)))
  have heop : (∑ k ∈ Finset.Iic j, (energyLevelCount C k : ℝ)) / C.M ≤
      avgEOP C.toNmCode C.k₁ C.k₂ C.B := by
    rw [avgEOP_eq_sum_ite, ← Nat.cast_sum, ← hT_card, Finset.sum_boole]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hTS)) (Nat.cast_nonneg _)
  linarith [C.avgEOP_le]

/-- Specialization of `energy_bound_of_delta_lt` when codeword energies are strictly increasing:
if `C.δ < (i + 1) / C.M`, then `C.B ≤ codewordEnergy C.toNmCode C.k₁ C.k₂ i`. -/
theorem energy_bound_of_strictMono_of_delta_lt (C : NmEDCode)
    (hmono : StrictMono (codewordEnergy C.toNmCode C.k₁ C.k₂)) (i : Fin C.M)
    (hδ : C.δ < ((i : ℕ) + 1 : ℝ) / C.M) :
    C.B ≤ codewordEnergy C.toNmCode C.k₁ C.k₂ i := by
  classical
  obtain ⟨j, hj⟩ := exists_energyLevels_get_eq C i
  let img := Finset.univ.image fun a : Fin C.M ↦ codewordEnergy C.toNmCode C.k₁ C.k₂ a
  have hfilter_j :
      (img.filter fun e ↦ e < codewordEnergy C.toNmCode C.k₁ C.k₂ i).card = (j : ℕ) := by
    rw [show img = Finset.univ.image (fun k : Fin (energyLevels C).length ↦ (energyLevels C)[k]) by
        ext e; simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ exists_energyLevels_get_eq C a,
          fun ⟨k, hk⟩ ↦ hk ▸ (mem_energyLevels_iff C _).mp (List.getElem_mem k.isLt)⟩,
      Finset.filter_image, Finset.card_image_of_injective _ (energyLevels_getElem_injective C),
      show (Finset.univ.filter fun k : Fin (energyLevels C).length ↦ (energyLevels C)[k] <
          codewordEnergy C.toNmCode C.k₁ C.k₂ i) = Finset.Iio j by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, ← hj]
        refine ⟨fun hlt ↦ ?_, fun hkj ↦ energyLevels_strictMono C hkj⟩
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hjk
        · exact lt_irrefl _ hlt
        · exact absurd hlt (not_lt_of_gt (energyLevels_strictMono C hjk)), Fin.card_Iio]
  have hfilter_i :
      (img.filter fun e ↦ e < codewordEnergy C.toNmCode C.k₁ C.k₂ i).card = (i : ℕ) := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hmono.injective,
      show (Finset.univ.filter fun a : Fin C.M ↦ codewordEnergy C.toNmCode C.k₁ C.k₂ a <
          codewordEnergy C.toNmCode C.k₁ C.k₂ i) = Finset.Iio i by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
        exact hmono.lt_iff_lt, Fin.card_Iio]
  have hcnt1 : ∀ k : Fin (energyLevels C).length, energyLevelCount C k = 1 := fun k ↦ by
    obtain ⟨a₀, ha₀⟩ := (mem_energyLevels_iff C _).mp (List.getElem_mem k.isLt)
    rw [energyLevelCount_def]
    change (Finset.univ.filter fun a : Fin C.M ↦
      codewordEnergy C.toNmCode C.k₁ C.k₂ a = (energyLevels C)[k]).card = 1
    rw [show (Finset.univ.filter fun a : Fin C.M ↦
        codewordEnergy C.toNmCode C.k₁ C.k₂ a = (energyLevels C)[k]) = {a₀} by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ hmono.injective (h.trans ha₀.symm), fun h ↦ h ▸ ha₀⟩, Finset.card_singleton]
  have hsum : (∑ k ∈ Finset.Iic j, (energyLevelCount C k : ℝ)) / C.M =
      ((i : ℕ) + 1 : ℝ) / C.M := by
    simp_rw [hcnt1, Finset.sum_const, nsmul_eq_mul, Nat.cast_one, mul_one, Fin.card_Iic,
      hfilter_j.symm.trans hfilter_i, Nat.cast_add, Nat.cast_one]
  rw [← hj]; exact energy_bound_of_delta_lt C j (hsum ▸ hδ)

private def energyCECodewords : Fin 2 → Fin 2 → ℂ
  | 0 => ![1, 1]
  | 1 => ![2, 2]

/-- Erratum counterexample at the equality boundary `δ = (∑_{k ≤ j} y_k) / M`: with `n = 2`,
`M = 2`, `0 < ε < 1`, codewords `![1, 1]` (`e₀ = 4`) and `![2, 2]` (`e₁ = 40`), `B = 5`, and
`δ = 1/2 = y₀ / M`, one has `δ ≤ y₀ / M` yet `ē₀ = 4 < 5 = B ≤ 40 = ē₁`. -/
theorem exists_counterexample_lemmaBnew_at_equality :
    ∃ C : NmEDCode, ∃ j : Fin (energyLevels C).length,
      2 ≤ C.n ∧ 2 ≤ C.M ∧ 0 < C.ε ∧ C.ε < 1 ∧ C.δ = 1 / 2 ∧
      C.δ = (∑ k ∈ Finset.Iic j, (energyLevelCount C k : ℝ)) / C.M ∧
      (energyLevels C)[j] < C.B := by
  let nm0 := mkEmptyNmCode 2 (by norm_num) 2 (by norm_num) {(1 : ℂ), (2 : ℂ)} 2 (by norm_num)
    energyCECodewords
    (fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [energyCECodewords])
    (fun i j hij ↦ by
      have h0 := congrArg (fun f : Fin 2 → ℂ ↦ (f 0).re) hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [energyCECodewords] at h0))
    (fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [energyCECodewords])
  let nm := mapPartitionCode nm0
  have he0 : codewordEnergy nm 1 1 ⟨0, by dsimp [nm, nm0, mkEmptyNmCode]; norm_num⟩ = 4 := by
    rw [codewordEnergy_def]; change 1 * (∑ m : Fin 2, ‖energyCECodewords 0 m‖ ^ 2) +
      1 * (∑ m : Fin 2, ‖energyCECodewords 0 m‖ ^ 4) = 4
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [energyCECodewords]; norm_num
  have he1 : codewordEnergy nm 1 1 ⟨1, by dsimp [nm, nm0, mkEmptyNmCode]; norm_num⟩ = 40 := by
    rw [codewordEnergy_def]; change 1 * (∑ m : Fin 2, ‖energyCECodewords 1 m‖ ^ 2) +
      1 * (∑ m : Fin 2, ‖energyCECodewords 1 m‖ ^ 4) = 40
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [energyCECodewords]; norm_num
  have heop : avgEOP nm 1 1 5 = 1 / 2 := by
    classical
    rw [avgEOP_eq_sum_ite]
    let e : Fin 2 ≃ Fin nm.M := finCongr (show 2 = nm.M from rfl)
    rw [← e.sum_comp, Fin.sum_univ_two, show codewordEnergy nm 1 1 (e 0) = 4 from he0,
      show codewordEnergy nm 1 1 (e 1) = 40 from he1, show (nm.M : ℝ) = 2 from rfl,
      ite_eq_left (by norm_num), ite_eq_right (by norm_num)]; norm_num
  let C := mkDefaultNmEDCode nm 5 (1 / 2) (by norm_num) (by norm_num) heop.le
  let j0 : Fin (energyLevels C).length := ⟨0, energyLevels_length_pos C⟩
  have hget0 : (energyLevels C)[j0] = 4 := by
    classical
    let S := Finset.univ.image fun i : Fin C.M ↦ codewordEnergy C.toNmCode C.k₁ C.k₂ i
    have hS : S = {4, 40} := by
      ext x; simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim
        (fun hx ↦ ⟨⟨0, by dsimp [C, nm, nm0, mkDefaultNmEDCode, mkEmptyNmCode]; norm_num⟩,
          hx ▸ he0⟩)
        (fun hx ↦ ⟨⟨1, by dsimp [C, nm, nm0, mkDefaultNmEDCode, mkEmptyNmCode]; norm_num⟩,
          hx ▸ he1⟩)⟩
      have hi2 : i.1 < 2 := by simpa [C, nm, nm0, mkDefaultNmEDCode, mkEmptyNmCode] using i.2
      rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
      · exact Or.inl (hi ▸ (congrArg (codewordEnergy nm 1 1) (Fin.ext h0.symm)).symm.trans he0)
      · exact Or.inr (hi ▸ (congrArg (codewordEnergy nm 1 1) (Fin.ext h1.symm)).symm.trans he1)
    have hmin : S.min' (by rw [hS]; exact Finset.insert_nonempty _ _) = 4 := by
      rw [Finset.min'_eq_iff]; exact ⟨by rw [hS]; simp, fun y hy ↦ by
        rw [hS, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> norm_num⟩
    exact (Finset.sorted_zero_eq_min' (s := S) (h := by
      rw [Finset.length_sort, hS]
      exact Finset.card_pos.mpr (Finset.insert_nonempty _ _))).trans hmin
  have hy0 : energyLevelCount C j0 = 1 := by
    classical
    rw [energyLevelCount_def, hget0]
    let e : Fin 2 ≃ Fin C.M := finCongr (show 2 = C.M from rfl)
    change (Finset.univ.filter fun i : Fin C.M ↦
      codewordEnergy C.toNmCode C.k₁ C.k₂ i = 4).card = 1
    rw [Finset.card_filter, ← e.sum_comp, Fin.sum_univ_two]
    change (if codewordEnergy nm 1 1 (e 0) = 4 then 1 else 0) +
      (if codewordEnergy nm 1 1 (e 1) = 4 then 1 else 0) = 1
    rw [show codewordEnergy nm 1 1 (e 0) = 4 from he0,
      show codewordEnergy nm 1 1 (e 1) = 40 from he1]; norm_num
  obtain ⟨hε0, hε1⟩ := mkDefaultNmEDCode_eps_bounds nm0 (by decide) _ _ _ _ _
  refine ⟨C, j0, le_rfl, le_rfl, hε0, hε1, rfl, ?_,
    by rw [hget0]; dsimp [C, mkDefaultNmEDCode]; norm_num⟩
  · rw [show Finset.Iic j0 = {j0} by
      ext k; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff]
      change k.val ≤ 0 ↔ k.val = 0; omega, Finset.sum_singleton, hy0]
    dsimp [C, nm, nm0, mkDefaultNmEDCode, mkEmptyNmCode]; norm_num

end Papers.arxiv_2211_05873

end
