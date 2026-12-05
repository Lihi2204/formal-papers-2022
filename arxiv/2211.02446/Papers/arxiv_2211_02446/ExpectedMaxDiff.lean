module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski,
   "Contradictory predictions with multiple agents", arXiv:2211.02446,
   https://arxiv.org/abs/2211.02446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2211_02446.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2211_02446.Symmetrization

/-!
# Sharp Expected Maximum Discrepancy of Coherent Predictions

This module evaluates the exact supremum of the expected maximum pairwise discrepancy
`\mathbb{E}[\max_{1 \le i < j \le n} |X_i - X_j|]` over coherent families of `n` random
variables (`n \ge 2`) for Stanisław Cichomski and Adam Osękowski, *"Contradictory predictions
with multiple agents"* (`arXiv:2211.02446v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.02446».expectedMaxDiffBound`: explicit four-branch formula equal to `1 / 2`
  for `n = 2`, `2 - \sqrt{2}` for `n = 3`, `7 / 2 - 2\sqrt{2}` for `n = 4`, and
  `(n - 2) / (n - 1)` for `n \ge 5`.
- `Papers.«arxiv-2211.02446».integral_maxDiff_le_expectedMaxDiffBound`: universe-polymorphic
  upper bound `\mathbb{E}[\max_{1 \le i < j \le n} |X_i - X_j|] \le \text{expectedMaxDiffBound}(n)`
  for any coherent `n`-tuple on an arbitrary probability space (`n \ge 2`).
- `Papers.«arxiv-2211.02446».expected_abs_sub_le_half`: two-agent coherent expectation bound
  `\mathbb{E}|X_0 - X_1| \le 1 / 2`.
- `Papers.«arxiv-2211.02446».thm_obj`: exact evaluation
  `expectedMaxDiffSup n = expectedMaxDiffBound n` for all `n \ge 2`.
- `Papers.«arxiv-2211.02446».expectedMaxDiffSup_two`: two-agent specialization
  `expectedMaxDiffSup 2 = 1 / 2`.

## Source correspondence

- `Contradictory.tex` (`arXiv:2211.02446v1`), Section 1:
  - Lines 98–100 (`\mathbb{E}|X - Y| \le 1 / 2`): `expected_abs_sub_le_half`,
    `expectedMaxDiffSup_two`.
  - Theorem 1.3 (`\eqref{obj}`, lines 102–112): `expectedMaxDiffBound`,
    `integral_maxDiff_le_expectedMaxDiffBound`, `thm_obj`.
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2211_02446

/-! ### Piecewise Formula for the Sharp Expected Maximum Discrepancy -/

/-- Sharp upper bound for
`\sup_{(X_1, \dots, X_n) \in \mathcal{C}} \mathbb{E}[\max_{1 \le i < j \le n} |X_i - X_j|]`
for `n \ge 2`: `1 / 2` for `n = 2`, `2 - \sqrt{2}` for `n = 3`, `7 / 2 - 2\sqrt{2}` for `n = 4`,
and `(n - 2) / (n - 1)` for `n \ge 5`. -/
@[expose] noncomputable def expectedMaxDiffBound (n : ℕ) : ℝ :=
  if n = 2 then 1 / 2
  else if n = 3 then 2 - Real.sqrt 2
  else if n = 4 then 7 / 2 - 2 * Real.sqrt 2
  else ((n : ℝ) - 2) / ((n : ℝ) - 1)

/-- Defining formula for `Papers.«arxiv-2211.02446».expectedMaxDiffBound`. -/
lemma expectedMaxDiffBound_def (n : ℕ) :
    expectedMaxDiffBound n =
      if n = 2 then 1 / 2
      else if n = 3 then 2 - Real.sqrt 2
      else if n = 4 then 7 / 2 - 2 * Real.sqrt 2
      else ((n : ℝ) - 2) / ((n : ℝ) - 1) :=
  rfl

/-- Value of `expectedMaxDiffBound` at `n = 2`. -/
@[simp]
lemma expectedMaxDiffBound_two : expectedMaxDiffBound 2 = 1 / 2 := by
  simp [expectedMaxDiffBound_def]

/-- Value of `expectedMaxDiffBound` at `n = 3`. -/
@[simp]
lemma expectedMaxDiffBound_three : expectedMaxDiffBound 3 = 2 - Real.sqrt 2 := by
  simp [expectedMaxDiffBound_def]

/-- Value of `expectedMaxDiffBound` at `n = 4`. -/
@[simp]
lemma expectedMaxDiffBound_four : expectedMaxDiffBound 4 = 7 / 2 - 2 * Real.sqrt 2 := by
  simp [expectedMaxDiffBound_def]

/-- Value of `expectedMaxDiffBound` for `n \ge 5`. -/
@[simp]
lemma expectedMaxDiffBound_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    expectedMaxDiffBound n = ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
  rw [expectedMaxDiffBound_def]
  split_ifs <;> first | omega | rfl

/-! ### Dual Potential Function and Pointwise Inequalities -/

private noncomputable def dualParam (n : ℕ) : ℝ :=
  if n ≤ 4 then 1 / Real.sqrt 2 else ((n : ℝ) - 2) / ((n : ℝ) - 1)

private noncomputable def dualBeta (n : ℕ) : ℝ := (dualParam n) ^ 2

private noncomputable def dualCap (n : ℕ) (y : ℝ) : ℝ := max 0 (y - dualBeta n)

private noncomputable def dualPot (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then dualCap n (1 - x) else -(((1 - x) / x) * dualCap n x)

private noncomputable def dualLowerConst (n : ℕ) : ℝ := max (-(1 / 2 : ℝ)) (dualBeta n - 1)

private lemma sqrt_two_bounds : (4 / 3 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma one_div_sqrt_two_eq : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [div_eq_div_iff hpos.ne' two_ne_zero, one_mul, Real.mul_self_sqrt zero_le_two]

private lemma dualParam_mem_Ioo (n : ℕ) : 1 / 2 < dualParam n ∧ dualParam n < 1 := by
  dsimp [dualParam]
  split_ifs with h4
  · rw [one_div_sqrt_two_eq]
    obtain ⟨h1, h2⟩ := sqrt_two_bounds
    constructor <;> linarith
  · have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
    have hden : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    exact ⟨(div_lt_div_iff₀ two_pos hden).mpr (by linarith), (div_lt_one hden).mpr (by linarith)⟩

private lemma dualBeta_bounds (n : ℕ) : 1 / 2 ≤ dualBeta n ∧ dualBeta n < 1 := by
  dsimp [dualBeta, dualParam]
  split_ifs with h4
  · rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    norm_num
  · have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
    have hden : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hs_lo : (3 / 4 : ℝ) ≤ ((n : ℝ) - 2) / ((n : ℝ) - 1) :=
      (div_le_div_iff₀ (by norm_num) hden).mpr (by linarith)
    have hs_hi : ((n : ℝ) - 2) / ((n : ℝ) - 1) < 1 := (div_lt_one hden).mpr (by linarith)
    constructor <;> nlinarith

private lemma neg_dualPot_le_sq (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    -dualPot n x ≤ (1 - dualParam n) ^ 2 := by
  dsimp [dualPot, dualCap, dualBeta]
  split_ifs with hx_half
  · linarith [le_max_left (0 : ℝ) (1 - x - dualParam n ^ 2), sq_nonneg (1 - dualParam n)]
  · rw [neg_neg]
    rcases le_total (x - dualParam n ^ 2) 0 with hle | hge
    · rw [max_eq_left hle, mul_zero]; exact sq_nonneg _
    · rw [max_eq_right hge, div_mul_eq_mul_div, div_le_iff₀ hx.1]
      nlinarith [sq_nonneg (x - dualParam n)]

private lemma sub_dualPot_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    x - dualPot n x ≤ 1 := by
  have hβ_pos : 0 < dualBeta n := lt_of_lt_of_le (by norm_num) (dualBeta_bounds n).1
  dsimp [dualPot, dualCap]
  split_ifs with hx_half
  · linarith [le_max_left (0 : ℝ) (1 - x - dualBeta n)]
  · rw [sub_neg_eq_add]
    have hcap_le : max (0 : ℝ) (x - dualBeta n) ≤ x := max_le hx.1.le (by linarith)
    have hmul : ((1 - x) / x) * max 0 (x - dualBeta n) ≤ ((1 - x) / x) * x :=
      mul_le_mul_of_nonneg_left hcap_le (div_nonneg (sub_nonneg.mpr hx.2) hx.1.le)
    rw [div_mul_cancel₀ _ hx.1.ne'] at hmul
    linarith

private lemma neg_sub_dualPot_le_lower (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    -x - dualPot n x ≤ dualLowerConst n := by
  have hβ_half : 1 / 2 ≤ dualBeta n := (dualBeta_bounds n).1
  dsimp [dualPot, dualCap, dualLowerConst]
  split_ifs with hx_half
  · refine le_trans ?_ (le_max_right _ _)
    rcases le_total (1 - x - dualBeta n) 0 with hle | hge
    · rw [max_eq_left hle]; linarith
    · rw [max_eq_right hge]; linarith
  · refine le_trans ?_ (le_max_left _ _)
    rw [sub_neg_eq_add]
    rcases le_total (x - dualBeta n) 0 with hle | hge
    · rw [max_eq_left hle, mul_zero]; linarith
    · rw [max_eq_right hge]
      have h1x : 0 ≤ (1 - x) / x := div_nonneg (sub_nonneg.mpr hx.2) hx.1.le
      have hstep1 : ((1 - x) / x) * (x - dualBeta n) ≤ ((1 - x) / x) * (x - 1 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) h1x
      have hdiv : ((1 - x) * (x - 1 / 2)) / x ≤ x - 1 / 2 :=
        (div_le_iff₀ hx.1).mpr (by nlinarith [sq_nonneg (x - 1 / 2)])
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at hstep1
      rw [div_mul_eq_mul_div]
      linarith

private lemma dualBound_eq_expectedMaxDiffBound {n : ℕ} (hn : 2 ≤ n) :
    1 + dualLowerConst n + ((n : ℝ) - 2) * (1 - dualParam n) ^ 2 = expectedMaxDiffBound n := by
  by_cases h4 : n ≤ 4
  · have hβ : dualBeta n = 1 / 2 := by
      simp only [dualBeta, dualParam, h4, ↓reduceIte, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have hlow : dualLowerConst n = -(1 / 2 : ℝ) := by simp only [dualLowerConst, hβ]; norm_num
    have hsq : (1 - dualParam n) ^ 2 = 3 / 2 - Real.sqrt 2 := by
      simp only [dualParam, h4, ↓reduceIte, one_div_sqrt_two_eq]
      nlinarith [Real.sq_sqrt zero_le_two]
    rw [hlow, hsq]
    interval_cases n
    · simp [expectedMaxDiffBound_two]; norm_num
    · rw [expectedMaxDiffBound_three]; norm_num; ring
    · rw [expectedMaxDiffBound_four]; norm_num; ring
  · have hn5 : 5 ≤ n := by omega
    rw [expectedMaxDiffBound_of_ge_five hn5]
    have h5r : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    have hden : (n : ℝ) - 1 ≠ 0 := by linarith
    have hs : dualParam n = ((n : ℝ) - 2) / ((n : ℝ) - 1) := by simp [dualParam, h4]
    have hβ_ge : 1 / 2 ≤ dualBeta n := (dualBeta_bounds n).1
    have hlow : dualLowerConst n = dualParam n ^ 2 - 1 := by
      dsimp [dualLowerConst, dualBeta]
      exact max_eq_right (by dsimp [dualBeta] at hβ_ge; linarith)
    rw [hlow, hs]
    field_simp [hden]
    ring

private lemma maxDiff_sub_sum_dualPot_le {Ω : Type*} {n : ℕ} (hn : 2 ≤ n)
    (X : Fin n → Ω → ℝ) (ω : Ω) (hX : ∀ i, X i ω ∈ Set.Ioc (0 : ℝ) 1) :
    maxDiff X ω - ∑ i : Fin n, dualPot n (X i ω) ≤ expectedMaxDiffBound n := by
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' hne_univ (fun i ↦ X i ω)
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' hne_univ (fun i ↦ X i ω)
  have hex_pair : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ maxDiff X ω = X i₁ ω - X i₂ ω := by
    rw [maxDiff_eq_sup'_sub_inf' hn X ω]
    change ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧
      Finset.univ.sup' hne_univ (fun i ↦ X i ω) -
        Finset.univ.inf' hne_univ (fun i ↦ X i ω) = X i₁ ω - X i₂ ω
    rw [hiMax, hiMin]
    by_cases h_eq : iMax = iMin
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], ?_⟩
      have hle0 : X ⟨0, by omega⟩ ω ≤ X iMax ω :=
        hiMax ▸ Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_univ _)
      have hge0 : X iMin ω ≤ X ⟨0, by omega⟩ ω :=
        hiMin ▸ Finset.inf'_le (fun i ↦ X i ω) (Finset.mem_univ _)
      have hle1 : X ⟨1, by omega⟩ ω ≤ X iMax ω :=
        hiMax ▸ Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_univ _)
      have hge1 : X iMin ω ≤ X ⟨1, by omega⟩ ω :=
        hiMin ▸ Finset.inf'_le (fun i ↦ X i ω) (Finset.mem_univ _)
      subst h_eq; linarith
    · exact ⟨iMax, iMin, h_eq, rfl⟩
  obtain ⟨i₁, i₂, hne, hmd⟩ := hex_pair
  let R : Finset (Fin n) := (Finset.univ.erase i₁).erase i₂
  have hi₂_mem : i₂ ∈ (Finset.univ : Finset (Fin n)).erase i₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
  have hsum_split : ∑ i : Fin n, dualPot n (X i ω) =
      dualPot n (X i₁ ω) + dualPot n (X i₂ ω) + ∑ k ∈ R, dualPot n (X k ω) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), ← Finset.add_sum_erase _ _ hi₂_mem,
      add_assoc]
  have hR_card : (R.card : ℝ) = (n : ℝ) - 2 := by
    have hc : R.card = n - 2 := by
      dsimp [R]
      rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem (Finset.mem_univ i₁),
        Finset.card_fin]
      omega
    rw [hc, Nat.cast_sub hn]; norm_num
  have hR_le : ∑ k ∈ R, -dualPot n (X k ω) ≤ ((n : ℝ) - 2) * (1 - dualParam n) ^ 2 := by
    calc
      ∑ k ∈ R, -dualPot n (X k ω) ≤ ∑ _k ∈ R, (1 - dualParam n) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ neg_dualPot_le_sq n (hX k)
      _ = ((n : ℝ) - 2) * (1 - dualParam n) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hR_card]
  have h1 := sub_dualPot_le_one n (hX i₁)
  have h2 := neg_sub_dualPot_le_lower n (hX i₂)
  rw [hmd, hsum_split, ← dualBound_eq_expectedMaxDiffBound hn]
  rw [Finset.sum_neg_distrib] at hR_le
  linarith

/-! ### Upper Bound via Symmetrization and Discretization -/

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_finset μ s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma measure_inter_eq_zero_of_coherentWitness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    {G : Fin n → MeasurableSpace Ω} {A : Set Ω}
    (hW : IsCoherentWitness P X G A) (j : Fin n) :
    P ({ω | X j ω = 0} ∩ A) = 0 := by
  obtain ⟨_, hGm, hAm, hXeq⟩ := (isCoherentWitness_def P X G A).mp hW
  let Z : Ω → ℝ := P[A.indicator (fun _ ↦ (1 : ℝ)) | G j]
  let E : Set Ω := {ω | Z ω = 0}
  have hEG : MeasurableSet[G j] E :=
    stronglyMeasurable_condExp.measurable (MeasurableSet.singleton 0)
  have hint0 : ∫ ω in E, Z ω ∂P = 0 := by
    rw [setIntegral_congr_fun (hGm j E hEG) (fun ω hω ↦ hω), integral_zero]
  have hintA : ∫ ω in E, Z ω ∂P = P.real (E ∩ A) := by
    rw [setIntegral_condExp (hGm j) ((integrable_const (1 : ℝ)).indicator hAm) hEG,
      setIntegral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one]
  have hEA_zero : P (E ∩ A) = 0 :=
    (ENNReal.toReal_eq_zero_iff (P (E ∩ A))).mp (hintA.symm.trans hint0)
      |>.resolve_right (measure_ne_top P _)
  have hsub : ({ω | X j ω = 0} ∩ A) ⊆ {ω | X j ω ≠ Z ω} ∪ (E ∩ A) := fun ω ⟨hx0, hωA⟩ ↦
    if hxz : X j ω = Z ω then Or.inr ⟨hxz.symm.trans hx0, hωA⟩ else Or.inl hxz
  exact measure_mono_null hsub (measure_union_null (ae_iff.mp (hXeq j)) hEA_zero)

private lemma ae_restrict_mem_Ioc_of_coherentWitness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    {G : Fin n → MeasurableSpace Ω} {A : Set Ω}
    (hW : IsCoherentWitness P X G A) :
    ∀ᵐ ω ∂P.restrict A, ∀ j : Fin n, X j ω ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨_, _, hAm, _⟩ := (isCoherentWitness_def P X G A).mp hW
  rw [ae_all_iff]
  intro j
  have hIcc : ∀ᵐ ω ∂P.restrict A, X j ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_of_ae ((hW.ae_nonneg j).and (hW.ae_le_one j))
  have hne0 : ∀ᵐ ω ∂P.restrict A, X j ω ≠ 0 := by
    rw [ae_restrict_iff' hAm]
    have hset : {ω | ¬ (ω ∈ A → X j ω ≠ 0)} = {ω | X j ω = 0} ∩ A := by ext ω; simp [and_comm]
    exact ae_iff.mpr (hset ▸ measure_inter_eq_zero_of_coherentWitness P hW j)
  filter_upwards [hIcc, hne0] with ω h01 hne
  exact ⟨lt_of_le_of_ne h01.1 hne.symm, h01.2⟩

private lemma finiteRange_eq_sum_indicator {Ω : Type*} {X : Ω → ℝ} {W : Finset ℝ}
    (hW : ∀ ω, X ω ∈ W) (g : ℝ → ℝ) (ω : Ω) :
    g (X ω) = ∑ y ∈ W, ({ω' | X ω' = y}).indicator (fun _ ↦ g y) ω := by
  classical
  have hterm : ∀ y ∈ W,
      ({ω' | X ω' = y}).indicator (fun _ ↦ g y) ω = if y = X ω then g y else 0 := by
    intro y _
    by_cases hxy : y = X ω
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' W (X ω) g]
  simp [hW ω]

private lemma integrable_comp_of_finiteRange {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ} (hXm : Measurable X)
    {W : Finset ℝ} (hW : ∀ ω, X ω ∈ W) (g : ℝ → ℝ) :
    Integrable (fun ω ↦ g (X ω)) μ := by
  have heq : (fun ω ↦ g (X ω)) =
      fun ω ↦ ∑ y ∈ W, ({ω' | X ω' = y}).indicator (fun _ ↦ g y) ω :=
    funext (finiteRange_eq_sum_indicator hW g)
  rw [heq]
  exact integrable_sum_finset μ W (f := fun y ω ↦ ({ω' | X ω' = y}).indicator (fun _ ↦ g y) ω)
    fun y _ ↦ (integrable_const (g y)).indicator (hXm (MeasurableSet.singleton y))

private lemma setIntegral_comp_of_finiteRange {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → ℝ} (hXm : Measurable X)
    {A : Set Ω} {W : Finset ℝ} (hW : ∀ ω, X ω ∈ W) (g : ℝ → ℝ) :
    ∫ ω in A, g (X ω) ∂P = ∑ y ∈ W, g y * P.real ({ω | X ω = y} ∩ A) := by
  have heq : (fun ω ↦ g (X ω)) =
      fun ω ↦ ∑ y ∈ W, ({ω' | X ω' = y}).indicator (fun _ ↦ g y) ω :=
    funext (finiteRange_eq_sum_indicator hW g)
  rw [heq, integral_sum_finset (P.restrict A) W
    (f := fun y ω ↦ ({ω' | X ω' = y}).indicator (fun _ ↦ g y) ω) fun y _ ↦
    ((integrable_const (g y)).indicator (hXm (MeasurableSet.singleton y))).integrableOn]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hmy : MeasurableSet {ω' | X ω' = y} := hXm (MeasurableSet.singleton y)
  rw [setIntegral_indicator hmy, setIntegral_const, smul_eq_mul, Set.inter_comm, mul_comm]

private lemma sum_setIntegral_dualPot_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {n m : ℕ}
    {X : Fin n → Ω → ℝ} {A : Set Ω} (hSymm : IsSymmCoherent P m X A) :
    ∑ i : Fin n, ∫ ω in A, dualPot n (X i ω) ∂P = 0 := by
  classical
  obtain ⟨⟨G, hW⟩, hCard, _, hBal⟩ := (isSymmCoherent_def P m X A).mp hSymm
  obtain ⟨hXm, _, hAm, _⟩ := (isCoherentWitness_def P X G A).mp hW
  let S : Fin n → Finset ℝ := fun i ↦ (hCard i).choose
  let U : Finset ℝ := Finset.univ.biUnion S
  let W : Finset ℝ := U ∪ U.image (fun y ↦ 1 - y)
  have hW_mem : ∀ i ω, X i ω ∈ W := fun i ω ↦
    Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hCard i).choose_spec.2 ω⟩)
  have hW_symm : ∀ y ∈ W, 1 - y ∈ W := by
    intro y hy
    rcases Finset.mem_union.mp hy with hyU | hyImg
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyU)
    · obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hyImg
      rw [show 1 - (1 - u) = u by ring]
      exact Finset.mem_union_left _ huU
  let M : ℝ → ℝ := fun y ↦ ∑ i : Fin n, P.real ({ω | X i ω = y} ∩ A)
  have hsum_W : ∑ i : Fin n, ∫ ω in A, dualPot n (X i ω) ∂P = ∑ y ∈ W, dualPot n y * M y := by
    have h_each : ∀ i : Fin n,
        ∫ ω in A, dualPot n (X i ω) ∂P = ∑ y ∈ W, dualPot n y * P.real ({ω | X i ω = y} ∩ A) :=
      fun i ↦ setIntegral_comp_of_finiteRange P (hXm i) (hW_mem i) (dualPot n)
    simp_rw [h_each]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum_W]
  have hae_Ioc := ae_restrict_mem_Ioc_of_coherentWitness P hW
  have hM_out : ∀ y, ¬ (0 < y ∧ y ≤ 1) → M y = 0 := by
    intro y hy
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hae_ne : ∀ᵐ ω ∂P.restrict A, X i ω ≠ y := by
      filter_upwards [hae_Ioc] with ω hω hxy
      exact hy (hxy ▸ hω i)
    rw [ae_restrict_iff' hAm] at hae_ne
    have hset : ({ω | X i ω = y} ∩ A) = {ω | ¬ (ω ∈ A → X i ω ≠ y)} := by ext ω; simp [and_comm]
    simp [measureReal_def, hset ▸ ae_iff.mp hae_ne]
  have hPot_half : dualPot n (1 / 2) = 0 := by
    have hβ : 1 / 2 ≤ dualBeta n := (dualBeta_bounds n).1
    simp only [dualPot, dualCap, le_rfl, ↓reduceIte]
    exact max_eq_left (by linarith)
  have hPot_one : dualPot n 1 = 0 := by
    have hnot : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [dualPot, hnot, ↓reduceIte]; norm_num
  let Vlo : Finset ℝ := W.filter (fun y ↦ 0 < y ∧ y < 1 / 2)
  let Vhi : Finset ℝ := W.filter (fun y ↦ 1 / 2 < y ∧ y < 1)
  have hdisj : Disjoint Vlo Vhi :=
    Finset.disjoint_filter.mpr fun _ _ hlo hhi ↦ by linarith
  have hfilter_eq : ∑ y ∈ W, dualPot n y * M y = ∑ y ∈ Vlo ∪ Vhi, dualPot n y * M y := by
    symm
    refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ W)
      (Finset.filter_subset _ W)) fun y hyW hyNot ↦ ?_
    by_cases hyIoc : 0 < y ∧ y ≤ 1
    · by_cases hy1 : y = 1
      · rw [hy1, hPot_one, zero_mul]
      · by_cases hyh : y = 1 / 2
        · rw [hyh, hPot_half, zero_mul]
        · exfalso; apply hyNot
          rcases lt_trichotomy y (1 / 2) with hlt | heq | hgt
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyW, hyIoc.1, hlt⟩)
          · exact absurd heq hyh
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hyW, hgt, lt_of_le_of_ne hyIoc.2 hy1⟩)
    · rw [hM_out y hyIoc, mul_zero]
  rw [hfilter_eq, Finset.sum_union hdisj]
  have hbij : ∑ z ∈ Vlo, dualPot n z * M z = ∑ y ∈ Vhi, dualPot n (1 - y) * M (1 - y) := by
    symm
    refine Finset.sum_bij (fun y _ ↦ 1 - y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ by linarith)
      (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
    · obtain ⟨hyW, h1, h2⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hW_symm y hyW, by linarith, by linarith⟩
    · obtain ⟨hzW, h1, h2⟩ := Finset.mem_filter.mp hz
      exact ⟨1 - z, Finset.mem_filter.mpr ⟨hW_symm z hzW, by linarith, by linarith⟩, by ring⟩
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  obtain ⟨_, hy_lo, hy_hi⟩ := Finset.mem_filter.mp hy
  have hbal_y : ((1 - y) / y) * M y = M (1 - y) := hBal y ⟨by linarith, hy_hi.le⟩
  have hle_lo : 1 - y ≤ 1 / 2 := by linarith
  have hnot_hi : ¬ (y ≤ 1 / 2) := by linarith
  have hpot_lo : dualPot n (1 - y) = dualCap n y := by
    simp only [dualPot, hle_lo, ↓reduceIte, show 1 - (1 - y) = y by ring]
  have hpot_hi : dualPot n y = -(((1 - y) / y) * dualCap n y) := by
    simp only [dualPot, hnot_hi, ↓reduceIte]
  rw [hpot_lo, hpot_hi, ← hbal_y]
  ring

private lemma setIntegral_maxDiff_le_half_expectedMaxDiffBound {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {n m : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {A : Set Ω}
    (hSymm : IsSymmCoherent P m X A) :
    ∫ ω in A, maxDiff X ω ∂P ≤ (1 / 2) * expectedMaxDiffBound n := by
  have hCoh : IsCoherent P X := hSymm.isBoundedCardCoherent.isCoherent
  obtain ⟨⟨G, hW⟩, hCard, hPA, _⟩ := (isSymmCoherent_def P m X A).mp hSymm
  obtain ⟨hXm, _, _, _⟩ := (isCoherentWitness_def P X G A).mp hW
  have hint_pot : ∀ i : Fin n, IntegrableOn (fun ω ↦ dualPot n (X i ω)) A P := fun i ↦
    let ⟨_, _, hS⟩ := hCard i
    (integrable_comp_of_finiteRange P (hXm i) hS (dualPot n)).integrableOn
  have hint_sum : IntegrableOn (fun ω ↦ ∑ i : Fin n, dualPot n (X i ω)) A P :=
    integrable_sum_finset (P.restrict A) Finset.univ fun i _ ↦ hint_pot i
  have hae_le : ∀ᵐ ω ∂P.restrict A,
      maxDiff X ω ≤ expectedMaxDiffBound n + ∑ i : Fin n, dualPot n (X i ω) := by
    filter_upwards [ae_restrict_mem_Ioc_of_coherentWitness P hW] with ω hω
    linarith [maxDiff_sub_sum_dualPot_le hn X ω hω]
  have hint_le : ∫ ω in A, maxDiff X ω ∂P ≤
      ∫ ω in A, (expectedMaxDiffBound n + ∑ i : Fin n, dualPot n (X i ω)) ∂P :=
    integral_mono_ae hCoh.integrable_maxDiff.integrableOn
      (Integrable.add integrableOn_const hint_sum) hae_le
  rw [integral_add integrableOn_const hint_sum, setIntegral_const, smul_eq_mul,
    integral_sum_finset (P.restrict A) Finset.univ (fun i _ ↦ hint_pot i),
    sum_setIntegral_dualPot_eq_zero P hSymm, add_zero] at hint_le
  have hPA_real : P.real A = 1 / 2 := by rw [measureReal_def, hPA]; norm_num
  rwa [hPA_real] at hint_le

private lemma isProbabilityMeasure_boolHalf :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) where
  measure_univ := by
    simp only [add_apply, smul_apply, MeasurableSet.univ, Measure.dirac_apply',
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_maxDiff_eq_two_mul_symm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {n m : ℕ} {X : Fin n → Ω → ℝ}
    {G : Fin n → MeasurableSpace Ω} {A : Set Ω}
    (hW : IsCoherentWitness P X G A)
    (hCard : ∀ j, ∃ S : Finset ℝ, S.card ≤ m ∧ ∀ ω, X j ω ∈ S) :
    ∫ ω, maxDiff X ω ∂P =
      2 * ∫ p in symmEvent A, maxDiff (symmVar X) p ∂(symmMeasure P) := by
  have := isProbabilityMeasure_boolHalf
  have hSymm := isSymmCoherent_symm P hW hCard
  have hf_symm : Integrable (maxDiff (symmVar X)) (symmMeasure P) :=
    hSymm.isBoundedCardCoherent.isCoherent.integrable_maxDiff
  obtain ⟨⟨G', hW'⟩, _, _, _⟩ := (isSymmCoherent_def _ _ _ _).mp hSymm
  obtain ⟨_, _, hSymmA, _⟩ := (isCoherentWitness_def _ _ _ _).mp hW'
  obtain ⟨_, _, hAm, _⟩ := (isCoherentWitness_def P X G A).mp hW
  have hfX : Integrable (maxDiff X) P :=
    ((isCoherent_def P X).mpr ⟨G, A, hW⟩).integrable_maxDiff
  let ν : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hprod : ∫ p in symmEvent A, maxDiff (symmVar X) p ∂(symmMeasure P) =
      ∫ b : Bool, ∫ ω, (symmEvent A).indicator (maxDiff (symmVar X)) (ω, b) ∂P ∂ν := by
    rw [← integral_indicator hSymmA, symmMeasure_def]
    exact integral_prod_symm ((symmEvent A).indicator (maxDiff (symmVar X)))
      (hf_symm.indicator hSymmA)
  let g : Bool → ℝ := fun b ↦ ∫ ω, (symmEvent A).indicator (maxDiff (symmVar X)) (ω, b) ∂P
  have hg_int : ∀ μ : Measure Bool, [IsFiniteMeasure μ] → Integrable g μ := fun μ _ ↦
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (max ‖g true‖ ‖g false‖)
      (ae_of_all μ fun b ↦ by cases b <;> [exact le_max_right _ _; exact le_max_left _ _])
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have hbool : ∫ b : Bool, g b ∂ν = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
    dsimp [ν]
    rw [integral_add_measure (hg_int _) (hg_int _),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp
  have hfun_true : (fun ω ↦ (symmEvent A).indicator (maxDiff (symmVar X)) (ω, true)) =
      A.indicator (maxDiff X) := by
    ext ω
    have hmd : maxDiff (symmVar X) (ω, true) = maxDiff X ω :=
      (maxDiff_comp (symmVar X) (fun ω' ↦ (ω', true)) ω).symm
    by_cases hω : ω ∈ A <;> simp [hω, hmd]
  have hfun_false : (fun ω ↦ (symmEvent A).indicator (maxDiff (symmVar X)) (ω, false)) =
      Aᶜ.indicator (maxDiff X) := by
    ext ω
    have hmd : maxDiff (symmVar X) (ω, false) = maxDiff X ω :=
      (maxDiff_comp (symmVar X) (fun ω' ↦ (ω', false)) ω).symm.trans (maxDiff_one_sub X ω)
    by_cases hω : ω ∈ A <;> simp [hω, hmd]
  have hsum_ind : (∫ ω, A.indicator (maxDiff X) ω ∂P) +
      (∫ ω, Aᶜ.indicator (maxDiff X) ω ∂P) = ∫ ω, maxDiff X ω ∂P := by
    rw [← integral_add (hfX.indicator hAm) (hfX.indicator hAm.compl)]
    have hpt : (fun ω ↦ A.indicator (maxDiff X) ω + Aᶜ.indicator (maxDiff X) ω) = maxDiff X := by
      ext ω; by_cases hω : ω ∈ A <;> simp [hω]
    rw [hpt]
  rw [hprod]
  change ∫ ω, maxDiff X ω ∂P = 2 * ∫ b : Bool, g b ∂ν
  rw [hbool, show g true = ∫ ω, A.indicator (maxDiff X) ω ∂P by dsimp [g]; rw [hfun_true],
    show g false = ∫ ω, Aᶜ.indicator (maxDiff X) ω ∂P by dsimp [g]; rw [hfun_false], ← hsum_ind]
  ring

private lemma integral_maxDiff_le_of_boundedCardCoherent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {n m : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} (hBC : IsBoundedCardCoherent P m X) :
    ∫ ω, maxDiff X ω ∂P ≤ expectedMaxDiffBound n := by
  obtain ⟨hCoh, hCard⟩ := (isBoundedCardCoherent_def P m X).mp hBC
  obtain ⟨G, A, hW⟩ := (isCoherent_def P X).mp hCoh
  rw [integral_maxDiff_eq_two_mul_symm P hW hCard]
  linarith [setIntegral_maxDiff_le_half_expectedMaxDiffBound (symmMeasure P) hn
    (isSymmCoherent_symm P hW hCard)]

/-- For any `n \ge 2` and any coherent `n`-tuple `X` on an arbitrary probability space,
`\mathbb{E}[\max_{1 \le i < j \le n} |X_i - X_j|] \le \text{expectedMaxDiffBound}(n)`. -/
theorem integral_maxDiff_le_expectedMaxDiffBound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} (hX : IsCoherent P X) :
    ∫ ω, maxDiff X ω ∂P ≤ expectedMaxDiffBound n := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (2 / ε)
  have hm : 0 < m := Nat.cast_pos.mp ((div_pos two_pos hε).trans hm_gt)
  have h2m : 2 * (1 / (m : ℝ)) ≤ ε := by
    rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hm), mul_comm]
    exact ((div_lt_iff₀ hε).mp hm_gt).le
  obtain ⟨Y, hYbc, hXY⟩ := exists_boundedCardCoherent_approx P hX m hm
  have hae_md : ∀ᵐ ω ∂P, maxDiff X ω ≤ maxDiff Y ω + 2 * (1 / (m : ℝ)) := by
    filter_upwards [ae_all_iff.mpr hXY] with ω hω
    exact maxDiff_sub_maxDiff_le X Y ω (by positivity) hω
  have hintY : Integrable (maxDiff Y) P := hYbc.isCoherent.integrable_maxDiff
  have hint_le : ∫ ω, maxDiff X ω ∂P ≤ ∫ ω, (maxDiff Y ω + 2 * (1 / (m : ℝ))) ∂P :=
    integral_mono_ae hX.integrable_maxDiff (hintY.add (integrable_const _)) hae_md
  rw [integral_add hintY (integrable_const _), integral_const, probReal_univ, one_smul] at hint_le
  linarith [integral_maxDiff_le_of_boundedCardCoherent P hn hYbc]

/-- For any coherent pair `(X_0, X_1)` of random variables on an arbitrary probability space,
`\mathbb{E}|X_0 - X_1| \le 1 / 2`. -/
theorem expected_abs_sub_le_half {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Fin 2 → Ω → ℝ} (hX : IsCoherent P X) :
    ∫ ω, |X 0 ω - X 1 ω| ∂P ≤ 1 / 2 := by
  have heq : (fun ω ↦ |X 0 ω - X 1 ω|) = maxDiff X := funext fun ω ↦ (maxDiff_fin_two X ω).symm
  rw [heq, ← expectedMaxDiffBound_two]
  exact integral_maxDiff_le_expectedMaxDiffBound P le_rfl hX

/-! ### Sharpness Witness Construction and Lower Bound -/

private def nextIdx {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩

private def prevIdx {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i.1 = 0 then ⟨n - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩

private lemma nextIdx_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (nextIdx hn i).1 = if i.1 + 1 < n then i.1 + 1 else 0 := by
  dsimp only [nextIdx]; split_ifs <;> rfl

private lemma prevIdx_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (prevIdx hn i).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
  dsimp only [prevIdx]; split_ifs <;> rfl

private lemma nextIdx_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : nextIdx hn i ≠ i := by
  have hi := i.isLt
  intro h
  have hv := congrArg Fin.val h
  rw [nextIdx_val] at hv
  split_ifs at hv <;> omega

private lemma nextIdx_prevIdx {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    nextIdx hn (prevIdx hn k) = k := by
  have hk := k.isLt
  ext; rw [nextIdx_val, prevIdx_val]; split_ifs <;> omega

private lemma prevIdx_ne_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : prevIdx hn k ≠ k := by
  intro h
  have h1 := nextIdx_prevIdx hn k
  rw [h] at h1
  exact nextIdx_ne_self hn k h1

private noncomputable def witnessQ1 (n : ℕ) : ℝ :=
  ((n : ℝ) - 2) * (1 - dualParam n) / dualParam n

private lemma witnessQ1_mul_dualParam (n : ℕ) :
    witnessQ1 n * dualParam n = ((n : ℝ) - 2) * (1 - dualParam n) :=
  div_mul_cancel₀ _ (lt_trans (by norm_num) (dualParam_mem_Ioo n).1).ne'

private lemma witnessQ1_mem_Icc {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ witnessQ1 n ∧ witnessQ1 n ≤ 1 := by
  obtain ⟨hs_half, hs_one⟩ := dualParam_mem_Ioo n
  have hs_pos : 0 < dualParam n := lt_trans (by norm_num) hs_half
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine ⟨div_nonneg (mul_nonneg hn2 (sub_nonneg.mpr hs_one.le)) hs_pos.le, ?_⟩
  dsimp [witnessQ1, dualParam]
  split_ifs with h4
  · rw [div_le_one (div_pos one_pos (Real.sqrt_pos.mpr two_pos)), one_div_sqrt_two_eq]
    obtain ⟨h1, h2⟩ := sqrt_two_bounds
    have hn4 : (n : ℝ) ≤ 4 := by exact_mod_cast h4
    have hmul : ((n : ℝ) - 2) * (1 - Real.sqrt 2 / 2) ≤ 2 * (1 - Real.sqrt 2 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
    have hden1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hden2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have heq : ((n : ℝ) - 2) * (1 - ((n : ℝ) - 2) / ((n : ℝ) - 1)) /
        (((n : ℝ) - 2) / ((n : ℝ) - 1)) = 1 := by field_simp [hden1, hden2]; ring
    rw [heq]

private lemma witness_convex_comb_eq_bound {n : ℕ} (hn : 2 ≤ n) :
    witnessQ1 n * dualParam n + (1 - witnessQ1 n) * (1 / 2) = expectedMaxDiffBound n := by
  by_cases h4 : n ≤ 4
  · have hs : dualParam n = Real.sqrt 2 / 2 := by
      simp only [dualParam, h4, ↓reduceIte, one_div_sqrt_two_eq]
    have hq1_mul : witnessQ1 n * dualParam n = ((n : ℝ) - 2) * (1 - Real.sqrt 2 / 2) := by
      rw [witnessQ1_mul_dualParam n, hs]
    have hq1 : witnessQ1 n = ((n : ℝ) - 2) * (Real.sqrt 2 - 1) := by
      dsimp [witnessQ1]; rw [hs]
      have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hpos]
      nlinarith [Real.sq_sqrt zero_le_two]
    have hcomb : witnessQ1 n * dualParam n + (1 - witnessQ1 n) * (1 / 2) =
        1 / 2 + ((n : ℝ) - 2) * (3 / 2 - Real.sqrt 2) := by rw [hq1_mul, hq1]; ring
    rw [hcomb]
    interval_cases n
    · simp [expectedMaxDiffBound_two]
    · rw [expectedMaxDiffBound_three]; norm_num; ring
    · rw [expectedMaxDiffBound_four]; norm_num; ring
  · have hn5 : 5 ≤ n := by omega
    rw [expectedMaxDiffBound_of_ge_five hn5]
    have h5r : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    have hden1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hden2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have hs : dualParam n = ((n : ℝ) - 2) / ((n : ℝ) - 1) := by simp [dualParam, h4]
    have hq1 : witnessQ1 n = 1 := by
      dsimp [witnessQ1]; rw [hs]; field_simp [hden1, hden2]; ring
    rw [hq1, hs]; ring

private noncomputable def witnessTypeWeight (n : ℕ) (t : Fin 2) : ℝ :=
  (if t = 0 then witnessQ1 n else 1 - witnessQ1 n) / (2 * (n : ℝ))

private noncomputable def witnessWeight (n : ℕ) (x : Fin 2 × Fin 2 × Fin n) : ℝ :=
  witnessTypeWeight n x.2.1

private lemma witnessWeight_nonneg {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 × Fin 2 × Fin n) :
    0 ≤ witnessWeight n x := by
  obtain ⟨hq0, hq1⟩ := witnessQ1_mem_Icc hn
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    linarith
  dsimp [witnessWeight, witnessTypeWeight]
  split_ifs
  · exact div_nonneg hq0 hn_pos.le
  · exact div_nonneg (sub_nonneg.mpr hq1) hn_pos.le

private lemma sum_witnessWeight {n : ℕ} (hn : 2 ≤ n) :
    ∑ x : Fin 2 × Fin 2 × Fin n, witnessWeight n x = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, witnessWeight, witnessTypeWeight, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero]
  field_simp [hn_ne]
  ring

private def witnessLabel {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (x : Fin 2 × Fin 2 × Fin n) : Fin 5 :=
  if x.2.2 = i then
    if x.1 = 0 then 0 else 1
  else if x.2.2 = nextIdx hn i then
    if x.2.1 = 1 then 2
    else if x.1 = 1 then 3 else 4
  else
    if x.1 = 0 then 3 else 4

private noncomputable def witnessVal (n : ℕ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1 / 2
  | ⟨3, _⟩ => dualParam n
  | ⟨4, _⟩ => 1 - dualParam n

private lemma sum_ite_singleton_nextIdx {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (P : Fin n → Prop) [DecidablePred P] (c : ℝ)
    (h_iff : ∀ x, P x ↔ x = nextIdx hn i) :
    (∑ x : Fin n, if P x then c else 0) = c := by
  have hcongr : ∀ x : Fin n, (if P x then c else 0) = if x = nextIdx hn i then c else 0 :=
    fun x ↦ if_congr (h_iff x) rfl rfl
  simp_rw [hcongr, Finset.sum_ite_eq']
  simp

private lemma sum_ite_not_pair {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (P : Fin n → Prop) [DecidablePred P] (c : ℝ)
    (h_iff : ∀ x, P x ↔ x ≠ i ∧ x ≠ nextIdx hn i) :
    (∑ x : Fin n, if P x then c else 0) = ((n : ℝ) - 2) * c := by
  let R : Finset (Fin n) := (Finset.univ.erase i).erase (nextIdx hn i)
  have hmem : nextIdx hn i ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨nextIdx_ne_self hn i, Finset.mem_univ _⟩
  have hR_card : (R.card : ℝ) = (n : ℝ) - 2 := by
    have hc : R.card = n - 2 := by
      dsimp [R]
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin]
      omega
    rw [hc, Nat.cast_sub hn]; norm_num
  have heq : (∑ x : Fin n, if P x then c else 0) = ∑ x ∈ Finset.univ, if x ∈ R then c else 0 :=
    Finset.sum_congr rfl fun x _ ↦ if_congr (by simp [R, h_iff x, and_comm]) rfl rfl
  rw [heq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, hR_card]

private lemma witness_fiber_balance {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (l : Fin 5) :
    (∑ x : Fin 2 × Fin 2 × Fin n,
        if witnessLabel hn i x = l then witnessWeight n x else 0) * witnessVal n l =
      ∑ x : Fin 2 × Fin 2 × Fin n,
        if witnessLabel hn i x = l ∧ x.1 = 0 then witnessWeight n x else 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnext_ne : nextIdx hn i ≠ i := nextIdx_ne_self hn i
  have hq_rel : witnessQ1 n * dualParam n = ((n : ℝ) - 2) * (1 - dualParam n) :=
    witnessQ1_mul_dualParam n
  fin_cases l <;> dsimp [witnessVal]
  · rw [mul_one]
    refine Finset.sum_congr rfl fun ⟨b, t, k⟩ _ ↦ ?_
    dsimp [witnessLabel]; fin_cases b <;> fin_cases t <;> split_ifs <;> simp_all
  · rw [mul_zero]; symm
    refine Finset.sum_eq_zero fun ⟨b, t, k⟩ _ ↦ ?_
    dsimp [witnessLabel]; fin_cases b <;> fin_cases t <;> split_ifs <;> simp_all
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, witnessWeight]
    simp only [Fin.isValue, and_true, one_ne_zero, and_false, ↓reduceIte, Finset.sum_const_zero,
      add_zero]
    have h00 : (∑ x : Fin n,
        if witnessLabel hn i (0, 0, x) = 2 then witnessTypeWeight n 0 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by dsimp [witnessLabel]; split_ifs <;> simp_all
    have h10 : (∑ x : Fin n,
        if witnessLabel hn i (1, 0, x) = 2 then witnessTypeWeight n 0 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by dsimp [witnessLabel]; split_ifs <;> simp_all
    have h01 : (∑ x : Fin n,
        if witnessLabel hn i (0, 1, x) = 2 then witnessTypeWeight n 1 else 0) =
          witnessTypeWeight n 1 :=
      sum_ite_singleton_nextIdx hn i _ _ fun x ↦ by
        dsimp [witnessLabel]; split_ifs <;> simp_all [hnext_ne.symm]
    have h11 : (∑ x : Fin n,
        if witnessLabel hn i (1, 1, x) = 2 then witnessTypeWeight n 1 else 0) =
          witnessTypeWeight n 1 :=
      sum_ite_singleton_nextIdx hn i _ _ fun x ↦ by
        dsimp [witnessLabel]; split_ifs <;> simp_all [hnext_ne.symm]
    rw [h00, h01, h10, h11]; ring
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, witnessWeight]
    simp only [Fin.isValue, and_true, one_ne_zero, and_false, ↓reduceIte, Finset.sum_const_zero,
      add_zero]
    have h00 : (∑ x : Fin n,
        if witnessLabel hn i (0, 0, x) = 3 then witnessTypeWeight n 0 else 0) =
          ((n : ℝ) - 2) * witnessTypeWeight n 0 :=
      sum_ite_not_pair hn i _ _ fun x ↦ by dsimp [witnessLabel]; split_ifs <;> simp_all
    have h01 : (∑ x : Fin n,
        if witnessLabel hn i (0, 1, x) = 3 then witnessTypeWeight n 1 else 0) =
          ((n : ℝ) - 2) * witnessTypeWeight n 1 :=
      sum_ite_not_pair hn i _ _ fun x ↦ by dsimp [witnessLabel]; split_ifs <;> simp_all
    have h10 : (∑ x : Fin n,
        if witnessLabel hn i (1, 0, x) = 3 then witnessTypeWeight n 0 else 0) =
          witnessTypeWeight n 0 :=
      sum_ite_singleton_nextIdx hn i _ _ fun x ↦ by
        dsimp [witnessLabel]; split_ifs <;> simp_all [hnext_ne.symm]
    have h11 : (∑ x : Fin n,
        if witnessLabel hn i (1, 1, x) = 3 then witnessTypeWeight n 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by dsimp [witnessLabel]; split_ifs <;> simp_all
    rw [h00, h01, h10, h11]
    dsimp [witnessTypeWeight]
    field_simp [hn_ne]; linarith [hq_rel]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, witnessWeight]
    simp only [Fin.isValue, and_true, one_ne_zero, and_false, ↓reduceIte, Finset.sum_const_zero,
      add_zero]
    have h00 : (∑ x : Fin n,
        if witnessLabel hn i (0, 0, x) = 4 then witnessTypeWeight n 0 else 0) =
          witnessTypeWeight n 0 :=
      sum_ite_singleton_nextIdx hn i _ _ fun x ↦ by
        dsimp [witnessLabel]; split_ifs <;> simp_all [hnext_ne.symm]
    have h01 : (∑ x : Fin n,
        if witnessLabel hn i (0, 1, x) = 4 then witnessTypeWeight n 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by dsimp [witnessLabel]; split_ifs <;> simp_all
    have h10 : (∑ x : Fin n,
        if witnessLabel hn i (1, 0, x) = 4 then witnessTypeWeight n 0 else 0) =
          ((n : ℝ) - 2) * witnessTypeWeight n 0 :=
      sum_ite_not_pair hn i _ _ fun x ↦ by dsimp [witnessLabel]; split_ifs <;> simp_all
    have h11 : (∑ x : Fin n,
        if witnessLabel hn i (1, 1, x) = 4 then witnessTypeWeight n 1 else 0) =
          ((n : ℝ) - 2) * witnessTypeWeight n 1 :=
      sum_ite_not_pair hn i _ _ fun x ↦ by dsimp [witnessLabel]; split_ifs <;> simp_all
    rw [h00, h01, h10, h11]
    dsimp [witnessTypeWeight]
    field_simp [hn_ne]; linarith [hq_rel]

private lemma maxDiff_eq_of_mem_Icc {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω)
    {a b : ℝ} (h_mem : ∀ j, X j ω ∈ Set.Icc a b)
    {iMin iMax : Fin n} (hMin : X iMin ω = a) (hMax : X iMax ω = b) (hne : iMin ≠ iMax) :
    maxDiff X ω = b - a := by
  have hab : a ≤ b := hMin ▸ (h_mem iMin).2
  apply le_antisymm
  · rw [maxDiff_le_iff X ω (sub_nonneg.mpr hab)]
    intro i j _
    rw [abs_sub_le_iff]
    constructor <;> linarith [(h_mem i).1, (h_mem i).2, (h_mem j).1, (h_mem j).2]
  · rcases lt_trichotomy iMin iMax with hlt | heq | hgt
    · have hle := abs_sub_le_maxDiff X ω hlt
      rwa [hMin, hMax, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hle
    · exact absurd heq hne
    · have hle := abs_sub_le_maxDiff X ω hgt
      rwa [hMin, hMax, abs_of_nonneg (sub_nonneg.mpr hab)] at hle

private lemma witnessVal_label_self {n : ℕ} (hn : 2 ≤ n) (b t : Fin 2) (k : Fin n) :
    witnessVal n (witnessLabel hn k (b, t, k)) = if b = 0 then 1 else 0 := by
  fin_cases b <;> simp [witnessLabel, witnessVal]

private lemma witnessVal_label_prev {n : ℕ} (hn : 2 ≤ n) (b t : Fin 2) (k : Fin n) :
    witnessVal n (witnessLabel hn (prevIdx hn k) (b, t, k)) =
      if t = 1 then 1 / 2 else if b = 1 then dualParam n else 1 - dualParam n := by
  have hne : k ≠ prevIdx hn k := (prevIdx_ne_self hn k).symm
  have hnx : nextIdx hn (prevIdx hn k) = k := nextIdx_prevIdx hn k
  fin_cases b <;> fin_cases t <;> simp [witnessLabel, hne, hnx, witnessVal]

private lemma witnessX_values {n : ℕ} (hn : 2 ≤ n) (b t : Fin 2) (j k : Fin n) :
    witnessVal n (witnessLabel hn j (b, t, k)) = (if b = 0 then 1 else 0) ∨
      witnessVal n (witnessLabel hn j (b, t, k)) =
        (if t = 1 then 1 / 2 else if b = 1 then dualParam n else 1 - dualParam n) ∨
      witnessVal n (witnessLabel hn j (b, t, k)) =
        (if b = 0 then dualParam n else 1 - dualParam n) := by
  dsimp [witnessLabel]
  split_ifs <;> (fin_cases b <;> fin_cases t <;> simp [witnessVal])

private lemma witness_maxDiff_eq {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 × Fin 2 × Fin n) :
    maxDiff (fun i (y : Fin 2 × Fin 2 × Fin n) ↦ witnessVal n (witnessLabel hn i y)) x =
      if x.2.1 = 0 then dualParam n else 1 / 2 := by
  rcases x with ⟨b, t, k⟩
  obtain ⟨hs_half, hs_one⟩ := dualParam_mem_Ioo n
  have hprev_ne : prevIdx hn k ≠ k := prevIdx_ne_self hn k
  let X : Fin n → (Fin 2 × Fin 2 × Fin n) → ℝ := fun i y ↦ witnessVal n (witnessLabel hn i y)
  fin_cases b <;> fin_cases t
  · change maxDiff X (0, 0, k) = dualParam n
    rw [show dualParam n = 1 - (1 - dualParam n) by ring]
    refine maxDiff_eq_of_mem_Icc X (0, 0, k)
      (fun j ↦ ?_) (witnessVal_label_prev hn 0 0 k) (witnessVal_label_self hn 0 0 k) hprev_ne
    rcases witnessX_values hn 0 0 j k with h | h | h <;> simp at h <;>
      exact ⟨by change _ ≤ witnessVal _ _; linarith, by change witnessVal _ _ ≤ _; linarith⟩
  · change maxDiff X (0, 1, k) = 1 / 2
    rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num]
    refine maxDiff_eq_of_mem_Icc X (0, 1, k)
      (fun j ↦ ?_) (witnessVal_label_prev hn 0 1 k) (witnessVal_label_self hn 0 1 k) hprev_ne
    rcases witnessX_values hn 0 1 j k with h | h | h <;> simp at h <;>
      exact ⟨by change _ ≤ witnessVal _ _; linarith, by change witnessVal _ _ ≤ _; linarith⟩
  · change maxDiff X (1, 0, k) = dualParam n
    rw [show dualParam n = dualParam n - 0 by ring]
    refine maxDiff_eq_of_mem_Icc X (1, 0, k)
      (fun j ↦ ?_) (witnessVal_label_self hn 1 0 k) (witnessVal_label_prev hn 1 0 k) hprev_ne.symm
    rcases witnessX_values hn 1 0 j k with h | h | h <;> simp at h <;>
      exact ⟨by change _ ≤ witnessVal _ _; linarith, by change witnessVal _ _ ≤ _; linarith⟩
  · change maxDiff X (1, 1, k) = 1 / 2
    rw [show (1 / 2 : ℝ) = 1 / 2 - 0 by ring]
    refine maxDiff_eq_of_mem_Icc X (1, 1, k)
      (fun j ↦ ?_) (witnessVal_label_self hn 1 1 k) (witnessVal_label_prev hn 1 1 k) hprev_ne.symm
    rcases witnessX_values hn 1 1 j k with h | h | h <;> simp at h <;>
      exact ⟨by change _ ≤ witnessVal _ _; linarith, by change witnessVal _ _ ≤ _; linarith⟩

private lemma isCoherent_of_discrete_fibers {Ω : Type} [MeasurableSpace Ω]
    (h_disc : ∀ S : Set Ω, MeasurableSet S) (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (label : Fin n → Ω → Fin 5) (val : Fin 5 → ℝ) (A : Set Ω)
    (h_bal : ∀ i l, P.real {ω | label i ω = l} * val l = P.real ({ω | label i ω = l} ∩ A)) :
    IsCoherent P (fun i ω ↦ val (label i ω)) := by
  classical
  let X : Fin n → Ω → ℝ := fun i ω ↦ val (label i ω)
  let G : Fin n → MeasurableSpace Ω := fun i ↦ MeasurableSpace.comap (label i) ⊤
  have hXm : ∀ i, Measurable (X i) := fun _ _ _ ↦ h_disc _
  have hGm : ∀ i, G i ≤ ‹MeasurableSpace Ω› := fun _ U _ ↦ h_disc U
  have hAm : MeasurableSet A := h_disc A
  have hX_measG : ∀ i, Measurable[G i] (X i) := fun _ U _ ↦
    MeasurableSpace.measurableSet_comap.mpr ⟨val ⁻¹' U, trivial, rfl⟩
  have hX_int : ∀ i, Integrable (X i) P := fun i ↦
    integrable_comp_of_finiteRange P (hXm i) (W := Finset.univ.image val)
      (fun _ ↦ Finset.mem_image_of_mem val (Finset.mem_univ _)) id
  refine (isCoherent_def P X).mpr ⟨G, A, (isCoherentWitness_def P X G A).mpr
    ⟨hXm, hGm, hAm, fun i ↦ ?_⟩⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (hGm i)
    ((integrable_const (1 : ℝ)).indicator hAm)
    (fun _ _ _ ↦ (hX_int i).integrableOn) (fun U hU _ ↦ ?_)
    (hX_measG i).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨t, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
  let F : Finset (Fin 5) := Finset.univ.filter (· ∈ t)
  let B : Fin 5 → Set Ω := fun l ↦ {ω | label i ω = l}
  have hpre : label i ⁻¹' t = ⋃ l ∈ F, B l := by ext ω; simp [F, B]
  have hdisj : Set.PairwiseDisjoint (↑F : Set (Fin 5)) B := fun l₁ _ l₂ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hpre, integral_biUnion_finset F (fun l _ ↦ h_disc (B l)) hdisj
      (fun _ _ ↦ (hX_int i).integrableOn),
    integral_biUnion_finset F (fun l _ ↦ h_disc (B l)) hdisj
      (fun _ _ ↦ ((integrable_const (1 : ℝ)).indicator hAm).integrableOn)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hX_eq : ∫ ω in B l, X i ω ∂P = P.real (B l) * val l := by
    have hcongr : ∫ ω in B l, X i ω ∂P = ∫ _ in B l, val l ∂P :=
      setIntegral_congr_fun (h_disc (B l)) fun ω hω ↦ by
        dsimp [X]; rw [show label i ω = l from hω]
    rw [hcongr, setIntegral_const, smul_eq_mul]
  have hA_eq : ∫ ω in B l, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (B l ∩ A) := by
    rw [setIntegral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  rw [hX_eq, hA_eq]
  exact h_bal i l

private lemma expectedMaxDiffBound_le_expectedMaxDiffSup {n : ℕ} (hn : 2 ≤ n) :
    expectedMaxDiffBound n ≤ expectedMaxDiffSup n := by
  classical
  let s : Finset (Fin 2 × Fin 2 × Fin n) := Finset.univ
  let p : Fin 2 × Fin 2 × Fin n → ℝ := witnessWeight n
  have hp_nn : ∀ x ∈ s, 0 ≤ p x := fun x _ ↦ witnessWeight_nonneg hn x
  have hp_sum : ∑ x ∈ s, p x = 1 := sum_witnessWeight hn
  let P : @Measure (↥s) ⊤ := ProbabilityTheory.finsetWeightMeasure s p hp_nn hp_sum
  have hprob : @IsProbabilityMeasure (↥s) ⊤ P :=
    ProbabilityTheory.instIsProbabilityMeasureFinsetWeightMeasure s p hp_nn hp_sum
  let A : Set (↥s) := {ω | ω.1.1 = 0}
  let X : Fin n → ↥s → ℝ := fun i ω ↦ witnessVal n (witnessLabel hn i ω.1)
  have hCoh : @IsCoherent (↥s) ⊤ P n X := by
    refine @isCoherent_of_discrete_fibers (↥s) ⊤ (fun _ ↦ trivial) P hprob n
      (fun i ω ↦ witnessLabel hn i ω.1) (witnessVal n) A fun i l ↦ ?_
    have hB_real : @Measure.real (↥s) ⊤ P {ω : ↥s | witnessLabel hn i ω.1 = l} =
        ∑ x ∈ s, if witnessLabel hn i x = l then p x else 0 := by
      rw [ProbabilityTheory.finsetWeightMeasure_real_setOf s p hp_nn hp_sum
        (fun x ↦ witnessLabel hn i x = l)]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : witnessLabel hn i x = l <;> simp [hx]
    have hBA_real : @Measure.real (↥s) ⊤ P ({ω : ↥s | witnessLabel hn i ω.1 = l} ∩ A) =
        ∑ x ∈ s, if witnessLabel hn i x = l ∧ x.1 = 0 then p x else 0 := by
      have hset : ({ω : ↥s | witnessLabel hn i ω.1 = l} ∩ A) =
          {ω : ↥s | witnessLabel hn i ω.1 = l ∧ ω.1.1 = 0} := rfl
      rw [hset, ProbabilityTheory.finsetWeightMeasure_real_setOf s p hp_nn hp_sum
        (fun x ↦ witnessLabel hn i x = l ∧ x.1 = 0)]
      exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases hx : witnessLabel hn i x = l ∧ x.1 = 0 <;> simp [hx]
    rw [hB_real, hBA_real]
    exact witness_fiber_balance hn i l
  have hint : ∫ ω, maxDiff X ω ∂P = expectedMaxDiffBound n := by
    have hmd_comp : ∀ ω : ↥s,
        maxDiff X ω =
          (fun y : Fin 2 × Fin 2 × Fin n ↦ if y.2.1 = 0 then dualParam n else 1 / 2) ω.1 :=
      fun ω ↦ (maxDiff_comp
        (fun i (y : Fin 2 × Fin 2 × Fin n) ↦ witnessVal n (witnessLabel hn i y))
        Subtype.val ω).trans (witness_maxDiff_eq hn ω.1)
    simp_rw [hmd_comp]
    rw [ProbabilityTheory.integral_finsetWeightMeasure s p hp_nn hp_sum
      (fun y ↦ if y.2.1 = 0 then dualParam n else 1 / 2)]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp [s, p]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [witnessWeight, witnessTypeWeight, Fin.isValue, ↓reduceIte, one_ne_zero,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← witness_convex_comb_eq_bound hn]
    field_simp [hn_ne]
    ring
  rw [expectedMaxDiffSup_def, ← hint]
  exact le_csSup (expectedMaxDiffSup_bddAbove n) ⟨↥s, ⊤, P, hprob, X, hCoh, rfl⟩

/-! ### Exact Supremum Evaluation -/

/-- Exact evaluation of the supremum of `\mathbb{E}[\max_{1 \le i < j \le n} |X_i - X_j|]`
over all coherent `n`-tuples of random variables (`n \ge 2`). -/
theorem thm_obj {n : ℕ} (hn : 2 ≤ n) :
    expectedMaxDiffSup n = expectedMaxDiffBound n := by
  refine le_antisymm ?_ (expectedMaxDiffBound_le_expectedMaxDiffSup hn)
  rw [expectedMaxDiffSup_def]
  refine csSup_le (expectedMaxDiffSup_nonempty n) ?_
  rintro r ⟨Ω, mΩ, P, hprob, X, hX, rfl⟩
  exact integral_maxDiff_le_expectedMaxDiffBound P hn hX

/-- Two-agent specialization: the supremum of `\mathbb{E}|X_0 - X_1|` over coherent pairs is
`1 / 2`. -/
theorem expectedMaxDiffSup_two : expectedMaxDiffSup 2 = 1 / 2 := by
  rw [thm_obj le_rfl, expectedMaxDiffBound_two]

end Papers.arxiv_2211_02446
