module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2208_00035.Construction
public import Papers.arxiv_2208_00035.StoppingSet

/-!
# Box-Dimension Pressure Equation, Level Filtration, and Stopping-Set Weights

This module formalizes the box-dimension pressure functional, its unique root $s \in [1, 2)$, the
$L^2$ contraction factor $\alpha < 1$, the level filtration $\mathscr{F}_n$, and the stopping-set
and level-sum weight processes $X_n, Y_n$ (`arXiv:2208.00035`).

## Main declarations

* `Papers.«arxiv-2208.00035».dimPressure`, `Papers.«arxiv-2208.00035».boxDimExp`,
  `Papers.«arxiv-2208.00035».l2DecayFactor`: pressure functional, unique box-dimension exponent
  $s \in [1, 2)$, and $L^2$ decay factor $\alpha < 1$.
* `Papers.«arxiv-2208.00035».wordWeight`, `Papers.«arxiv-2208.00035».relWordWeight`,
  `Papers.«arxiv-2208.00035».subStopRelWeight`, `Papers.«arxiv-2208.00035».scaleSum`,
  `Papers.«arxiv-2208.00035».levelSum`, `Papers.«arxiv-2208.00035».levelFiltration`,
  `Papers.«arxiv-2208.00035».condScaleSum`: weights, processes $X_n, Y_n$, and level filtration
  $\mathscr{F}_n$.

## Source correspondence

* `random-self-affine-functions.tex` (`arXiv:2208.00035`):
  - `\label{eq:box-dimension-equation}` (lines 351--357, 847--851): `dimPressure`,
    `existsUnique_dimPressure_eq_one`, `boxDimExp`, `l2DecayFactor`, `l2DecayFactor_lt_one`.
  - `\label{sec:box-dimension}` (lines 741--745, 789--797): `wordWeight`, `relWordWeight`,
    `subStopRelWeight`, `scaleSum`, `levelSum`, `levelFiltration`, `condScaleSum`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory ProbabilityTheory Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

/-! ### Box-dimension pressure functional, unique exponent, and L² decay factor -/

section BoxDimEquation

variable {m : ℕ} {Θ : Type*} [MeasurableSpace Θ]

/-- Dimension pressure functional
$\Phi(s) = \mathbb{E}\bigl[\sum_{i=0}^{m-1} a_i l_i^{s-1}\bigr]$. -/
noncomputable def dimPressure (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (s : ℝ) : ℝ :=
  ∫ θ, (∑ i : Fin m, baseRatio Y i θ * P.len i ^ (s - 1)) ∂μ

theorem dimPressure_def (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (s : ℝ) :
    dimPressure P μ Y s = ∫ θ, (∑ i : Fin m, baseRatio Y i θ * P.len i ^ (s - 1)) ∂μ := rfl

lemma integrable_baseRatio {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y] (i : Fin m) :
    Integrable (baseRatio Y i) μ := by
  simpa using integrable_baseRatio_rpow (μ := μ) (Y := Y) i zero_le_one

lemma integrable_baseRatio_sq {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y] (i : Fin m) :
    Integrable (fun θ ↦ baseRatio Y i θ ^ 2) μ := by
  simpa [Real.rpow_two] using
    integrable_baseRatio_rpow (μ := μ) (Y := Y) i (by positivity : (0 : ℝ) ≤ 2)

/-- Linearity expansion $\Phi(s) = \sum_{i=0}^{m-1} \mathbb{E}[a_i] \, l_i^{s-1}$. -/
theorem dimPressure_eq_sum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (s : ℝ) :
    dimPressure P μ Y s = ∑ i : Fin m, (∫ θ, baseRatio Y i θ ∂μ) * P.len i ^ (s - 1) := by
  rw [dimPressure_def,
    integral_finsetSum Finset.univ fun i _ ↦ (integrable_baseRatio i).mul_const _]
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _

/-- The dimension pressure $\Phi(s)$ is strictly decreasing in $s$. -/
theorem strictAnti_dimPressure (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    StrictAnti (dimPressure P μ Y) := by
  intro s t hst
  rw [dimPressure_eq_sum, dimPressure_eq_sum]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_)
    ⟨⟨0, P.pos⟩, Finset.mem_univ _, ?_⟩
  · have hnonneg : 0 ≤ ∫ θ, baseRatio Y i θ ∂μ :=
      integral_nonneg fun θ ↦ baseRatio_nonneg Y i θ
    have hpow : P.len i ^ (t - 1) ≤ P.len i ^ (s - 1) :=
      (Real.strictAnti_rpow_of_base_lt_one (P.len_pos i) (P.len_lt_one i)).antitone (by linarith)
    exact mul_le_mul_of_nonneg_left hpow hnonneg
  · have hpos : 0 < ∫ θ, baseRatio Y ⟨0, P.pos⟩ θ ∂μ := integral_baseRatio_zero_pos P
    have hpow : P.len ⟨0, P.pos⟩ ^ (t - 1) < P.len ⟨0, P.pos⟩ ^ (s - 1) :=
      Real.strictAnti_rpow_of_base_lt_one (P.len_pos _) (P.len_lt_one _) (by linarith)
    exact mul_lt_mul_of_pos_left hpow hpos

/-- The dimension pressure $\Phi(s)$ is continuous in $s$. -/
theorem continuous_dimPressure (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    Continuous (dimPressure P μ Y) := by
  have heq : dimPressure P μ Y =
      fun s ↦ ∑ i : Fin m, (∫ θ, baseRatio Y i θ ∂μ) * P.len i ^ (s - 1) :=
    funext fun s ↦ dimPressure_eq_sum P s
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (Continuous.rpow continuous_const (continuous_id.sub continuous_const)
      fun _ ↦ Or.inl (P.len_pos i).ne')

/-- At $s = 1$, $\Phi(1) \ge 1$. -/
theorem one_le_dimPressure_one (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    1 ≤ dimPressure P μ Y 1 := by
  rw [dimPressure_def]
  have h1 : ∀ θ, (1 : ℝ) ≤ ∑ i : Fin m, baseRatio Y i θ * P.len i ^ ((1 : ℝ) - 1) := by
    intro θ
    have hsum : ∑ i : Fin m, baseSignedRatio Y i θ = 1 := sum_stepSignedRatio Y [] θ P.pos
    calc (1 : ℝ) = |∑ i : Fin m, baseSignedRatio Y i θ| := by rw [hsum, abs_one]
      _ ≤ ∑ i : Fin m, |baseSignedRatio Y i θ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, baseRatio Y i θ * P.len i ^ ((1 : ℝ) - 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [baseRatio_def, stepRatio_def, baseSignedRatio_def]
  calc (1 : ℝ) = ∫ _ : Θ, (1 : ℝ) ∂μ := by simp
    _ ≤ ∫ θ, (∑ i : Fin m, baseRatio Y i θ * P.len i ^ ((1 : ℝ) - 1)) ∂μ :=
      integral_mono (integrable_const 1)
        (integrable_finsetSum Finset.univ fun i _ ↦ (integrable_baseRatio i).mul_const _) h1

/-- At $s = 2$, $\Phi(2) < 1$. -/
theorem dimPressure_two_lt_one (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    dimPressure P μ Y 2 < 1 := by
  rw [dimPressure_eq_sum]
  calc ∑ i : Fin m, (∫ θ, baseRatio Y i θ ∂μ) * P.len i ^ ((2 : ℝ) - 1)
      = ∑ i : Fin m, (∫ θ, baseRatio Y i θ ∂μ) * P.len i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        norm_num
    _ < ∑ i : Fin m, (1 : ℝ) * P.len i := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr P.nonempty_fin)
          fun i _ ↦ mul_lt_mul_of_pos_right (integral_baseRatio_lt_one P i) (P.len_pos i)
    _ = 1 := by simp

/-- Existence and uniqueness of the box-dimension exponent solving $\Phi(s) = 1$. -/
theorem existsUnique_dimPressure_eq_one (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∃! s : ℝ, dimPressure P μ Y s = 1 := by
  have hivt : (1 : ℝ) ∈ Icc (dimPressure P μ Y 2) (dimPressure P μ Y 1) :=
    ⟨(dimPressure_two_lt_one P).le, one_le_dimPressure_one P⟩
  obtain ⟨s, _, hs⟩ :=
    intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) (continuous_dimPressure P).continuousOn hivt
  exact ⟨s, hs, fun t ht ↦ (strictAnti_dimPressure P).injective (ht.trans hs.symm)⟩

/-- Unique box-dimension exponent $s \in [1, 2)$ solving
$\mathbb{E}\bigl[\sum_{i=0}^{m-1} a_i l_i^{s-1}\bigr] = 1$, defaulting to $1$ if no root exists. -/
noncomputable def boxDimExp (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) : ℝ :=
  by classical exact if h : ∃ s : ℝ, dimPressure P μ Y s = 1 then Classical.choose h else 1

theorem boxDimExp_def (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) :
    boxDimExp P μ Y =
      by classical exact if h : ∃ s : ℝ, dimPressure P μ Y s = 1 then Classical.choose h else 1 :=
  rfl

/-- Defining equation $\Phi(s) = 1$ satisfied by `boxDimExp`. -/
theorem boxDimExp_spec (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    dimPressure P μ Y (boxDimExp P μ Y) = 1 := by
  classical
  have h : ∃ s : ℝ, dimPressure P μ Y s = 1 := (existsUnique_dimPressure_eq_one P).exists
  rw [boxDimExp_def, dite_eq_left h]
  exact Classical.choose_spec h

/-- Any root of $\Phi(s) = 1$ coincides with `boxDimExp`. -/
theorem eq_boxDimExp_of_dimPressure_eq_one (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] {s : ℝ} (hs : dimPressure P μ Y s = 1) :
    s = boxDimExp P μ Y :=
  (existsUnique_dimPressure_eq_one P).unique hs (boxDimExp_spec P)

@[simp, grind =]
theorem dimPressure_eq_one_iff (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] {s : ℝ} :
    dimPressure P μ Y s = 1 ↔ s = boxDimExp P μ Y :=
  ⟨eq_boxDimExp_of_dimPressure_eq_one P, fun h ↦ h ▸ boxDimExp_spec P⟩

/-- Lower bound $1 \le s$ for `boxDimExp`. -/
theorem one_le_boxDimExp (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    1 ≤ boxDimExp P μ Y := by
  by_contra! hlt
  have hgt : dimPressure P μ Y 1 < dimPressure P μ Y (boxDimExp P μ Y) :=
    strictAnti_dimPressure (μ := μ) (Y := Y) P hlt
  linarith [one_le_dimPressure_one (μ := μ) (Y := Y) P, boxDimExp_spec (μ := μ) (Y := Y) P]

/-- Strict upper bound $s < 2$ for `boxDimExp`. -/
theorem boxDimExp_lt_two (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    boxDimExp P μ Y < 2 := by
  by_contra! hle
  have hle' : dimPressure P μ Y (boxDimExp P μ Y) ≤ dimPressure P μ Y 2 :=
    (strictAnti_dimPressure (μ := μ) (Y := Y) P).antitone hle
  linarith [dimPressure_two_lt_one (μ := μ) (Y := Y) P, boxDimExp_spec (μ := μ) (Y := Y) P]

/-- Single-step branch weight mean $p_k = \mathbb{E}[a_k l_k^{s - 1}]$. -/
noncomputable def branchProb (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (k : Fin m) : ℝ :=
  (∫ θ, baseRatio Y k θ ∂μ) * P.len k ^ (boxDimExp P μ Y - 1)

theorem branchProb_def (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (k : Fin m) :
    branchProb P μ Y k = (∫ θ, baseRatio Y k θ ∂μ) * P.len k ^ (boxDimExp P μ Y - 1) := rfl

theorem branchProb_nonneg (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (k : Fin m) :
    0 ≤ branchProb P μ Y k :=
  mul_nonneg (integral_nonneg fun θ ↦ baseRatio_nonneg Y k θ)
    (Real.rpow_nonneg (P.len_nonneg k) _)

theorem sum_branchProb (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∑ k : Fin m, branchProb P μ Y k = 1 := by
  simp [branchProb, ← dimPressure_eq_sum]

/-- Second-moment contraction factor
$\alpha = \mathbb{E}\bigl[\sum_{i=0}^{m-1} a_i^2 l_i^{2(s - 1)}\bigr]$. -/
noncomputable def l2DecayFactor (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) : ℝ :=
  ∫ θ, (∑ i : Fin m, baseRatio Y i θ ^ 2 * P.len i ^ (2 * (boxDimExp P μ Y - 1))) ∂μ

theorem l2DecayFactor_def (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) :
    l2DecayFactor P μ Y =
      ∫ θ, (∑ i : Fin m, baseRatio Y i θ ^ 2 * P.len i ^ (2 * (boxDimExp P μ Y - 1))) ∂μ := rfl

/-- Linearity expansion $\alpha = \sum_{i=0}^{m-1} \mathbb{E}[a_i^2] \, l_i^{2(s - 1)}$. -/
theorem l2DecayFactor_eq_sum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    l2DecayFactor P μ Y =
      ∑ i : Fin m, (∫ θ, baseRatio Y i θ ^ 2 ∂μ) * P.len i ^ (2 * (boxDimExp P μ Y - 1)) := by
  rw [l2DecayFactor_def,
    integral_finsetSum Finset.univ fun i _ ↦ (integrable_baseRatio_sq i).mul_const _]
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _

/-- Nonnegativity $0 \le \alpha$. -/
theorem l2DecayFactor_nonneg (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} :
    0 ≤ l2DecayFactor P μ Y :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (P.len_nonneg i) _)

private lemma integral_strict_lt_of_ae_le_ae_lt {μ : Measure Θ} [IsProbabilityMeasure μ]
    {f g : Θ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ᵐ θ ∂μ, f θ ≤ g θ) (hlt : ∀ᵐ θ ∂μ, f θ < g θ) :
    ∫ θ, f θ ∂μ < ∫ θ, g θ ∂μ := by
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) fun heq ↦ ?_
  have hae_eq : f =ᵐ[μ] g := (integral_eq_iff_of_ae_le hf hg hle).mp heq
  have hae_false : ∀ᵐ θ ∂μ, False := by
    filter_upwards [hae_eq, hlt] with θ h1 h2; exact h2.ne h1
  have h1 : μ univ = 0 :=
    measure_mono_null (fun _ _ ↦ by simp) (ae_iff.mp hae_false)
  rw [measure_univ] at h1
  exact one_ne_zero h1

/-- Strict contraction $\alpha < 1$. -/
theorem l2DecayFactor_lt_one (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    l2DecayFactor P μ Y < 1 := by
  have hs1 : 0 ≤ boxDimExp P μ Y - 1 := sub_nonneg.mpr (one_le_boxDimExp P)
  have hterm_le_one : ∀ i : Fin m, ∀ θ,
      baseRatio Y i θ * P.len i ^ (boxDimExp P μ Y - 1) ≤ 1 := by
    intro i θ
    have ha : baseRatio Y i θ ≤ 1 :=
      baseRatio_le_one Y i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) [] θ)
    have hl : P.len i ^ (boxDimExp P μ Y - 1) ≤ 1 :=
      Real.rpow_le_one (P.len_nonneg i) (P.len_le_one i) hs1
    exact (mul_le_mul ha hl (Real.rpow_nonneg (P.len_nonneg i) _) zero_le_one).trans_eq (one_mul 1)
  have hsq_eq : ∀ i : Fin m, ∀ θ,
      baseRatio Y i θ ^ 2 * P.len i ^ (2 * (boxDimExp P μ Y - 1)) =
        (baseRatio Y i θ * P.len i ^ (boxDimExp P μ Y - 1)) ^ 2 := by
    intro i θ
    have hrpow : P.len i ^ (2 * (boxDimExp P μ Y - 1)) =
        (P.len i ^ (boxDimExp P μ Y - 1)) ^ 2 := by
      rw [mul_comm 2 _, Real.rpow_mul (P.len_nonneg i), Real.rpow_two]
    rw [hrpow]; ring
  have h_le : ∀ θ, ∑ i : Fin m, baseRatio Y i θ ^ 2 * P.len i ^ (2 * (boxDimExp P μ Y - 1)) ≤
      ∑ i : Fin m, baseRatio Y i θ * P.len i ^ (boxDimExp P μ Y - 1) := by
    intro θ
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hsq_eq i θ]
    have hnonneg : 0 ≤ baseRatio Y i θ * P.len i ^ (boxDimExp P μ Y - 1) :=
      mul_nonneg (baseRatio_nonneg Y i θ) (Real.rpow_nonneg (P.len_nonneg i) _)
    nlinarith [hterm_le_one i θ]
  have h_lt : ∀ᵐ θ ∂μ,
      ∑ i : Fin m, baseRatio Y i θ ^ 2 * P.len i ^ (2 * (boxDimExp P μ Y - 1)) <
        ∑ i : Fin m, baseRatio Y i θ * P.len i ^ (boxDimExp P μ Y - 1) := by
    filter_upwards [ae_baseRatio_zero_pos (μ := μ) (Y := Y) P,
      ae_baseRatio_lt_one (μ := μ) (Y := Y) P ⟨0, P.pos⟩] with θ h0 hlt1
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, P.pos⟩, Finset.mem_univ _, ?_⟩
    · rw [hsq_eq i θ]
      have hnonneg : 0 ≤ baseRatio Y i θ * P.len i ^ (boxDimExp P μ Y - 1) :=
        mul_nonneg (baseRatio_nonneg Y i θ) (Real.rpow_nonneg (P.len_nonneg i) _)
      nlinarith [hterm_le_one i θ]
    · rw [hsq_eq ⟨0, P.pos⟩ θ]
      have hlen_pos : 0 < P.len ⟨0, P.pos⟩ ^ (boxDimExp P μ Y - 1) :=
        Real.rpow_pos_of_pos (P.len_pos _) _
      have hlen_le : P.len ⟨0, P.pos⟩ ^ (boxDimExp P μ Y - 1) ≤ 1 :=
        Real.rpow_le_one (P.len_nonneg _) (P.len_le_one _) hs1
      have hprod_pos : 0 < baseRatio Y ⟨0, P.pos⟩ θ * P.len ⟨0, P.pos⟩ ^ (boxDimExp P μ Y - 1) :=
        mul_pos h0 hlen_pos
      have hprod_lt :
          baseRatio Y ⟨0, P.pos⟩ θ * P.len ⟨0, P.pos⟩ ^ (boxDimExp P μ Y - 1) < 1 :=
        (mul_le_of_le_one_right (baseRatio_nonneg Y _ θ) hlen_le).trans_lt hlt1
      nlinarith
  have hint_lhs : Integrable (fun θ ↦
      ∑ i : Fin m, baseRatio Y i θ ^ 2 * P.len i ^ (2 * (boxDimExp P μ Y - 1))) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (integrable_baseRatio_sq i).mul_const _
  have hint_rhs : Integrable (fun θ ↦
      ∑ i : Fin m, baseRatio Y i θ * P.len i ^ (boxDimExp P μ Y - 1)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (integrable_baseRatio i).mul_const _
  calc l2DecayFactor P μ Y
      < dimPressure P μ Y (boxDimExp P μ Y) :=
        integral_strict_lt_of_ae_le_ae_lt hint_lhs hint_rhs (ae_of_all μ h_le) h_lt
    _ = 1 := boxDimExp_spec P

end BoxDimEquation

/-! ### Filtration, word weights, stopping-set sum X_n, and conditional expectation Y_n -/

section FiltrationAndWeights

variable {m : ℕ} {Θ : Type*}

/-- Word weight $t_w = h_w l_w^{s - 1}$ with $s = \mathrm{boxDimExp}\, P\, \mu\, Y$. -/
noncomputable def wordWeight [MeasurableSpace Θ] (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ) : ℝ :=
  wordHeight Y w θ * P.wordLen w ^ (boxDimExp P μ Y - 1)

/-- Relative word weight $\tilde{t}_{u, v} = \prod_{k=0}^{|v|-1} a_{u \mathbin{+\!+} v|_k,\, v_k}
\, l_v^{s - 1}$, equal to $t_{u \mathbin{+\!+} v} / t_u$ without division. -/
noncomputable def relWordWeight [MeasurableSpace Θ] (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (u v : List (Fin m)) (θ : Θ) : ℝ :=
  (∏ k : Fin v.length, stepRatio Y (u ++ v.take k.1) v[k.1] θ) *
    P.wordLen v ^ (boxDimExp P μ Y - 1)

/-- Sub-stopping relative weight $\tilde{t}_\gamma =
\tilde{t}_{\gamma|_n,\, \gamma.\mathrm{drop}\, n}$ for $\gamma \in Q_n(w)$. -/
noncomputable def subStopRelWeight [MeasurableSpace Θ] (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) (γ : List (Fin m)) (θ : Θ) : ℝ :=
  relWordWeight P μ Y (γ.take n) (γ.drop n) θ

/-- Stopping-set sum $X_n = \sum_{w \in Q_n} t_w$. -/
noncomputable def scaleSum [MeasurableSpace Θ] (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) (θ : Θ) : ℝ :=
  ∑ w ∈ P.scaleStoppingSet n, wordWeight P μ Y w θ

/-- Level-$n$ sum $\sum_{w \in \mathcal{I}_n} t_w$. -/
noncomputable def levelSum [MeasurableSpace Θ] (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) (θ : Θ) : ℝ :=
  ∑ w ∈ wordsOfLength m n, wordWeight P μ Y w θ

/-- Natural filtration $\mathscr{F}_n = \sigma\{\mathbf{Y}_w : |w| < n\}$ intersected with the
ambient measurable space on $\Theta$. -/
def levelFiltration {m : ℕ} {Θ : Type*} [mΘ : MeasurableSpace Θ]
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) : Filtration ℕ mΘ where
  seq n := mΘ ⊓
    (⨆ (w : {u : List (Fin m) // u.length < n}), MeasurableSpace.comap (Y w.1) inferInstance)
  mono' _ _ hnm := inf_le_inf_left mΘ <| iSup_le fun w ↦
    le_iSup_of_le ⟨w.1, lt_of_lt_of_le w.2 hnm⟩ le_rfl
  le' _ := inf_le_left

/-- Conditional expectation process $Y_n = \mathbb{E}[X_n \mid \mathscr{F}_n]$. -/
noncomputable def condScaleSum [mΘ : MeasurableSpace Θ] (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) : Θ → ℝ :=
  μ[scaleSum P μ Y n | levelFiltration Y n]

variable [mΘ : MeasurableSpace Θ]

theorem wordWeight_def (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ) :
    wordWeight P μ Y w θ = wordHeight Y w θ * P.wordLen w ^ (boxDimExp P μ Y - 1) := rfl

theorem relWordWeight_def (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (u v : List (Fin m)) (θ : Θ) :
    relWordWeight P μ Y u v θ =
      (∏ k : Fin v.length, stepRatio Y (u ++ v.take k.1) v[k.1] θ) *
        P.wordLen v ^ (boxDimExp P μ Y - 1) := rfl

theorem subStopRelWeight_def (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) (γ : List (Fin m)) (θ : Θ) :
    subStopRelWeight P μ Y n γ θ = relWordWeight P μ Y (γ.take n) (γ.drop n) θ := rfl

theorem scaleSum_def (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) (θ : Θ) :
    scaleSum P μ Y n θ = ∑ w ∈ P.scaleStoppingSet n, wordWeight P μ Y w θ := rfl

theorem levelSum_def (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) (θ : Θ) :
    levelSum P μ Y n θ = ∑ w ∈ wordsOfLength m n, wordWeight P μ Y w θ := rfl

theorem condScaleSum_def (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) :
    condScaleSum P μ Y n = μ[scaleSum P μ Y n | levelFiltration Y n] := rfl

@[simp, grind =]
theorem wordWeight_nil (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    wordWeight P μ Y [] θ = 1 := by simp [wordWeight]

@[simp, grind =]
theorem relWordWeight_nil (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (u : List (Fin m)) (θ : Θ) :
    relWordWeight P μ Y u [] θ = 1 := by simp [relWordWeight]

@[simp, grind =]
theorem scaleSum_zero (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    scaleSum P μ Y 0 θ = 1 := by simp [scaleSum, wordWeight_nil]

@[simp, grind =]
theorem levelSum_zero (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    levelSum P μ Y 0 θ = 1 := by simp [levelSum, wordWeight_nil]

theorem relWordWeight_nil_left (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (v : List (Fin m)) (θ : Θ) :
    relWordWeight P μ Y [] v θ = wordWeight P μ Y v θ := by
  rw [relWordWeight_def, wordWeight_def, wordHeight_eq_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have htake : v.take (k.1 + 1) = v.take k.1 ++ [v[k.1]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem k.2, Option.toList_some]
  rw [htake, wordRatio_append_singleton, List.nil_append]

theorem wordWeight_append_singleton (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (u : List (Fin m)) (i : Fin m) (θ : Θ) :
    wordWeight P μ Y (u ++ [i]) θ =
      wordWeight P μ Y u θ * (stepRatio Y u i θ * P.len i ^ (boxDimExp P μ Y - 1)) := by
  rw [wordWeight_def, wordWeight_def, wordHeight_append_singleton, P.wordLen_append,
    P.wordLen_singleton, Real.mul_rpow (P.wordLen_nonneg u) (P.len_nonneg i)]
  ring

theorem wordWeight_nonneg (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ) :
    0 ≤ wordWeight P μ Y w θ :=
  mul_nonneg (wordHeight_nonneg Y w θ) (Real.rpow_nonneg (P.wordLen_nonneg w) _)

theorem relWordWeight_nonneg (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (u v : List (Fin m)) (θ : Θ) :
    0 ≤ relWordWeight P μ Y u v θ :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ stepRatio_nonneg _ _ _ _)
    (Real.rpow_nonneg (P.wordLen_nonneg v) _)

theorem subStopRelWeight_nonneg (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) (γ : List (Fin m)) (θ : Θ) :
    0 ≤ subStopRelWeight P μ Y n γ θ :=
  relWordWeight_nonneg P μ Y (γ.take n) (γ.drop n) θ

theorem wordWeight_le_one (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (w : List (Fin m)) (θ : Θ) :
    wordWeight P μ Y w θ ≤ 1 := by
  have hh : wordHeight Y w θ ≤ 1 :=
    wordHeight_le_one Y w θ fun u j ↦ IsStatSelfAffineProcess.mem_Icc (μ := μ) u θ j
  have hl : P.wordLen w ^ (boxDimExp P μ Y - 1) ≤ 1 :=
    Real.rpow_le_one (P.wordLen_nonneg w) (P.wordLen_le_one w)
      (sub_nonneg.mpr (one_le_boxDimExp P))
  exact (mul_le_mul hh hl (Real.rpow_nonneg (P.wordLen_nonneg w) _) zero_le_one).trans_eq
    (one_mul 1)

theorem relWordWeight_le_one (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (u v : List (Fin m)) (θ : Θ) :
    relWordWeight P μ Y u v θ ≤ 1 := by
  have hprod : ∏ k : Fin v.length, stepRatio Y (u ++ v.take k.1) v[k.1] θ ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ ↦ stepRatio_nonneg _ _ _ _) fun k _ ↦
      stepRatio_le_one Y (u ++ v.take k.1) v[k.1] θ
        (IsStatSelfAffineProcess.mem_Icc (μ := μ) _ θ)
  have hl : P.wordLen v ^ (boxDimExp P μ Y - 1) ≤ 1 :=
    Real.rpow_le_one (P.wordLen_nonneg v) (P.wordLen_le_one v)
      (sub_nonneg.mpr (one_le_boxDimExp P))
  exact (mul_le_mul hprod hl (Real.rpow_nonneg (P.wordLen_nonneg v) _) zero_le_one).trans_eq
    (one_mul 1)

theorem subStopRelWeight_le_one (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (n : ℕ) (γ : List (Fin m)) (θ : Θ) :
    subStopRelWeight P μ Y n γ θ ≤ 1 :=
  relWordWeight_le_one P (γ.take n) (γ.drop n) θ

theorem wordWeight_append_eq_mul_relWordWeight (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (u v : List (Fin m)) (θ : Θ) :
    wordWeight P μ Y (u ++ v) θ = wordWeight P μ Y u θ * relWordWeight P μ Y u v θ := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v i ih =>
    rw [← List.append_assoc, wordWeight_append_singleton, ih, mul_assoc]
    congr 1
    rw [relWordWeight_def, relWordWeight_def, P.wordLen_append, P.wordLen_singleton,
      Real.mul_rpow (P.wordLen_nonneg v) (P.len_nonneg i)]
    have hlen : v.length + 1 = (v ++ [i]).length := by simp
    have hprod : ∏ k : Fin (v ++ [i]).length,
        stepRatio Y (u ++ (v ++ [i]).take k.1) (v ++ [i])[k.1] θ =
        (∏ k : Fin v.length, stepRatio Y (u ++ v.take k.1) v[k.1] θ) *
          stepRatio Y (u ++ v) i θ := by
      rw [← Fin.prod_congr' _ hlen, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        simp only [Fin.cast, Fin.val_castSucc]
        rw [List.take_append_of_le_length k.2.le, List.getElem_append_left k.2]
      · have hvtake : (v ++ [i]).take v.length = v := List.take_left
        have hget : (v ++ [i])[v.length]'(by simp) = i := by simp
        simp [Fin.cast, hvtake, hget]
    rw [hprod]
    ring

theorem wordWeight_eq_mul_subStopRelWeight (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) {w γ : List (Fin m)}
    (hw : w ∈ wordsOfLength m n) (hγ : γ ∈ P.subStoppingSet n w) (θ : Θ) :
    wordWeight P μ Y γ θ = wordWeight P μ Y w θ * subStopRelWeight P μ Y n γ θ := by
  have htake : γ.take n = w := ((P.mem_subStoppingSet_iff_take_eq hw).mp hγ).2
  have hsplit : w ++ γ.drop n = γ := by rw [← htake, List.take_append_drop]
  calc wordWeight P μ Y γ θ = wordWeight P μ Y (w ++ γ.drop n) θ := by rw [hsplit]
    _ = wordWeight P μ Y w θ * relWordWeight P μ Y w (γ.drop n) θ :=
      wordWeight_append_eq_mul_relWordWeight P μ Y w (γ.drop n) θ
    _ = wordWeight P μ Y w θ * subStopRelWeight P μ Y n γ θ := by
      rw [subStopRelWeight_def, htake]

theorem scaleSum_eq_sum_wordsOfLength (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) (θ : Θ) :
    scaleSum P μ Y n θ =
      ∑ w ∈ wordsOfLength m n,
        wordWeight P μ Y w θ * ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ := by
  rw [scaleSum_def, P.sum_scaleStoppingSet_eq_sum_wordsOfLength n]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ hγ ↦ wordWeight_eq_mul_subStopRelWeight P μ Y n hw hγ θ

theorem levelSum_succ (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) (θ : Θ) :
    levelSum P μ Y (n + 1) θ =
      ∑ w ∈ wordsOfLength m n,
        wordWeight P μ Y w θ *
          ∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1) := by
  rw [levelSum_def, sum_wordsOfLength_succ]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ wordWeight_append_singleton P μ Y w i θ

end FiltrationAndWeights

end Papers.arxiv_2208_00035
