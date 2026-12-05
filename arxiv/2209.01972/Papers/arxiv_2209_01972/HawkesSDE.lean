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

public import Papers.arxiv_2209_01972.HawkesProcessDef

import Mathlib.Data.Set.Card

/-!
# Poisson-Imbedded Linear Hawkes SDE and Bounded-Mark Truncation

Formalizes the monotone Picard construction and bounded-mark truncation of the Poisson-imbedded
linear Hawkes SDE (`\label{eq:Hawkes}` and `\label{eq:HawkesM}`) in Section 4.2 of Hillairet and
Réveillac, *On the chaotic expansion for counting processes* (`arXiv:2209.01972v1`) under standard
Lean axioms:

- Monotone Picard iterates `hawkesLambdaIterENN`, extended-nonnegative intensity `hawkesLambdaENN`,
  canonical intensity `hawkesLambda`, counting process `hawkesHENN`/`hawkesH`, strict-past
  predictability `isStronglyPredictable_hawkesLambda`, `natFiltration`-adaptedness, and finite-set
  stabilization lemmas (`hawkesLambda_eq_sde_of_finite`, `hawkesH_eq_sde_and_ncard_of_finite`).
- Self-consistent bounded-mark truncated system `(hawkesTruncH M μ Φ, hawkesTruncLambda M μ Φ)`,
  window invariance, predictability, deterministic pathwise SDE equations on every `ω : ConfigX`,
  and square-integrability `memLp_hawkesTruncH_two`.

## Main declarations

- `Papers.«arxiv-2209.01972».hawkesLambdaIterENN`, `Papers.«arxiv-2209.01972».hawkesLambdaENN`,
  `Papers.«arxiv-2209.01972».hawkesLambda`, `Papers.«arxiv-2209.01972».hawkesHENN`,
  `Papers.«arxiv-2209.01972».hawkesH`.
- `Papers.«arxiv-2209.01972».isStronglyPredictable_hawkesLambda`,
  `Papers.«arxiv-2209.01972».adapted_hawkesLambda`,
  `Papers.«arxiv-2209.01972».adapted_hawkesH`.
- `Papers.«arxiv-2209.01972».hawkesTruncLambda`, `Papers.«arxiv-2209.01972».hawkesTruncH`,
  `Papers.«arxiv-2209.01972».hawkesTruncLambda_eq_sde`,
  `Papers.«arxiv-2209.01972».hawkesTruncH_eq_sde`,
  `Papers.«arxiv-2209.01972».memLp_hawkesTruncH_two`.

## Source correspondence

- `main.tex`:
  - `\label{eq:Hawkes}`: `hawkesH`, `hawkesLambda`.
  - `\label{eq:HawkesM}` (`main.tex:861-871`): `hawkesTruncH`, `hawkesTruncLambda`,
    `hawkesTruncLambda_eq_sde`, `hawkesTruncH_eq_sde`, `memLp_hawkesTruncH_two`.

## Formalization notes

- In `\label{eq:HawkesM}` (`main.tex:866`), the printed equation for $H_t^M$ writes
  $\mathbf{1}_{\{\theta \le \lambda_s\}}$ with the untruncated $\lambda_s$ instead of the
  self-consistent truncated intensity $\lambda_s^M$ needed for
  $\mathcal{F}^{N^{T,M}}$-measurability in Theorem 3.14; formalized with the self-consistent
  system `(hawkesTruncH M μ Φ, hawkesTruncLambda M μ Φ)` which agrees with
  `(hawkesH μ Φ, hawkesLambda μ Φ)` on $\Omega^M$.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Monotone Picard Construction of the Hawkes SDE -/

/-- $k$-th monotone Picard iterate in $\mathbb{R}_{\ge 0}^\infty$ for the Poisson-imbedded linear
Hawkes intensity. -/
def hawkesLambdaIterENN (μ : ℝ) (Φ : ℝ → ℝ) : ℕ → ℝ≥0 → ConfigX → ℝ≥0∞
  | 0, _, _ => 0
  | k + 1, t, ω =>
      ENNReal.ofReal μ + ∑' x : ω.pts,
        if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧
            (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1.1 ω
          then ENNReal.ofReal (Φ ((t : ℝ) - (x.1.1 : ℝ))) else 0

@[simp, grind =] theorem hawkesLambdaIterENN_zero (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    hawkesLambdaIterENN μ Φ 0 t ω = 0 := (rfl)

@[simp, grind =] theorem hawkesLambdaIterENN_succ (μ : ℝ) (Φ : ℝ → ℝ) (k : ℕ) (t : ℝ≥0)
    (ω : ConfigX) :
    hawkesLambdaIterENN μ Φ (k + 1) t ω =
      ENNReal.ofReal μ + ∑' x : ω.pts,
        if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧
            (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1.1 ω
          then ENNReal.ofReal (Φ ((t : ℝ) - (x.1.1 : ℝ))) else 0 := (rfl)

/-- Monotonicity of `hawkesLambdaIterENN μ Φ k t ω` in the Picard step $k \in \mathbb{N}$. -/
theorem monotone_hawkesLambdaIterENN (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    Monotone (fun k ↦ hawkesLambdaIterENN μ Φ k t ω) := by
  have hstep : ∀ (k : ℕ) (s : ℝ≥0),
      hawkesLambdaIterENN μ Φ k s ω ≤ hawkesLambdaIterENN μ Φ (k + 1) s ω := by
    intro k; induction k with
    | zero => intro _; exact zero_le
    | succ k ih =>
      intro s; rw [hawkesLambdaIterENN_succ, hawkesLambdaIterENN_succ]
      gcongr with x
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 ⟨h1.1, h1.2.1, h1.2.2.trans (ih x.1.1)⟩)
      · exact zero_le
      · exact le_rfl
  exact monotone_nat_of_le_succ fun k ↦ hstep k t

theorem hawkesLambdaIterENN_mono (μ : ℝ) (Φ : ℝ → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (t : ℝ≥0)
    (ω : ConfigX) : hawkesLambdaIterENN μ Φ k₁ t ω ≤ hawkesLambdaIterENN μ Φ k₂ t ω :=
  monotone_hawkesLambdaIterENN μ Φ t ω hk

/-- Extended-nonnegative intensity $\lambda_t^{\mathrm{ENN}}(\omega) := \sup_{k \in \mathbb{N}}
\lambda_t^{(k)}(\omega)$ on `ConfigX`. -/
def hawkesLambdaENN (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ≥0∞ :=
  ⨆ k : ℕ, hawkesLambdaIterENN μ Φ k t ω

lemma hawkesLambdaENN_def (μ : ℝ) (Φ : ℝ → ℝ) :
    hawkesLambdaENN μ Φ = fun t ω ↦ ⨆ k : ℕ, hawkesLambdaIterENN μ Φ k t ω := (rfl)
@[simp, grind =] theorem hawkesLambdaENN_apply (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    hawkesLambdaENN μ Φ t ω = ⨆ k : ℕ, hawkesLambdaIterENN μ Φ k t ω := (rfl)

theorem hawkesLambdaIterENN_le_hawkesLambdaENN (μ : ℝ) (Φ : ℝ → ℝ) (k : ℕ) (t : ℝ≥0)
    (ω : ConfigX) : hawkesLambdaIterENN μ Φ k t ω ≤ hawkesLambdaENN μ Φ t ω :=
  le_iSup (fun j ↦ hawkesLambdaIterENN μ Φ j t ω) k

theorem ofReal_le_hawkesLambdaENN (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    ENNReal.ofReal μ ≤ hawkesLambdaENN μ Φ t ω :=
  le_iSup_of_le 1 (by rw [hawkesLambdaIterENN_succ]; exact le_self_add)

/-- Canonical Poisson-imbedded linear Hawkes intensity $\lambda_t(\omega)$ on `ConfigX`. -/
def hawkesLambda (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ :=
  (hawkesLambdaENN μ Φ t ω).toReal

lemma hawkesLambda_def (μ : ℝ) (Φ : ℝ → ℝ) :
    hawkesLambda μ Φ = fun t ω ↦ (hawkesLambdaENN μ Φ t ω).toReal := (rfl)
@[simp, grind =] theorem hawkesLambda_apply (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    hawkesLambda μ Φ t ω = (hawkesLambdaENN μ Φ t ω).toReal := (rfl)
theorem hawkesLambda_nonneg (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    0 ≤ hawkesLambda μ Φ t ω := ENNReal.toReal_nonneg

/-- Extended-nonnegative counting process $H_t^{\mathrm{ENN}}(\omega)$ of accepted Poisson jumps
in $(0, t]$. -/
def hawkesHENN (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ≥0∞ :=
  ∑' x : ω.pts,
    if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω
      then 1 else 0

lemma hawkesHENN_def (μ : ℝ) (Φ : ℝ → ℝ) :
    hawkesHENN μ Φ = fun t ω ↦ ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω
        then 1 else 0 := (rfl)
@[simp, grind =] theorem hawkesHENN_apply (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    hawkesHENN μ Φ t ω = ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω
        then 1 else 0 := (rfl)

theorem hawkesHENN_mono (μ : ℝ) (Φ : ℝ → ℝ) (ω : ConfigX) :
    Monotone (fun t ↦ hawkesHENN μ Φ t ω) := fun _ _ hst ↦ by
  dsimp only; rw [hawkesHENN_apply, hawkesHENN_apply]
  refine tsum_le_tsum fun x ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 ⟨h1.1, h1.2.1.trans hst, h1.2.2⟩)
  · exact zero_le
  · exact le_rfl

/-- Canonical Poisson-imbedded linear Hawkes counting process $H_t(\omega)$ on `ConfigX`. -/
def hawkesH (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ :=
  (hawkesHENN μ Φ t ω).toReal

lemma hawkesH_def (μ : ℝ) (Φ : ℝ → ℝ) :
    hawkesH μ Φ = fun t ω ↦ (hawkesHENN μ Φ t ω).toReal := (rfl)
@[simp, grind =] theorem hawkesH_apply (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    hawkesH μ Φ t ω = (hawkesHENN μ Φ t ω).toReal := (rfl)
theorem hawkesH_nonneg (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    0 ≤ hawkesH μ Φ t ω := ENNReal.toReal_nonneg

@[grind =] theorem hawkesHENN_zero (μ : ℝ) (Φ : ℝ → ℝ) (ω : ConfigX) :
    hawkesHENN μ Φ 0 ω = 0 := by
  rw [hawkesHENN_apply, tsum_eq_zero_iff]
  intro x; exact ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans_le h.2.1) (lt_irrefl 0)

@[grind =] theorem hawkesH_zero (μ : ℝ) (Φ : ℝ → ℝ) (ω : ConfigX) :
    hawkesH μ Φ 0 ω = 0 := by rw [hawkesH_apply, hawkesHENN_zero, ENNReal.toReal_zero]

lemma hawkesLambdaIterENN_congr_pts_lt (μ : ℝ) (Φ : ℝ → ℝ) :
    ∀ (k : ℕ) {t : ℝ≥0} {ω₁ ω₂ : ConfigX},
      (∀ z : SpaceX, z.1 < t → (z ∈ ω₁.pts ↔ z ∈ ω₂.pts)) →
      hawkesLambdaIterENN μ Φ k t ω₁ = hawkesLambdaIterENN μ Φ k t ω₂
  | 0, _, _, _, _ => rfl
  | k + 1, t, ω₁, ω₂, hpts => by
    rw [hawkesLambdaIterENN_succ, hawkesLambdaIterENN_succ]; congr 1
    have hrew : ∀ (ω : ConfigX) (x : SpaceX),
        (if (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧ (x.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1 ω
          then ENNReal.ofReal (Φ ((t : ℝ) - (x.1 : ℝ))) else 0) =
        if x.1 < t then (if (0 : ℝ≥0) < x.1 ∧ (x.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1 ω
          then ENNReal.ofReal (Φ ((t : ℝ) - (x.1 : ℝ))) else 0) else 0 := fun _ x ↦ by
      by_cases hxt : x.1 < t <;> simp [hxt]
    simp_rw [hrew]
    refine tsum_pts_congr_pred hpts
      (fun z ↦ if (0 : ℝ≥0) < z.1 ∧ (z.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k z.1 ω₁
        then ENNReal.ofReal (Φ ((t : ℝ) - (z.1 : ℝ))) else 0)
      (fun z ↦ if (0 : ℝ≥0) < z.1 ∧ (z.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k z.1 ω₂
        then ENNReal.ofReal (Φ ((t : ℝ) - (z.1 : ℝ))) else 0) fun z hzt ↦ ?_
    rw [hawkesLambdaIterENN_congr_pts_lt μ Φ k fun y hy ↦ hpts y (hy.trans hzt)]

theorem hawkesLambdaIterENN_insertPt_of_le (μ : ℝ) (Φ : ℝ → ℝ) (k : ℕ) {t : ℝ≥0} {z : SpaceX}
    (htz : t ≤ z.1) (ω : ConfigX) :
    hawkesLambdaIterENN μ Φ k t (ω.insertPt z) = hawkesLambdaIterENN μ Φ k t ω :=
  hawkesLambdaIterENN_congr_pts_lt μ Φ k fun y hy ↦ by
    have hyz : y ≠ z := fun h ↦ (not_le_of_gt (h ▸ hy)) htz
    simp [PointConfig.pts_insertPt, hyz]

/-- `hawkesLambdaENN μ Φ t` depends only on the strict-past window $(-\infty, t) \times
\mathbb{R}_+$. -/
theorem hawkesLambdaENN_window_Iio (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    hawkesLambdaENN μ Φ t (ω.window (Set.Iio t ×ˢ Set.univ)) = hawkesLambdaENN μ Φ t ω := by
  simp only [hawkesLambdaENN_apply]
  exact iSup_congr fun k ↦ hawkesLambdaIterENN_congr_pts_lt μ Φ k fun z hz ↦ by
    simp [PointConfig.pts_window, hz]

/-- `hawkesLambda μ Φ t` depends only on the strict-past window $(-\infty, t) \times
\mathbb{R}_+$. -/
theorem hawkesLambda_window_Iio (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    hawkesLambda μ Φ t (ω.window (Set.Iio t ×ˢ Set.univ)) = hawkesLambda μ Φ t ω := by
  rw [hawkesLambda_apply, hawkesLambda_apply, hawkesLambdaENN_window_Iio]

/-- Inserting a point $z$ with $t \le z.1$ leaves `hawkesLambdaENN μ Φ t ω` unchanged. -/
theorem hawkesLambdaENN_insertPt_of_le (μ : ℝ) (Φ : ℝ → ℝ) {t : ℝ≥0} {z : SpaceX}
    (htz : t ≤ z.1) (ω : ConfigX) :
    hawkesLambdaENN μ Φ t (ω.insertPt z) = hawkesLambdaENN μ Φ t ω := by
  simp [hawkesLambdaENN_apply, hawkesLambdaIterENN_insertPt_of_le μ Φ _ htz ω]

/-- Inserting a point $z$ with $t \le z.1$ leaves `hawkesLambda μ Φ t ω` unchanged. -/
theorem hawkesLambda_insertPt_of_le (μ : ℝ) (Φ : ℝ → ℝ) {t : ℝ≥0} {z : SpaceX}
    (htz : t ≤ z.1) (ω : ConfigX) :
    hawkesLambda μ Φ t (ω.insertPt z) = hawkesLambda μ Φ t ω := by
  rw [hawkesLambda_apply, hawkesLambda_apply, hawkesLambdaENN_insertPt_of_le μ Φ htz ω]

/-- `hawkesHENN μ Φ t` depends only on the closed-past window $[0, t] \times \mathbb{R}_+$. -/
theorem hawkesHENN_window_Icc (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    hawkesHENN μ Φ t (ω.window (Set.Icc 0 t ×ˢ Set.univ)) = hawkesHENN μ Φ t ω := by
  rw [hawkesHENN_apply, hawkesHENN_apply,
    tsum_pts_window ω (Set.Icc 0 t ×ˢ Set.univ) (fun z ↦
      if (0 : ℝ≥0) < z.1 ∧ z.1 ≤ t ∧
          (z.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ z.1 (ω.window (Set.Icc 0 t ×ˢ Set.univ))
        then (1 : ℝ≥0∞) else 0)]
  refine tsum_congr fun x ↦ ?_
  by_cases hle : x.1.1 ≤ t
  · have hxmem : x.1 ∈ Set.Icc (0 : ℝ≥0) t ×ˢ (Set.univ : Set ℝ≥0) := ⟨⟨zero_le, hle⟩, trivial⟩
    rw [Set.indicator_of_mem hxmem]
    have hl : hawkesLambdaENN μ Φ x.1.1 (ω.window (Set.Icc 0 t ×ˢ Set.univ)) =
        hawkesLambdaENN μ Φ x.1.1 ω := by
      rw [← hawkesLambdaENN_window_Iio μ Φ x.1.1 (ω.window _), PointConfig.window_window,
        ← hawkesLambdaENN_window_Iio μ Φ x.1.1 ω]
      congr 2; ext z; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, zero_le, true_and,
        Set.mem_univ, and_true, Set.mem_Iio]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le.trans hle, h⟩⟩
    rw [hl]
  · have hxnot : x.1 ∉ Set.Icc (0 : ℝ≥0) t ×ˢ (Set.univ : Set ℝ≥0) := fun h ↦ hle h.1.2
    rw [Set.indicator_of_notMem hxnot]; simp [hle]

/-- `hawkesH μ Φ t` depends only on the closed-past window $[0, t] \times \mathbb{R}_+$. -/
theorem hawkesH_window_Icc (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    hawkesH μ Φ t (ω.window (Set.Icc 0 t ×ˢ Set.univ)) = hawkesH μ Φ t ω := by
  rw [hawkesH_apply, hawkesH_apply, hawkesHENN_window_Icc]

theorem hawkesLambdaENN_zero (μ : ℝ) (Φ : ℝ → ℝ) (ω : ConfigX) :
    hawkesLambdaENN μ Φ 0 ω = ENNReal.ofReal μ := by
  rw [hawkesLambdaENN_apply]
  refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le 1 (by simp))
  cases k with
  | zero => exact zero_le
  | succ k => simp [hawkesLambdaIterENN_succ]

theorem hawkesLambda_zero {μ : ℝ} (hμ : 0 ≤ μ) (Φ : ℝ → ℝ) (ω : ConfigX) :
    hawkesLambda μ Φ 0 ω = μ := by
  rw [hawkesLambda_apply, hawkesLambdaENN_zero, ENNReal.toReal_ofReal hμ]

theorem hawkesLambdaENN_empty (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) :
    hawkesLambdaENN μ Φ t PointConfig.empty = ENNReal.ofReal μ := by
  rw [hawkesLambdaENN_apply]
  refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le 1 ?_)
  · cases k <;> simp [hawkesLambdaIterENN_succ, PointConfig.pts_empty]
  · simp [hawkesLambdaIterENN_succ, PointConfig.pts_empty]

theorem hawkesLambda_empty {μ : ℝ} (hμ : 0 ≤ μ) (Φ : ℝ → ℝ) (t : ℝ≥0) :
    hawkesLambda μ Φ t PointConfig.empty = μ := by
  rw [hawkesLambda_apply, hawkesLambdaENN_empty, ENNReal.toReal_ofReal hμ]

@[grind =] theorem hawkesH_empty (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) :
    hawkesH μ Φ t PointConfig.empty = 0 := by
  simp [hawkesH_apply, hawkesHENN_apply, PointConfig.pts_empty]

/-- Joint measurability of `(t, ω) ↦ hawkesLambdaIterENN μ Φ k t ω` when `Φ` is measurable. -/
theorem measurable_hawkesLambdaIterENN_uncurry (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    ∀ k : ℕ, Measurable (Function.uncurry (hawkesLambdaIterENN μ Φ k))
  | 0 => measurable_const
  | k + 1 => by
    have ih := measurable_hawkesLambdaIterENN_uncurry μ hΦ k
    have hm_coe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
    have hm_enn : Measurable ((↑) : ℝ≥0 → ℝ≥0∞) := ENNReal.continuous_coe.measurable
    have hg : Measurable fun q : (ℝ≥0 × ConfigX) × SpaceX ↦
        if (0 : ℝ≥0) < q.2.1 ∧ q.2.1 < q.1.1 ∧
            (q.2.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k q.2.1 q.1.2
          then ENNReal.ofReal (Φ ((q.1.1 : ℝ) - (q.2.1 : ℝ))) else 0 := by
      have hm1 : MeasurableSet {q : (ℝ≥0 × ConfigX) × SpaceX | (0 : ℝ≥0) < q.2.1} :=
        measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
      have hm2 : MeasurableSet {q : (ℝ≥0 × ConfigX) × SpaceX | q.2.1 < q.1.1} :=
        measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
      have hm3 : MeasurableSet {q : (ℝ≥0 × ConfigX) × SpaceX |
          (q.2.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k q.2.1 q.1.2} :=
        measurableSet_le (hm_enn.comp (measurable_snd.comp measurable_snd))
          (ih.comp ((measurable_fst.comp measurable_snd).prodMk
            (measurable_snd.comp measurable_fst)))
      have hm_val : Measurable fun q : (ℝ≥0 × ConfigX) × SpaceX ↦
          ENNReal.ofReal (Φ ((q.1.1 : ℝ) - (q.2.1 : ℝ))) :=
        ENNReal.measurable_ofReal.comp (hΦ.comp
          ((hm_coe.comp (measurable_fst.comp measurable_fst)).sub
            (hm_coe.comp (measurable_fst.comp measurable_snd))))
      exact Measurable.ite (hm1.inter (hm2.inter hm3)) hm_val measurable_const
    exact measurable_const.add (measurable_tsum_pts_prod hg)

/-- Joint measurability of `(t, ω) ↦ hawkesLambdaENN μ Φ t ω` when `Φ` is measurable. -/
theorem measurable_hawkesLambdaENN_uncurry (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Measurable (Function.uncurry (hawkesLambdaENN μ Φ)) := by
  have heq : Function.uncurry (hawkesLambdaENN μ Φ) =
      fun p ↦ ⨆ k : ℕ, Function.uncurry (hawkesLambdaIterENN μ Φ k) p := funext fun ⟨_, _⟩ ↦ rfl
  rw [heq]; exact Measurable.iSup (measurable_hawkesLambdaIterENN_uncurry μ hΦ)

@[fun_prop] theorem measurable_hawkesLambdaENN (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (t : ℝ≥0) : Measurable (hawkesLambdaENN μ Φ t) :=
  (measurable_hawkesLambdaENN_uncurry μ hΦ).comp (measurable_const.prodMk measurable_id)

/-- Joint measurability of `(t, ω) ↦ hawkesLambda μ Φ t ω` when `Φ` is measurable. -/
theorem measurable_hawkesLambda_uncurry (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Measurable (Function.uncurry (hawkesLambda μ Φ)) :=
  ENNReal.measurable_toReal.comp (measurable_hawkesLambdaENN_uncurry μ hΦ)

@[fun_prop] theorem measurable_hawkesLambda (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (t : ℝ≥0) :
    Measurable (hawkesLambda μ Φ t) :=
  (measurable_hawkesLambda_uncurry μ hΦ).comp (measurable_const.prodMk measurable_id)

/-- Strong predictability of `hawkesLambda μ Φ` with respect to `natFiltration`. -/
theorem isStronglyPredictable_hawkesLambda (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    IsStronglyPredictable natFiltration (hawkesLambda μ Φ) :=
  isStronglyPredictable_of_window_Iio (measurable_hawkesLambda_uncurry μ hΦ)
    (hawkesLambda_window_Iio μ Φ)

/-- Adaptedness of `hawkesLambda μ Φ` with respect to `natFiltration`. -/
theorem adapted_hawkesLambda (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Adapted natFiltration (hawkesLambda μ Φ) :=
  (isStronglyPredictable_hawkesLambda μ hΦ).stronglyAdapted.adapted

/-- Joint measurability of `(t, ω) ↦ hawkesHENN μ Φ t ω` when `Φ` is measurable. -/
theorem measurable_hawkesHENN_uncurry (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Measurable (Function.uncurry (hawkesHENN μ Φ)) := by
  have hL := measurable_hawkesLambdaENN_uncurry μ hΦ
  have hm_enn : Measurable ((↑) : ℝ≥0 → ℝ≥0∞) := ENNReal.continuous_coe.measurable
  let g : (ℝ≥0 × ConfigX) × SpaceX → ℝ≥0∞ := fun q ↦
    if (0 : ℝ≥0) < q.2.1 ∧ q.2.1 ≤ q.1.1 ∧ (q.2.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ q.2.1 q.1.2
      then (1 : ℝ≥0∞) else 0
  have heq : Function.uncurry (hawkesHENN μ Φ) = fun p ↦ ∑' x : p.2.pts, g (p, x.1) :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [heq]; refine measurable_tsum_pts_prod (Measurable.ite ?_ measurable_const measurable_const)
  have hm1 : MeasurableSet {q : (ℝ≥0 × ConfigX) × SpaceX | (0 : ℝ≥0) < q.2.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  have hm2 : MeasurableSet {q : (ℝ≥0 × ConfigX) × SpaceX | q.2.1 ≤ q.1.1} :=
    measurableSet_le (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
  have hm3 : MeasurableSet {q : (ℝ≥0 × ConfigX) × SpaceX |
      (q.2.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ q.2.1 q.1.2} :=
    measurableSet_le (hm_enn.comp (measurable_snd.comp measurable_snd))
      (hL.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  exact hm1.inter (hm2.inter hm3)

/-- Joint measurability of `(t, ω) ↦ hawkesH μ Φ t ω` when `Φ` is measurable. -/
theorem measurable_hawkesH_uncurry (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Measurable (Function.uncurry (hawkesH μ Φ)) :=
  ENNReal.measurable_toReal.comp (measurable_hawkesHENN_uncurry μ hΦ)

@[fun_prop] theorem measurable_hawkesHENN (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (t : ℝ≥0) :
    Measurable (hawkesHENN μ Φ t) :=
  (measurable_hawkesHENN_uncurry μ hΦ).comp (measurable_const.prodMk measurable_id)

@[fun_prop] theorem measurable_hawkesH (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (t : ℝ≥0) :
    Measurable (hawkesH μ Φ t) :=
  (measurable_hawkesH_uncurry μ hΦ).comp (measurable_const.prodMk measurable_id)

/-- Adaptedness of `hawkesH μ Φ` with respect to `natFiltration`. -/
theorem adapted_hawkesH (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Adapted natFiltration (hawkesH μ Φ) := fun t ↦ by
  have heq : hawkesH μ Φ t = (hawkesH μ Φ t) ∘ (PointConfig.window (Set.Icc 0 t ×ˢ Set.univ)) :=
    funext fun ω ↦ (hawkesH_window_Icc μ Φ t ω).symm
  rw [heq]; exact (measurable_hawkesH μ hΦ t).comp (measurable_window_Icc_natFiltration t)

lemma finite_of_hawkesHENN_lt_top {μ : ℝ} {Φ : ℝ → ℝ} {t : ℝ≥0} {ω : ConfigX}
    (hlt : hawkesHENN μ Φ t ω < ⊤) :
    {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 ≤ t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}.Finite := by
  by_contra hinf
  have hinf' : {x : ω.pts | (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧
      (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω}.Infinite := fun hf ↦
    hinf ((hf.image Subtype.val).subset fun x ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, h, rfl⟩)
  have hle_all : ∀ k : ℕ, (k : ℝ≥0∞) ≤ hawkesHENN μ Φ t ω := fun k ↦ by
    obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq k
    have hsum : (k : ℝ≥0∞) = ∑ x ∈ F,
        if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω
          then (1 : ℝ≥0∞) else 0 := by
      have hcongr : ∀ x ∈ F,
          (if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω
            then (1 : ℝ≥0∞) else 0) = 1 := fun x hx ↦ by
        have hxP : (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧
            (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω := hFsub hx
        exact ite_eq_left_iff.mpr fun h ↦ absurd hxP h
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hFcard, nsmul_eq_mul, mul_one]
    rw [hsum, hawkesHENN_apply, tsum_eq_iSup_sum]
    exact le_iSup (fun s : Finset ω.pts ↦ ∑ x ∈ s,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω
        then (1 : ℝ≥0∞) else 0) F
  let N : ℕ := ⌈(hawkesHENN μ Φ t ω).toReal⌉₊ + 1
  have hN : (hawkesHENN μ Φ t ω).toReal < (N : ℝ) := by
    have hle : (hawkesHENN μ Φ t ω).toReal ≤ (⌈(hawkesHENN μ Φ t ω).toReal⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : (N : ℝ) = (⌈(hawkesHENN μ Φ t ω).toReal⌉₊ : ℝ) + 1 := by simp [N]
    linarith
  have hltN : hawkesHENN μ Φ t ω < (N : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hN
  exact (not_le_of_gt hltN) (hle_all N)

lemma hawkesLambdaENN_stabilizes_of_finite (μ : ℝ) (Φ : ℝ → ℝ) {t : ℝ≥0} {ω : ConfigX}
    (hfin : {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}.Finite) :
    ∃ K : ℕ, (∀ u ≤ t, ∀ k ≥ K + 1,
      hawkesLambdaIterENN μ Φ k u ω = hawkesLambdaIterENN μ Φ (K + 1) u ω) ∧
      (∀ u ≤ t, hawkesLambdaENN μ Φ u ω = hawkesLambdaIterENN μ Φ (K + 1) u ω) := by
  let S : Set SpaceX := {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
    (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}
  let Sk : ℕ → Set SpaceX := fun k ↦ {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
    (x.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1 ω}
  have hSk_sub : ∀ k, Sk k ⊆ S := fun k x ⟨hx, h0, hlt, hle⟩ ↦
    ⟨hx, h0, hlt, hle.trans (le_iSup (fun j ↦ hawkesLambdaIterENN μ Φ j x.1 ω) k)⟩
  have hSk_mono : ∀ k₁ k₂, k₁ ≤ k₂ → Sk k₁ ⊆ Sk k₂ := fun k₁ k₂ hk x ⟨hx, h0, hlt, hle⟩ ↦
    ⟨hx, h0, hlt, hle.trans (monotone_hawkesLambdaIterENN μ Φ x.1 ω hk)⟩
  have hSk_fin : ∀ k, (Sk k).Finite := fun k ↦ hfin.subset (hSk_sub k)
  let c : ℕ → ℕ := fun k ↦ (Sk k).ncard
  have hc_bdd : BddAbove (Set.range c) := by
    refine ⟨S.ncard, ?_⟩; rintro _ ⟨k, rfl⟩; exact Set.ncard_le_ncard (hSk_sub k) hfin
  obtain ⟨K, hK⟩ : ∃ K : ℕ, c K = sSup (Set.range c) := Nat.sSup_mem (Set.range_nonempty c) hc_bdd
  have hSk_eq : ∀ k ≥ K, Sk k = Sk K := fun k hk ↦ by
    have hle1 : c K ≤ c k := Set.ncard_le_ncard (hSk_mono K k hk) (hSk_fin k)
    have hle2 : c k ≤ c K := hK ▸ le_csSup hc_bdd ⟨k, rfl⟩
    exact (Set.eq_of_subset_of_ncard_le (hSk_mono K k hk) (by omega) (hSk_fin k)).symm
  have hiter_eq : ∀ u ≤ t, ∀ k ≥ K + 1,
      hawkesLambdaIterENN μ Φ k u ω = hawkesLambdaIterENN μ Φ (K + 1) u ω := by
    intro u hut k hk
    rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
    rw [show K + 1 + m = (K + m) + 1 by omega, hawkesLambdaIterENN_succ, hawkesLambdaIterENN_succ]
    congr 1; refine tsum_congr fun x ↦ ?_
    by_cases hxu : (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < u
    · have hxt : x.1.1 < t := hxu.2.trans_le hut
      have hiff : (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ (K + m) x.1.1 ω ↔
          (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ K x.1.1 ω := by
        have hmem : (x.1 ∈ Sk (K + m) ↔ x.1 ∈ Sk K) := by rw [hSk_eq (K + m) (by omega)]
        simpa [Sk, x.2, hxu.1, hxt] using hmem
      simp [hxu.1, hxu.2, hiff]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hxu,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hxu]
  refine ⟨K, hiter_eq, fun u hut ↦ ?_⟩
  rw [hawkesLambdaENN_apply]
  refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup (fun j ↦ hawkesLambdaIterENN μ Φ j u ω) (K + 1))
  by_cases hj : j ≤ K + 1
  · exact monotone_hawkesLambdaIterENN μ Φ u ω hj
  · rw [hiter_eq u hut j (by omega)]

lemma hawkesLambdaENN_eq_sde_and_lt_top_of_finite (μ : ℝ) (Φ : ℝ → ℝ) {t : ℝ≥0}
    {ω : ConfigX} (hfin : {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}.Finite) :
    hawkesLambdaENN μ Φ t ω < ⊤ ∧
      hawkesLambdaENN μ Φ t ω = ENNReal.ofReal μ + ∑' x : ω.pts,
        if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω
          then ENNReal.ofReal (Φ ((t : ℝ) - (x.1.1 : ℝ))) else 0 := by
  obtain ⟨K, hiter, hsup⟩ := hawkesLambdaENN_stabilizes_of_finite μ Φ hfin
  have heq : hawkesLambdaENN μ Φ t ω = ENNReal.ofReal μ + ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω
        then ENNReal.ofReal (Φ ((t : ℝ) - (x.1.1 : ℝ))) else 0 := by
    rw [hsup t le_rfl, ← hiter t le_rfl (K + 2) (by omega), hawkesLambdaIterENN_succ]; congr 1
    refine tsum_congr fun x ↦ ?_
    by_cases hx : (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t
    · rw [← hsup x.1.1 hx.2.le]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx]
  refine ⟨?_, heq⟩
  rw [heq, tsum_pts_eq_sum_of_finite (M₀ := ℝ≥0∞) hfin
    fun z ↦ ENNReal.ofReal (Φ ((t : ℝ) - (z.1 : ℝ)))]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩

lemma hawkesLambda_eq_sde_of_finite {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : ∀ u ≥ 0, 0 ≤ Φ u) {t : ℝ≥0} {ω : ConfigX}
    (hfin : {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}.Finite) :
    hawkesLambda μ Φ t ω = μ + ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω
        then Φ ((t : ℝ) - (x.1.1 : ℝ)) else 0 := by
  obtain ⟨_, heq⟩ := hawkesLambdaENN_eq_sde_and_lt_top_of_finite μ Φ hfin
  have h_pt_lt_top : ∀ x : ω.pts, x.1.1 < t → hawkesLambdaENN μ Φ x.1.1 ω < ⊤ := fun x hxt ↦
    (hawkesLambdaENN_eq_sde_and_lt_top_of_finite μ Φ
      (hfin.subset fun y ⟨hy, h0, hyx, hle⟩ ↦ ⟨hy, h0, hyx.trans hxt, hle⟩)).1
  have hcongr : ∀ x : ω.pts,
      ((0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω) ↔
      ((0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω) :=
    fun x ↦ and_congr_right fun _ ↦ and_congr_right fun hxt ↦ by
      rw [hawkesLambda_apply, coe_le_iff_coe_le_toReal (h_pt_lt_top x hxt).ne]
  have hsum_real : (∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω
        then Φ ((t : ℝ) - (x.1.1 : ℝ)) else 0) =
      ∑ x ∈ hfin.toFinset, Φ ((t : ℝ) - (x.1 : ℝ)) := by
    simp_rw [hcongr]
    exact tsum_pts_eq_sum_of_finite (M₀ := ℝ) hfin fun z ↦ Φ ((t : ℝ) - (z.1 : ℝ))
  have heq' : hawkesLambdaENN μ Φ t ω =
      ENNReal.ofReal μ + ∑ x ∈ hfin.toFinset, ENNReal.ofReal (Φ ((t : ℝ) - (x.1 : ℝ))) := by
    rw [heq, tsum_pts_eq_sum_of_finite (M₀ := ℝ≥0∞) hfin
      fun z ↦ ENNReal.ofReal (Φ ((t : ℝ) - (z.1 : ℝ)))]
  rw [hawkesLambda_apply, heq', hsum_real,
    ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne,
    ENNReal.toReal_ofReal hμ, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
  exact ENNReal.toReal_ofReal (hΦ _ (sub_nonneg.mpr
    (NNReal.coe_le_coe.mpr (hfin.mem_toFinset.mp hx).2.2.1.le)))

lemma hawkesH_eq_sde_and_ncard_of_finite (μ : ℝ) (Φ : ℝ → ℝ) {t : ℝ≥0} {ω : ConfigX}
    (hfin : {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 ≤ t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}.Finite) :
    hawkesH μ Φ t ω =
        (({x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 ≤ t ∧
          (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}.ncard : ℕ) : ℝ) ∧
      hawkesH μ Φ t ω = ∑' x : ω.pts,
        if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω
          then 1 else 0 := by
  have h_pt_lt_top : ∀ x : ω.pts, x.1.1 ≤ t → hawkesLambdaENN μ Φ x.1.1 ω < ⊤ := fun x hxt ↦
    (hawkesLambdaENN_eq_sde_and_lt_top_of_finite μ Φ
      (hfin.subset fun y ⟨hy, h0, hyx, hle⟩ ↦ ⟨hy, h0, hyx.le.trans hxt, hle⟩)).1
  have hcongr : ∀ x : ω.pts,
      ((0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω) ↔
      ((0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω) := fun x ↦
    and_congr_right fun _ ↦ and_congr_right fun hxt ↦ by
      rw [hawkesLambda_apply, coe_le_iff_coe_le_toReal (h_pt_lt_top x hxt).ne]
  have h1 : hawkesHENN μ Φ t ω = (hfin.toFinset.card : ℝ≥0∞) := by
    rw [hawkesHENN_apply, tsum_pts_eq_sum_of_finite (M₀ := ℝ≥0∞) hfin (fun _ ↦ (1 : ℝ≥0∞)),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω
        then (1 : ℝ) else 0) = (hfin.toFinset.card : ℝ) := by
    simp_rw [← hcongr]
    rw [tsum_pts_eq_sum_of_finite (M₀ := ℝ) hfin (fun _ ↦ (1 : ℝ)), Finset.sum_const,
      nsmul_eq_mul, mul_one]
  rw [hawkesH_apply, h1, ENNReal.toReal_natCast, h2, ← Set.ncard_eq_toFinset_card _ hfin]
  exact ⟨rfl, rfl⟩

/-! ### 2. Bounded-Mark Truncation of the Hawkes SDE -/

/-- Real-valued intensity $\lambda_t^M(\omega)$ of the self-consistent bounded-mark truncated
Hawkes SDE, realized via mark windowing onto $\mathbb{R}_+ \times [0, M]$. -/
def hawkesTruncLambda (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ :=
  hawkesLambda μ Φ t (ω.window (Set.univ ×ˢ Set.Icc 0 M))

lemma hawkesTruncLambda_def (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) :
    hawkesTruncLambda M μ Φ = fun t ω ↦ hawkesLambda μ Φ t (ω.window (Set.univ ×ˢ Set.Icc 0 M)) :=
  (rfl)

@[simp, grind =] theorem hawkesTruncLambda_apply (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0)
    (ω : ConfigX) :
    hawkesTruncLambda M μ Φ t ω = hawkesLambda μ Φ t (ω.window (Set.univ ×ˢ Set.Icc 0 M)) := (rfl)

/-- Real-valued counting process $H_t^M(\omega)$ of the self-consistent bounded-mark truncated
Hawkes SDE. -/
def hawkesTruncH (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ :=
  hawkesH μ Φ t (ω.window (Set.univ ×ˢ Set.Icc 0 M))

lemma hawkesTruncH_def (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) :
    hawkesTruncH M μ Φ = fun t ω ↦ hawkesH μ Φ t (ω.window (Set.univ ×ˢ Set.Icc 0 M)) := (rfl)

@[simp, grind =] theorem hawkesTruncH_apply (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0)
    (ω : ConfigX) :
    hawkesTruncH M μ Φ t ω = hawkesH μ Φ t (ω.window (Set.univ ×ˢ Set.Icc 0 M)) := (rfl)

@[grind =] theorem hawkesTruncH_zero (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (ω : ConfigX) :
    hawkesTruncH M μ Φ 0 ω = 0 := by rw [hawkesTruncH_apply, hawkesH_zero]

/-- `hawkesTruncLambda M μ Φ t` depends only on $(-\infty, t) \times [0, M]$. -/
theorem hawkesTruncLambda_window_Iio_Icc (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    hawkesTruncLambda M μ Φ t (ω.window (Set.Iio t ×ˢ Set.Icc 0 M)) =
      hawkesTruncLambda M μ Φ t ω := by
  rw [hawkesTruncLambda_apply, hawkesTruncLambda_apply, PointConfig.window_window,
    ← hawkesLambda_window_Iio μ Φ t (ω.window (Set.univ ×ˢ Set.Icc 0 M)),
    PointConfig.window_window]
  congr 2; ext x; simp; tauto

/-- For $t \le T$, `hawkesTruncLambda M μ Φ t` depends only on `ω.window (rectTM T M)`. -/
theorem hawkesTruncLambda_window_rectTM (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) {t T : ℝ≥0} (htT : t ≤ T)
    (ω : ConfigX) :
    hawkesTruncLambda M μ Φ t (ω.window (rectTM T M)) = hawkesTruncLambda M μ Φ t ω := by
  rw [← hawkesTruncLambda_window_Iio_Icc M μ Φ t (ω.window (rectTM T M)), PointConfig.window_window]
  have hinter : rectTM T M ∩ (Set.Iio t ×ˢ Set.Icc 0 M) = Set.Iio t ×ˢ Set.Icc 0 M := by
    ext x; simp only [mem_rectTM_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_Iio, Set.mem_Icc,
      zero_le, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1.le.trans htT, h.2⟩, h⟩⟩
  rw [hinter, hawkesTruncLambda_window_Iio_Icc]

/-- For $t \le T$, `hawkesTruncH M μ Φ t` depends only on `ω.window (rectTM T M)`. -/
theorem hawkesTruncH_window_rectTM (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) {t T : ℝ≥0} (htT : t ≤ T)
    (ω : ConfigX) :
    hawkesTruncH M μ Φ t (ω.window (rectTM T M)) = hawkesTruncH M μ Φ t ω := by
  rw [hawkesTruncH_apply, hawkesTruncH_apply, PointConfig.window_window,
    ← hawkesH_window_Icc μ Φ t (ω.window (Set.univ ×ˢ Set.Icc 0 M)), PointConfig.window_window,
    ← hawkesH_window_Icc μ Φ t, PointConfig.window_window]
  congr 2; ext x
  simp only [mem_rectTM_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, Set.mem_Icc, zero_le,
    true_and, and_true]
  exact ⟨fun h ↦ ⟨h.1.1.2, h.2⟩, fun h ↦ ⟨⟨⟨h.2.trans htT, h.1⟩, h.1⟩, h.2⟩⟩

/-- Joint measurability of `(t, ω) ↦ hawkesTruncLambda M μ Φ t ω` when `Φ` is measurable. -/
theorem measurable_hawkesTruncLambda_uncurry (M : ℝ≥0) (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Measurable (Function.uncurry (hawkesTruncLambda M μ Φ)) :=
  (measurable_hawkesLambda_uncurry μ hΦ).comp (measurable_fst.prodMk
    ((measurable_window_of_measurableSet (MeasurableSet.univ.prod measurableSet_Icc)).comp
      measurable_snd))

/-- Strong predictability of `hawkesTruncLambda M μ Φ` with respect to `natFiltration`. -/
theorem isStronglyPredictable_hawkesTruncLambda (M : ℝ≥0) (μ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ) : IsStronglyPredictable natFiltration (hawkesTruncLambda M μ Φ) :=
  isStronglyPredictable_of_window_Iio (measurable_hawkesTruncLambda_uncurry M μ hΦ) fun t ω ↦ by
    rw [hawkesTruncLambda_apply, hawkesTruncLambda_apply, PointConfig.window_window,
      ← hawkesLambda_window_Iio μ Φ t (ω.window (Set.univ ×ˢ Set.Icc 0 M)),
      PointConfig.window_window]
    congr 2; ext x; simp; tauto

@[fun_prop] theorem measurable_hawkesTruncH (M : ℝ≥0) (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (t : ℝ≥0) : Measurable (hawkesTruncH M μ Φ t) :=
  (measurable_hawkesH μ hΦ t).comp
    (measurable_window_of_measurableSet (MeasurableSet.univ.prod measurableSet_Icc))

/-- Adaptedness of `hawkesTruncH M μ Φ` with respect to `natFiltration`. -/
theorem adapted_hawkesTruncH (M : ℝ≥0) (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Adapted natFiltration (hawkesTruncH M μ Φ) := fun t ↦ by
  have heq : hawkesTruncH M μ Φ t =
      (hawkesTruncH M μ Φ t) ∘ (PointConfig.window (Set.Icc 0 t ×ˢ Set.univ)) := by
    funext ω; dsimp only [Function.comp_apply]
    rw [hawkesTruncH_apply, hawkesTruncH_apply, PointConfig.window_window,
      ← hawkesH_window_Icc μ Φ t (ω.window (Set.univ ×ˢ Set.Icc 0 M)), PointConfig.window_window]
    congr 2; ext x; simp; tauto
  rw [heq]; exact (measurable_hawkesTruncH M μ hΦ t).comp (measurable_window_Icc_natFiltration t)

lemma finite_pts_window_mark_le (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    {x ∈ (ω.window (Set.univ ×ˢ Set.Icc 0 M)).pts | (0 : ℝ≥0) < x.1 ∧ x.1 ≤ t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 (ω.window (Set.univ ×ˢ Set.Icc 0 M))}.Finite :=
  (ω.finite_inter (isBounded_rectTM t M)).subset fun x hx ↦ by
    have hx' := (PointConfig.pts_window (Set.univ ×ˢ Set.Icc 0 M) ω).subset hx.1
    exact ⟨hx'.1, mem_rectTM_iff.mpr ⟨hx.2.2.1, hx'.2.2.2⟩⟩

/-- When $0 \le \mu$, `μ ≤ hawkesTruncLambda M μ Φ t ω` for every `t` and every `ω`. -/
theorem le_hawkesTruncLambda (M : ℝ≥0) {μ : ℝ} (hμ : 0 ≤ μ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    μ ≤ hawkesTruncLambda M μ Φ t ω := by
  let ωM := ω.window (Set.univ ×ˢ Set.Icc 0 M)
  have hle : ENNReal.ofReal μ ≤ hawkesLambdaENN μ Φ t ωM := ofReal_le_hawkesLambdaENN μ Φ t ωM
  have hlt : hawkesLambdaENN μ Φ t ωM < ⊤ :=
    (hawkesLambdaENN_eq_sde_and_lt_top_of_finite μ Φ
      ((finite_pts_window_mark_le M μ Φ t ω).subset fun x hx ↦
        ⟨hx.1, hx.2.1, hx.2.2.1.le, hx.2.2.2⟩)).1
  have hmono := ENNReal.toReal_mono hlt.ne hle
  rwa [ENNReal.toReal_ofReal hμ] at hmono

/-- Deterministic self-consistent intensity equation for `hawkesTruncLambda` on every
`ω : ConfigX`. -/
theorem hawkesTruncLambda_eq_sde (M : ℝ≥0) {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : ∀ u ≥ 0, 0 ≤ Φ u) (t : ℝ≥0) (ω : ConfigX) :
    hawkesTruncLambda M μ Φ t ω = μ + ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ x.1.2 ≤ M ∧
          (x.1.2 : ℝ) ≤ hawkesTruncLambda M μ Φ x.1.1 ω
        then Φ ((t : ℝ) - (x.1.1 : ℝ)) else 0 := by
  have hfin : {x ∈ (ω.window (Set.univ ×ˢ Set.Icc 0 M)).pts | (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 (ω.window (Set.univ ×ˢ Set.Icc 0 M))}.Finite :=
    (finite_pts_window_mark_le M μ Φ t ω).subset fun x hx ↦
      ⟨hx.1, hx.2.1, hx.2.2.1.le, hx.2.2.2⟩
  rw [hawkesTruncLambda_apply, hawkesLambda_eq_sde_of_finite hμ hΦ hfin,
    tsum_pts_window ω (Set.univ ×ˢ Set.Icc 0 M) (fun z ↦
      if (0 : ℝ≥0) < z.1 ∧ z.1 < t ∧
          (z.2 : ℝ) ≤ hawkesLambda μ Φ z.1 (ω.window (Set.univ ×ˢ Set.Icc 0 M))
        then Φ ((t : ℝ) - (z.1 : ℝ)) else 0)]
  congr 1; refine tsum_congr fun x ↦ ?_
  by_cases hxM : x.1.2 ≤ M
  · have hm : x.1 ∈ (Set.univ : Set ℝ≥0) ×ˢ Set.Icc (0 : ℝ≥0) M := ⟨trivial, zero_le, hxM⟩
    rw [Set.indicator_of_mem hm, ← hawkesTruncLambda_apply]; simp [hxM]
  · have hm : x.1 ∉ (Set.univ : Set ℝ≥0) ×ˢ Set.Icc (0 : ℝ≥0) M := fun h ↦ hxM h.2.2
    rw [Set.indicator_of_notMem hm]; simp [hxM]

/-- Deterministic counting equation for `hawkesTruncH` on every `ω : ConfigX`. -/
theorem hawkesTruncH_eq_sde (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    hawkesTruncH M μ Φ t ω = ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ x.1.2 ≤ M ∧
          (x.1.2 : ℝ) ≤ hawkesTruncLambda M μ Φ x.1.1 ω
        then 1 else 0 := by
  rw [hawkesTruncH_apply,
    (hawkesH_eq_sde_and_ncard_of_finite μ Φ (finite_pts_window_mark_le M μ Φ t ω)).2,
    tsum_pts_window ω (Set.univ ×ˢ Set.Icc 0 M) (fun z ↦
      if (0 : ℝ≥0) < z.1 ∧ z.1 ≤ t ∧
          (z.2 : ℝ) ≤ hawkesLambda μ Φ z.1 (ω.window (Set.univ ×ˢ Set.Icc 0 M))
        then (1 : ℝ) else 0)]
  refine tsum_congr fun x ↦ ?_
  by_cases hxM : x.1.2 ≤ M
  · have hm : x.1 ∈ (Set.univ : Set ℝ≥0) ×ˢ Set.Icc (0 : ℝ≥0) M := ⟨trivial, zero_le, hxM⟩
    rw [Set.indicator_of_mem hm, ← hawkesTruncLambda_apply]; simp [hxM]
  · have hm : x.1 ∉ (Set.univ : Set ℝ≥0) ×ˢ Set.Icc (0 : ℝ≥0) M := fun h ↦ hxM h.2.2
    rw [Set.indicator_of_notMem hm]; simp [hxM]

/-- Bounded-rectangle form of `hawkesTruncH` with truncated intensity $\lambda_s^M \wedge M$. -/
theorem hawkesTruncH_eq_tsum_rectTM (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    hawkesTruncH M μ Φ t ω = ∑' x : (ω.pts ∩ rectTM t M : Set SpaceX),
      if (0 : ℝ≥0) < x.1.1 ∧ (x.1.2 : ℝ) ≤ min (M : ℝ) (hawkesTruncLambda M μ Φ x.1.1 ω)
        then (1 : ℝ) else 0 := by
  rw [hawkesTruncH_eq_sde,
    tsum_pts_inter ω (rectTM t M) (fun z ↦
      if (0 : ℝ≥0) < z.1 ∧ (z.2 : ℝ) ≤ min (M : ℝ) (hawkesTruncLambda M μ Φ z.1 ω)
        then (1 : ℝ) else 0)]
  refine tsum_congr fun x ↦ ?_
  by_cases hrect : x.1 ∈ rectTM t M
  · rw [Set.indicator_of_mem hrect]
    have hr := mem_rectTM_iff.mp hrect
    simp [hr.1, hr.2, le_min_iff, NNReal.coe_le_coe.mpr hr.2]
  · rw [Set.indicator_of_notMem hrect]
    rw [mem_rectTM_iff] at hrect
    exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.2.2.1⟩ hrect

/-- When all points of `ω` with time $< t$ already have mark $\le M$, `hawkesTruncLambda` agrees
with `hawkesLambda`. -/
theorem hawkesTruncLambda_eq_hawkesLambda_of_pts_mark_le {M : ℝ≥0} (μ : ℝ) (Φ : ℝ → ℝ) {t : ℝ≥0}
    {ω : ConfigX} (hmark : ∀ x ∈ ω.pts, x.1 < t → x.2 ≤ M) :
    hawkesTruncLambda M μ Φ t ω = hawkesLambda μ Φ t ω := by
  rw [hawkesTruncLambda_apply, ← hawkesLambda_window_Iio μ Φ t
    (ω.window (Set.univ ×ˢ Set.Icc 0 M)), PointConfig.window_window,
    ← hawkesLambda_window_Iio μ Φ t ω]
  congr 1; ext x
  simp only [PointConfig.pts_window, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, Set.mem_Icc,
    zero_le, true_and, Set.mem_Iio, and_true]
  exact ⟨fun ⟨hx, _, hlt⟩ ↦ ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨hx, hmark x hx hlt, hlt⟩⟩

/-- Square-integrability `MemLp (hawkesTruncH M μ Φ T) 2 poissonP` for every `M, T : ℝ≥0` and
measurable `Φ`. -/
theorem memLp_hawkesTruncH_two (M : ℝ≥0) (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (T : ℝ≥0) :
    MemLp (hawkesTruncH M μ Φ T) 2 poissonP := by
  have hdom : MemLp (factorialIntTM T M 1 (fun _ ↦ 1)) 2 poissonP :=
    memLp_factorialIntTM_two T M 1 measurable_const (memLp_const 1)
  refine hdom.mono' (measurable_hawkesTruncH M μ hΦ T).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ hawkesTruncH M μ Φ T ω := hawkesH_nonneg μ Φ T _
  rw [Real.norm_of_nonneg hnn, hawkesTruncH_eq_tsum_rectTM, factorialIntTM_def]
  classical
  have _ := (ω.finite_inter (isBounded_rectTM T M)).to_subtype
  have _ := Fintype.ofFinite (ω.pts ∩ rectTM T M : Set SpaceX)
  have _ := (finite_distinctTuples_rectTM T M 1 ω).to_subtype
  have _ := Fintype.ofFinite (distinctTuples 1 (ω.pts ∩ rectTM T M))
  let e : distinctTuples 1 (ω.pts ∩ rectTM T M) ≃ (ω.pts ∩ rectTM T M : Set SpaceX) :=
    { toFun := fun x ↦ ⟨x.1 0, (mem_distinctTuples_iff.mp x.2).2 ⟨0, rfl⟩⟩
      invFun := fun y ↦ ⟨fun _ ↦ y.1, mem_distinctTuples_iff.mpr
        ⟨fun i j _ ↦ Subsingleton.elim i j, fun _ ⟨_, hz⟩ ↦ hz ▸ y.2⟩⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0])
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [e.tsum_eq (fun _ ↦ (1 : ℝ)), tsum_fintype, tsum_fintype]
  exact Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num

end Papers.arxiv_2209_01972
