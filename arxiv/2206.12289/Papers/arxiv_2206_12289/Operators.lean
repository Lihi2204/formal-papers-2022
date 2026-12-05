module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Zagour, "Mathematical modeling of
   multilane vehicular traffic by discrete kinetic theory approach", arXiv:2206.12289 (v1),
   https://arxiv.org/abs/2206.12289, DOI: https://doi.org/10.1142/S0218202523500252. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12289.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatially Homogeneous Collision Operator and Integral Estimates

This module formalizes the spatially homogeneous discrete kinetic collision operator `𝒥`, the
Banach path space `X_T = C([0, T]; 𝕄_{Ln})`, and the quadratic/Lipschitz estimates on `𝒥` and the
time-integral operator `ϕ(f)(t) = ∫_0^t 𝒥(f)(s) ds` from Mohamed Zagour (`arXiv:2206.12289v1`,
Section 4 and Section 4.1).

## Main declarations

- `HomogeneousKernel`: structural assumptions `(H1)` (non-negativity and stochasticity of the
  table of games `𝒜_{hp,r}^{i,ℓ}`) and `(H2)` (positivity and uniform upper bound of the
  encounter rate `η^ℓ`), paired with Lipschitz regularity in the macroscopic density profile.
- `clampedDensityProfile`, `clampedDensityProfile_eq_laneDensity_of_mem_Icc`: coordinate
  projection `ρ ↦ (max 0 (min 1 (ρ q)))_q` onto `[0, 1]^L`, which agrees with `laneDensity f` on
  the physical density cube `[0, 1]^L` (in particular on non-negative distributions with `‖f‖ ≤ 1`).
- `homogGain`, `homogLossRate`, `homogLoss`, `homogCollision`: clamped spatially homogeneous gain,
  loss, and net collision operators.
- `rawHomogGain`, `rawHomogLossRate`, `rawHomogLoss`, `rawHomogCollision`: exact unclamped
  spatially homogeneous gain, loss, and net collision operators matching `sn-article.tex`,
  Eq. `\label{SptialP}`, line 589 verbatim.
- `homogCollision_eq_rawHomogCollision`, `homogCollision_eq_rawHomogCollision_of_nonneg`: exact
  agreement of `homogCollision` and `rawHomogCollision` on the physical domain `[0, 1]^L`.
- `inhomogCollision_eq_rawHomogCollision_of_homogeneous`: spatially homogeneous reduction showing
  that `inhomogCollision` reduces to `rawHomogCollision` under `∂_x f = 0`, zero external action,
  and unit-mass visibility weights (`sn-article.tex`, lines 580–594).
- `homogCollision_sum_eq_zero`: algebraic conservation of total mass `∑_{ℓ, i} 𝒥_i^ℓ(f) = 0`.
- `collisionConst`, `homogCollision_norm_le_global`, `homogCollision_norm_le`,
  `homogCollision_sub_norm_le`: global quadratic norm bound `‖𝒥(f)‖ ≤ (2 * C_η) ‖f‖²` and
  bounded-ball (`‖f‖, ‖g‖ ≤ R`) quadratic/Lipschitz bounds
  `‖𝒥(f)‖ ≤ C₁(R) ‖f‖²` and `‖𝒥(f) - 𝒥(g)‖ ≤ C₁(R) (‖f‖ + ‖g‖) ‖f - g‖`
  (`sn-article.tex`, Lemma 1, line 622).
- `PathSpace`, `extendOnIcc`, `integralOp`, `integralOp_norm_le`, `integralOp_sub_norm_le`: the
  Banach space `X_T = C([0, T]; 𝕄_{Ln})` and the bounded-ball (`‖f‖_∞, ‖g‖_∞ ≤ R`) integral
  operator estimates (`sn-article.tex`, Lemma 2, line 630).

## Source correspondence

- `sn-article.tex`, Section 4 and Section 4.1 (Eq. `\label{SptialP}`, lines 580–605)
- `sn-article.tex`, Section 4.1 (Assumptions `(H1)` and `(H2)`, lines 610–612)
- `sn-article.tex`, Section 4.1 (Lemma 1 and Lemma 2, lines 621–633)

## Formalization Notes

Lemma 1 (`sn-article.tex`, line 622) and Lemma 2 (`\label{Lema3}`, line 630) require Lipschitz
continuity of `η` and `𝒜` with respect to the lane densities in addition to `(H1)`–`(H2)`,
require `(H1)`–`(H2)` on `[0, 1]^L` rather than `[0, 1/L]^L` when `ρ_0 ∈ (1/L, 1]`, and require
an explicit bounded-ball radius `R` for the Lipschitz inequalities `homogCollision_sub_norm_le`
and `integralOp_sub_norm_le` (whereas the first quadratic inequality holds globally on the clamped
operator with constant `2 * C_η`, proved in `homogCollision_norm_le_global`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2206_12289

open Filter Topology MeasureTheory intervalIntegral

/-- Structural hypotheses `(H1)` and `(H2)` (`sn-article.tex`, lines 610–612) together with
Lipschitz regularity in density for the spatially homogeneous collision kernel. -/
structure HomogeneousKernel (L n : ℕ) where
  /-- Encounter rate `η^r(ρ_r)` per unit time in lane `r`. -/
  encounter : Fin L → ℝ → ℝ
  /-- Transition probability table `𝒜_{hp,r}^{i,ℓ}(ρ)` from `(r, h)` to `(ℓ, i)` upon
  interacting with `(r, p)`. -/
  table : Fin L → Fin n → Fin n → Fin L → Fin n → (Fin L → ℝ) → ℝ
  /-- Uniform upper bound `C_η > 0` on the encounter rate (`(H2)`). -/
  encounter_bound : ℝ
  /-- Positivity of `C_η`. -/
  encounter_bound_pos : 0 < encounter_bound
  /-- Strict positivity of `η^r(ρ_r)` on `[0, 1]` (`(H2)`). -/
  encounter_pos : ∀ r : Fin L, ∀ ρ_r : ℝ, 0 ≤ ρ_r → ρ_r ≤ 1 → 0 < encounter r ρ_r
  /-- Upper bound `η^r(ρ_r) ≤ C_η` on `[0, 1]` (`(H2)`). -/
  encounter_le : ∀ r : Fin L, ∀ ρ_r : ℝ, 0 ≤ ρ_r → ρ_r ≤ 1 → encounter r ρ_r ≤ encounter_bound
  /-- Non-negativity of transition probabilities on `[0, 1]^L` (`(H1)`). -/
  table_nonneg : ∀ (r : Fin L) (h p : Fin n) (ℓ : Fin L) (i : Fin n) (ρ : Fin L → ℝ),
    (∀ q, 0 ≤ ρ q ∧ ρ q ≤ 1) → 0 ≤ table r h p ℓ i ρ
  /-- Normalization `∑_{ℓ, i} 𝒜_{hp,r}^{i,ℓ}(ρ) = 1` on `[0, 1]^L` (`(H1)`). -/
  table_sum_one : ∀ (r : Fin L) (h p : Fin n) (ρ : Fin L → ℝ),
    (∀ q, 0 ≤ ρ q ∧ ρ q ≤ 1) → ∑ ℓ : Fin L, ∑ i : Fin n, table r h p ℓ i ρ = 1
  /-- Lipschitz constant of `η^r` on `[0, 1]`. -/
  encounter_lip : ℝ
  /-- Non-negativity of `encounter_lip`. -/
  encounter_lip_nonneg : 0 ≤ encounter_lip
  /-- Lipschitz continuity of `η^r` on `[0, 1]`. -/
  encounter_lipschitz : ∀ (r : Fin L) (x y : ℝ),
    0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |encounter r x - encounter r y| ≤ encounter_lip * |x - y|
  /-- Lipschitz constant of `𝒜_{hp,r}^{i,ℓ}` with respect to the `ℓ¹` norm on `[0, 1]^L`. -/
  table_lip : ℝ
  /-- Non-negativity of `table_lip`. -/
  table_lip_nonneg : 0 ≤ table_lip
  /-- Lipschitz continuity of `𝒜_{hp,r}^{i,ℓ}` on `[0, 1]^L`. -/
  table_lipschitz : ∀ (r : Fin L) (h p : Fin n) (ℓ : Fin L) (i : Fin n) (ρ₁ ρ₂ : Fin L → ℝ),
    (∀ q, 0 ≤ ρ₁ q ∧ ρ₁ q ≤ 1) → (∀ q, 0 ≤ ρ₂ q ∧ ρ₂ q ≤ 1) →
    |table r h p ℓ i ρ₁ - table r h p ℓ i ρ₂| ≤ table_lip * ∑ q : Fin L, |ρ₁ q - ρ₂ q|

lemma HomogeneousKernel.table_le_one {L n : ℕ} (K : HomogeneousKernel L n)
    (r : Fin L) (h p : Fin n) (ℓ : Fin L) (i : Fin n) (ρ : Fin L → ℝ)
    (hρ : ∀ q, 0 ≤ ρ q ∧ ρ q ≤ 1) :
    K.table r h p ℓ i ρ ≤ 1 := by
  have h1 : K.table r h p ℓ i ρ ≤ ∑ j : Fin n, K.table r h p ℓ j ρ :=
    Finset.single_le_sum (f := fun j ↦ K.table r h p ℓ j ρ)
      (fun j _ ↦ K.table_nonneg r h p ℓ j ρ hρ) (Finset.mem_univ i)
  have h2 : ∑ j : Fin n, K.table r h p ℓ j ρ ≤ ∑ m : Fin L, ∑ j : Fin n, K.table r h p m j ρ :=
    Finset.single_le_sum (f := fun m ↦ ∑ j : Fin n, K.table r h p m j ρ)
      (fun m _ ↦ Finset.sum_nonneg fun j _ ↦ K.table_nonneg r h p m j ρ hρ) (Finset.mem_univ ℓ)
  rw [← K.table_sum_one r h p ρ hρ]
  exact h1.trans h2

/-- Coordinate projection of the lane density vector `ρ(f)` onto `[0, 1]^L`. -/
def clampedDensityProfile {L n : ℕ} (f : StateSpace L n) (q : Fin L) : ℝ :=
  max 0 (min 1 (laneDensity f q))

lemma clampedDensityProfile_mem_Icc {L n : ℕ} (f : StateSpace L n) (q : Fin L) :
    0 ≤ clampedDensityProfile f q ∧ clampedDensityProfile f q ≤ 1 := by
  unfold clampedDensityProfile
  refine ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

lemma clampedDensityProfile_eq_laneDensity {L n : ℕ} {f : StateSpace L n}
    (hf : IsNonneg f) (hnorm : ‖f‖ ≤ 1) (q : Fin L) :
    clampedDensityProfile f q = laneDensity f q := by
  have h0 : 0 ≤ laneDensity f q := laneDensity_nonneg hf q
  have h1 : laneDensity f q ≤ 1 := by
    calc laneDensity f q ≤ |laneDensity f q| := le_abs_self _
      _ ≤ ‖f‖ := abs_laneDensity_le_norm f q
      _ ≤ 1 := hnorm
  unfold clampedDensityProfile
  rw [min_eq_right h1, max_eq_right h0]

/-- On any distribution whose lane densities lie in `[0, 1]`, the clamped density profile agrees
identically with `laneDensity f`. -/
lemma clampedDensityProfile_eq_laneDensity_of_mem_Icc {L n : ℕ} {f : StateSpace L n}
    (hf : ∀ q : Fin L, 0 ≤ laneDensity f q ∧ laneDensity f q ≤ 1) (q : Fin L) :
    clampedDensityProfile f q = laneDensity f q := by
  unfold clampedDensityProfile
  rw [min_eq_right (hf q).2, max_eq_right (hf q).1]

lemma abs_clampedDensityProfile_sub_le {L n : ℕ} (f g : StateSpace L n) (q : Fin L) :
    |clampedDensityProfile f q - clampedDensityProfile g q| ≤ ‖f - g‖ := by
  have hclamp : |max (0 : ℝ) (min 1 (laneDensity f q)) - max 0 (min 1 (laneDensity g q))| ≤
      |laneDensity f q - laneDensity g q| := by
    set a := laneDensity f q
    set b := laneDensity g q
    have h1 : |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
      rw [abs_sub_le_iff]
      rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
        simp only [min_eq_left, min_eq_right, *] <;>
        constructor <;>
        linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have h2 : |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
      set u := min (1 : ℝ) a
      set v := min (1 : ℝ) b
      rw [abs_sub_le_iff]
      rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
        simp only [max_eq_left, max_eq_right, *] <;>
        constructor <;>
        linarith [le_abs_self (u - v), neg_le_abs (u - v)]
    exact h2.trans h1
  exact hclamp.trans (abs_laneDensity_sub_le_norm f g q)

/-- Spatially homogeneous gain term `𝒢_i^ℓ(f)` (`sn-article.tex`, Eq. `\label{SptialP}`). -/
def homogGain {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) : StateSpace L n :=
  WithLp.toLp 1 fun p : Fin L × Fin n ↦
    ∑ r : Fin L, K.encounter r (clampedDensityProfile f r) *
      ∑ h : Fin n, ∑ q : Fin n,
        K.table r h q p.1 p.2 (clampedDensityProfile f) * f (r, h) * f (r, q)

lemma homogGain_apply {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n)
    (ℓ : Fin L) (i : Fin n) :
    homogGain K f (ℓ, i) =
      ∑ r : Fin L, K.encounter r (clampedDensityProfile f r) *
        ∑ h : Fin n, ∑ q : Fin n,
          K.table r h q ℓ i (clampedDensityProfile f) * f (r, h) * f (r, q) :=
  rfl

lemma homogGain_nonneg {L n : ℕ} (K : HomogeneousKernel L n) {f : StateSpace L n}
    (hf : IsNonneg f) : IsNonneg (homogGain K f) := by
  intro ℓ i
  rw [homogGain_apply]
  refine Finset.sum_nonneg fun r _ ↦ mul_nonneg ?_ ?_
  · exact (K.encounter_pos r _ (clampedDensityProfile_mem_Icc f r).1
      (clampedDensityProfile_mem_Icc f r).2).le
  · refine Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
    refine mul_nonneg (mul_nonneg ?_ (hf r h)) (hf r q)
    exact K.table_nonneg r h q ℓ i _ (clampedDensityProfile_mem_Icc f)

/-- Spatially homogeneous loss rate `L^ℓ(f) = η^ℓ[ρ_ℓ] ρ_ℓ` in lane `ℓ`
(`sn-article.tex`, Eq. `\label{*}`). -/
def homogLossRate {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) (ℓ : Fin L) : ℝ :=
  K.encounter ℓ (clampedDensityProfile f ℓ) * laneDensity f ℓ

lemma homogLossRate_def {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) (ℓ : Fin L) :
    homogLossRate K f ℓ = K.encounter ℓ (clampedDensityProfile f ℓ) * laneDensity f ℓ :=
  rfl

lemma homogLossRate_nonneg {L n : ℕ} (K : HomogeneousKernel L n) {f : StateSpace L n}
    (hf : IsNonneg f) (ℓ : Fin L) :
    0 ≤ homogLossRate K f ℓ :=
  mul_nonneg (K.encounter_pos ℓ _ (clampedDensityProfile_mem_Icc f ℓ).1
    (clampedDensityProfile_mem_Icc f ℓ).2).le (laneDensity_nonneg hf ℓ)

/-- Spatially homogeneous loss vector `(L^ℓ(f) f_i^ℓ)_{ℓ, i}`. -/
def homogLoss {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) : StateSpace L n :=
  WithLp.toLp 1 fun p : Fin L × Fin n ↦ homogLossRate K f p.1 * f p

lemma homogLoss_apply {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n)
    (ℓ : Fin L) (i : Fin n) :
    homogLoss K f (ℓ, i) = homogLossRate K f ℓ * f (ℓ, i) :=
  rfl

/-- Full spatially homogeneous nonlinear collision operator `𝒥(f) = 𝒢(f) - ℒ(f)`
(`sn-article.tex`, line 621). -/
def homogCollision {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) : StateSpace L n :=
  homogGain K f - homogLoss K f

lemma homogCollision_def {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) :
    homogCollision K f = homogGain K f - homogLoss K f :=
  rfl

lemma homogCollision_apply {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n)
    (ℓ : Fin L) (i : Fin n) :
    homogCollision K f (ℓ, i) = homogGain K f (ℓ, i) - homogLoss K f (ℓ, i) :=
  rfl

/-- Exact unclamped spatially homogeneous gain term `𝒢_i^ℓ(f)` evaluated directly at
`laneDensity f` (`sn-article.tex`, Eq. `\label{SptialP}`, line 589). -/
def rawHomogGain {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) : StateSpace L n :=
  WithLp.toLp 1 fun p : Fin L × Fin n ↦
    ∑ r : Fin L, K.encounter r (laneDensity f r) *
      ∑ h : Fin n, ∑ q : Fin n,
        K.table r h q p.1 p.2 (laneDensity f) * f (r, h) * f (r, q)

lemma rawHomogGain_apply {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n)
    (ℓ : Fin L) (i : Fin n) :
    rawHomogGain K f (ℓ, i) =
      ∑ r : Fin L, K.encounter r (laneDensity f r) *
        ∑ h : Fin n, ∑ q : Fin n,
          K.table r h q ℓ i (laneDensity f) * f (r, h) * f (r, q) :=
  rfl

/-- Exact unclamped spatially homogeneous loss rate `η^ℓ[ρ_ℓ] ρ_ℓ` in lane `ℓ`
(`sn-article.tex`, Eq. `\label{SptialP}`, line 589). -/
def rawHomogLossRate {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) (ℓ : Fin L) : ℝ :=
  K.encounter ℓ (laneDensity f ℓ) * laneDensity f ℓ

lemma rawHomogLossRate_def {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n)
    (ℓ : Fin L) :
    rawHomogLossRate K f ℓ = K.encounter ℓ (laneDensity f ℓ) * laneDensity f ℓ :=
  rfl

/-- Exact unclamped spatially homogeneous loss vector `(η^ℓ[ρ_ℓ] ρ_ℓ f_i^ℓ)_{ℓ, i}`. -/
def rawHomogLoss {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) : StateSpace L n :=
  WithLp.toLp 1 fun p : Fin L × Fin n ↦ rawHomogLossRate K f p.1 * f p

lemma rawHomogLoss_apply {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n)
    (ℓ : Fin L) (i : Fin n) :
    rawHomogLoss K f (ℓ, i) = rawHomogLossRate K f ℓ * f (ℓ, i) :=
  rfl

/-- Exact unclamped spatially homogeneous collision operator `𝒥(f) = 𝒢(f) - ℒ(f)` matching
`sn-article.tex`, Eq. `\label{SptialP}`, line 589 verbatim without density clamping. -/
def rawHomogCollision {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) :
    StateSpace L n :=
  rawHomogGain K f - rawHomogLoss K f

lemma rawHomogCollision_def {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) :
    rawHomogCollision K f = rawHomogGain K f - rawHomogLoss K f :=
  rfl

lemma rawHomogCollision_apply {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n)
    (ℓ : Fin L) (i : Fin n) :
    rawHomogCollision K f (ℓ, i) = rawHomogGain K f (ℓ, i) - rawHomogLoss K f (ℓ, i) :=
  rfl

/-- On the physical density cube `[0, 1]^L`, the clamped collision operator `homogCollision`
agrees identically with the exact unclamped operator `rawHomogCollision`. -/
theorem homogCollision_eq_rawHomogCollision {L n : ℕ} (K : HomogeneousKernel L n)
    {f : StateSpace L n} (hf : ∀ q : Fin L, 0 ≤ laneDensity f q ∧ laneDensity f q ≤ 1) :
    homogCollision K f = rawHomogCollision K f := by
  have hρ : clampedDensityProfile f = laneDensity f :=
    funext fun q ↦ clampedDensityProfile_eq_laneDensity_of_mem_Icc hf q
  ext ⟨ℓ, i⟩
  simp only [homogCollision_apply, rawHomogCollision_apply, homogGain_apply, rawHomogGain_apply,
    homogLoss_apply, rawHomogLoss_apply, homogLossRate_def, rawHomogLossRate_def, hρ]

/-- For every non-negative distribution `f` with `‖f‖ ≤ 1`, the clamped collision operator
`homogCollision` agrees identically with the exact unclamped operator `rawHomogCollision`. -/
theorem homogCollision_eq_rawHomogCollision_of_nonneg {L n : ℕ} (K : HomogeneousKernel L n)
    {f : StateSpace L n} (hf : IsNonneg f) (hnorm : ‖f‖ ≤ 1) :
    homogCollision K f = rawHomogCollision K f :=
  homogCollision_eq_rawHomogCollision K fun q ↦
    ⟨laneDensity_nonneg hf q, (le_abs_self _).trans ((abs_laneDensity_le_norm f q).trans hnorm)⟩

/-- Spatially homogeneous reduction (`sn-article.tex`, Section 4, lines 580–594): when the
distribution `f` is independent of `x` (`∂_x f = 0`, so `ρ*_r = ρ_r`), the external action vanishes
(`μ = 0`), and the visibility weights satisfy `∫_x^{x + ξ(x)} ω^r(x, x*) dx* = 1`, the
inhomogeneous collision operator `inhomogCollision` reduces verbatim to `rawHomogCollision`. -/
theorem inhomogCollision_eq_rawHomogCollision_of_homogeneous {L n : ℕ}
    (K : HomogeneousKernel L n) (ω : Fin L → ℝ → ℝ → ℝ) (ξ : ℝ → ℝ)
    (f : ℝ → StateSpace L n) (t x : ℝ) (ℓ : Fin L) (i : Fin n)
    (hω : ∀ r : Fin L, (∫ xStar in x..(x + ξ x), ω r x xStar) = 1) :
    inhomogCollision K.encounter K.table ω ξ (fun _ _ ↦ 0) (fun _ ↦ 0)
      (fun s _ r ↦ perceivedDensity L (laneDensity (f s) r) 0) (fun s _ ↦ f s) t x ℓ i =
      rawHomogCollision K (f t) (ℓ, i) := by
  have hgain :
      inhomogGain K.encounter K.table ω ξ
        (fun s _ r ↦ perceivedDensity L (laneDensity (f s) r) 0) (fun s _ ↦ f s) t x ℓ i =
      rawHomogGain K (f t) (ℓ, i) := by
    rw [inhomogGain_def, rawHomogGain_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [perceivedDensity_zero_grad]
    rw [intervalIntegral.integral_const_mul, hω r, mul_one]
    ring
  have hloss :
      f t (ℓ, i) *
        inhomogLoss K.encounter ω ξ
          (fun s _ r ↦ perceivedDensity L (laneDensity (f s) r) 0) (fun s _ ↦ f s) t x ℓ =
      rawHomogLoss K (f t) (ℓ, i) := by
    rw [inhomogLoss_def, rawHomogLoss_apply, rawHomogLossRate_def]
    simp only [perceivedDensity_zero_grad]
    rw [intervalIntegral.integral_const_mul, hω ℓ, mul_one, mul_comm]
  have hext :
      inhomogExternalAction (fun _ _ ↦ 0) (fun _ ↦ 0)
        (fun s _ r ↦ perceivedDensity L (laneDensity (f s) r) 0) (fun s _ ↦ f s) t x ℓ i = 0 := by
    rw [inhomogExternalAction_def]
    ring
  rw [inhomogCollision_def, hgain, hloss, hext, add_zero, rawHomogCollision_apply]

private lemma sum_table_weighted {L n : ℕ} (K : HomogeneousKernel L n)
    (ρ : Fin L → ℝ) (hρ : ∀ q, 0 ≤ ρ q ∧ ρ q ≤ 1)
    (w : Fin L → Fin n → Fin n → ℝ) :
    (∑ ℓ : Fin L, ∑ i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
      K.table r h q ℓ i ρ * w r h q) =
    ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n, w r h q := by
  have step1 : (∑ ℓ : Fin L, ∑ i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
      K.table r h q ℓ i ρ * w r h q) =
      ∑ r : Fin L, ∑ ℓ : Fin L, ∑ i : Fin n, ∑ h : Fin n, ∑ q : Fin n,
        K.table r h q ℓ i ρ * w r h q := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm (β := ℝ), Finset.sum_comm (β := ℝ)]
  rw [step1]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have step2 : (∑ ℓ : Fin L, ∑ i : Fin n, ∑ h : Fin n, ∑ q : Fin n,
      K.table r h q ℓ i ρ * w r h q) =
      ∑ h : Fin n, ∑ ℓ : Fin L, ∑ i : Fin n, ∑ q : Fin n,
        K.table r h q ℓ i ρ * w r h q := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm (β := ℝ), Finset.sum_comm (β := ℝ)]
  rw [step2]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have step3 : (∑ ℓ : Fin L, ∑ i : Fin n, ∑ q : Fin n,
      K.table r h q ℓ i ρ * w r h q) =
      ∑ q : Fin n, ∑ ℓ : Fin L, ∑ i : Fin n,
        K.table r h q ℓ i ρ * w r h q := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm (β := ℝ), Finset.sum_comm (β := ℝ)]
  rw [step3]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h1 : (∑ ℓ : Fin L, ∑ i : Fin n, K.table r h q ℓ i ρ * w r h q) =
      (∑ ℓ : Fin L, ∑ i : Fin n, K.table r h q ℓ i ρ) * w r h q := by
    rw [Finset.sum_congr rfl fun ℓ _ ↦ (Finset.sum_mul _ _ _).symm, ← Finset.sum_mul]
  rw [h1, K.table_sum_one r h q ρ hρ, one_mul]

/-- Algebraic mass conservation identity `∑_{ℓ, i} 𝒥_i^ℓ(f) = 0` (`sn-article.tex`, line 594). -/
theorem homogCollision_sum_eq_zero {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) :
    ∑ ℓ : Fin L, ∑ i : Fin n, homogCollision K f (ℓ, i) = 0 := by
  have hgain : ∑ ℓ : Fin L, ∑ i : Fin n, homogGain K f (ℓ, i) =
      ∑ r : Fin L, K.encounter r (clampedDensityProfile f r) *
        (laneDensity f r * laneDensity f r) := by
    have hexp : (∑ ℓ : Fin L, ∑ i : Fin n, homogGain K f (ℓ, i)) =
        ∑ ℓ : Fin L, ∑ i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
          K.table r h q ℓ i (clampedDensityProfile f) *
            (K.encounter r (clampedDensityProfile f r) * f (r, h) * f (r, q)) := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [homogGain_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hexp, sum_table_weighted K _ (clampedDensityProfile_mem_Icc f)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← laneDensity_def]
  have hloss : ∑ ℓ : Fin L, ∑ i : Fin n, homogLoss K f (ℓ, i) =
      ∑ ℓ : Fin L, K.encounter ℓ (clampedDensityProfile f ℓ) *
        (laneDensity f ℓ * laneDensity f ℓ) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp_rw [homogLoss_apply, homogLossRate, ← Finset.mul_sum, laneDensity_def, mul_assoc]
  simp only [homogCollision_apply, Finset.sum_sub_distrib, hgain, hloss, sub_self]

private lemma sum_lane_abs_sq_le_norm_sq {L n : ℕ} (f : StateSpace L n) :
    ∑ r : Fin L, (∑ h : Fin n, |f (r, h)|) * (∑ q : Fin n, |f (r, q)|) ≤ ‖f‖ ^ 2 := by
  have hnonneg : ∀ r : Fin L, 0 ≤ ∑ h : Fin n, |f (r, h)| :=
    fun r ↦ Finset.sum_nonneg fun h _ ↦ abs_nonneg _
  have hle : ∀ r : Fin L, ∑ h : Fin n, |f (r, h)| ≤ ‖f‖ := by
    intro r
    rw [stateSpace_norm_eq_sum]
    exact Finset.single_le_sum (f := fun m ↦ ∑ h : Fin n, |f (m, h)|)
      (fun m _ ↦ hnonneg m) (Finset.mem_univ r)
  calc ∑ r : Fin L, (∑ h : Fin n, |f (r, h)|) * (∑ q : Fin n, |f (r, q)|)
      ≤ ∑ r : Fin L, (∑ h : Fin n, |f (r, h)|) * ‖f‖ :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hle r) (hnonneg r)
    _ = (∑ r : Fin L, ∑ h : Fin n, |f (r, h)|) * ‖f‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖f‖ * ‖f‖ := by rw [stateSpace_norm_eq_sum]
    _ = ‖f‖ ^ 2 := (sq _).symm

/-- Quadratic upper bound `‖𝒢(f)‖ ≤ C_η ‖f‖²` on the gain operator. -/
lemma homogGain_norm_le {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) :
    ‖homogGain K f‖ ≤ K.encounter_bound * ‖f‖ ^ 2 := by
  rw [stateSpace_norm_eq_sum]
  have hρ := clampedDensityProfile_mem_Icc f
  have hstep1 : ∑ ℓ : Fin L, ∑ i : Fin n, |homogGain K f (ℓ, i)| ≤
      ∑ ℓ : Fin L, ∑ i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
        K.table r h q ℓ i (clampedDensityProfile f) *
          (K.encounter r (clampedDensityProfile f r) * |f (r, h)| * |f (r, q)|) := by
    refine Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    rw [homogGain_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    have hη_pos := K.encounter_pos r _ (hρ r).1 (hρ r).2
    rw [abs_mul, abs_of_pos hη_pos]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hη_pos.le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hη_pos.le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (K.table_nonneg r h q ℓ i _ hρ)]
    exact le_of_eq (by ring)
  rw [sum_table_weighted K _ hρ] at hstep1
  calc ∑ ℓ : Fin L, ∑ i : Fin n, |homogGain K f (ℓ, i)|
      ≤ ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
          K.encounter r (clampedDensityProfile f r) * |f (r, h)| * |f (r, q)| := hstep1
    _ ≤ ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
          K.encounter_bound * |f (r, h)| * |f (r, q)| := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun h _ ↦
          Finset.sum_le_sum fun q _ ↦ ?_
        have h1 := K.encounter_le r _ (hρ r).1 (hρ r).2
        gcongr
    _ = K.encounter_bound *
          ∑ r : Fin L, (∑ h : Fin n, |f (r, h)|) * (∑ q : Fin n, |f (r, q)|) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ K.encounter_bound * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_lane_abs_sq_le_norm_sq f) K.encounter_bound_pos.le

/-- Quadratic upper bound `‖ℒ(f)‖ ≤ C_η ‖f‖²` on the loss operator. -/
lemma homogLoss_norm_le {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) :
    ‖homogLoss K f‖ ≤ K.encounter_bound * ‖f‖ ^ 2 := by
  rw [stateSpace_norm_eq_sum]
  have hρ := clampedDensityProfile_mem_Icc f
  calc ∑ ℓ : Fin L, ∑ i : Fin n, |homogLoss K f (ℓ, i)|
      = ∑ ℓ : Fin L, K.encounter ℓ (clampedDensityProfile f ℓ) *
          |laneDensity f ℓ| * ∑ i : Fin n, |f (ℓ, i)| := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        simp_rw [homogLoss_apply, homogLossRate, abs_mul,
          abs_of_pos (K.encounter_pos ℓ _ (hρ ℓ).1 (hρ ℓ).2), ← Finset.mul_sum]
    _ ≤ ∑ ℓ : Fin L, K.encounter_bound *
          ((∑ h : Fin n, |f (ℓ, h)|) * (∑ i : Fin n, |f (ℓ, i)|)) := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        have h1 : K.encounter ℓ (clampedDensityProfile f ℓ) * |laneDensity f ℓ| ≤
            K.encounter_bound * ∑ h : Fin n, |f (ℓ, h)| :=
          mul_le_mul (K.encounter_le ℓ _ (hρ ℓ).1 (hρ ℓ).2)
            (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) K.encounter_bound_pos.le
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    _ = K.encounter_bound *
          ∑ ℓ : Fin L, (∑ h : Fin n, |f (ℓ, h)|) * (∑ i : Fin n, |f (ℓ, i)|) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ K.encounter_bound * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_lane_abs_sq_le_norm_sq f) K.encounter_bound_pos.le

/-- Explicit quadratic and local Lipschitz constant `C₁(L, n, K, R) > 0` for the collision
operator `𝒥` on a ball of radius `R` (`sn-article.tex`, Lemma 1, line 622; see
`README.md#formalization-notes`). -/
def collisionConst (L n : ℕ) (K : HomogeneousKernel L n) (R : ℝ) : ℝ :=
  2 * K.encounter_bound +
    (2 * K.encounter_lip + (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip) * max R 0

lemma collisionConst_def (L n : ℕ) (K : HomogeneousKernel L n) (R : ℝ) :
    collisionConst L n K R =
      2 * K.encounter_bound +
        (2 * K.encounter_lip +
          (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip) * max R 0 :=
  rfl

lemma collisionConst_pos (L n : ℕ) (K : HomogeneousKernel L n) (R : ℝ) :
    0 < collisionConst L n K R := by
  unfold collisionConst
  have ha := K.encounter_lip_nonneg
  have hb := K.encounter_bound_pos
  have hc := K.table_lip_nonneg
  positivity

/-- Global (`R`-independent) first inequality of Lemma 1 (`sn-article.tex`, line 624):
`‖𝒥(f)‖ ≤ (2 * C_η) ‖f‖²` on the clamped collision operator `homogCollision`. -/
theorem homogCollision_norm_le_global {L n : ℕ} (K : HomogeneousKernel L n)
    (f : StateSpace L n) :
    ‖homogCollision K f‖ ≤ (2 * K.encounter_bound) * ‖f‖ ^ 2 := by
  calc ‖homogCollision K f‖
      = ‖homogGain K f - homogLoss K f‖ := rfl
    _ ≤ ‖homogGain K f‖ + ‖homogLoss K f‖ := norm_sub_le _ _
    _ ≤ K.encounter_bound * ‖f‖ ^ 2 + K.encounter_bound * ‖f‖ ^ 2 :=
        add_le_add (homogGain_norm_le K f) (homogLoss_norm_le K f)
    _ = (2 * K.encounter_bound) * ‖f‖ ^ 2 := by ring

/-- First inequality of Lemma 1 (`sn-article.tex`, line 624): `‖𝒥(f)‖ ≤ C₁(R) ‖f‖²`
(see also `homogCollision_norm_le_global` for the `R`-independent constant `2 * C_η` and
`README.md#formalization-notes`). -/
theorem homogCollision_norm_le {L n : ℕ} (K : HomogeneousKernel L n) (R : ℝ) (f : StateSpace L n) :
    ‖homogCollision K f‖ ≤ collisionConst L n K R * ‖f‖ ^ 2 := by
  have h2e : 2 * K.encounter_bound ≤ collisionConst L n K R := by
    unfold collisionConst
    have ha := K.encounter_lip_nonneg
    have hb := K.encounter_bound_pos.le
    have hc := K.table_lip_nonneg
    have hnonneg : 0 ≤ (2 * K.encounter_lip +
        (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip) * max R 0 := by positivity
    linarith
  calc ‖homogCollision K f‖
      = ‖homogGain K f - homogLoss K f‖ := rfl
    _ ≤ ‖homogGain K f‖ + ‖homogLoss K f‖ := norm_sub_le _ _
    _ ≤ K.encounter_bound * ‖f‖ ^ 2 + K.encounter_bound * ‖f‖ ^ 2 :=
        add_le_add (homogGain_norm_le K f) (homogLoss_norm_le K f)
    _ = (2 * K.encounter_bound) * ‖f‖ ^ 2 := by ring
    _ ≤ collisionConst L n K R * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2e (sq_nonneg _)

/-- Local Lipschitz bound on the gain operator `𝒢(f) - 𝒢(g)` for `‖f‖, ‖g‖ ≤ R`. -/
lemma homogGain_sub_norm_le {L n : ℕ} (K : HomogeneousKernel L n) {R : ℝ}
    {f g : StateSpace L n} (hf : ‖f‖ ≤ R) (_hg : ‖g‖ ≤ R) :
    ‖homogGain K f - homogGain K g‖ ≤
      (K.encounter_lip + (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip) *
        max R 0 * (‖f‖ + ‖g‖) * ‖f - g‖ +
      K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖ := by
  have hR : max R 0 = R := max_eq_left ((norm_nonneg f).trans hf)
  have hKpos := K.encounter_bound_pos.le
  have hKlip := K.encounter_lip_nonneg
  have hTlip := K.table_lip_nonneg
  rw [hR, stateSpace_norm_eq_sum]
  have hρf := clampedDensityProfile_mem_Icc f
  have hρg := clampedDensityProfile_mem_Icc g
  have hdiff_ρ_sum : ∑ q : Fin L, |clampedDensityProfile f q - clampedDensityProfile g q| ≤
      (L : ℝ) * ‖f - g‖ := by
    calc ∑ q : Fin L, |clampedDensityProfile f q - clampedDensityProfile g q|
        ≤ ∑ _q : Fin L, ‖f - g‖ :=
          Finset.sum_le_sum fun q _ ↦ abs_clampedDensityProfile_sub_le f g q
      _ = (L : ℝ) * ‖f - g‖ := by simp
  have hterm : ∀ (ℓ : Fin L) (i : Fin n),
      |(homogGain K f - homogGain K g) (ℓ, i)| ≤
        ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
          (K.table r h q ℓ i (clampedDensityProfile f) *
            (|K.encounter r (clampedDensityProfile f r) -
              K.encounter r (clampedDensityProfile g r)| * |f (r, h)| * |f (r, q)|) +
          K.encounter r (clampedDensityProfile g r) *
            |K.table r h q ℓ i (clampedDensityProfile f) -
              K.table r h q ℓ i (clampedDensityProfile g)| * |f (r, h)| * |f (r, q)| +
          K.table r h q ℓ i (clampedDensityProfile g) *
            (K.encounter r (clampedDensityProfile g r) *
              (|f (r, h) - g (r, h)| * |f (r, q)| + |g (r, h)| * |f (r, q) - g (r, q)|))) := by
    intro ℓ i
    change |homogGain K f (ℓ, i) - homogGain K g (ℓ, i)| ≤ _
    simp only [homogGain_apply, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    set ηf := K.encounter r (clampedDensityProfile f r)
    set ηg := K.encounter r (clampedDensityProfile g r)
    have hηg_pos : 0 ≤ ηg := (K.encounter_pos r _ (hρg r).1 (hρg r).2).le
    have hsplit :
        ηf * (∑ h : Fin n, ∑ q : Fin n,
          K.table r h q ℓ i (clampedDensityProfile f) * f (r, h) * f (r, q)) -
        ηg * (∑ h : Fin n, ∑ q : Fin n,
          K.table r h q ℓ i (clampedDensityProfile g) * g (r, h) * g (r, q)) =
        ∑ h : Fin n, ∑ q : Fin n,
          (ηf * (K.table r h q ℓ i (clampedDensityProfile f) * f (r, h) * f (r, q)) -
            ηg * (K.table r h q ℓ i (clampedDensityProfile g) * g (r, h) * g (r, q))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hsplit]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    set Af := K.table r h q ℓ i (clampedDensityProfile f)
    set Ag := K.table r h q ℓ i (clampedDensityProfile g)
    have hAf_nn : 0 ≤ Af := K.table_nonneg r h q ℓ i _ hρf
    have hAg_nn : 0 ≤ Ag := K.table_nonneg r h q ℓ i _ hρg
    have hid : ηf * (Af * f (r, h) * f (r, q)) - ηg * (Ag * g (r, h) * g (r, q)) =
        Af * ((ηf - ηg) * f (r, h) * f (r, q)) +
        ηg * (Af - Ag) * f (r, h) * f (r, q) +
        Ag * (ηg * ((f (r, h) - g (r, h)) * f (r, q) + g (r, h) * (f (r, q) - g (r, q)))) := by
      ring
    rw [hid]
    calc |Af * ((ηf - ηg) * f (r, h) * f (r, q)) +
          ηg * (Af - Ag) * f (r, h) * f (r, q) +
          Ag * (ηg * ((f (r, h) - g (r, h)) * f (r, q) + g (r, h) * (f (r, q) - g (r, q))))|
        ≤ |Af * ((ηf - ηg) * f (r, h) * f (r, q))| +
          |ηg * (Af - Ag) * f (r, h) * f (r, q)| +
          |Ag * (ηg * ((f (r, h) - g (r, h)) * f (r, q) + g (r, h) * (f (r, q) - g (r, q))))| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = Af * (|ηf - ηg| * |f (r, h)| * |f (r, q)|) +
          ηg * |Af - Ag| * |f (r, h)| * |f (r, q)| +
          Ag * (ηg * |(f (r, h) - g (r, h)) * f (r, q) + g (r, h) * (f (r, q) - g (r, q))|) := by
          simp only [abs_mul, abs_of_nonneg hAf_nn, abs_of_nonneg hηg_pos, abs_of_nonneg hAg_nn]
      _ ≤ Af * (|ηf - ηg| * |f (r, h)| * |f (r, q)|) +
          ηg * |Af - Ag| * |f (r, h)| * |f (r, q)| +
          Ag * (ηg * (|f (r, h) - g (r, h)| * |f (r, q)| +
            |g (r, h)| * |f (r, q) - g (r, q)|)) := by
          gcongr
          calc |(f (r, h) - g (r, h)) * f (r, q) + g (r, h) * (f (r, q) - g (r, q))|
              ≤ |(f (r, h) - g (r, h)) * f (r, q)| + |g (r, h) * (f (r, q) - g (r, q))| :=
                abs_add_le _ _
            _ = |f (r, h) - g (r, h)| * |f (r, q)| + |g (r, h)| * |f (r, q) - g (r, q)| := by
                simp only [abs_mul]
  have hsq : ‖f‖ ^ 2 ≤ R * (‖f‖ + ‖g‖) := by
    nlinarith [norm_nonneg f, norm_nonneg g]
  have hpiece1 : ∑ ℓ : Fin L, ∑ i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
      K.table r h q ℓ i (clampedDensityProfile f) *
        (|K.encounter r (clampedDensityProfile f r) -
          K.encounter r (clampedDensityProfile g r)| * |f (r, h)| * |f (r, q)|) ≤
      K.encounter_lip * R * (‖f‖ + ‖g‖) * ‖f - g‖ := by
    rw [sum_table_weighted K _ hρf]
    calc ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
          |K.encounter r (clampedDensityProfile f r) - K.encounter r (clampedDensityProfile g r)| *
            |f (r, h)| * |f (r, q)|
        ≤ ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
            (K.encounter_lip * ‖f - g‖) * |f (r, h)| * |f (r, q)| := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun h _ ↦
            Finset.sum_le_sum fun q _ ↦ ?_
          have hlip_r : |K.encounter r (clampedDensityProfile f r) -
              K.encounter r (clampedDensityProfile g r)| ≤ K.encounter_lip * ‖f - g‖ :=
            (K.encounter_lipschitz r _ _ (hρf r).1 (hρf r).2 (hρg r).1 (hρg r).2).trans
              (mul_le_mul_of_nonneg_left (abs_clampedDensityProfile_sub_le f g r) hKlip)
          gcongr
      _ = K.encounter_lip * ‖f - g‖ *
            ∑ r : Fin L, (∑ h : Fin n, |f (r, h)|) * (∑ q : Fin n, |f (r, q)|) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ K.encounter_lip * ‖f - g‖ * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_lane_abs_sq_le_norm_sq f) (by positivity)
      _ ≤ K.encounter_lip * ‖f - g‖ * (R * (‖f‖ + ‖g‖)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = K.encounter_lip * R * (‖f‖ + ‖g‖) * ‖f - g‖ := by ring
  have hpiece2 : ∑ ℓ : Fin L, ∑ i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
      K.encounter r (clampedDensityProfile g r) *
        |K.table r h q ℓ i (clampedDensityProfile f) -
          K.table r h q ℓ i (clampedDensityProfile g)| * |f (r, h)| * |f (r, q)| ≤
      (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip * R * (‖f‖ + ‖g‖) * ‖f - g‖ := by
    calc ∑ ℓ : Fin L, ∑ i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
          K.encounter r (clampedDensityProfile g r) *
            |K.table r h q ℓ i (clampedDensityProfile f) -
              K.table r h q ℓ i (clampedDensityProfile g)| * |f (r, h)| * |f (r, q)|
        ≤ ∑ _ℓ : Fin L, ∑ _i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
            K.encounter_bound * (K.table_lip * ((L : ℝ) * ‖f - g‖)) * |f (r, h)| * |f (r, q)| := by
          refine Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          have h1 := K.encounter_le r _ (hρg r).1 (hρg r).2
          have h2 : |K.table r h q ℓ i (clampedDensityProfile f) -
              K.table r h q ℓ i (clampedDensityProfile g)| ≤
              K.table_lip * ((L : ℝ) * ‖f - g‖) :=
            (K.table_lipschitz r h q ℓ i _ _ hρf hρg).trans
              (mul_le_mul_of_nonneg_left hdiff_ρ_sum hTlip)
          gcongr
      _ = (L : ℝ) * (n : ℝ) * (K.encounter_bound * (K.table_lip * ((L : ℝ) * ‖f - g‖))) *
            ∑ r : Fin L, (∑ h : Fin n, |f (r, h)|) * (∑ q : Fin n, |f (r, q)|) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (L : ℝ) * (n : ℝ) * (K.encounter_bound * (K.table_lip * ((L : ℝ) * ‖f - g‖))) *
            ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_lane_abs_sq_le_norm_sq f) (by positivity)
      _ ≤ (L : ℝ) * (n : ℝ) * (K.encounter_bound * (K.table_lip * ((L : ℝ) * ‖f - g‖))) *
            (R * (‖f‖ + ‖g‖)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip * R *
            (‖f‖ + ‖g‖) * ‖f - g‖ := by ring
  have hpiece3 : ∑ ℓ : Fin L, ∑ i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
      K.table r h q ℓ i (clampedDensityProfile g) *
        (K.encounter r (clampedDensityProfile g r) *
          (|f (r, h) - g (r, h)| * |f (r, q)| + |g (r, h)| * |f (r, q) - g (r, q)|)) ≤
      K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖ := by
    rw [sum_table_weighted K _ hρg]
    have hlane_fg : ∀ r : Fin L, ∑ h : Fin n, |f (r, h) - g (r, h)| ≤ ‖f - g‖ := by
      intro r
      rw [stateSpace_norm_eq_sum]
      exact Finset.single_le_sum (f := fun m ↦ ∑ h : Fin n, |(f - g) (m, h)|)
        (fun m _ ↦ Finset.sum_nonneg fun h _ ↦ abs_nonneg _) (Finset.mem_univ r)
    have hlane_f : ∀ r : Fin L, ∑ q : Fin n, |f (r, q)| ≤ ‖f‖ := by
      intro r
      rw [stateSpace_norm_eq_sum]
      exact Finset.single_le_sum (f := fun m ↦ ∑ q : Fin n, |f (m, q)|)
        (fun m _ ↦ Finset.sum_nonneg fun q _ ↦ abs_nonneg _) (Finset.mem_univ r)
    have hlane_g : ∀ r : Fin L, ∑ h : Fin n, |g (r, h)| ≤ ‖g‖ := by
      intro r
      rw [stateSpace_norm_eq_sum]
      exact Finset.single_le_sum (f := fun m ↦ ∑ h : Fin n, |g (m, h)|)
        (fun m _ ↦ Finset.sum_nonneg fun h _ ↦ abs_nonneg _) (Finset.mem_univ r)
    have hnorm_sub : ∑ r : Fin L, ∑ h : Fin n, |f (r, h) - g (r, h)| = ‖f - g‖ := by
      rw [stateSpace_norm_eq_sum]
      rfl
    calc ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
          K.encounter r (clampedDensityProfile g r) *
            (|f (r, h) - g (r, h)| * |f (r, q)| + |g (r, h)| * |f (r, q) - g (r, q)|)
        = ∑ r : Fin L, K.encounter r (clampedDensityProfile g r) *
            ((∑ h : Fin n, |f (r, h) - g (r, h)|) * (∑ q : Fin n, |f (r, q)|) +
              (∑ h : Fin n, |g (r, h)|) * (∑ q : Fin n, |f (r, q) - g (r, q)|)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          have hswap1 : (∑ x : Fin n, ∑ y : Fin n,
              (|f (r, y) - g (r, y)| * |f (r, x)| + |g (r, y)| * |f (r, x) - g (r, x)|)) =
              (∑ y : Fin n, ∑ x : Fin n, |f (r, y) - g (r, y)| * |f (r, x)|) +
              (∑ y : Fin n, ∑ x : Fin n, |g (r, y)| * |f (r, x) - g (r, x)|) := by
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_add_distrib]
          rw [hswap1, Finset.sum_mul_sum, Finset.sum_mul_sum]
      _ ≤ ∑ r : Fin L, K.encounter_bound *
            ((∑ h : Fin n, |f (r, h) - g (r, h)|) * ‖f‖ +
              ‖g‖ * (∑ q : Fin n, |f (r, q) - g (r, q)|)) := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul ?_ ?_ (by positivity) hKpos
          · exact K.encounter_le r _ (hρg r).1 (hρg r).2
          · refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left (hlane_f r)
                (Finset.sum_nonneg fun h _ ↦ abs_nonneg _)
            · exact mul_le_mul_of_nonneg_right (hlane_g r)
                (Finset.sum_nonneg fun q _ ↦ abs_nonneg _)
      _ = K.encounter_bound * (‖f - g‖ * ‖f‖ + ‖g‖ * ‖f - g‖) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, ← Finset.mul_sum, hnorm_sub]
      _ = K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖ := by ring
  calc ∑ ℓ : Fin L, ∑ i : Fin n, |(homogGain K f - homogGain K g) (ℓ, i)|
      ≤ ∑ ℓ : Fin L, ∑ i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
          (K.table r h q ℓ i (clampedDensityProfile f) *
            (|K.encounter r (clampedDensityProfile f r) -
              K.encounter r (clampedDensityProfile g r)| * |f (r, h)| * |f (r, q)|) +
          K.encounter r (clampedDensityProfile g r) *
            |K.table r h q ℓ i (clampedDensityProfile f) -
              K.table r h q ℓ i (clampedDensityProfile g)| * |f (r, h)| * |f (r, q)| +
          K.table r h q ℓ i (clampedDensityProfile g) *
            (K.encounter r (clampedDensityProfile g r) *
              (|f (r, h) - g (r, h)| * |f (r, q)| + |g (r, h)| * |f (r, q) - g (r, q)|))) :=
        Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun i _ ↦ hterm ℓ i
    _ = (∑ ℓ : Fin L, ∑ i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
          K.table r h q ℓ i (clampedDensityProfile f) *
            (|K.encounter r (clampedDensityProfile f r) -
              K.encounter r (clampedDensityProfile g r)| * |f (r, h)| * |f (r, q)|)) +
        (∑ ℓ : Fin L, ∑ i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
          K.encounter r (clampedDensityProfile g r) *
            |K.table r h q ℓ i (clampedDensityProfile f) -
              K.table r h q ℓ i (clampedDensityProfile g)| * |f (r, h)| * |f (r, q)|) +
        (∑ ℓ : Fin L, ∑ i : Fin n, ∑ r : Fin L, ∑ h : Fin n, ∑ q : Fin n,
          K.table r h q ℓ i (clampedDensityProfile g) *
            (K.encounter r (clampedDensityProfile g r) *
              (|f (r, h) - g (r, h)| * |f (r, q)| + |g (r, h)| * |f (r, q) - g (r, q)|))) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ K.encounter_lip * R * (‖f‖ + ‖g‖) * ‖f - g‖ +
        (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip * R * (‖f‖ + ‖g‖) * ‖f - g‖ +
        K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖ :=
        add_le_add (add_le_add hpiece1 hpiece2) hpiece3
    _ = (K.encounter_lip + (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip) *
          R * (‖f‖ + ‖g‖) * ‖f - g‖ +
        K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖ := by ring

/-- Local Lipschitz bound on the loss operator `ℒ(f) - ℒ(g)` for `‖f‖, ‖g‖ ≤ R`. -/
lemma homogLoss_sub_norm_le {L n : ℕ} (K : HomogeneousKernel L n) {R : ℝ}
    {f g : StateSpace L n} (hf : ‖f‖ ≤ R) (_hg : ‖g‖ ≤ R) :
    ‖homogLoss K f - homogLoss K g‖ ≤
      (K.encounter_lip * max R 0 + K.encounter_bound) * (‖f‖ + ‖g‖) * ‖f - g‖ := by
  have hR : max R 0 = R := max_eq_left ((norm_nonneg f).trans hf)
  have hKpos := K.encounter_bound_pos.le
  have hKlip := K.encounter_lip_nonneg
  rw [hR, stateSpace_norm_eq_sum]
  have hρf := clampedDensityProfile_mem_Icc f
  have hρg := clampedDensityProfile_mem_Icc g
  have hterm : ∀ (ℓ : Fin L) (i : Fin n),
      |(homogLoss K f - homogLoss K g) (ℓ, i)| ≤
        |K.encounter ℓ (clampedDensityProfile f ℓ) - K.encounter ℓ (clampedDensityProfile g ℓ)| *
          |laneDensity f ℓ| * |f (ℓ, i)| +
        K.encounter ℓ (clampedDensityProfile g ℓ) *
          |laneDensity f ℓ - laneDensity g ℓ| * |f (ℓ, i)| +
        K.encounter ℓ (clampedDensityProfile g ℓ) *
          |laneDensity g ℓ| * |f (ℓ, i) - g (ℓ, i)| := by
    intro ℓ i
    change |homogLoss K f (ℓ, i) - homogLoss K g (ℓ, i)| ≤ _
    simp only [homogLoss_apply, homogLossRate]
    set ηf := K.encounter ℓ (clampedDensityProfile f ℓ)
    set ηg := K.encounter ℓ (clampedDensityProfile g ℓ)
    have hηg_pos : 0 ≤ ηg := (K.encounter_pos ℓ _ (hρg ℓ).1 (hρg ℓ).2).le
    have hid : ηf * laneDensity f ℓ * f (ℓ, i) - ηg * laneDensity g ℓ * g (ℓ, i) =
        (ηf - ηg) * laneDensity f ℓ * f (ℓ, i) +
        ηg * (laneDensity f ℓ - laneDensity g ℓ) * f (ℓ, i) +
        ηg * laneDensity g ℓ * (f (ℓ, i) - g (ℓ, i)) := by
      ring
    rw [hid]
    calc |(ηf - ηg) * laneDensity f ℓ * f (ℓ, i) +
          ηg * (laneDensity f ℓ - laneDensity g ℓ) * f (ℓ, i) +
          ηg * laneDensity g ℓ * (f (ℓ, i) - g (ℓ, i))|
        ≤ |(ηf - ηg) * laneDensity f ℓ * f (ℓ, i)| +
          |ηg * (laneDensity f ℓ - laneDensity g ℓ) * f (ℓ, i)| +
          |ηg * laneDensity g ℓ * (f (ℓ, i) - g (ℓ, i))| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |ηf - ηg| * |laneDensity f ℓ| * |f (ℓ, i)| +
          ηg * |laneDensity f ℓ - laneDensity g ℓ| * |f (ℓ, i)| +
          ηg * |laneDensity g ℓ| * |f (ℓ, i) - g (ℓ, i)| := by
          simp only [abs_mul, abs_of_nonneg hηg_pos]
  calc ∑ ℓ : Fin L, ∑ i : Fin n, |(homogLoss K f - homogLoss K g) (ℓ, i)|
      ≤ ∑ ℓ : Fin L, ∑ i : Fin n,
          (|K.encounter ℓ (clampedDensityProfile f ℓ) - K.encounter ℓ (clampedDensityProfile g ℓ)| *
            |laneDensity f ℓ| * |f (ℓ, i)| +
          K.encounter ℓ (clampedDensityProfile g ℓ) *
            |laneDensity f ℓ - laneDensity g ℓ| * |f (ℓ, i)| +
          K.encounter ℓ (clampedDensityProfile g ℓ) *
            |laneDensity g ℓ| * |f (ℓ, i) - g (ℓ, i)|) :=
        Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun i _ ↦ hterm ℓ i
    _ ≤ ∑ ℓ : Fin L, ∑ i : Fin n,
          (K.encounter_lip * ‖f - g‖ * (∑ h : Fin n, |f (ℓ, h)|) * |f (ℓ, i)| +
          K.encounter_bound * ‖f - g‖ * |f (ℓ, i)| +
          K.encounter_bound * ‖g‖ * |f (ℓ, i) - g (ℓ, i)|) := by
        refine Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : |K.encounter ℓ (clampedDensityProfile f ℓ) -
            K.encounter ℓ (clampedDensityProfile g ℓ)| ≤ K.encounter_lip * ‖f - g‖ :=
          (K.encounter_lipschitz ℓ _ _ (hρf ℓ).1 (hρf ℓ).2 (hρg ℓ).1 (hρg ℓ).2).trans
            (mul_le_mul_of_nonneg_left (abs_clampedDensityProfile_sub_le f g ℓ) hKlip)
        have h2 : |laneDensity f ℓ| ≤ ∑ h : Fin n, |f (ℓ, h)| := Finset.abs_sum_le_sum_abs _ _
        have h3 := K.encounter_le ℓ _ (hρg ℓ).1 (hρg ℓ).2
        have h4 := abs_laneDensity_sub_le_norm f g ℓ
        have h5 := abs_laneDensity_le_norm g ℓ
        gcongr
    _ = K.encounter_lip * ‖f - g‖ *
          (∑ ℓ : Fin L, (∑ h : Fin n, |f (ℓ, h)|) * (∑ i : Fin n, |f (ℓ, i)|)) +
        K.encounter_bound * ‖f - g‖ * ‖f‖ +
        K.encounter_bound * ‖g‖ * ‖f - g‖ := by
        simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
          stateSpace_norm_eq_sum, PiLp.sub_apply]
    _ ≤ K.encounter_lip * ‖f - g‖ * ‖f‖ ^ 2 +
        K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖ := by
        have hle := sum_lane_abs_sq_le_norm_sq f
        have h1 : K.encounter_lip * ‖f - g‖ *
            (∑ ℓ : Fin L, (∑ h : Fin n, |f (ℓ, h)|) * (∑ i : Fin n, |f (ℓ, i)|)) ≤
            K.encounter_lip * ‖f - g‖ * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hle (by positivity)
        linarith [show K.encounter_bound * ‖f - g‖ * ‖f‖ + K.encounter_bound * ‖g‖ * ‖f - g‖ =
            K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖ by ring]
    _ ≤ (K.encounter_lip * R + K.encounter_bound) * (‖f‖ + ‖g‖) * ‖f - g‖ := by
        have hsq : ‖f‖ ^ 2 ≤ R * (‖f‖ + ‖g‖) := by
          nlinarith [norm_nonneg f, norm_nonneg g]
        calc K.encounter_lip * ‖f - g‖ * ‖f‖ ^ 2 + K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖
            ≤ K.encounter_lip * ‖f - g‖ * (R * (‖f‖ + ‖g‖)) +
                K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖ := by gcongr
          _ = (K.encounter_lip * R + K.encounter_bound) * (‖f‖ + ‖g‖) * ‖f - g‖ := by ring

/-- Second inequality of Lemma 1 (`sn-article.tex`, line 625) on the ball of radius `R`:
`‖𝒥(f) - 𝒥(g)‖ ≤ C₁(R) (‖f‖ + ‖g‖) ‖f - g‖` whenever `‖f‖, ‖g‖ ≤ R` (see
`README.md#formalization-notes`). -/
theorem homogCollision_sub_norm_le {L n : ℕ} (K : HomogeneousKernel L n) {R : ℝ}
    {f g : StateSpace L n} (hf : ‖f‖ ≤ R) (hg : ‖g‖ ≤ R) :
    ‖homogCollision K f - homogCollision K g‖ ≤
      collisionConst L n K R * (‖f‖ + ‖g‖) * ‖f - g‖ := by
  have hid : homogCollision K f - homogCollision K g =
      (homogGain K f - homogGain K g) - (homogLoss K f - homogLoss K g) := by
    simp only [homogCollision]
    abel
  rw [hid]
  calc ‖(homogGain K f - homogGain K g) - (homogLoss K f - homogLoss K g)‖
      ≤ ‖homogGain K f - homogGain K g‖ + ‖homogLoss K f - homogLoss K g‖ := norm_sub_le _ _
    _ ≤ ((K.encounter_lip + (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip) *
          max R 0 * (‖f‖ + ‖g‖) * ‖f - g‖ +
        K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖) +
        (K.encounter_lip * max R 0 + K.encounter_bound) * (‖f‖ + ‖g‖) * ‖f - g‖ :=
        add_le_add (homogGain_sub_norm_le K hf hg) (homogLoss_sub_norm_le K hf hg)
    _ = collisionConst L n K R * (‖f‖ + ‖g‖) * ‖f - g‖ := by
        unfold collisionConst
        ring

/-- Continuity of the spatially homogeneous collision operator `𝒥 : 𝕄_{Ln} → 𝕄_{Ln}`. -/
lemma homogCollision_continuous {L n : ℕ} (K : HomogeneousKernel L n) :
    Continuous (homogCollision K) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  let R := ‖f‖ + 1
  let C := collisionConst L n K R * (2 * R)
  have hC : 0 < C := by
    have h1 := collisionConst_pos L n K R
    have h2 : 0 < 2 * R := by linarith [norm_nonneg f]
    exact mul_pos h1 h2
  refine ⟨min 1 (ε / (2 * C)), lt_min zero_lt_one (by positivity), fun {g} hgf ↦ ?_⟩
  rw [dist_eq_norm] at hgf ⊢
  have hfR : ‖f‖ ≤ R := by simp [R]
  have hgR : ‖g‖ ≤ R := by
    have h1 : ‖g‖ ≤ ‖f‖ + ‖g - f‖ := norm_le_insert' g f
    linarith [hgf.le, min_le_left (1 : ℝ) (ε / (2 * C))]
  have hsum : ‖g‖ + ‖f‖ ≤ 2 * R := by linarith
  calc ‖homogCollision K g - homogCollision K f‖
      ≤ collisionConst L n K R * (‖g‖ + ‖f‖) * ‖g - f‖ :=
        homogCollision_sub_norm_le K hgR hfR
    _ ≤ C * ‖g - f‖ := by
        have h1 : collisionConst L n K R * (‖g‖ + ‖f‖) ≤ C :=
          mul_le_mul_of_nonneg_left hsum (collisionConst_pos L n K R).le
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ C * (ε / (2 * C)) :=
        mul_le_mul_of_nonneg_left (hgf.le.trans (min_le_right _ _)) hC.le
    _ = ε / 2 := by field_simp [hC.ne']
    _ < ε := half_lt_self hε

/-- The real Banach space `X_T = C([0, T]; 𝕄_{Ln})` of continuous trajectories on `[0, T]`
equipped with the supremum norm `‖f‖_∞ = sup_{t ∈ [0, T]} ‖f(t)‖_1` (`sn-article.tex`,
lines 602–605). -/
abbrev PathSpace (L n : ℕ) (T : ℝ) := C(Set.Icc (0 : ℝ) T, StateSpace L n)

/-- Constant-endpoint extension of a continuous trajectory `f ∈ X_T` to all `t ∈ ℝ`. -/
def extendOnIcc {L n : ℕ} {T : ℝ} (hT : 0 ≤ T) (f : PathSpace L n T) (t : ℝ) :
    StateSpace L n :=
  f ⟨max 0 (min T t), ⟨le_max_left 0 _, max_le hT (min_le_left T t)⟩⟩

lemma extendOnIcc_of_mem {L n : ℕ} {T : ℝ} (hT : 0 ≤ T) (f : PathSpace L n T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    extendOnIcc hT f t = f ⟨t, ht⟩ := by
  unfold extendOnIcc
  congr 1
  ext
  simp [min_eq_right ht.2, max_eq_right ht.1]

lemma extendOnIcc_continuous {L n : ℕ} {T : ℝ} (hT : 0 ≤ T) (f : PathSpace L n T) :
    Continuous (extendOnIcc hT f) := by
  refine f.continuous.comp (Continuous.subtype_mk ?_ _)
  exact continuous_const.max (continuous_const.min continuous_id)

lemma extendOnIcc_norm_le {L n : ℕ} {T : ℝ} (hT : 0 ≤ T) (f : PathSpace L n T) (t : ℝ) :
    ‖extendOnIcc hT f t‖ ≤ ‖f‖ :=
  ContinuousMap.norm_coe_le_norm f _

/-- Time-integral operator `ϕ(f)(t) = ∫_0^t 𝒥(f)(s) ds` on `X_T` (`sn-article.tex`, line 628). -/
noncomputable def integralOp {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ} (hT : 0 ≤ T)
    (f : PathSpace L n T) : PathSpace L n T where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ), homogCollision K (extendOnIcc hT f s)
  continuous_toFun := by
    have hcont : Continuous fun s : ℝ ↦ homogCollision K (extendOnIcc hT f s) :=
      (homogCollision_continuous K).comp (extendOnIcc_continuous hT f)
    have hprim : Continuous fun t : ℝ ↦
        ∫ s in (0 : ℝ)..t, homogCollision K (extendOnIcc hT f s) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (intervalIntegral.integral_hasDerivAt_right
          (hcont.intervalIntegrable 0 t)
          (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
          hcont.continuousAt).continuousAt
    exact hprim.comp continuous_subtype_val

lemma integralOp_apply {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ} (hT : 0 ≤ T)
    (f : PathSpace L n T) (t : Set.Icc (0 : ℝ) T) :
    integralOp K hT f t = ∫ s in (0 : ℝ)..(t : ℝ), homogCollision K (extendOnIcc hT f s) :=
  rfl

lemma integralOp_zero {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ} (hT : 0 ≤ T)
    (f : PathSpace L n T) :
    integralOp K hT f ⟨0, Set.left_mem_Icc.mpr hT⟩ = 0 := by
  simp [integralOp_apply]

/-- First inequality of Lemma 2 (`\label{Lema3}`, `sn-article.tex`, line 631):
`‖ϕ(f)‖_∞ ≤ T C₁(R) ‖f‖_∞²` (see `README.md#formalization-notes`). -/
theorem integralOp_norm_le {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ} (hT : 0 ≤ T)
    (R : ℝ) (f : PathSpace L n T) :
    ‖integralOp K hT f‖ ≤ (T * collisionConst L n K R) * ‖f‖ ^ 2 := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, Set.left_mem_Icc.mpr hT⟩⟩
  have hCpos := (collisionConst_pos L n K R).le
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [integralOp_apply]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have htT : (t : ℝ) ≤ T := t.2.2
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) (t : ℝ),
      ‖homogCollision K (extendOnIcc hT f s)‖ ≤ collisionConst L n K R * ‖f‖ ^ 2 := by
    intro s _
    calc ‖homogCollision K (extendOnIcc hT f s)‖
        ≤ collisionConst L n K R * ‖extendOnIcc hT f s‖ ^ 2 :=
          homogCollision_norm_le K R _
      _ ≤ collisionConst L n K R * ‖f‖ ^ 2 := by
          have h1 := extendOnIcc_norm_le hT f s
          gcongr
  calc ‖∫ s in (0 : ℝ)..(t : ℝ), homogCollision K (extendOnIcc hT f s)‖
      ≤ (collisionConst L n K R * ‖f‖ ^ 2) * |(t : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
          hbound s (by simpa [ht0] using hs)
    _ = (t : ℝ) * (collisionConst L n K R * ‖f‖ ^ 2) := by
        rw [sub_zero, abs_of_nonneg ht0, mul_comm]
    _ ≤ T * (collisionConst L n K R * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_right htT (by positivity)
    _ = (T * collisionConst L n K R) * ‖f‖ ^ 2 := by ring

/-- Second inequality of Lemma 2 (`\label{Lema3}`, `sn-article.tex`, line 632) on the ball of
radius `R`: `‖ϕ(f) - ϕ(g)‖_∞ ≤ T C₁(R) (‖f‖_∞ + ‖g‖_∞) ‖f - g‖_∞` whenever `‖f‖_∞, ‖g‖_∞ ≤ R`
(see `README.md#formalization-notes`). -/
theorem integralOp_sub_norm_le {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ} (hT : 0 ≤ T)
    {R : ℝ} {f g : PathSpace L n T} (hf : ‖f‖ ≤ R) (hg : ‖g‖ ≤ R) :
    ‖integralOp K hT f - integralOp K hT g‖ ≤
      (T * collisionConst L n K R) * (‖f‖ + ‖g‖) * ‖f - g‖ := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, Set.left_mem_Icc.mpr hT⟩⟩
  have hCpos := (collisionConst_pos L n K R).le
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  change ‖integralOp K hT f t - integralOp K hT g t‖ ≤ _
  rw [integralOp_apply, integralOp_apply]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have htT : (t : ℝ) ≤ T := t.2.2
  have hcont_f : Continuous fun s : ℝ ↦ homogCollision K (extendOnIcc hT f s) :=
    (homogCollision_continuous K).comp (extendOnIcc_continuous hT f)
  have hcont_g : Continuous fun s : ℝ ↦ homogCollision K (extendOnIcc hT g s) :=
    (homogCollision_continuous K).comp (extendOnIcc_continuous hT g)
  rw [← intervalIntegral.integral_sub (hcont_f.intervalIntegrable 0 t)
    (hcont_g.intervalIntegrable 0 t)]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) (t : ℝ),
      ‖homogCollision K (extendOnIcc hT f s) - homogCollision K (extendOnIcc hT g s)‖ ≤
        collisionConst L n K R * (‖f‖ + ‖g‖) * ‖f - g‖ := by
    intro s _
    have hfs : ‖extendOnIcc hT f s‖ ≤ R := (extendOnIcc_norm_le hT f s).trans hf
    have hgs : ‖extendOnIcc hT g s‖ ≤ R := (extendOnIcc_norm_le hT g s).trans hg
    have hsub_s : ‖extendOnIcc hT f s - extendOnIcc hT g s‖ ≤ ‖f - g‖ := by
      have heq : extendOnIcc hT f s - extendOnIcc hT g s = extendOnIcc hT (f - g) s := rfl
      rw [heq]
      exact extendOnIcc_norm_le hT (f - g) s
    calc ‖homogCollision K (extendOnIcc hT f s) - homogCollision K (extendOnIcc hT g s)‖
        ≤ collisionConst L n K R *
            (‖extendOnIcc hT f s‖ + ‖extendOnIcc hT g s‖) *
            ‖extendOnIcc hT f s - extendOnIcc hT g s‖ :=
          homogCollision_sub_norm_le K hfs hgs
      _ ≤ collisionConst L n K R * (‖f‖ + ‖g‖) * ‖f - g‖ := by
          have h1 : ‖extendOnIcc hT f s‖ + ‖extendOnIcc hT g s‖ ≤ ‖f‖ + ‖g‖ :=
            add_le_add (extendOnIcc_norm_le hT f s) (extendOnIcc_norm_le hT g s)
          gcongr
  calc ‖∫ s in (0 : ℝ)..(t : ℝ),
          (homogCollision K (extendOnIcc hT f s) - homogCollision K (extendOnIcc hT g s))‖
      ≤ (collisionConst L n K R * (‖f‖ + ‖g‖) * ‖f - g‖) * |(t : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
          hbound s (by simpa [ht0] using hs)
    _ = (t : ℝ) * (collisionConst L n K R * (‖f‖ + ‖g‖) * ‖f - g‖) := by
        rw [sub_zero, abs_of_nonneg ht0, mul_comm]
    _ ≤ T * (collisionConst L n K R * (‖f‖ + ‖g‖) * ‖f - g‖) :=
        mul_le_mul_of_nonneg_right htT (by positivity)
    _ = (T * collisionConst L n K R) * (‖f‖ + ‖g‖) * ‖f - g‖ := by ring

end Papers.arxiv_2206_12289
