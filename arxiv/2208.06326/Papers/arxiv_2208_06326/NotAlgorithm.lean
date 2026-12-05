module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2208_06326.Algorithms

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Narrowest-Over-Threshold Multiple-Changepoint Theory (Theorem 6)

This module formalizes the multiple-changepoint analysis of Algorithm 3 (`narrowestOverThreshold`)
from Sections 3 and 5 of Gao and Wang (`arXiv:2208.06326v1`):

1. **Interval families and events (`cpreg.tex:490-500`)**: `IsNullTrimmedInterval`
   (`\mathcal{I}_0`), `IsSeededInterval` (`\mathcal{I}_i`), `IsLocalizableInterval`
   (`\tilde{\mathcal{I}}_i`), and `notOmega0`, `notOmega1`, `notOmega2`, `notOmega3`
   (`\Omega_0, \Omega_1, \Omega_2, \Omega_3`).
2. **Deterministic exact count and localization (`thm_multiple_deterministic`,
   `cpreg.tex:502-505, 1145-1169`)**: on `\Omega_0 \cap \Omega_1 \cap \Omega_2 \cap \Omega_3`,
   `narrowestOverThreshold` outputs strictly increasing estimates of exact count `\hat{\nu} = \nu`
   satisfying `|\hat{z}_i - z_i| \le n \phi_i` for every `i`.
3. **Finite-sample seeded-interval probability (`exists_thm_multiple_small_n_counterexample`,
   `thm_multiple_prob_ge_of_twelve_le`, `cpreg.tex:508, 1141`)**: explicit `n = 2` counterexample
   showing `\mathcal{I}_1 = \emptyset` when `n \Delta_\tau` is too small, together with the repaired
   finite-sample bound under `12 \le n \Delta_\tau`.
4. **Continuous interval coupling (`uniformUnitTriangle`, `coupledOpenSeededEvent`,
   `measureReal_coupled_omega0_ge`, `eventually_notOmega0_of_coupledOpenSeededEvent`,
   `cpreg.tex:520-528, 1171`)**: uniform measure on the unit upper triangle and asymptotic transfer
   of the open seeded event to `notOmega0` along `IsMultipleChangepointRegime`.

## Formalization Notes

In Theorem 6 (`\label{Thm:Multiple}`, `cpreg.tex:508, 1141` of `arXiv:2208.06326v1`), the display
`\mathbb{P}((s_m, e_m] \in \mathcal{I}_i) \ge \Delta_\tau^2 / 36` treats discrete endpoints in
`\{0, \dots, n\}` as continuous. For `n = 2`, `\nu = 1`, `z = (0, 1, 2)`, `\Delta_\tau = 1/2`, and
`M = 100`, `[z_1 - n\Delta_\tau/2, z_1 - n\Delta_\tau/3] = [1/2, 2/3]` contains no integers, so
`\mathcal{I}_1 = \emptyset` and `\hat{\nu} = 0 \ne 1` everywhere while `1 - \exp(-25/36) > 0`
(`exists_thm_multiple_small_n_counterexample`). Assuming `12 \le n \Delta_\tau` restores
`\mathbb{P}((s_m, e_m] \in \mathcal{I}_i) \ge \Delta_\tau^2 / 36` and the probability bound
(`thm_multiple_prob_ge_of_twelve_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

/-! ### 1. Candidate Interval Families and Events of Theorem 6 -/

/-- Trimmed null interval condition `(s + n ϖ, e - n ϖ] ∩ {z_1, …, z_ν} = ∅`
(`\mathcal{I}_0` in Theorem 6, `cpreg.tex:492`). -/
def IsNullTrimmedInterval {ν : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (ϖ : ℝ) (se : ℕ × ℕ) : Prop :=
  ∀ i : Fin ν, ¬ ((se.1 : ℝ) + (n : ℝ) * ϖ < (z i.castSucc.succ : ℝ) ∧
    (z i.castSucc.succ : ℝ) ≤ (se.2 : ℝ) - (n : ℝ) * ϖ)

theorem isNullTrimmedInterval_def {ν : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (ϖ : ℝ) (se : ℕ × ℕ) :
    IsNullTrimmedInterval n z ϖ se = ∀ i : Fin ν,
      ¬ ((se.1 : ℝ) + (n : ℝ) * ϖ < (z i.castSucc.succ : ℝ) ∧
        (z i.castSucc.succ : ℝ) ≤ (se.2 : ℝ) - (n : ℝ) * ϖ) := by rfl

theorem isNullTrimmedInterval_iff {ν : ℕ} {n : ℕ} {z : Fin (ν + 2) → ℕ} {ϖ : ℝ} {se : ℕ × ℕ} :
    IsNullTrimmedInterval n z ϖ se ↔ ∀ i : Fin ν,
      ¬ ((se.1 : ℝ) + (n : ℝ) * ϖ < (z i.castSucc.succ : ℝ) ∧
        (z i.castSucc.succ : ℝ) ≤ (se.2 : ℝ) - (n : ℝ) * ϖ) := by rfl

/-- Seeded interval condition `s ∈ [z_i - n Δτ / 2, z_i - n Δτ / 3]` and
`e ∈ [z_i + n Δτ / 3, z_i + n Δτ / 2]` (`\mathcal{I}_i` in Theorem 6, `cpreg.tex:492`). -/
def IsSeededInterval {ν : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ : ℝ) (i : Fin ν)
    (se : ℕ × ℕ) : Prop :=
  (z i.castSucc.succ : ℝ) - (n : ℝ) * Δτ / 2 ≤ (se.1 : ℝ) ∧
    (se.1 : ℝ) ≤ (z i.castSucc.succ : ℝ) - (n : ℝ) * Δτ / 3 ∧
    (z i.castSucc.succ : ℝ) + (n : ℝ) * Δτ / 3 ≤ (se.2 : ℝ) ∧
    (se.2 : ℝ) ≤ (z i.castSucc.succ : ℝ) + (n : ℝ) * Δτ / 2

theorem isSeededInterval_def {ν : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ : ℝ) (i : Fin ν)
    (se : ℕ × ℕ) :
    IsSeededInterval n z Δτ i se = ((z i.castSucc.succ : ℝ) - (n : ℝ) * Δτ / 2 ≤ (se.1 : ℝ) ∧
      (se.1 : ℝ) ≤ (z i.castSucc.succ : ℝ) - (n : ℝ) * Δτ / 3 ∧
      (z i.castSucc.succ : ℝ) + (n : ℝ) * Δτ / 3 ≤ (se.2 : ℝ) ∧
      (se.2 : ℝ) ≤ (z i.castSucc.succ : ℝ) + (n : ℝ) * Δτ / 2) := by rfl

theorem isSeededInterval_iff {ν : ℕ} {n : ℕ} {z : Fin (ν + 2) → ℕ} {Δτ : ℝ} {i : Fin ν}
    {se : ℕ × ℕ} :
    IsSeededInterval n z Δτ i se ↔ (z i.castSucc.succ : ℝ) - (n : ℝ) * Δτ / 2 ≤ (se.1 : ℝ) ∧
      (se.1 : ℝ) ≤ (z i.castSucc.succ : ℝ) - (n : ℝ) * Δτ / 3 ∧
      (z i.castSucc.succ : ℝ) + (n : ℝ) * Δτ / 3 ≤ (se.2 : ℝ) ∧
      (se.2 : ℝ) ≤ (z i.castSucc.succ : ℝ) + (n : ℝ) * Δτ / 2 := by rfl

/-- Localizable interval condition `min(z_i - s, e - z_i) ≥ n Δτ / 6` and `e - s ≤ n Δτ`
(`\tilde{\mathcal{I}}_i` in Theorem 6, `cpreg.tex:492`). -/
def IsLocalizableInterval {ν : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ : ℝ) (i : Fin ν)
    (se : ℕ × ℕ) : Prop :=
  (n : ℝ) * Δτ / 6 ≤
      min ((z i.castSucc.succ : ℝ) - (se.1 : ℝ)) ((se.2 : ℝ) - (z i.castSucc.succ : ℝ)) ∧
    ((se.2 : ℝ) - (se.1 : ℝ)) ≤ (n : ℝ) * Δτ

theorem isLocalizableInterval_def {ν : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ : ℝ) (i : Fin ν)
    (se : ℕ × ℕ) :
    IsLocalizableInterval n z Δτ i se = ((n : ℝ) * Δτ / 6 ≤
        min ((z i.castSucc.succ : ℝ) - (se.1 : ℝ)) ((se.2 : ℝ) - (z i.castSucc.succ : ℝ)) ∧
      ((se.2 : ℝ) - (se.1 : ℝ)) ≤ (n : ℝ) * Δτ) := by rfl

theorem isLocalizableInterval_iff {ν : ℕ} {n : ℕ} {z : Fin (ν + 2) → ℕ} {Δτ : ℝ} {i : Fin ν}
    {se : ℕ × ℕ} :
    IsLocalizableInterval n z Δτ i se ↔ (n : ℝ) * Δτ / 6 ≤
        min ((z i.castSucc.succ : ℝ) - (se.1 : ℝ)) ((se.2 : ℝ) - (z i.castSucc.succ : ℝ)) ∧
      ((se.2 : ℝ) - (se.1 : ℝ)) ≤ (n : ℝ) * Δτ := by rfl

/-- Event `Ω_0` of Theorem 6 (`cpreg.tex:494`): every true changepoint has a seeded interval. -/
def notOmega0 {ν M : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ : ℝ)
    (intervals : Fin M → ℕ × ℕ) : Prop :=
  ∀ i : Fin ν, ∃ m : Fin M, IsSeededInterval n z Δτ i (intervals m)

theorem notOmega0_def {ν M : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ : ℝ)
    (intervals : Fin M → ℕ × ℕ) :
    notOmega0 n z Δτ intervals =
      ∀ i : Fin ν, ∃ m : Fin M, IsSeededInterval n z Δτ i (intervals m) := by rfl

theorem notOmega0_iff {ν M : ℕ} {n : ℕ} {z : Fin (ν + 2) → ℕ} {Δτ : ℝ}
    {intervals : Fin M → ℕ × ℕ} :
    notOmega0 n z Δτ intervals ↔
      ∀ i : Fin ν, ∃ m : Fin M, IsSeededInterval n z Δτ i (intervals m) := by rfl

/-- Event `Ω_1` of Theorem 6 (`cpreg.tex:495`): no trimmed null interval is rejected. -/
def notOmega1 {ν M : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (ϖ : ℝ)
    (intervals : Fin M → ℕ × ℕ) (psiOnTrimmed : Fin M → ℕ) : Prop :=
  ∀ m : Fin M, IsNullTrimmedInterval n z ϖ (intervals m) → psiOnTrimmed m = 0

theorem notOmega1_def {ν M : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (ϖ : ℝ)
    (intervals : Fin M → ℕ × ℕ) (psiOnTrimmed : Fin M → ℕ) :
    notOmega1 n z ϖ intervals psiOnTrimmed =
      ∀ m : Fin M, IsNullTrimmedInterval n z ϖ (intervals m) → psiOnTrimmed m = 0 := by rfl

theorem notOmega1_iff {ν M : ℕ} {n : ℕ} {z : Fin (ν + 2) → ℕ} {ϖ : ℝ}
    {intervals : Fin M → ℕ × ℕ} {psiOnTrimmed : Fin M → ℕ} :
    notOmega1 n z ϖ intervals psiOnTrimmed ↔
      ∀ m : Fin M, IsNullTrimmedInterval n z ϖ (intervals m) → psiOnTrimmed m = 0 := by rfl

/-- Event `Ω_2` of Theorem 6 (`cpreg.tex:496`): every seeded interval is rejected. -/
def notOmega2 {ν M : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ : ℝ)
    (intervals : Fin M → ℕ × ℕ) (psiOnTrimmed : Fin M → ℕ) : Prop :=
  ∀ i : Fin ν, ∀ m : Fin M, IsSeededInterval n z Δτ i (intervals m) → psiOnTrimmed m = 1

theorem notOmega2_def {ν M : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ : ℝ)
    (intervals : Fin M → ℕ × ℕ) (psiOnTrimmed : Fin M → ℕ) :
    notOmega2 n z Δτ intervals psiOnTrimmed =
      ∀ i : Fin ν, ∀ m : Fin M, IsSeededInterval n z Δτ i (intervals m) → psiOnTrimmed m = 1 := by
  rfl

theorem notOmega2_iff {ν M : ℕ} {n : ℕ} {z : Fin (ν + 2) → ℕ} {Δτ : ℝ}
    {intervals : Fin M → ℕ × ℕ} {psiOnTrimmed : Fin M → ℕ} :
    notOmega2 n z Δτ intervals psiOnTrimmed ↔
      ∀ i : Fin ν, ∀ m : Fin M, IsSeededInterval n z Δτ i (intervals m) → psiOnTrimmed m = 1 := by
  rfl

/-- Event `Ω_3` of Theorem 6 (`cpreg.tex:500`): every localizable interval localizes within
`n φ_i`. -/
def notOmega3 {ν M : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ : ℝ) (φ : Fin ν → ℝ)
    (intervals : Fin M → ℕ × ℕ) (zHatOnInterval : Fin M → ℕ) : Prop :=
  ∀ i : Fin ν, ∀ m : Fin M, IsLocalizableInterval n z Δτ i (intervals m) →
    |(zHatOnInterval m : ℝ) - ((z i.castSucc.succ : ℝ) - ((intervals m).1 : ℝ))| ≤ (n : ℝ) * φ i

theorem notOmega3_def {ν M : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ : ℝ) (φ : Fin ν → ℝ)
    (intervals : Fin M → ℕ × ℕ) (zHatOnInterval : Fin M → ℕ) :
    notOmega3 n z Δτ φ intervals zHatOnInterval =
      ∀ i : Fin ν, ∀ m : Fin M, IsLocalizableInterval n z Δτ i (intervals m) →
        |(zHatOnInterval m : ℝ) - ((z i.castSucc.succ : ℝ) - ((intervals m).1 : ℝ))| ≤
          (n : ℝ) * φ i := by rfl

theorem notOmega3_iff {ν M : ℕ} {n : ℕ} {z : Fin (ν + 2) → ℕ} {Δτ : ℝ} {φ : Fin ν → ℝ}
    {intervals : Fin M → ℕ × ℕ} {zHatOnInterval : Fin M → ℕ} :
    notOmega3 n z Δτ φ intervals zHatOnInterval ↔
      ∀ i : Fin ν, ∀ m : Fin M, IsLocalizableInterval n z Δτ i (intervals m) →
        |(zHatOnInterval m : ℝ) - ((z i.castSucc.succ : ℝ) - ((intervals m).1 : ℝ))| ≤
          (n : ℝ) * φ i := by rfl

/-! ### 2. Deterministic Exact Count and Localization (Theorem 6, Part 1) -/

private def goodChangepoints {ν : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ : ℝ) (s e : ℕ) :
    Finset (Fin ν) :=
  Finset.univ.filter fun i ↦ s < z i.castSucc.succ ∧ z i.castSucc.succ ≤ e ∧
    (n : ℝ) * Δτ / 2 ≤ min ((z i.castSucc.succ : ℝ) - (s : ℝ)) ((e : ℝ) - (z i.castSucc.succ : ℝ))

private def notSegmentInv {ν : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ : ℝ) (φ : Fin ν → ℝ)
    (s e : ℕ) : Prop :=
  s ≤ e ∧ e ≤ n ∧ ∀ i : Fin ν, s < z i.castSucc.succ → z i.castSucc.succ ≤ e →
    (n : ℝ) * Δτ / 2 ≤
        min ((z i.castSucc.succ : ℝ) - (s : ℝ)) ((e : ℝ) - (z i.castSucc.succ : ℝ)) ∨
      min ((z i.castSucc.succ : ℝ) - (s : ℝ)) ((e : ℝ) - (z i.castSucc.succ : ℝ)) ≤ (n : ℝ) * φ i

private theorem two_le_of_changepointGrid_nonempty {ν n : ℕ} {z : Fin (ν + 2) → ℕ}
    (hz : IsChangepointGrid n z) (i : Fin ν) : 2 ≤ n := by
  rcases isChangepointGrid_iff.mp hz with ⟨hz0, hzn, hmono⟩
  have h1 : z 0 < z i.castSucc.succ := hmono (Fin.succ_pos i.castSucc)
  have h2 : z i.castSucc.succ < z (Fin.last (ν + 1)) := hmono (by simp [Fin.lt_def])
  omega

private theorem changepoint_gap_ge {ν n : ℕ} {z : Fin (ν + 2) → ℕ} {Δτ : ℝ}
    (hz : IsChangepointGrid n z)
    (hspacing : ∀ r : Fin (ν + 1), (n : ℝ) * Δτ ≤ (z r.succ : ℝ) - (z r.castSucc : ℝ))
    {i j : Fin ν} (hij : i < j) :
    (n : ℝ) * Δτ ≤ (z j.castSucc.succ : ℝ) - (z i.castSucc.succ : ℝ) := by
  have hi_le : i.castSucc.succ ≤ j.castSucc.castSucc := by
    simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hij
  have hmono : (z i.castSucc.succ : ℝ) ≤ (z j.castSucc.castSucc : ℝ) := by
    exact_mod_cast (isChangepointGrid_iff.mp hz).2.2.monotone hi_le
  linarith [hspacing j.castSucc]

private theorem changepoint_margins_ge {ν n : ℕ} {z : Fin (ν + 2) → ℕ} {Δτ : ℝ}
    (hz : IsChangepointGrid n z)
    (hspacing : ∀ r : Fin (ν + 1), (n : ℝ) * Δτ ≤ (z r.succ : ℝ) - (z r.castSucc : ℝ))
    (i : Fin ν) :
    (n : ℝ) * Δτ ≤ (z i.castSucc.succ : ℝ) ∧
      (n : ℝ) * Δτ ≤ (n : ℝ) - (z i.castSucc.succ : ℝ) := by
  rcases isChangepointGrid_iff.mp hz with ⟨hz0, hzn, hmono⟩
  let r0 : Fin (ν + 1) := 0
  have h0_le : (z r0.succ : ℝ) ≤ (z i.castSucc.succ : ℝ) := by
    exact_mod_cast hmono.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le i.castSucc))
  have hz0' : (z r0.castSucc : ℝ) = 0 := by simp [r0, hz0]
  let rL : Fin (ν + 1) := Fin.last ν
  have hleL : i.castSucc.succ ≤ rL.castSucc := by
    simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, rL, Fin.val_last]; omega
  have hL_le : (z i.castSucc.succ : ℝ) ≤ (z rL.castSucc : ℝ) := by
    exact_mod_cast hmono.monotone hleL
  have hzn' : (z rL.succ : ℝ) = (n : ℝ) := by
    have hsucc : rL.succ = Fin.last (ν + 1) := by ext; simp [rL]
    simp [hsucc, hzn]
  exact ⟨by linarith [hspacing r0], by linarith [hspacing rL]⟩

private theorem isNullTrimmedInterval_of_segmentInv_of_notMem_good {ν n : ℕ}
    {z : Fin (ν + 2) → ℕ} {Δτ ϖ : ℝ} {φ : Fin ν → ℝ} {s e : ℕ} {se : ℕ × ℕ}
    (hz : IsChangepointGrid n z) (hΔτ : 0 < Δτ) (hϖ : ϖ = Δτ / 6)
    (hφ_lt : ∀ i : Fin ν, φ i < ϖ) (hinv : notSegmentInv n z Δτ φ s e)
    (hsub : s ≤ se.1 ∧ se.1 < se.2 ∧ se.2 ≤ e)
    (hno_good : ∀ i ∈ goodChangepoints n z Δτ s e,
      ¬ ((se.1 : ℝ) + (n : ℝ) * ϖ < (z i.castSucc.succ : ℝ) ∧
        (z i.castSucc.succ : ℝ) ≤ (se.2 : ℝ) - (n : ℝ) * ϖ)) :
    IsNullTrimmedInterval n z ϖ se := by
  intro i hmem
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_changepointGrid_nonempty hz i))
  have hs_le : (s : ℝ) ≤ (se.1 : ℝ) := by exact_mod_cast hsub.1
  have he_le : (se.2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast hsub.2.2
  have hnϖ_pos : 0 < (n : ℝ) * ϖ := mul_pos hn_pos (by linarith)
  have hzi_gt : s < z i.castSucc.succ := by
    exact_mod_cast (show (s : ℝ) < (z i.castSucc.succ : ℝ) by linarith [hmem.1])
  have hzi_le : z i.castSucc.succ ≤ e := by
    exact_mod_cast (show (z i.castSucc.succ : ℝ) ≤ (e : ℝ) by linarith [hmem.2])
  rcases hinv.2.2 i hzi_gt hzi_le with hgood | hbad
  · exact hno_good i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi_gt, hzi_le, hgood⟩) hmem
  · have hφi : (n : ℝ) * φ i < (n : ℝ) * ϖ := mul_lt_mul_of_pos_left (hφ_lt i) hn_pos
    rcases min_le_iff.mp hbad with hleft | hright <;> linarith [hmem.1, hmem.2]

private theorem notSearch_image_of_segmentInv {ν M n : ℕ}
    {z : Fin (ν + 2) → ℕ} {Δτ ϖ : ℝ} {φ : Fin ν → ℝ}
    {intervals : Fin M → ℕ × ℕ} {psiOnTrimmed zHatOnInterval : Fin M → ℕ}
    (hz : IsChangepointGrid n z)
    (hspacing : ∀ r : Fin (ν + 1), (n : ℝ) * Δτ ≤ (z r.succ : ℝ) - (z r.castSucc : ℝ))
    (hΔτ : 0 < Δτ) (hϖ : ϖ = Δτ / 6) (hφ_lt : ∀ i : Fin ν, φ i < ϖ)
    (hint : ∀ m : Fin M, (intervals m).1 < (intervals m).2 ∧ (intervals m).2 ≤ n)
    (hΩ0 : notOmega0 n z Δτ intervals) (hΩ1 : notOmega1 n z ϖ intervals psiOnTrimmed)
    (hΩ2 : notOmega2 n z Δτ intervals psiOnTrimmed)
    (hΩ3 : notOmega3 n z Δτ φ intervals zHatOnInterval) :
    ∀ k s e : ℕ, e - s = k → notSegmentInv n z Δτ φ s e →
      ∃ f : Fin ν → ℕ,
        (∀ i ∈ goodChangepoints n z Δτ s e,
          |(f i : ℝ) - (z i.castSucc.succ : ℝ)| ≤ (n : ℝ) * φ i) ∧
          notSearch intervals psiOnTrimmed zHatOnInterval s e =
            (goodChangepoints n z Δτ s e).image f := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s e hk hinv
    let G := goodChangepoints n z Δτ s e
    let R := notRejectSet intervals psiOnTrimmed s e
    by_cases hG : G.Nonempty
    · obtain ⟨i', hi'⟩ := hG
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast
          (lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_changepointGrid_nonempty hz i'))
      have hnϖ_eq : (n : ℝ) * ϖ = (n : ℝ) * Δτ / 6 := by rw [hϖ]; ring
      obtain ⟨m', hm'_seed⟩ := hΩ0 i'
      have hi'_min := (le_min_iff.mp ((Finset.mem_filter.mp hi').2.2.2))
      have hm'_mem : m' ∈ R := mem_notRejectSet_iff.mpr
        ⟨by exact_mod_cast (show (s : ℝ) ≤ ((intervals m').1 : ℝ) by linarith [hm'_seed.1]),
         (hint m').1,
         by exact_mod_cast (show ((intervals m').2 : ℝ) ≤ (e : ℝ) by linarith [hm'_seed.2.2.2]),
         hΩ2 i' m' hm'_seed⟩
      have hR : R.Nonempty := ⟨m', hm'_mem⟩
      let m₀ := selectNarrowest intervals R hR
      have hm₀_spec := selectNarrowest_mem_and_le intervals R hR
      have hm₀_R := mem_notRejectSet_iff.mp hm₀_spec.1
      have hm₀_width : ((intervals m₀).2 : ℝ) - ((intervals m₀).1 : ℝ) ≤ (n : ℝ) * Δτ := by
        have hw_real : ((intervals m₀).2 : ℝ) - ((intervals m₀).1 : ℝ) ≤
            ((intervals m').2 : ℝ) - ((intervals m').1 : ℝ) := by
          have := (hint m₀).1.le; have := (hint m').1.le
          exact_mod_cast (hm₀_spec.2 m' hm'_mem)
        linarith [hm'_seed.1, hm'_seed.2.2.2]
      have hex_good : ∃ i₀ ∈ G,
          ((intervals m₀).1 : ℝ) + (n : ℝ) * ϖ < (z i₀.castSucc.succ : ℝ) ∧
            (z i₀.castSucc.succ : ℝ) ≤ ((intervals m₀).2 : ℝ) - (n : ℝ) * ϖ := by
        by_contra hnone
        have hnull := isNullTrimmedInterval_of_segmentInv_of_notMem_good hz hΔτ hϖ hφ_lt hinv
          ⟨hm₀_R.1, hm₀_R.2.1, hm₀_R.2.2.1⟩ fun i hi hmem ↦ hnone ⟨i, hi, hmem⟩
        have hzero := hΩ1 m₀ hnull
        linarith [hm₀_R.2.2.2]
      obtain ⟨i₀, hi₀_G, hi₀_left, hi₀_right⟩ := hex_good
      have hm₀_loc : IsLocalizableInterval n z Δτ i₀ (intervals m₀) :=
        ⟨le_min (by linarith) (by linarith), hm₀_width⟩
      let b := (intervals m₀).1 + zHatOnInterval m₀
      have hb_err : |(b : ℝ) - (z i₀.castSucc.succ : ℝ)| ≤ (n : ℝ) * φ i₀ := by
        have hcast : (b : ℝ) - (z i₀.castSucc.succ : ℝ) =
            (zHatOnInterval m₀ : ℝ) - ((z i₀.castSucc.succ : ℝ) - ((intervals m₀).1 : ℝ)) := by
          simp [b]; ring
        exact hcast ▸ hΩ3 i₀ m₀ hm₀_loc
      have hφi₀_lt : (n : ℝ) * φ i₀ < (n : ℝ) * ϖ := mul_lt_mul_of_pos_left (hφ_lt i₀) hn_pos
      have hb_abs := abs_le.mp hb_err
      have hs0_real : (s : ℝ) ≤ ((intervals m₀).1 : ℝ) := by exact_mod_cast hm₀_R.1
      have he0_real : ((intervals m₀).2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast hm₀_R.2.2.1
      have hsb : s < b := by exact_mod_cast (show (s : ℝ) < (b : ℝ) by linarith [hb_abs.1])
      have hbe : b < e := by exact_mod_cast (show (b : ℝ) < (e : ℝ) by linarith [hb_abs.2])
      have hsb_real : (s : ℝ) < (b : ℝ) := by exact_mod_cast hsb
      have hbe_real : (b : ℝ) < (e : ℝ) := by exact_mod_cast hbe
      have hφ_half : ∀ i : Fin ν, (n : ℝ) * φ i < (n : ℝ) * Δτ / 2 := fun i ↦ by
        have : φ i < Δτ / 2 := by linarith [hφ_lt i]
        have := mul_lt_mul_of_pos_left this hn_pos
        linarith
      have hinv_L : notSegmentInv n z Δτ φ s b := by
        refine ⟨hsb.le, hbe.le.trans hinv.2.1, fun i his hib ↦ ?_⟩
        have hib_r : (z i.castSucc.succ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hib
        rcases lt_trichotomy i i₀ with hilt | rfl | higt
        · have hgap := changepoint_gap_ge hz hspacing hilt
          rcases hinv.2.2 i his (hib.trans hbe.le) with hgood | hbad
          · exact Or.inl (le_min (le_min_iff.mp hgood).1 (by linarith [hb_abs.1]))
          · rcases min_le_iff.mp hbad with hl | hr
            · exact Or.inr ((min_le_left _ _).trans hl)
            · linarith [hφ_half i, hb_abs.1]
        · exact Or.inr ((min_le_right _ _).trans (by linarith [hb_abs.2]))
        · linarith [changepoint_gap_ge hz hspacing higt, hb_abs.2]
      have hinv_R : notSegmentInv n z Δτ φ b e := by
        refine ⟨hbe.le, hinv.2.1, fun i hbi hie ↦ ?_⟩
        have hbi_r : (b : ℝ) < (z i.castSucc.succ : ℝ) := by exact_mod_cast hbi
        rcases lt_trichotomy i i₀ with hilt | rfl | higt
        · linarith [changepoint_gap_ge hz hspacing hilt, hb_abs.1]
        · exact Or.inr ((min_le_left _ _).trans (by linarith [hb_abs.1]))
        · have hgap := changepoint_gap_ge hz hspacing higt
          rcases hinv.2.2 i (hsb.trans hbi) hie with hgood | hbad
          · exact Or.inl (le_min (by linarith [hb_abs.2]) (le_min_iff.mp hgood).2)
          · rcases min_le_iff.mp hbad with hl | hr
            · linarith [hφ_half i, hb_abs.2]
            · exact Or.inr ((min_le_right _ _).trans hr)
      have hG_L : goodChangepoints n z Δτ s b = G.filter (· < i₀) := by
        ext i
        simp only [G, goodChangepoints, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨his, hib, hmin⟩
          have hib_r : (z i.castSucc.succ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hib
          rcases lt_trichotomy i i₀ with hilt | rfl | higt
          · exact ⟨⟨his, hib.trans hbe.le,
              le_min (le_min_iff.mp hmin).1 (by linarith [(le_min_iff.mp hmin).2])⟩, hilt⟩
          · linarith [(le_min_iff.mp hmin).2, hb_abs.2]
          · linarith [changepoint_gap_ge hz hspacing higt, hb_abs.2]
        · rintro ⟨⟨his, _, hmin⟩, hilt⟩
          have hgap := changepoint_gap_ge hz hspacing hilt
          have hbi_m : (n : ℝ) * Δτ / 2 < (b : ℝ) - (z i.castSucc.succ : ℝ) := by
            linarith [hb_abs.1]
          have hib : z i.castSucc.succ ≤ b :=
            (Nat.cast_lt.mp (show (z i.castSucc.succ : ℝ) < (b : ℝ) by
              have : 0 < (n : ℝ) * Δτ / 2 := by positivity
              linarith)).le
          exact ⟨his, hib, le_min (le_min_iff.mp hmin).1 hbi_m.le⟩
      have hG_R : goodChangepoints n z Δτ b e = G.filter (i₀ < ·) := by
        ext i
        simp only [G, goodChangepoints, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hbi, hie, hmin⟩
          have hbi_r : (b : ℝ) < (z i.castSucc.succ : ℝ) := by exact_mod_cast hbi
          rcases lt_trichotomy i i₀ with hilt | rfl | higt
          · linarith [changepoint_gap_ge hz hspacing hilt, hb_abs.1]
          · linarith [(le_min_iff.mp hmin).1, hb_abs.1]
          · exact ⟨⟨hsb.trans hbi, hie,
              le_min (by linarith [(le_min_iff.mp hmin).1]) (le_min_iff.mp hmin).2⟩, higt⟩
        · rintro ⟨⟨_, hie, hmin⟩, higt⟩
          have hgap := changepoint_gap_ge hz hspacing higt
          have hbi_m : (n : ℝ) * Δτ / 2 < (z i.castSucc.succ : ℝ) - (b : ℝ) := by
            linarith [hb_abs.2]
          have hbi : b < z i.castSucc.succ :=
            Nat.cast_lt.mp (show (b : ℝ) < (z i.castSucc.succ : ℝ) by
              have : 0 < (n : ℝ) * Δτ / 2 := by positivity
              linarith)
          exact ⟨hbi, hie, le_min hbi_m.le (le_min_iff.mp hmin).2⟩
      obtain ⟨fL, hfL_err, hfL_eq⟩ := ih (b - s) (by omega) s b rfl hinv_L
      obtain ⟨fR, hfR_err, hfR_eq⟩ := ih (e - b) (by omega) b e rfl hinv_R
      let f : Fin ν → ℕ := fun i ↦ if i < i₀ then fL i else if i = i₀ then b else fR i
      refine ⟨f, fun i hi ↦ ?_, ?_⟩
      · rcases lt_trichotomy i i₀ with hilt | rfl | higt
        · simpa [f, hilt] using hfL_err i (hG_L ▸ Finset.mem_filter.mpr ⟨hi, hilt⟩)
        · simpa [f] using hb_err
        · simpa [f, asymm higt, higt.ne'] using
            hfR_err i (hG_R ▸ Finset.mem_filter.mpr ⟨hi, higt⟩)
      · have hunfold : notSearch intervals psiOnTrimmed zHatOnInterval s e =
            insert b (notSearch intervals psiOnTrimmed zHatOnInterval s b ∪
              notSearch intervals psiOnTrimmed zHatOnInterval b e) := by
          rw [notSearch_eq]
          dsimp only
          change (if hR' : R.Nonempty then _ else _) = _
          simp only [hR, ↓reduceDIte]
          change (if s < b ∧ b < e then _ else _) = _
          have hcond : (s < b ∧ b < e) = True := eq_true ⟨hsb, hbe⟩
          simp only [hcond, ↓reduceIte]
          rfl
        rw [hunfold, hfL_eq, hfR_eq, hG_L, hG_R]
        change insert b ((G.filter (· < i₀)).image fL ∪ (G.filter (i₀ < ·)).image fR) = G.image f
        ext x
        rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image,
          Finset.mem_image]
        constructor
        · rintro (rfl | ⟨i, hi_f, rfl⟩ | ⟨i, hi_f, rfl⟩)
          · exact ⟨i₀, hi₀_G, by simp [f]⟩
          · obtain ⟨hi, hilt⟩ := Finset.mem_filter.mp hi_f
            exact ⟨i, hi, by simp [f, hilt]⟩
          · obtain ⟨hi, higt⟩ := Finset.mem_filter.mp hi_f
            exact ⟨i, hi, by simp [f, asymm higt, higt.ne']⟩
        · rintro ⟨i, hi, rfl⟩
          rcases lt_trichotomy i i₀ with hilt | rfl | higt
          · exact Or.inr (Or.inl ⟨i, Finset.mem_filter.mpr ⟨hi, hilt⟩, by simp [f, hilt]⟩)
          · exact Or.inl (by simp [f])
          · exact Or.inr (Or.inr ⟨i, Finset.mem_filter.mpr ⟨hi, higt⟩,
              by simp [f, asymm higt, higt.ne']⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hG
      have hR_empty : ¬ R.Nonempty := by
        rintro ⟨m, hm⟩
        have hm' := mem_notRejectSet_iff.mp hm
        have hnull := isNullTrimmedInterval_of_segmentInv_of_notMem_good hz hΔτ hϖ hφ_lt hinv
          ⟨hm'.1, hm'.2.1, hm'.2.2.1⟩ fun i hi ↦ by
            have : i ∈ G := hi; simp [hG] at this
        have hzero := hΩ1 m hnull
        linarith [hm'.2.2.2]
      refine ⟨fun _ ↦ 0, fun i hi ↦ ?_, ?_⟩
      · have : i ∈ G := hi; simp [hG] at this
      · change notSearch intervals psiOnTrimmed zHatOnInterval s e = G.image _
        rw [notSearch_eq, hG]
        dsimp only
        change (if hR' : R.Nonempty then _ else _) = _
        simp [hR_empty]

/-- **Theorem 6, Part 1 (`\label{Thm:Multiple}`, `cpreg.tex:502-505, 1145-1169`)**:
on `\Omega_0 \cap \Omega_1 \cap \Omega_2 \cap \Omega_3`, Algorithm 3 (`narrowestOverThreshold`)
outputs strictly increasing estimates `\hat{z}_1 < \cdots < \hat{z}_{\hat{\nu}}` of exact count
`\hat{\nu} = \nu` satisfying `|\hat{z}_i - z_i| \le n \phi_i` and `n^{-1} |\hat{z}_i - z_i| \le
\phi_i` for every `i \in [\nu]`. -/
theorem thm_multiple_deterministic {ν M n : ℕ}
    {z : Fin (ν + 2) → ℕ} {Δτ ϖ : ℝ} {φ : Fin ν → ℝ}
    {intervals : Fin M → ℕ × ℕ} {psiOnTrimmed zHatOnInterval : Fin M → ℕ}
    (hz : IsChangepointGrid n z)
    (hspacing : ∀ r : Fin (ν + 1), (n : ℝ) * Δτ ≤ (z r.succ : ℝ) - (z r.castSucc : ℝ))
    (hΔτ : 0 < Δτ) (hϖ : ϖ = Δτ / 6) (hφ_lt : ∀ i : Fin ν, φ i < ϖ)
    (hint : ∀ m : Fin M, (intervals m).1 < (intervals m).2 ∧ (intervals m).2 ≤ n)
    (hΩ0 : notOmega0 n z Δτ intervals) (hΩ1 : notOmega1 n z ϖ intervals psiOnTrimmed)
    (hΩ2 : notOmega2 n z Δτ intervals psiOnTrimmed)
    (hΩ3 : notOmega3 n z Δτ φ intervals zHatOnInterval) :
    let out := narrowestOverThreshold n intervals psiOnTrimmed zHatOnInterval
    out.Pairwise (· < ·) ∧
      ∃ hlen : out.length = ν,
        ∀ i : Fin ν,
          |(out[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) : ℝ) - (z i.castSucc.succ : ℝ)| ≤
              (n : ℝ) * φ i ∧
            (n : ℝ)⁻¹ *
                |(out[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) : ℝ) - (z i.castSucc.succ : ℝ)| ≤
              φ i := by
  dsimp only
  have hroot_good : goodChangepoints n z Δτ 0 n = Finset.univ := by
    ext i
    simp only [goodChangepoints, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast
        (lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_changepointGrid_nonempty hz i))
    obtain ⟨hleft, hright⟩ := changepoint_margins_ge hz hspacing i
    have hpos : 0 < (n : ℝ) * Δτ := mul_pos hn_pos hΔτ
    have hgt : 0 < z i.castSucc.succ := by
      exact_mod_cast (show (0 : ℝ) < (z i.castSucc.succ : ℝ) by linarith)
    have hle : z i.castSucc.succ ≤ n := by
      exact_mod_cast (show (z i.castSucc.succ : ℝ) ≤ (n : ℝ) by linarith)
    exact ⟨hgt, hle, le_min (by simp; linarith) (by linarith)⟩
  have hroot_inv : notSegmentInv n z Δτ φ 0 n :=
    ⟨Nat.zero_le n, le_rfl, fun i _ _ ↦ Or.inl
      (Finset.mem_filter.mp (hroot_good.symm ▸ Finset.mem_univ i)).2.2.2⟩
  obtain ⟨f, hf_err, hf_eq⟩ :=
    notSearch_image_of_segmentInv hz hspacing hΔτ hϖ hφ_lt hint hΩ0 hΩ1 hΩ2 hΩ3
      (n - 0) 0 n rfl hroot_inv
  rw [hroot_good] at hf_err hf_eq
  have hf_mono : StrictMono f := fun i j hij ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast
        (lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_changepointGrid_nonempty hz i))
    have hgap := changepoint_gap_ge hz hspacing hij
    have hi_err := abs_le.mp (hf_err i (Finset.mem_univ i))
    have hj_err := abs_le.mp (hf_err j (Finset.mem_univ j))
    have hφi := mul_lt_mul_of_pos_left (hϖ ▸ hφ_lt i) hn_pos
    have hφj := mul_lt_mul_of_pos_left (hϖ ▸ hφ_lt j) hn_pos
    exact_mod_cast (show (f i : ℝ) < (f j : ℝ) by linarith [hi_err.2, hj_err.1])
  let out := narrowestOverThreshold n intervals psiOnTrimmed zHatOnInterval
  have hout_sort : out = (Finset.univ.image f).sort (· ≤ ·) := by
    dsimp [out]; rw [narrowestOverThreshold_def, hf_eq]
  have hout_eq : out = List.ofFn f := by
    have hperm : out.Perm (List.ofFn f) := by
      rw [List.perm_ext_iff_of_nodup]
      · intro x; rw [hout_sort, Finset.mem_sort, Finset.mem_image, List.mem_ofFn]; simp
      · rw [hout_sort]; exact Finset.sort_nodup _ _
      · exact (List.pairwise_ofFn.mpr hf_mono).imp ne_of_lt
    refine hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) ?_
      ((List.pairwise_ofFn.mpr hf_mono).imp le_of_lt)
    rw [hout_sort]
    exact Finset.pairwise_sort _ _
  have hpair : out.Pairwise (· < ·) := by rw [hout_eq]; exact List.pairwise_ofFn.mpr hf_mono
  have hlen : out.length = ν := by rw [hout_eq, List.length_ofFn]
  refine ⟨hpair, hlen, fun i ↦ ?_⟩
  have hget : out[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) = f i := by simp [hout_eq]
  rw [hget]
  have herr := hf_err i (Finset.mem_univ i)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast
      (lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_changepointGrid_nonempty hz i))
  exact ⟨herr, (inv_mul_le_iff₀ hn_pos).mpr herr⟩

/-! ### 3. Discrete Uniform Interval Law, Small-`n` Counterexample, and Repaired Bound -/

/-- Discrete candidate interval set `{(s, e) ∈ ℕ × ℕ : s < e ∧ e ≤ n}` (`cpreg.tex:335`). -/
def discreteIntervalSet (n : ℕ) : Set (ℕ × ℕ) :=
  {se : ℕ × ℕ | se.1 < se.2 ∧ se.2 ≤ n}

theorem discreteIntervalSet_def (n : ℕ) :
    discreteIntervalSet n = {se : ℕ × ℕ | se.1 < se.2 ∧ se.2 ≤ n} := by rfl

theorem mem_discreteIntervalSet_iff {n : ℕ} {se : ℕ × ℕ} :
    se ∈ discreteIntervalSet n ↔ se.1 < se.2 ∧ se.2 ≤ n := by rfl

/-- Uniform probability distribution on `discreteIntervalSet n` (`cpreg.tex:335`). -/
def uniformDiscreteIntervalLaw (n : ℕ) : Measure (ℕ × ℕ) :=
  ProbabilityTheory.uniformOn (discreteIntervalSet n)

theorem uniformDiscreteIntervalLaw_def (n : ℕ) :
    uniformDiscreteIntervalLaw n = ProbabilityTheory.uniformOn (discreteIntervalSet n) := by rfl

private def discreteIntervalFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic n ×ˢ Finset.Iic n).filter fun se ↦ se.1 < se.2

private theorem coe_discreteIntervalFinset (n : ℕ) :
    (discreteIntervalFinset n : Set (ℕ × ℕ)) = discreteIntervalSet n := by
  ext ⟨s, e⟩
  simp only [discreteIntervalFinset, Finset.coe_filter, Finset.mem_product, Finset.mem_Iic,
    mem_discreteIntervalSet_iff, Set.mem_ofPred_eq]
  omega

private theorem two_mul_card_discreteIntervalFinset (n : ℕ) :
    2 * (discreteIntervalFinset n).card = n * (n + 1) := by
  induction n with
  | zero =>
    have hempty : discreteIntervalFinset 0 = ∅ := by
      ext ⟨s, e⟩; simp [discreteIntervalFinset]; omega
    simp [hempty]
  | succ m ih =>
    let topSlice : Finset (ℕ × ℕ) := (Finset.range (m + 1)).image fun s ↦ (s, m + 1)
    have hsplit : discreteIntervalFinset (m + 1) = discreteIntervalFinset m ∪ topSlice := by
      ext ⟨s, e⟩
      simp only [discreteIntervalFinset, topSlice, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Iic, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        by_cases he : e ≤ m
        · left; omega
        · right; exact ⟨s, by omega, Prod.ext rfl (by omega)⟩
      · rintro (h | ⟨a, ha, hab⟩)
        · omega
        · injection hab with hs he; omega
    have hdisj : Disjoint (discreteIntervalFinset m) topSlice := by
      rw [Finset.disjoint_left]
      intro ⟨s, e⟩ h1 h2
      simp only [discreteIntervalFinset, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Iic] at h1
      simp only [topSlice, Finset.mem_image, Finset.mem_range] at h2
      rcases h2 with ⟨a, _, hab⟩
      injection hab with _ he; omega
    have hcard : (discreteIntervalFinset (m + 1)).card =
        (discreteIntervalFinset m).card + (m + 1) := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_range]
    calc 2 * (discreteIntervalFinset (m + 1)).card
        = 2 * (discreteIntervalFinset m).card + 2 * (m + 1) := by omega
      _ = m * (m + 1) + 2 * (m + 1) := by rw [ih]
      _ = (m + 1) * (m + 1 + 1) := by ring

private theorem finite_discreteIntervalSet (n : ℕ) : (discreteIntervalSet n).Finite :=
  coe_discreteIntervalFinset n ▸ Finset.finite_toSet _

theorem isProbabilityMeasure_uniformDiscreteIntervalLaw {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (uniformDiscreteIntervalLaw n) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (finite_discreteIntervalSet n)
    ⟨(0, 1), by simp [discreteIntervalSet, hn]⟩

theorem ae_mem_discreteIntervalSet_uniformDiscreteIntervalLaw (n : ℕ) :
    ∀ᵐ se ∂uniformDiscreteIntervalLaw n, se ∈ discreteIntervalSet n := by
  rw [ae_iff, show {se : ℕ × ℕ | se ∉ discreteIntervalSet n} = (discreteIntervalSet n)ᶜ from rfl,
    uniformDiscreteIntervalLaw,
    (ProbabilityTheory.uniformOn_eq_zero_iff (finite_discreteIntervalSet n)).mpr
      (Set.inter_compl_self _)]

private theorem ae_mem_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {ν₀ : Measure α} {X : Ω → α} {S : Set α}
    (hX : HasLaw X ν₀ μ) (hS : MeasurableSet S) (hae : ∀ᵐ x ∂ν₀, x ∈ S) :
    ∀ᵐ ω ∂μ, X ω ∈ S := by
  rw [ae_iff] at hae ⊢
  exact (hX.measure_eq hS.compl).trans hae

private theorem iIndepFun_eval_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (ν : ι → Measure α) [∀ i, IsProbabilityMeasure (ν i)] :
    iIndepFun (fun i (ω : ι → α) ↦ ω i) (Measure.pi ν) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpi : (⋂ i ∈ S, (fun ω : ι → α ↦ ω i) ⁻¹' sets i) =
      Set.univ.pi (fun i ↦ if i ∈ S then sets i else Set.univ) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h i ↦ by by_cases hi : i ∈ S <;> simp [hi, h i],
      fun h i hi ↦ by simpa [hi] using h i⟩
  rw [hpi, Measure.pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
  have h1 : (∏ x ∈ Finset.univ.filter (· ∈ S), ν x (if x ∈ S then sets x else Set.univ)) =
      ∏ i ∈ S, ν i (sets i) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  have h2 : (∏ x ∈ Finset.univ.filter (fun x ↦ x ∉ S),
      ν x (if x ∈ S then sets x else Set.univ)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by rw [Finset.mem_filter] at hi; simp [hi.2]
  rw [h1, h2, mul_one]
  exact Finset.prod_congr rfl fun i hi ↦
    ((measurePreserving_eval ν i).measure_preimage (hsets i hi).nullMeasurableSet).symm

/-- **Erratum 4 counterexample (`cpreg.tex:508, 1141`)**: at `n = 2`, `ν = 1`, `z = ![0, 1, 2]`,
`Δτ = 1 / 2`, `ϖ = (1 / 2) / 6`, `M = 100`, and `φ = fun _ ↦ 1 / 24`, i.i.d. intervals with law
`uniformDiscreteIntervalLaw 2` satisfy every hypothesis of Theorem 6 (`cpreg.tex:490-505`),
`\mathcal{I}_1` and `\tilde{\mathcal{I}}_1` are empty, `\Omega_1 = \Omega_2 = \Omega_3 =
\mathrm{univ}`, `narrowestOverThreshold` returns `[]` of length `0 ≠ 1` everywhere (left-hand side
probability `0`), while the literal right-hand side `1 - \exp(-25 / 36)` is strictly positive. -/
theorem exists_thm_multiple_small_n_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (intervals : Ω → Fin 100 → ℕ × ℕ) (psi zHat : Ω → Fin 100 → ℕ),
      let z : Fin (1 + 2) → ℕ := ![0, 1, 2]
      let Δτ : ℝ := 1 / 2
      let ϖ : ℝ := Δτ / 6
      let φ : Fin 1 → ℝ := fun _ ↦ 1 / 24
      IsProbabilityMeasure μ ∧
        IsChangepointGrid 2 z ∧
        (∀ r : Fin 2, (2 : ℝ) * Δτ ≤ (z r.succ : ℝ) - (z r.castSucc : ℝ)) ∧
        0 < Δτ ∧
        (∀ i : Fin 1, 0 < φ i ∧ φ i < ϖ) ∧
        iIndepFun (fun m ω ↦ intervals ω m) μ ∧
        (∀ m : Fin 100, HasLaw (fun ω ↦ intervals ω m) (uniformDiscreteIntervalLaw 2) μ) ∧
        (∀ ω : Ω, ∀ m : Fin 100, (intervals ω m).1 < (intervals ω m).2 ∧ (intervals ω m).2 ≤ 2) ∧
        (∀ i : Fin 1, ∀ se : ℕ × ℕ, ¬ IsSeededInterval 2 z Δτ i se) ∧
        (∀ i : Fin 1, ∀ se : ℕ × ℕ, ¬ IsLocalizableInterval 2 z Δτ i se) ∧
        {ω : Ω | notOmega1 2 z ϖ (intervals ω) (psi ω)} = Set.univ ∧
        {ω : Ω | notOmega2 2 z Δτ (intervals ω) (psi ω)} = Set.univ ∧
        {ω : Ω | notOmega3 2 z Δτ φ (intervals ω) (zHat ω)} = Set.univ ∧
        (∀ ω : Ω, narrowestOverThreshold 2 (intervals ω) (psi ω) (zHat ω) = []) ∧
        μ.real {ω : Ω |
          let out := narrowestOverThreshold 2 (intervals ω) (psi ω) (zHat ω)
          ∃ hlen : out.length = 1,
            ∀ i : Fin 1,
              (2 : ℝ)⁻¹ *
                  |(out[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) : ℝ) - (z i.castSucc.succ : ℝ)| ≤
                φ i} <
          1 - μ.real {ω : Ω | notOmega1 2 z ϖ (intervals ω) (psi ω)}ᶜ -
            μ.real {ω : Ω | notOmega2 2 z Δτ (intervals ω) (psi ω)}ᶜ -
            μ.real {ω : Ω | notOmega3 2 z Δτ φ (intervals ω) (zHat ω)}ᶜ -
            (1 : ℝ) * Real.exp (-Δτ ^ 2 * (100 : ℝ) / 36) := by
  let ν₂ : Measure (ℕ × ℕ) := uniformDiscreteIntervalLaw 2
  have hprob₂ : IsProbabilityMeasure ν₂ :=
    isProbabilityMeasure_uniformDiscreteIntervalLaw (by decide : 1 ≤ 2)
  let Ω := Fin 100 → ℕ × ℕ
  let μ : Measure Ω := Measure.pi fun _ : Fin 100 ↦ ν₂
  let fix : ℕ × ℕ → ℕ × ℕ := fun se ↦ if se.1 < se.2 ∧ se.2 ≤ 2 then se else (0, 1)
  let intervals : Ω → Fin 100 → ℕ × ℕ := fun ω m ↦ fix (ω m)
  let psi : Ω → Fin 100 → ℕ := fun _ _ ↦ 0
  let zHat : Ω → Fin 100 → ℕ := fun _ _ ↦ 0
  refine ⟨Ω, inferInstance, μ, intervals, psi, zHat, ?_⟩
  dsimp only
  let z : Fin (1 + 2) → ℕ := ![0, 1, 2]
  let Δτ : ℝ := 1 / 2
  let ϖ : ℝ := Δτ / 6
  let φ : Fin 1 → ℝ := fun _ ↦ 1 / 24
  have hfix_ae : ∀ m : Fin 100, (fun ω : Ω ↦ intervals ω m) =ᵐ[μ] (fun ω : Ω ↦ ω m) := by
    intro m
    have heval := (measurePreserving_eval (fun _ : Fin 100 ↦ ν₂) m).quasiMeasurePreserving
    filter_upwards [heval.ae (ae_mem_discreteIntervalSet_uniformDiscreteIntervalLaw 2)] with ω hω
    change ω m ∈ discreteIntervalSet 2 at hω
    rw [mem_discreteIntervalSet_iff] at hω
    simp [intervals, fix, hω]
  have hindep : iIndepFun (fun m (ω : Ω) ↦ intervals ω m) μ :=
    (iIndepFun_congr fun m ↦ (hfix_ae m).symm).mp (iIndepFun_eval_pi (fun _ : Fin 100 ↦ ν₂))
  have hlaw : ∀ m : Fin 100, HasLaw (fun ω : Ω ↦ intervals ω m) ν₂ μ := fun m ↦
    ((measurePreserving_eval (fun _ : Fin 100 ↦ ν₂) m).hasLaw).congr (hfix_ae m)
  have hno_seed : ∀ i : Fin 1, ∀ se : ℕ × ℕ, ¬ IsSeededInterval 2 z Δτ i se := by
    intro i ⟨s, e⟩ hseed
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    rw [isSeededInterval_iff] at hseed
    have hz1 : z (0 : Fin 1).castSucc.succ = 1 := rfl
    rw [hz1] at hseed
    by_cases hs0 : s = 0
    · subst hs0; norm_num [Δτ] at hseed
    · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hs0)
      linarith [show Δτ = 1 / 2 from rfl, hseed.2.1]
  have hno_loc : ∀ i : Fin 1, ∀ se : ℕ × ℕ, ¬ IsLocalizableInterval 2 z Δτ i se := by
    intro i ⟨s, e⟩ hloc
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    rw [isLocalizableInterval_iff] at hloc
    dsimp only at hloc
    have hz1 : z (0 : Fin 1).castSucc.succ = 1 := rfl
    rw [hz1] at hloc
    have hmin := le_min_iff.mp hloc.1
    have hs_lt : (s : ℝ) < 1 := by linarith [show Δτ = 1 / 2 from rfl, hmin.1]
    have he_gt : (1 : ℝ) < (e : ℝ) := by linarith [show Δτ = 1 / 2 from rfl, hmin.2]
    have hs0 : s = 0 := by simpa using hs_lt
    have he2 : 1 < e := Nat.cast_lt.mp (show ((1 : ℕ) : ℝ) < (e : ℝ) by push_cast; exact he_gt)
    subst hs0
    norm_num [Δτ] at hloc
    omega
  have hout_nil : ∀ ω : Ω, narrowestOverThreshold 2 (intervals ω) (psi ω) (zHat ω) = [] := by
    intro ω
    have hR : ¬ (notRejectSet (intervals ω) (psi ω) 0 2).Nonempty := by
      rintro ⟨m, hm⟩; rw [mem_notRejectSet_iff] at hm; simp [psi] at hm
    rw [narrowestOverThreshold_def, notSearch_eq]; simp [hR]
  have hΩ1_univ : {ω : Ω | notOmega1 2 z ϖ (intervals ω) (psi ω)} = Set.univ := by
    ext ω; simp [notOmega1, psi]
  have hΩ2_univ : {ω : Ω | notOmega2 2 z Δτ (intervals ω) (psi ω)} = Set.univ :=
    Set.eq_univ_of_forall fun _ i _ hm ↦ absurd hm (hno_seed i _)
  have hΩ3_univ : {ω : Ω | notOmega3 2 z Δτ φ (intervals ω) (zHat ω)} = Set.univ :=
    Set.eq_univ_of_forall fun _ i _ hm ↦ absurd hm (hno_loc i _)
  have hgrid : IsChangepointGrid 2 z := by
    rw [isChangepointGrid_iff]
    refine ⟨rfl, rfl, fun a b hab ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [z]
  have hsp : ∀ r : Fin 2, (2 : ℝ) * Δτ ≤ (z r.succ : ℝ) - (z r.castSucc : ℝ) := by
    intro r; fin_cases r <;> norm_num [z, Δτ]
  have hφ_bds : ∀ i : Fin 1, 0 < φ i ∧ φ i < ϖ := by
    intro i; fin_cases i; norm_num [φ, ϖ, Δτ]
  have hvalid : ∀ ω : Ω, ∀ m : Fin 100, (intervals ω m).1 < (intervals ω m).2 ∧
      (intervals ω m).2 ≤ 2 := by
    intro ω m; simp only [intervals, fix]; split_ifs with h; exacts [h, by decide]
  have hstrict : μ.real {ω : Ω |
      let out := narrowestOverThreshold 2 (intervals ω) (psi ω) (zHat ω)
      ∃ hlen : out.length = 1,
        ∀ i : Fin 1,
          (2 : ℝ)⁻¹ *
              |(out[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) : ℝ) - (z i.castSucc.succ : ℝ)| ≤
            φ i} <
      1 - μ.real {ω : Ω | notOmega1 2 z ϖ (intervals ω) (psi ω)}ᶜ -
        μ.real {ω : Ω | notOmega2 2 z Δτ (intervals ω) (psi ω)}ᶜ -
        μ.real {ω : Ω | notOmega3 2 z Δτ φ (intervals ω) (zHat ω)}ᶜ -
        (1 : ℝ) * Real.exp (-Δτ ^ 2 * (100 : ℝ) / 36) := by
    have hempty : {ω : Ω |
        let out := narrowestOverThreshold 2 (intervals ω) (psi ω) (zHat ω)
        ∃ hlen : out.length = 1,
          ∀ i : Fin 1,
            (2 : ℝ)⁻¹ *
                |(out[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) : ℝ) - (z i.castSucc.succ : ℝ)| ≤
              φ i} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨hlen, _⟩ ↦ by simp [hout_nil ω] at hlen
    rw [hempty, hΩ1_univ, hΩ2_univ, hΩ3_univ]
    simp only [Set.compl_univ, measureReal_empty, sub_zero, one_mul]
    have hexp : Real.exp (-Δτ ^ 2 * (100 : ℝ) / 36) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num [Δτ]
    linarith
  exact ⟨inferInstance, hgrid, hsp, by norm_num [Δτ], hφ_bds, hindep, hlaw, hvalid, hno_seed,
    hno_loc, hΩ1_univ, hΩ2_univ, hΩ3_univ, hout_nil, hstrict⟩

private theorem nine_mul_sq_le_sixteen_mul_card_Icc_sq {L : ℝ} (hL : 2 ≤ L) :
    9 * L ^ 2 ≤ 16 * ((Finset.Icc (Nat.ceil (2 * L)) (Nat.floor (3 * L))).card : ℝ) ^ 2 := by
  let a := Nat.ceil (2 * L)
  let b := Nat.floor (3 * L)
  have ha_lt : (a : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb_gt : 3 * L < (b : ℝ) + 1 := Nat.lt_floor_add_one (3 * L)
  have hab_lt : a < b := by exact_mod_cast (show (a : ℝ) < (b : ℝ) by linarith)
  let m := (Finset.Icc a b).card
  have hm_real : (m : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
    have hab_le : a ≤ b + 1 := by omega
    rw [show m = b + 1 - a from Nat.card_Icc a b, Nat.cast_sub hab_le, Nat.cast_add, Nat.cast_one]
  have hL_lt_m1 : L < (m : ℝ) + 1 := by linarith
  have hm_ge2 : 2 ≤ m := by
    have hm_gt : 1 < m := Nat.cast_lt.mp (show ((1 : ℕ) : ℝ) < (m : ℝ) by push_cast; linarith)
    omega
  by_cases hm3 : 3 ≤ m
  · have hm3_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    nlinarith
  · have hm2 : m = 2 := by omega
    have hm2_real : (m : ℝ) = 2 := by exact_mod_cast hm2
    have hL_lt : L < 8 / 3 := by
      by_contra hge
      push Not at hge
      by_cases hL3 : 3 ≤ L
      · linarith
      · push Not at hL3
        have ha6 : a ≤ 6 := Nat.ceil_le.mpr (by norm_num; linarith)
        have hb8 : 8 ≤ b := Nat.le_floor (by norm_num; linarith)
        have : m = b + 1 - a := Nat.card_Icc a b
        omega
    nlinarith

/-- Under `12 ≤ n * Δτ`, a single draw from `uniformDiscreteIntervalLaw n` lands in
`IsSeededInterval n z Δτ i` with probability at least `Δτ ^ 2 / 36` (`cpreg.tex:1141`). -/
theorem measureReal_isSeededInterval_ge_of_twelve_le {ν n : ℕ} {z : Fin (ν + 2) → ℕ} {Δτ : ℝ}
    (hz : IsChangepointGrid n z)
    (hspacing : ∀ r : Fin (ν + 1), (n : ℝ) * Δτ ≤ (z r.succ : ℝ) - (z r.castSucc : ℝ))
    (hΔτ : 0 < Δτ) (h12 : 12 ≤ (n : ℝ) * Δτ) (i : Fin ν) :
    Δτ ^ 2 / 36 ≤ (uniformDiscreteIntervalLaw n).real {se | IsSeededInterval n z Δτ i se} := by
  let L : ℝ := (n : ℝ) * Δτ / 6
  have hL_eq : 6 * L = (n : ℝ) * Δτ := by dsimp [L]; ring
  have hL2 : 2 ≤ L := by linarith
  obtain ⟨hleft_margin, hright_margin⟩ := changepoint_margins_ge hz hspacing i
  have hn24_real : (24 : ℝ) ≤ (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) by linarith)
  let K : Finset ℕ := Finset.Icc (Nat.ceil (2 * L)) (Nat.floor (3 * L))
  have hK_mem : ∀ k ∈ K, 2 * L ≤ (k : ℝ) ∧ (k : ℝ) ≤ 3 * L ∧ k ≤ z i.castSucc.succ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_lo : 2 * L ≤ (k : ℝ) := (Nat.le_ceil (2 * L)).trans (by exact_mod_cast hk.1)
    have hk_hi : (k : ℝ) ≤ 3 * L :=
      (by exact_mod_cast hk.2 : (k : ℝ) ≤ (Nat.floor (3 * L) : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hk_zi : (k : ℝ) ≤ (z i.castSucc.succ : ℝ) := by linarith
    exact ⟨hk_lo, hk_hi, by exact_mod_cast hk_zi⟩
  let S_left : Finset ℕ := K.image fun k ↦ z i.castSucc.succ - k
  let S_right : Finset ℕ := K.image fun k ↦ z i.castSucc.succ + k
  have hcard_left : S_left.card = K.card := Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have := (hK_mem k₁ hk₁).2.2; have := (hK_mem k₂ hk₂).2.2; omega
  have hcard_right : S_right.card = K.card := Finset.card_image_of_injOn fun _ _ _ _ heq ↦ by omega
  let prodSet : Finset (ℕ × ℕ) := S_left ×ˢ S_right
  have hprod_sub_seed : (prodSet : Set (ℕ × ℕ)) ⊆ {se | IsSeededInterval n z Δτ i se} := by
    rintro ⟨s, e⟩ hse
    simp only [prodSet, S_left, S_right, Finset.coe_product, Set.mem_prod, Finset.mem_coe,
      Finset.mem_image] at hse
    rcases hse with ⟨⟨k₁, hk₁, rfl⟩, ⟨k₂, hk₂, rfl⟩⟩
    obtain ⟨hk₁_lo, hk₁_hi, hk₁_le⟩ := hK_mem k₁ hk₁
    obtain ⟨hk₂_lo, hk₂_hi, _⟩ := hK_mem k₂ hk₂
    change IsSeededInterval n z Δτ i _
    rw [isSeededInterval_iff]
    have hs_cast : ((z i.castSucc.succ - k₁ : ℕ) : ℝ) = (z i.castSucc.succ : ℝ) - (k₁ : ℝ) :=
      Nat.cast_sub hk₁_le
    have he_cast : ((z i.castSucc.succ + k₂ : ℕ) : ℝ) = (z i.castSucc.succ : ℝ) + (k₂ : ℝ) := by
      push_cast; ring
    rw [hs_cast, he_cast]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hprod_sub_disc : prodSet ⊆ discreteIntervalFinset n := by
    intro se hse
    have hseed := isSeededInterval_iff.mp (hprod_sub_seed hse)
    have hlt : se.1 < se.2 := by
      exact_mod_cast (show (se.1 : ℝ) < (se.2 : ℝ) by linarith [hseed.2.1, hseed.2.2.1])
    have hle : se.2 ≤ n := by
      exact_mod_cast (show (se.2 : ℝ) ≤ (n : ℝ) by linarith [hseed.2.2.2])
    simp only [discreteIntervalFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    exact ⟨⟨hlt.le.trans hle, hle⟩, hlt⟩
  have : IsProbabilityMeasure (uniformDiscreteIntervalLaw n) :=
    isProbabilityMeasure_uniformDiscreteIntervalLaw hn1
  have hmono : (uniformDiscreteIntervalLaw n).real (prodSet : Set (ℕ × ℕ)) ≤
      (uniformDiscreteIntervalLaw n).real {se | IsSeededInterval n z Δτ i se} :=
    measureReal_mono hprod_sub_seed
  have heval : (uniformDiscreteIntervalLaw n).real (prodSet : Set (ℕ × ℕ)) =
      ((K.card : ℝ) ^ 2) / ((discreteIntervalFinset n).card : ℝ) := by
    rw [Measure.real, uniformDiscreteIntervalLaw, ← coe_discreteIntervalFinset,
      ProbabilityTheory.uniformOn_apply_finset, Finset.inter_eq_right.mpr hprod_sub_disc,
      ENNReal.toReal_div]
    simp [prodSet, Finset.card_product, hcard_left, hcard_right, sq]
  rw [heval] at hmono
  refine le_trans ?_ hmono
  have hcard_disc_real : 2 * ((discreteIntervalFinset n).card : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast two_mul_card_discreteIntervalFinset n
  have hcard_pos : (0 : ℝ) < ((discreteIntervalFinset n).card : ℝ) := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h9 : 9 * L ^ 2 ≤ 16 * (K.card : ℝ) ^ 2 := nine_mul_sq_le_sixteen_mul_card_Icc_sq hL2
  rw [div_le_div_iff₀ (by norm_num) hcard_pos]
  have hL_def : (n : ℝ) * Δτ = 6 * L := by dsimp [L]; ring
  have hstep2 : 9 * L ^ 2 * ((n : ℝ) + 1) ≤ 18 * (K.card : ℝ) ^ 2 * (n : ℝ) := by
    calc 9 * L ^ 2 * ((n : ℝ) + 1)
        ≤ 16 * (K.card : ℝ) ^ 2 * ((n : ℝ) + 1) := by nlinarith
      _ = (K.card : ℝ) ^ 2 * (16 * ((n : ℝ) + 1)) := by ring
      _ ≤ (K.card : ℝ) ^ 2 * (18 * (n : ℝ)) := by nlinarith [sq_nonneg (K.card : ℝ)]
      _ = 18 * (K.card : ℝ) ^ 2 * (n : ℝ) := by ring
  have hstep3 : ((n : ℝ) * Δτ) ^ 2 * (2 * ((discreteIntervalFinset n).card : ℝ)) ≤
      72 * (K.card : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
    rw [hL_def, hcard_disc_real]; nlinarith
  nlinarith [sq_pos_of_pos hn_pos]

private theorem measureReal_forall_exists_ge_of_iid {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {ν₀ : Measure α} [IsProbabilityMeasure ν₀]
    {ν M : ℕ} {A : Fin ν → Set α} {p₀ : ℝ}
    (hA_meas : ∀ i : Fin ν, MeasurableSet (A i))
    (hA_ge : ∀ i : Fin ν, p₀ ≤ ν₀.real (A i)) {f : Ω → Fin M → α}
    (hindep : iIndepFun (fun m ω ↦ f ω m) μ)
    (hlaw : ∀ m : Fin M, HasLaw (fun ω ↦ f ω m) ν₀ μ) :
    1 - (ν : ℝ) * Real.exp (-p₀ * (M : ℝ)) ≤
      μ.real {ω : Ω | ∀ i : Fin ν, ∃ m : Fin M, f ω m ∈ A i} := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let E : Set Ω := {ω : Ω | ∀ i : Fin ν, ∃ m : Fin M, f ω m ∈ A i}
  have hE_eq : E = ⋂ i : Fin ν, ⋃ m : Fin M, (fun ω ↦ f ω m) ⁻¹' (A i) := by ext ω; simp [E]
  have hE_nullmeas : NullMeasurableSet E μ := by
    rw [hE_eq]
    exact NullMeasurableSet.iInter fun i ↦ NullMeasurableSet.iUnion fun m ↦
      (hlaw m).aemeasurable.nullMeasurable (hA_meas i)
  have hE_compl_sum : μ.real E + μ.real Eᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl₀ (μ := μ) hE_nullmeas
  have hE_compl_eq : Eᶜ = ⋃ i : Fin ν, ⋂ m : Fin M, (fun ω ↦ f ω m) ⁻¹' (A i)ᶜ := by
    rw [hE_eq]; ext ω; simp
  have hcompl_le : μ.real Eᶜ ≤ (ν : ℝ) * Real.exp (-p₀ * (M : ℝ)) := by
    rw [hE_compl_eq]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hterm : ∀ i : Fin ν,
        μ.real (⋂ m : Fin M, (fun ω ↦ f ω m) ⁻¹' (A i)ᶜ) ≤ Real.exp (-p₀ * (M : ℝ)) := by
      intro i
      have hinter_eq : (⋂ m : Fin M, (fun ω ↦ f ω m) ⁻¹' (A i)ᶜ) =
          ⋂ m ∈ (Finset.univ : Finset (Fin M)), (fun ω ↦ f ω m) ⁻¹' (A i)ᶜ := by ext ω; simp
      have hmeas_prod : μ (⋂ m : Fin M, (fun ω ↦ f ω m) ⁻¹' (A i)ᶜ) = (ν₀ (A i)ᶜ) ^ M := by
        rw [hinter_eq,
          hindep.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ (hA_meas i).compl)]
        have hcongr : ∀ m ∈ (Finset.univ : Finset (Fin M)),
            μ ((fun ω ↦ f ω m) ⁻¹' (A i)ᶜ) = ν₀ (A i)ᶜ := fun m _ ↦
          (hlaw m).measure_eq (hA_meas i).compl
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Measure.real, hmeas_prod, ENNReal.toReal_pow, ← Measure.real,
        show ν₀.real (A i)ᶜ = 1 - ν₀.real (A i) by
          simpa using measureReal_compl (μ := ν₀) (hA_meas i)]
      have h1_sub_nonneg : 0 ≤ 1 - ν₀.real (A i) := by
        have hle1 : ν₀.real (A i) ≤ 1 :=
          (measureReal_mono (μ := ν₀) (Set.subset_univ (A i))).trans_eq (by simp [Measure.real])
        linarith
      have h1_sub_le : 1 - ν₀.real (A i) ≤ Real.exp (-p₀) :=
        (by linarith [hA_ge i] : 1 - ν₀.real (A i) ≤ 1 - p₀).trans
          (by linarith [Real.add_one_le_exp (-p₀)])
      calc (1 - ν₀.real (A i)) ^ M
          ≤ (Real.exp (-p₀)) ^ M := pow_le_pow_left₀ h1_sub_nonneg h1_sub_le M
        _ = Real.exp (-p₀ * (M : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    calc ∑ i : Fin ν, μ.real (⋂ m : Fin M, (fun ω ↦ f ω m) ⁻¹' (A i)ᶜ)
        ≤ ∑ _i : Fin ν, Real.exp (-p₀ * (M : ℝ)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (ν : ℝ) * Real.exp (-p₀ * (M : ℝ)) := by simp
  linarith

/-- Under `12 ≤ n * Δτ`, `notOmega0` holds with probability at least
`1 - ν * exp(-Δτ ^ 2 * M / 36)` for i.i.d. uniform discrete intervals (`cpreg.tex:1141`). -/
theorem measureReal_notOmega0_ge_of_twelve_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν M n : ℕ} {z : Fin (ν + 2) → ℕ} {Δτ : ℝ} {intervals : Ω → Fin M → ℕ × ℕ}
    (hz : IsChangepointGrid n z)
    (hspacing : ∀ r : Fin (ν + 1), (n : ℝ) * Δτ ≤ (z r.succ : ℝ) - (z r.castSucc : ℝ))
    (hΔτ : 0 < Δτ) (h12 : 12 ≤ (n : ℝ) * Δτ)
    (hindep : iIndepFun (fun m ω ↦ intervals ω m) μ)
    (hlaw : ∀ m : Fin M, HasLaw (fun ω ↦ intervals ω m) (uniformDiscreteIntervalLaw n) μ) :
    1 - (ν : ℝ) * Real.exp (-Δτ ^ 2 * (M : ℝ) / 36) ≤
      μ.real {ω : Ω | notOmega0 n z Δτ (intervals ω)} := by
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    norm_num at h12
  have : IsProbabilityMeasure (uniformDiscreteIntervalLaw n) :=
    isProbabilityMeasure_uniformDiscreteIntervalLaw hn1
  have hexp : -(Δτ ^ 2 / 36) * (M : ℝ) = -Δτ ^ 2 * (M : ℝ) / 36 := by ring
  rw [← hexp]
  exact measureReal_forall_exists_ge_of_iid
    (A := fun i ↦ {se | IsSeededInterval n z Δτ i se})
    (fun _ ↦ (isOpen_discrete _).measurableSet)
    (fun i ↦ measureReal_isSeededInterval_ge_of_twelve_le hz hspacing hΔτ h12 i) hindep hlaw

/-- **Theorem 6, Part 2 — Repaired Finite-Sample Probability Bound (`\label{Thm:Multiple}`,
`cpreg.tex:508`, under `12 ≤ n * Δτ`)**: for i.i.d. uniform discrete intervals with
`12 ≤ n * Δτ`, exact count and localization hold with probability at least
`1 - ℙ(Ω_1^c) - ℙ(Ω_2^c) - ℙ(Ω_3^c) - ν exp(-Δτ^2 M / 36)`. -/
theorem thm_multiple_prob_ge_of_twelve_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν M n : ℕ} {z : Fin (ν + 2) → ℕ} {Δτ ϖ : ℝ} {φ : Fin ν → ℝ}
    {intervals : Ω → Fin M → ℕ × ℕ} {psiOnTrimmed zHatOnInterval : Ω → Fin M → ℕ}
    (hz : IsChangepointGrid n z)
    (hspacing : ∀ r : Fin (ν + 1), (n : ℝ) * Δτ ≤ (z r.succ : ℝ) - (z r.castSucc : ℝ))
    (hΔτ : 0 < Δτ) (h12 : 12 ≤ (n : ℝ) * Δτ) (hϖ : ϖ = Δτ / 6) (hφ_lt : ∀ i : Fin ν, φ i < ϖ)
    (hindep : iIndepFun (fun m ω ↦ intervals ω m) μ)
    (hlaw : ∀ m : Fin M, HasLaw (fun ω ↦ intervals ω m) (uniformDiscreteIntervalLaw n) μ) :
    1 - μ.real {ω : Ω | notOmega1 n z ϖ (intervals ω) (psiOnTrimmed ω)}ᶜ -
        μ.real {ω : Ω | notOmega2 n z Δτ (intervals ω) (psiOnTrimmed ω)}ᶜ -
        μ.real {ω : Ω | notOmega3 n z Δτ φ (intervals ω) (zHatOnInterval ω)}ᶜ -
        (ν : ℝ) * Real.exp (-Δτ ^ 2 * (M : ℝ) / 36) ≤
      μ.real {ω : Ω |
        let out := narrowestOverThreshold n (intervals ω) (psiOnTrimmed ω) (zHatOnInterval ω)
        out.Pairwise (· < ·) ∧
          ∃ hlen : out.length = ν,
            ∀ i : Fin ν,
              |(out[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) : ℝ) - (z i.castSucc.succ : ℝ)| ≤
                  (n : ℝ) * φ i ∧
                (n : ℝ)⁻¹ *
                    |(out[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) : ℝ) -
                      (z i.castSucc.succ : ℝ)| ≤
                  φ i} := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let V : Set Ω := {ω : Ω | ∀ m : Fin M, (intervals ω m).1 < (intervals ω m).2 ∧
    (intervals ω m).2 ≤ n}
  have hV_ae : ∀ᵐ ω ∂μ, ω ∈ V :=
    ae_all_iff.mpr fun m ↦ ae_mem_of_hasLaw (hlaw m) (isOpen_discrete _).measurableSet
      (ae_mem_discreteIntervalSet_uniformDiscreteIntervalLaw n)
  have hVc_zero : μ.real Vᶜ = 0 := (measureReal_eq_zero_iff).mpr (ae_iff.mp hV_ae)
  let Ω0 : Set Ω := {ω : Ω | notOmega0 n z Δτ (intervals ω)}
  let Ω1 : Set Ω := {ω : Ω | notOmega1 n z ϖ (intervals ω) (psiOnTrimmed ω)}
  let Ω2 : Set Ω := {ω : Ω | notOmega2 n z Δτ (intervals ω) (psiOnTrimmed ω)}
  let Ω3 : Set Ω := {ω : Ω | notOmega3 n z Δτ φ (intervals ω) (zHatOnInterval ω)}
  let E : Set Ω := {ω : Ω |
    let out := narrowestOverThreshold n (intervals ω) (psiOnTrimmed ω) (zHatOnInterval ω)
    out.Pairwise (· < ·) ∧
      ∃ hlen : out.length = ν,
        ∀ i : Fin ν,
          |(out[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) : ℝ) - (z i.castSucc.succ : ℝ)| ≤
              (n : ℝ) * φ i ∧
            (n : ℝ)⁻¹ *
                |(out[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) : ℝ) - (z i.castSucc.succ : ℝ)| ≤
              φ i}
  have hΩ0_nullmeas : NullMeasurableSet Ω0 μ := by
    have hΩ0_eq : Ω0 = ⋂ i : Fin ν, ⋃ m : Fin M,
        (fun ω ↦ intervals ω m) ⁻¹' {se | IsSeededInterval n z Δτ i se} := by
      ext ω; simp [Ω0, notOmega0]
    rw [hΩ0_eq]
    exact NullMeasurableSet.iInter fun _ ↦ NullMeasurableSet.iUnion fun m ↦
      (hlaw m).aemeasurable.nullMeasurable (isOpen_discrete _).measurableSet
  have hΩ0c_le : μ.real Ω0ᶜ ≤ (ν : ℝ) * Real.exp (-Δτ ^ 2 * (M : ℝ) / 36) := by
    have hsum : μ.real Ω0 + μ.real Ω0ᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl₀ (μ := μ) hΩ0_nullmeas
    linarith [measureReal_notOmega0_ge_of_twelve_le hz hspacing hΔτ h12 hindep hlaw]
  have huniv_sub : Set.univ ⊆ E ∪ Vᶜ ∪ Ω0ᶜ ∪ Ω1ᶜ ∪ Ω2ᶜ ∪ Ω3ᶜ := fun ω _ ↦ by
    by_cases hV : ω ∈ V
    · by_cases h0 : ω ∈ Ω0
      · by_cases h1 : ω ∈ Ω1
        · by_cases h2 : ω ∈ Ω2
          · by_cases h3 : ω ∈ Ω3
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
                (thm_multiple_deterministic hz hspacing hΔτ hϖ hφ_lt hV h0 h1 h2 h3)))))
            · exact Or.inr h3
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h0)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hV))))
  have h1_le : 1 ≤ μ.real E + μ.real Vᶜ + μ.real Ω0ᶜ + μ.real Ω1ᶜ + μ.real Ω2ᶜ + μ.real Ω3ᶜ := by
    have u1 := measureReal_union_le (μ := μ) (E ∪ Vᶜ ∪ Ω0ᶜ ∪ Ω1ᶜ ∪ Ω2ᶜ) Ω3ᶜ
    have u2 := measureReal_union_le (μ := μ) (E ∪ Vᶜ ∪ Ω0ᶜ ∪ Ω1ᶜ) Ω2ᶜ
    have u3 := measureReal_union_le (μ := μ) (E ∪ Vᶜ ∪ Ω0ᶜ) Ω1ᶜ
    have u4 := measureReal_union_le (μ := μ) (E ∪ Vᶜ) Ω0ᶜ
    have u5 := measureReal_union_le (μ := μ) E Vᶜ
    have um : 1 ≤ μ.real (E ∪ Vᶜ ∪ Ω0ᶜ ∪ Ω1ᶜ ∪ Ω2ᶜ ∪ Ω3ᶜ) :=
      (by simp [Measure.real] : (1 : ℝ) = μ.real Set.univ).trans_le (measureReal_mono huniv_sub)
    linarith
  linarith

/-! ### 4. Continuous Unit-Triangle Coupling and Asymptotic `Ω_0` Transfer -/

/-- Upper unit triangle `{(s̃, ẽ) ∈ ℝ × ℝ : 0 ≤ s̃ < ẽ ≤ 1}` in `(\ref{Eq:IntervalCoupling})`
(`cpreg.tex:524`). -/
def unitTriangleSet : Set (ℝ × ℝ) :=
  {se : ℝ × ℝ | 0 ≤ se.1 ∧ se.1 < se.2 ∧ se.2 ≤ 1}

theorem unitTriangleSet_def :
    unitTriangleSet = {se : ℝ × ℝ | 0 ≤ se.1 ∧ se.1 < se.2 ∧ se.2 ≤ 1} := by rfl

theorem mem_unitTriangleSet_iff {se : ℝ × ℝ} :
    se ∈ unitTriangleSet ↔ 0 ≤ se.1 ∧ se.1 < se.2 ∧ se.2 ≤ 1 := by rfl

/-- Uniform probability distribution `Unif({(a, b] : 0 ≤ a < b ≤ 1})` on `unitTriangleSet`
(`cpreg.tex:524`). -/
def uniformUnitTriangle : Measure (ℝ × ℝ) :=
  (2 : ℝ≥0∞) • MeasureTheory.volume.restrict unitTriangleSet

theorem uniformUnitTriangle_def :
    uniformUnitTriangle = (2 : ℝ≥0∞) • MeasureTheory.volume.restrict unitTriangleSet := by rfl

theorem measurableSet_unitTriangleSet : MeasurableSet unitTriangleSet :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

private theorem volume_unitTriangleSet : MeasureTheory.volume unitTriangleSet = 1 / 2 := by
  let U : Set (ℝ × ℝ) := unitTriangleSet
  let L : Set (ℝ × ℝ) := Prod.swap ⁻¹' unitTriangleSet
  let D : Set (ℝ × ℝ) := {se : ℝ × ℝ | 0 ≤ se.1 ∧ se.1 ≤ 1 ∧ se.1 = se.2}
  have hU_meas : MeasurableSet U := measurableSet_unitTriangleSet
  have hL_meas : MeasurableSet L := measurable_swap hU_meas
  have hD_meas : MeasurableSet D :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_eq_fun measurable_fst measurable_snd))
  have hD_zero : MeasureTheory.volume D = 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.measure_prod_null_of_ae_null hD_meas (Eventually.of_forall fun x ↦
      measure_mono_null (t := ({x} : Set ℝ)) (fun _ hy ↦ hy.2.2.symm) Real.volume_singleton)
  have hL_vol : MeasureTheory.volume L = MeasureTheory.volume U := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap.measure_preimage hU_meas.nullMeasurableSet
  have hdisj_UL : Disjoint U L := Set.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 ↦ by
    change 0 ≤ x ∧ x < y ∧ y ≤ 1 at h1; change 0 ≤ y ∧ y < x ∧ x ≤ 1 at h2; linarith
  have hdisj_ULD : Disjoint (U ∪ L) D := Set.disjoint_left.mpr fun ⟨x, y⟩ hUL hD ↦ by
    change 0 ≤ x ∧ x ≤ 1 ∧ x = y at hD
    rcases hUL with h1 | h2
    · change 0 ≤ x ∧ x < y ∧ y ≤ 1 at h1; linarith
    · change 0 ≤ y ∧ y < x ∧ x ≤ 1 at h2; linarith
  have hbox_eq : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = (U ∪ L) ∪ D := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_Icc, Set.mem_union, U, L, D, mem_unitTriangleSet_iff,
      Set.mem_preimage, Set.mem_ofPred_eq, Prod.swap]
    refine ⟨fun ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hx0, hlt, hy1⟩)
      · exact Or.inr ⟨hx0, hx1, rfl⟩
      · exact Or.inl (Or.inr ⟨hy0, hgt, hx1⟩)
    · rintro ((⟨hx0, hlt, hy1⟩ | ⟨hy0, hgt, hx1⟩) | ⟨hx0, hx1, rfl⟩)
      · exact ⟨⟨hx0, hlt.le.trans hy1⟩, ⟨hx0.trans hlt.le, hy1⟩⟩
      · exact ⟨⟨hy0.trans hgt.le, hx1⟩, ⟨hy0, hgt.le.trans hx1⟩⟩
      · exact ⟨⟨hx0, hx1⟩, ⟨hx0, hx1⟩⟩
  have hbox_vol : MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      mul_one]
  rw [hbox_eq, measure_union hdisj_ULD hD_meas, hD_zero, add_zero,
    measure_union hdisj_UL hL_meas, hL_vol, ← two_mul] at hbox_vol
  calc MeasureTheory.volume U
      = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * MeasureTheory.volume U) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [hbox_vol]
    _ = 1 / 2 := by rw [mul_one, one_div]

theorem isProbabilityMeasure_uniformUnitTriangle : IsProbabilityMeasure uniformUnitTriangle := by
  refine ⟨?_⟩
  rw [uniformUnitTriangle, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    volume_unitTriangleSet, one_div]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

instance instIsProbabilityMeasureUniformUnitTriangle :
    IsProbabilityMeasure uniformUnitTriangle :=
  isProbabilityMeasure_uniformUnitTriangle

theorem ae_mem_unitTriangleSet_uniformUnitTriangle :
    ∀ᵐ se ∂uniformUnitTriangle, se ∈ unitTriangleSet := by
  rw [ae_iff, show {se : ℝ × ℝ | se ∉ unitTriangleSet} = unitTriangleSetᶜ from rfl,
    uniformUnitTriangle, smul_apply, Measure.restrict_apply measurableSet_unitTriangleSet.compl,
    Set.compl_inter_self, measure_empty, smul_zero]

/-- Open `p`-independent seeded-interval event on `unitTriangleSet` (`cpreg.tex:522-527, 1171`). -/
def coupledOpenSeededEvent {ν M : ℕ} (τ : Fin (ν + 2) → ℝ) (Δτ : ℝ)
    (u : Fin M → ℝ × ℝ) : Prop :=
  ∀ i : Fin ν, ∃ m : Fin M,
    τ i.castSucc.succ - Δτ / 2 < (u m).1 ∧ (u m).1 < τ i.castSucc.succ - Δτ / 3 ∧
      τ i.castSucc.succ + Δτ / 3 < (u m).2 ∧ (u m).2 < τ i.castSucc.succ + Δτ / 2

theorem coupledOpenSeededEvent_def {ν M : ℕ} (τ : Fin (ν + 2) → ℝ) (Δτ : ℝ)
    (u : Fin M → ℝ × ℝ) :
    coupledOpenSeededEvent τ Δτ u = ∀ i : Fin ν, ∃ m : Fin M,
      τ i.castSucc.succ - Δτ / 2 < (u m).1 ∧ (u m).1 < τ i.castSucc.succ - Δτ / 3 ∧
        τ i.castSucc.succ + Δτ / 3 < (u m).2 ∧ (u m).2 < τ i.castSucc.succ + Δτ / 2 := by rfl

theorem coupledOpenSeededEvent_iff {ν M : ℕ} {τ : Fin (ν + 2) → ℝ} {Δτ : ℝ}
    {u : Fin M → ℝ × ℝ} :
    coupledOpenSeededEvent τ Δτ u ↔ ∀ i : Fin ν, ∃ m : Fin M,
      τ i.castSucc.succ - Δτ / 2 < (u m).1 ∧ (u m).1 < τ i.castSucc.succ - Δτ / 3 ∧
        τ i.castSucc.succ + Δτ / 3 < (u m).2 ∧ (u m).2 < τ i.castSucc.succ + Δτ / 2 := by rfl

private theorem tau_bounds_of_spacing {ν : ℕ} {τ : Fin (ν + 2) → ℝ} {Δτ : ℝ}
    (hΔτ : 0 < Δτ) (hτ0 : τ 0 = 0) (hτ1 : τ (Fin.last (ν + 1)) = 1)
    (hτ_sp : ∀ r : Fin (ν + 1), Δτ ≤ τ r.succ - τ r.castSucc) (i : Fin ν) :
    Δτ ≤ τ i.castSucc.succ ∧ τ i.castSucc.succ ≤ 1 - Δτ := by
  have hmono : StrictMono τ := Fin.strictMono_iff_lt_succ.mpr fun r ↦ by linarith [hτ_sp r]
  let r0 : Fin (ν + 1) := 0
  have h0_le : τ r0.succ ≤ τ i.castSucc.succ :=
    hmono.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le i.castSucc))
  have hcast0 : τ r0.castSucc = 0 := hτ0
  let rL : Fin (ν + 1) := Fin.last ν
  have hleL : i.castSucc.succ ≤ rL.castSucc := by
    simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, rL, Fin.val_last]; omega
  have hL_le : τ i.castSucc.succ ≤ τ rL.castSucc := hmono.monotone hleL
  have hsuccL : τ rL.succ = 1 := by
    have : rL.succ = Fin.last (ν + 1) := by ext; simp [rL]
    rw [this, hτ1]
  exact ⟨by linarith [hτ_sp r0], by linarith [hτ_sp rL]⟩

/-- Limiting changepoint proportions under Condition 3 (`IsMultipleChangepointRegime`) satisfy
`τ 0 = 0`, `τ (Fin.last (ν + 1)) = 1`, and `Δτ ≤ τ_{r+1} - τ_r` (`cpreg.tex:518`). -/
theorem isMultipleChangepointRegime_tau_props {ν : ℕ} {n : ℕ → ℕ} {z : ℕ → Fin (ν + 2) → ℕ}
    {τ : Fin (ν + 2) → ℝ} {η Δτ : ℝ}
    (hreg : IsMultipleChangepointRegime n z τ η Δτ) :
    τ 0 = 0 ∧ τ (Fin.last (ν + 1)) = 1 ∧
      ∀ r : Fin (ν + 1), Δτ ≤ τ r.succ - τ r.castSucc := by
  rcases isMultipleChangepointRegime_iff.mp hreg with ⟨_, _, _, hev, _, hτ_lim⟩
  have h0_ev : (fun p : ℕ ↦ (z p 0 : ℝ) / (n p : ℝ)) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hev] with p hp; rw [(isChangepointGrid_iff.mp hp.2.1).1]; simp
  have hL_ev : (fun p : ℕ ↦ (z p (Fin.last (ν + 1)) : ℝ) / (n p : ℝ)) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hev, eventually_gt_atTop 0] with p hp hp0
    have hn_pos : (0 : ℝ) < (n p : ℝ) := by exact_mod_cast (hp0.trans hp.1)
    rw [(isChangepointGrid_iff.mp hp.2.1).2.1, div_self hn_pos.ne']
  refine ⟨tendsto_nhds_unique (hτ_lim 0) (tendsto_const_nhds.congr' h0_ev.symm),
    tendsto_nhds_unique (hτ_lim (Fin.last (ν + 1))) (tendsto_const_nhds.congr' hL_ev.symm),
    fun r ↦ ge_of_tendsto ((hτ_lim r.succ).sub (hτ_lim r.castSucc)) ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with p hp hp0
  have hn_pos : (0 : ℝ) < (n p : ℝ) := by exact_mod_cast (hp0.trans hp.1)
  rw [← sub_div, le_div_iff₀ hn_pos, mul_comm]; exact (hp.2.2 r).le

/-- Probability lower bound `1 - ν * exp(-Δτ ^ 2 * M / 36)` for `coupledOpenSeededEvent τ Δτ (u ω)`
under i.i.d. `uniformUnitTriangle` draws (`cpreg.tex:524, 1171`). -/
theorem measureReal_coupled_omega0_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν M : ℕ} {τ : Fin (ν + 2) → ℝ} {Δτ : ℝ} {u : Ω → Fin M → ℝ × ℝ}
    (hΔτ : 0 < Δτ) (hτ0 : τ 0 = 0) (hτ1 : τ (Fin.last (ν + 1)) = 1)
    (hτ_sp : ∀ r : Fin (ν + 1), Δτ ≤ τ r.succ - τ r.castSucc)
    (hindep : iIndepFun (fun m ω ↦ u ω m) μ)
    (hlaw : ∀ m : Fin M, HasLaw (fun ω ↦ u ω m) uniformUnitTriangle μ) :
    1 - (ν : ℝ) * Real.exp (-Δτ ^ 2 * (M : ℝ) / 36) ≤
      μ.real {ω : Ω | coupledOpenSeededEvent τ Δτ (u ω)} := by
  let box : Fin ν → Set (ℝ × ℝ) := fun i ↦
    Set.Ioo (τ i.castSucc.succ - Δτ / 2) (τ i.castSucc.succ - Δτ / 3) ×ˢ
      Set.Ioo (τ i.castSucc.succ + Δτ / 3) (τ i.castSucc.succ + Δτ / 2)
  have hbox_meas : ∀ i : Fin ν, MeasurableSet (box i) :=
    fun _ ↦ isOpen_Ioo.measurableSet.prod isOpen_Ioo.measurableSet
  have hbox_ge : ∀ i : Fin ν, Δτ ^ 2 / 36 ≤ uniformUnitTriangle.real (box i) := fun i ↦ by
    obtain ⟨hlo, hhi⟩ := tau_bounds_of_spacing hΔτ hτ0 hτ1 hτ_sp i
    have hsub : box i ⊆ unitTriangleSet := fun ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ↦
      ⟨by linarith, by linarith, by linarith⟩
    have heq : uniformUnitTriangle (box i) =
        (2 : ℝ≥0∞) * (ENNReal.ofReal (Δτ / 6) * ENNReal.ofReal (Δτ / 6)) := by
      rw [uniformUnitTriangle, smul_apply, Measure.restrict_apply (hbox_meas i),
        Set.inter_eq_left.mpr hsub, smul_eq_mul, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Ioo, Real.volume_Ioo]
      have hd1 : (τ i.castSucc.succ - Δτ / 3) - (τ i.castSucc.succ - Δτ / 2) = Δτ / 6 := by ring
      have hd2 : (τ i.castSucc.succ + Δτ / 2) - (τ i.castSucc.succ + Δτ / 3) = Δτ / 6 := by ring
      rw [hd1, hd2]
    have hreal : uniformUnitTriangle.real (box i) = 2 * (Δτ / 6) * (Δτ / 6) := by
      rw [Measure.real, heq, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (by positivity)]; ring
    rw [hreal]; nlinarith [sq_nonneg Δτ]
  have hexp : -(Δτ ^ 2 / 36) * (M : ℝ) = -Δτ ^ 2 * (M : ℝ) / 36 := by ring
  have hev_eq : {ω : Ω | coupledOpenSeededEvent τ Δτ (u ω)} =
      {ω : Ω | ∀ i : Fin ν, ∃ m : Fin M, u ω m ∈ box i} := by
    ext ω; simp [coupledOpenSeededEvent, box, Set.mem_prod, Set.mem_Ioo, and_assoc]
  rw [hev_eq, ← hexp]
  exact measureReal_forall_exists_ge_of_iid hbox_meas hbox_ge hindep hlaw

/-- Every `(s̃, ẽ) ∈ unitTriangleSet` maps via `coupledInterval n` (`1 ≤ n`) to a valid discrete
interval `s < e ∧ e ≤ n` (`cpreg.tex:525`). -/
theorem coupledInterval_valid_of_mem_unitTriangleSet {n : ℕ} (hn : 1 ≤ n) {se : ℝ × ℝ}
    (hse : se ∈ unitTriangleSet) :
    (coupledInterval n se).1 < (coupledInterval n se).2 ∧ (coupledInterval n se).2 ≤ n := by
  rcases mem_unitTriangleSet_iff.mp hse with ⟨hs0, hlt, he1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  simp only [coupledInterval_fst, coupledInterval_snd]
  exact ⟨Nat.lt_ceil.mpr ((Nat.floor_le (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left hlt hn_pos)), Nat.ceil_le.mpr (by nlinarith)⟩

/-- Joint probability lower bound for `u ω m ∈ unitTriangleSet` together with
`coupledOpenSeededEvent τ Δτ (u ω)` (`cpreg.tex:524, 1171`). -/
theorem measureReal_unitTriangle_and_coupledOpenSeededEvent_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν M : ℕ} {τ : Fin (ν + 2) → ℝ} {Δτ : ℝ} {u : Ω → Fin M → ℝ × ℝ}
    (hΔτ : 0 < Δτ) (hτ0 : τ 0 = 0) (hτ1 : τ (Fin.last (ν + 1)) = 1)
    (hτ_sp : ∀ r : Fin (ν + 1), Δτ ≤ τ r.succ - τ r.castSucc)
    (hindep : iIndepFun (fun m ω ↦ u ω m) μ)
    (hlaw : ∀ m : Fin M, HasLaw (fun ω ↦ u ω m) uniformUnitTriangle μ) :
    1 - (ν : ℝ) * Real.exp (-Δτ ^ 2 * (M : ℝ) / 36) ≤
      μ.real {ω : Ω | (∀ m : Fin M, u ω m ∈ unitTriangleSet) ∧
        coupledOpenSeededEvent τ Δτ (u ω)} := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let V : Set Ω := {ω : Ω | ∀ m : Fin M, u ω m ∈ unitTriangleSet}
  let E : Set Ω := {ω : Ω | coupledOpenSeededEvent τ Δτ (u ω)}
  have hV_ae : ∀ᵐ ω ∂μ, ω ∈ V :=
    ae_all_iff.mpr fun m ↦ ae_mem_of_hasLaw (hlaw m) measurableSet_unitTriangleSet
      ae_mem_unitTriangleSet_uniformUnitTriangle
  have hVc_zero : μ.real Vᶜ = 0 := (measureReal_eq_zero_iff).mpr (ae_iff.mp hV_ae)
  have hdiff_zero : μ.real (E \ (V ∩ E)) = 0 :=
    measureReal_mono_null (show E \ (V ∩ E) ⊆ Vᶜ from fun _ hω hV ↦ hω.2 ⟨hV, hω.1⟩) hVc_zero
  change _ ≤ μ.real (V ∩ E)
  rw [measureReal_eq_measureReal_of_null_sdiff Set.inter_subset_right hdiff_zero]
  exact measureReal_coupled_omega0_ge hΔτ hτ0 hτ1 hτ_sp hindep hlaw

/-- Under Condition 3 (`IsMultipleChangepointRegime`), every `se` in `coupledOpenSeededEvent τ Δτ`
with `se m ∈ unitTriangleSet` eventually (`∀ᶠ p in atTop`) induces valid discrete intervals
satisfying `notOmega0` (`cpreg.tex:522-527, 1171`). -/
theorem eventually_notOmega0_of_coupledOpenSeededEvent {ν M : ℕ}
    {n : ℕ → ℕ} {z : ℕ → Fin (ν + 2) → ℕ} {τ : Fin (ν + 2) → ℝ} {η Δτ : ℝ}
    (hreg : IsMultipleChangepointRegime n z τ η Δτ)
    {se : Fin M → ℝ × ℝ} (hse_tri : ∀ m : Fin M, se m ∈ unitTriangleSet)
    (hse_open : coupledOpenSeededEvent τ Δτ se) :
    ∀ᶠ p in atTop,
      (∀ m : Fin M,
        (coupledInterval (n p) (se m)).1 < (coupledInterval (n p) (se m)).2 ∧
          (coupledInterval (n p) (se m)).2 ≤ n p) ∧
        notOmega0 (n p) (z p) Δτ (fun m ↦ coupledInterval (n p) (se m)) := by
  obtain ⟨hτ0, hτ1, hτ_sp⟩ := isMultipleChangepointRegime_tau_props hreg
  rcases isMultipleChangepointRegime_iff.mp hreg with ⟨_, _, hΔτ, hev, _, hτ_lim⟩
  have hn_atTop : Tendsto (fun p : ℕ ↦ (n p : ℝ)) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt B
      filter_upwards [hev, eventually_ge_atTop N] with p hp hpN
      exact hN.le.trans (by exact_mod_cast (lt_of_le_of_lt hpN hp.1).le)
  have hinv_zero : Tendsto (fun p : ℕ ↦ (1 : ℝ) / (n p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn_atTop
  have hvalid_ev : ∀ᶠ p in atTop, ∀ m : Fin M,
      (coupledInterval (n p) (se m)).1 < (coupledInterval (n p) (se m)).2 ∧
        (coupledInterval (n p) (se m)).2 ≤ n p := by
    filter_upwards [hev] with p hp m
    exact coupledInterval_valid_of_mem_unitTriangleSet (by omega) (hse_tri m)
  have hseed_ev : ∀ᶠ p in atTop,
      notOmega0 (n p) (z p) Δτ (fun m ↦ coupledInterval (n p) (se m)) := by
    simp_rw [notOmega0_def]; rw [eventually_all]; intro i
    obtain ⟨m, hm1, hm2, hm3, hm4⟩ := hse_open i
    obtain ⟨hlo_tau, _⟩ := tau_bounds_of_spacing hΔτ hτ0 hτ1 hτ_sp i
    have hs_pos : 0 < (se m).1 := by linarith
    have he_pos : 0 < (se m).2 := by linarith
    let τp : ℕ → ℝ := fun p ↦ (z p i.castSucc.succ : ℝ) / (n p : ℝ)
    have hτp_lim : Tendsto τp atTop (𝓝 (τ i.castSucc.succ)) := hτ_lim i.castSucc.succ
    have hc2 : Tendsto (fun _ : ℕ ↦ Δτ / 2) atTop (𝓝 (Δτ / 2)) := tendsto_const_nhds
    have hc3 : Tendsto (fun _ : ℕ ↦ Δτ / 3) atTop (𝓝 (Δτ / 3)) := tendsto_const_nhds
    have hlim_s_sub : Tendsto (fun p : ℕ ↦ (se m).1 - 1 / (n p : ℝ)) atTop (𝓝 (se m).1) := by
      simpa using tendsto_const_nhds.sub hinv_zero
    have hlim_e_add : Tendsto (fun p : ℕ ↦ (se m).2 + 1 / (n p : ℝ)) atTop (𝓝 (se m).2) := by
      simpa using tendsto_const_nhds.add hinv_zero
    have hev1 := (tendsto_order.mp (hlim_s_sub.sub (hτp_lim.sub hc2))).1 0 (by linarith)
    have hev2 := (tendsto_order.mp (hτp_lim.sub hc3)).1 (se m).1 hm2
    have hev3 := (tendsto_order.mp (hτp_lim.add hc3)).2 (se m).2 hm3
    have hev4 := (tendsto_order.mp ((hτp_lim.add hc2).sub hlim_e_add)).1 0 (by linarith)
    filter_upwards [hev, eventually_gt_atTop 0, hev1, hev2, hev3, hev4] with p hp hp0 h1 h2 h3 h4
    refine ⟨m, ?_⟩
    rw [isSeededInterval_iff]; simp only [coupledInterval_fst, coupledInterval_snd]
    have hn_pos : (0 : ℝ) < (n p : ℝ) := by exact_mod_cast (hp0.trans hp.1)
    have hzp_eq : τp p * (n p : ℝ) = (z p i.castSucc.succ : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
    have hinv_eq : (1 / (n p : ℝ)) * (n p : ℝ) = 1 := one_div_mul_cancel hn_pos.ne'
    have hfl_gt : (n p : ℝ) * (se m).1 - 1 < (Nat.floor ((n p : ℝ) * (se m).1) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hfl_le : (Nat.floor ((n p : ℝ) * (se m).1) : ℝ) ≤ (n p : ℝ) * (se m).1 :=
      Nat.floor_le (by positivity)
    have hce_ge : (n p : ℝ) * (se m).2 ≤ (Nat.ceil ((n p : ℝ) * (se m).2) : ℝ) := Nat.le_ceil _
    have hce_lt : (Nat.ceil ((n p : ℝ) * (se m).2) : ℝ) < (n p : ℝ) * (se m).2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have m1 : 0 < (((se m).1 - 1 / (n p : ℝ)) - (τp p - Δτ / 2)) * (n p : ℝ) := mul_pos h1 hn_pos
    have e1 : (((se m).1 - 1 / (n p : ℝ)) - (τp p - Δτ / 2)) * (n p : ℝ) =
        (n p : ℝ) * (se m).1 - 1 - ((z p i.castSucc.succ : ℝ) - (n p : ℝ) * Δτ / 2) := by
      calc (((se m).1 - 1 / (n p : ℝ)) - (τp p - Δτ / 2)) * (n p : ℝ)
          = (n p : ℝ) * (se m).1 - (1 / (n p : ℝ)) * (n p : ℝ) -
              (τp p * (n p : ℝ) - (n p : ℝ) * Δτ / 2) := by ring
        _ = (n p : ℝ) * (se m).1 - 1 - ((z p i.castSucc.succ : ℝ) - (n p : ℝ) * Δτ / 2) := by
            rw [hinv_eq, hzp_eq]
    have m2 := mul_lt_mul_of_pos_right h2 hn_pos
    have e2 : (τp p - Δτ / 3) * (n p : ℝ) = (z p i.castSucc.succ : ℝ) - (n p : ℝ) * Δτ / 3 := by
      rw [sub_mul, hzp_eq]; ring
    have m3 := mul_lt_mul_of_pos_right h3 hn_pos
    have e3 : (τp p + Δτ / 3) * (n p : ℝ) = (z p i.castSucc.succ : ℝ) + (n p : ℝ) * Δτ / 3 := by
      rw [add_mul, hzp_eq]; ring
    have m4 : 0 < ((τp p + Δτ / 2) - ((se m).2 + 1 / (n p : ℝ))) * (n p : ℝ) := mul_pos h4 hn_pos
    have e4 : ((τp p + Δτ / 2) - ((se m).2 + 1 / (n p : ℝ))) * (n p : ℝ) =
        (z p i.castSucc.succ : ℝ) + (n p : ℝ) * Δτ / 2 - ((n p : ℝ) * (se m).2 + 1) := by
      calc ((τp p + Δτ / 2) - ((se m).2 + 1 / (n p : ℝ))) * (n p : ℝ)
          = τp p * (n p : ℝ) + (n p : ℝ) * Δτ / 2 -
              ((n p : ℝ) * (se m).2 + (1 / (n p : ℝ)) * (n p : ℝ)) := by ring
        _ = (z p i.castSucc.succ : ℝ) + (n p : ℝ) * Δτ / 2 - ((n p : ℝ) * (se m).2 + 1) := by
            rw [hzp_eq, hinv_eq]
    have c1 : (se m).1 * (n p : ℝ) = (n p : ℝ) * (se m).1 := mul_comm _ _
    have c2 : (se m).2 * (n p : ℝ) = (n p : ℝ) * (se m).2 := mul_comm _ _
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact hvalid_ev.and hseed_ev

end Papers.arxiv_2208_06326

end
