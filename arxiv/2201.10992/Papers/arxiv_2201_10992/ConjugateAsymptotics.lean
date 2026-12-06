module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michal Misiurewicz, Georgios Piliouras, "Unpredictable dynamics in
   congestion games: memory loss can prevent chaos", arXiv:2201.10992 (v1),
   https://arxiv.org/abs/2201.10992. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10992.ConjugateFixedPoint
public import Papers.arxiv_2201_10992.DynamicsAndConjugacy

import PaperLib.Dynamics.Interval.Covering
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymptotic Dynamics of the Conjugate EWA Map for Large Intensity of Choice

Formalization of Section 4.5 (Lemmas 4.15--4.19, Theorem 4.20, Lemmas 4.22--4.23, and
Theorem 4.24) of Bielawski, Chotibut, Falniowski, Misiurewicz, and Piliouras
(`arXiv:2201.10992v1`) for $F_{a,b,\sigma}(y) = (1 - \sigma) y + \frac{1}{\exp(a y) + 1} - b$:

- **Period-2 asymptotics ($b \in (\frac{1-\sigma}{2-\sigma}, \frac{1}{2-\sigma})$)**:
  bounds via $F_-, F_+$, asymptotic period-2 points $x_\pm$, derivative and trapping estimates on
  $I_\pm$, and Theorem 4.20 (globally attracting period-2 orbit off a countable preimage set).
- **Chaotic regime ($b < \frac{1-\sigma}{2-\sigma}$ or $b > \frac{1}{2-\sigma}$)**:
  critical-point characterization (Lemma 4.22), preimage/iterate lower bound (Lemma 4.23), and
  existence of a minimal period-3 orbit (Theorem 4.24).

## Main declarations

- `ewaLinLeft`, `ewaLinRight`, `ewaLinLeft_add_inv_lt_ewaConjugateMap`,
  `ewaConjugateMap_lt_ewaLinRight_add_inv`, `ewaPhi`, `ewaAsympLeft`, `ewaAsympRight`,
  `exists_threshold_deriv_ewaConjugateMap_nonneg`, `exists_threshold_deriv_Icc_asymp`,
  `exists_threshold_mapsTo_Icc_asymp`, `exists_threshold_attracting_period_two_ewaConjugateMap`,
  `deriv_ewaConjugateMap_eq_zero_iff`, `exists_critLeft_preimage_iterate_three_gt`,
  `exists_minimalPeriod_three_ewaConjugateMap`.

## Source correspondence

`sigma-jet-arxiv.tex` (`arXiv:2201.10992v1`, lines 1002--1270).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2201_10992

open Dynamics Filter Function Set Topology

section LinearComparisonsAndPeriodTwo

/-- Left asymptotic linear comparison map $F_-(x) = (1 - \sigma) x + 1 - b$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaLinLeft (b σ x : ℝ) : ℝ := (1 - σ) * x + 1 - b
/-- Definitional unfolding of `ewaLinLeft`. -/
theorem ewaLinLeft_def : ewaLinLeft = fun b σ x : ℝ ↦ (1 - σ) * x + 1 - b := by rfl
/-- Pointwise evaluation formula for `ewaLinLeft`. -/
@[simp] theorem ewaLinLeft_apply (b σ x : ℝ) : ewaLinLeft b σ x = (1 - σ) * x + 1 - b := by rfl

/-- Right asymptotic linear comparison map $F_+(x) = (1 - \sigma) x - b$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaLinRight (b σ x : ℝ) : ℝ := (1 - σ) * x - b
/-- Definitional unfolding of `ewaLinRight`. -/
theorem ewaLinRight_def : ewaLinRight = fun b σ x : ℝ ↦ (1 - σ) * x - b := by rfl
/-- Pointwise evaluation formula for `ewaLinRight`. -/
@[simp] theorem ewaLinRight_apply (b σ x : ℝ) : ewaLinRight b σ x = (1 - σ) * x - b := by rfl

private lemma exp_add_one_pos (z : ℝ) : 0 < Real.exp z + 1 := by linarith [Real.exp_pos z]

/-- Lower linear bound $F_+(x) < F_{a,b,\sigma}(x)$ for all $a, b, \sigma, x \in \mathbb{R}$. -/
theorem ewaLinRight_lt_ewaConjugateMap (a b σ x : ℝ) :
    ewaLinRight b σ x < ewaConjugateMap a b σ x := by
  simp only [ewaLinRight_apply, ewaConjugateMap_apply]
  linarith [one_div_pos.mpr (exp_add_one_pos (a * x))]

/-- Upper linear bound $F_{a,b,\sigma}(x) < F_-(x)$ for all $a, b, \sigma, x \in \mathbb{R}$. -/
theorem ewaConjugateMap_lt_ewaLinLeft (a b σ x : ℝ) :
    ewaConjugateMap a b σ x < ewaLinLeft b σ x := by
  simp only [ewaConjugateMap_apply, ewaLinLeft_apply]
  have hlt : 1 / (Real.exp (a * x) + 1) < 1 :=
    (div_lt_one (exp_add_one_pos (a * x))).mpr (by linarith [Real.exp_pos (a * x)])
  linarith

/-- Quantitative left asymptotic estimate (Lemma 4.15, `sigma-jet-arxiv.tex:1009-1012`, $x < 0$):
$F_-(x) + \frac{1}{a x} < F_{a,b,\sigma}(x)$ for $a > 0$ and $x < 0$. -/
theorem ewaLinLeft_add_inv_lt_ewaConjugateMap {a b σ x : ℝ} (ha : 0 < a) (hx : x < 0) :
    ewaLinLeft b σ x + 1 / (a * x) < ewaConjugateMap a b σ x := by
  simp only [ewaLinLeft_apply, ewaConjugateMap_apply]
  have hpos := exp_add_one_pos (a * x)
  have h1 : 1 - 1 / (Real.exp (a * x) + 1) < Real.exp (a * x) := by
    rw [show 1 - 1 / (Real.exp (a * x) + 1) = Real.exp (a * x) / (Real.exp (a * x) + 1) by
      field_simp [hpos.ne']; ring, div_lt_iff₀ hpos]; nlinarith [Real.exp_pos (a * x)]
  have h2 : Real.exp (a * x) < -(1 / (a * x)) := calc
    Real.exp (a * x) = (Real.exp (-(a * x)))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ < (-(a * x))⁻¹ := inv_strictAnti₀ (by nlinarith)
        (by linarith [Real.add_one_le_exp (-(a * x))])
    _ = -(1 / (a * x)) := by ring
  linarith

/-- Quantitative right asymptotic estimate (Lemma 4.15, `sigma-jet-arxiv.tex:1009-1012`, $x > 0$):
$F_{a,b,\sigma}(x) < F_+(x) + \frac{1}{a x}$ for $a > 0$ and $x > 0$. -/
theorem ewaConjugateMap_lt_ewaLinRight_add_inv {a b σ x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ewaConjugateMap a b σ x < ewaLinRight b σ x + 1 / (a * x) := by
  simp only [ewaConjugateMap_apply, ewaLinRight_apply]
  linarith [one_div_lt_one_div_of_lt (Real.exp_pos (a * x)) (by linarith :
    Real.exp (a * x) < Real.exp (a * x) + 1), one_div_lt_one_div_of_lt (mul_pos ha hx)
    (by linarith [Real.add_one_le_exp (a * x)] : a * x < Real.exp (a * x))]

/-- Auxiliary parameter $\phi(b) = 2 b - \sigma b - 1 + \sigma$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaPhi (b σ : ℝ) : ℝ := 2 * b - σ * b - 1 + σ
/-- Definitional unfolding of `ewaPhi`. -/
theorem ewaPhi_def : ewaPhi = fun b σ : ℝ ↦ 2 * b - σ * b - 1 + σ := by rfl
/-- Evaluation formula for `ewaPhi`. -/
@[simp] theorem ewaPhi_apply (b σ : ℝ) : ewaPhi b σ = 2 * b - σ * b - 1 + σ := by rfl

/-- Left asymptotic period-2 point $x_- = -\phi(b) / (\sigma (2 - \sigma))$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaAsympLeft (b σ : ℝ) : ℝ := -ewaPhi b σ / (σ * (2 - σ))
/-- Definitional unfolding of `ewaAsympLeft`. -/
theorem ewaAsympLeft_def : ewaAsympLeft = fun b σ : ℝ ↦ -ewaPhi b σ / (σ * (2 - σ)) := by rfl
/-- Evaluation formula for `ewaAsympLeft`. -/
@[simp] theorem ewaAsympLeft_apply (b σ : ℝ) :
    ewaAsympLeft b σ = -ewaPhi b σ / (σ * (2 - σ)) := by rfl

/-- Right asymptotic period-2 point $x_+ = \phi(1 - b) / (\sigma (2 - \sigma))$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaAsympRight (b σ : ℝ) : ℝ := ewaPhi (1 - b) σ / (σ * (2 - σ))
/-- Definitional unfolding of `ewaAsympRight`. -/
theorem ewaAsympRight_def :
    ewaAsympRight = fun b σ : ℝ ↦ ewaPhi (1 - b) σ / (σ * (2 - σ)) := by rfl
/-- Evaluation formula for `ewaAsympRight`. -/
@[simp] theorem ewaAsympRight_apply (b σ : ℝ) :
    ewaAsympRight b σ = ewaPhi (1 - b) σ / (σ * (2 - σ)) := by rfl

/-- Positivity of $\phi(b)$ for $\sigma < 2$ and $b > \frac{1 - \sigma}{2 - \sigma}$. -/
theorem ewaPhi_pos_of_mem {b σ : ℝ} (hσ : σ < 2) (hb : (1 - σ) / (2 - σ) < b) :
    0 < ewaPhi b σ := by
  rw [ewaPhi_apply]; linarith [(div_lt_iff₀ (by linarith : 0 < 2 - σ)).mp hb]

/-- Linear period-2 identity $F_-(x_-) = x_+$ (first part of Lemma 4.16,
`sigma-jet-arxiv.tex:1041-1043`). -/
theorem ewaLinLeft_ewaAsympLeft {b σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    ewaLinLeft b σ (ewaAsympLeft b σ) = ewaAsympRight b σ := by
  simp only [ewaLinLeft_apply, ewaAsympLeft_apply, ewaAsympRight_apply, ewaPhi_apply]
  field_simp [mul_ne_zero hσ0.ne' (by linarith : 2 - σ ≠ 0)]; ring

/-- Linear period-2 identity $F_+(x_+) = x_-$ (second part of Lemma 4.16,
`sigma-jet-arxiv.tex:1041-1043`). -/
theorem ewaLinRight_ewaAsympRight {b σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    ewaLinRight b σ (ewaAsympRight b σ) = ewaAsympLeft b σ := by
  simp only [ewaLinRight_apply, ewaAsympRight_apply, ewaAsympLeft_apply, ewaPhi_apply]
  field_simp [mul_ne_zero hσ0.ne' (by linarith : 2 - σ ≠ 0)]; ring

private lemma exp_div_exp_add_one_sq_le_exp_neg_abs (z : ℝ) :
    Real.exp z / (Real.exp z + 1) ^ 2 ≤ Real.exp (-|z|) := by
  rcases le_or_gt z 0 with hz | hz
  · rw [abs_of_nonpos hz, neg_neg]
    exact div_le_self (Real.exp_pos z).le (by nlinarith [Real.exp_pos z])
  · rw [abs_of_pos hz, Real.exp_neg]
    calc Real.exp z / (Real.exp z + 1) ^ 2 ≤ Real.exp z / Real.exp z ^ 2 := by
          gcongr; linarith [Real.exp_pos z]
      _ = (Real.exp z)⁻¹ := by field_simp [(Real.exp_pos z).ne']

/-- Uniform derivative bounds $0 \le F'_{a,b,\sigma}(x) < 1 - \sigma$ away from $0$ for
sufficiently large $a$ (Lemma 4.17, `sigma-jet-arxiv.tex:1060-1064`). -/
theorem exists_threshold_deriv_ewaConjugateMap_nonneg {σ ε : ℝ} (hσ : σ < 1) (hε : 0 < ε) :
    ∃ α > 0, ∀ a ≥ α, ∀ b x : ℝ, ε ≤ |x| →
      0 ≤ deriv (ewaConjugateMap a b σ) x ∧ deriv (ewaConjugateMap a b σ) x < 1 - σ := by
  have htend0 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (nhds 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have htend : Tendsto (fun a : ℝ ↦ a * Real.exp (-ε * a)) atTop (nhds 0) := by
    have h0 := (htend0.comp (Tendsto.const_mul_atTop hε tendsto_id)).const_mul ε⁻¹
    rw [mul_zero] at h0; exact h0.congr fun a ↦ by dsimp; field_simp [hε.ne']
  obtain ⟨α₀, hα₀⟩ :=
    eventually_atTop.mp (htend.eventually (Iic_mem_nhds (by linarith : 0 < 1 - σ)))
  refine ⟨max α₀ 1, by positivity, fun a ha b x hx ↦ ?_⟩
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ha)
  rw [deriv_ewaConjugateMap]
  have hpos := div_pos (mul_pos ha0 (Real.exp_pos (a * x))) (pow_pos (exp_add_one_pos (a * x)) 2)
  have hle1 : Real.exp (a * x) / (Real.exp (a * x) + 1) ^ 2 ≤ Real.exp (-ε * a) :=
    (exp_div_exp_add_one_sq_le_exp_neg_abs (a * x)).trans (Real.exp_le_exp.mpr (by
      rw [abs_mul, abs_of_pos ha0]; nlinarith))
  have hle2 := mul_le_mul_of_nonneg_left hle1 ha0.le
  rw [← mul_div_assoc] at hle2
  exact ⟨by linarith [hα₀ a ((le_max_left _ _).trans ha)], by linarith⟩

/-- Half-width $K = \phi(b_0) / (2 \sigma (2 - \sigma))$ of the asymptotic period-2 intervals. -/
@[nolint defsWithUnderscore]
noncomputable def ewaAsympRadius (b₀ σ : ℝ) : ℝ := ewaPhi b₀ σ / (2 * σ * (2 - σ))
/-- Definitional unfolding of `ewaAsympRadius`. -/
theorem ewaAsympRadius_def :
    ewaAsympRadius = fun b₀ σ : ℝ ↦ ewaPhi b₀ σ / (2 * σ * (2 - σ)) := by rfl
/-- Evaluation formula for `ewaAsympRadius`. -/
@[simp] theorem ewaAsympRadius_apply (b₀ σ : ℝ) :
    ewaAsympRadius b₀ σ = ewaPhi b₀ σ / (2 * σ * (2 - σ)) := by rfl

/-- Left trapping interval $I_-(b) = [x_-(b, \sigma) - K, x_-(b, \sigma) + K]$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaAsympIccLeft (b b₀ σ : ℝ) : Set ℝ :=
  Icc (ewaAsympLeft b σ - ewaAsympRadius b₀ σ) (ewaAsympLeft b σ + ewaAsympRadius b₀ σ)
/-- Definitional unfolding of `ewaAsympIccLeft`. -/
theorem ewaAsympIccLeft_def : ewaAsympIccLeft = fun b b₀ σ : ℝ ↦
    Icc (ewaAsympLeft b σ - ewaAsympRadius b₀ σ)
      (ewaAsympLeft b σ + ewaAsympRadius b₀ σ) := by rfl
/-- Evaluation formula for `ewaAsympIccLeft`. -/
@[simp] theorem ewaAsympIccLeft_apply (b b₀ σ : ℝ) : ewaAsympIccLeft b b₀ σ =
    Icc (ewaAsympLeft b σ - ewaAsympRadius b₀ σ)
      (ewaAsympLeft b σ + ewaAsympRadius b₀ σ) := by rfl

/-- Right trapping interval $I_+(b) = [x_+(b, \sigma) - K, x_+(b, \sigma) + K]$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaAsympIccRight (b b₀ σ : ℝ) : Set ℝ :=
  Icc (ewaAsympRight b σ - ewaAsympRadius b₀ σ) (ewaAsympRight b σ + ewaAsympRadius b₀ σ)
/-- Definitional unfolding of `ewaAsympIccRight`. -/
theorem ewaAsympIccRight_def : ewaAsympIccRight = fun b b₀ σ : ℝ ↦
    Icc (ewaAsympRight b σ - ewaAsympRadius b₀ σ)
      (ewaAsympRight b σ + ewaAsympRadius b₀ σ) := by rfl
/-- Evaluation formula for `ewaAsympIccRight`. -/
@[simp] theorem ewaAsympIccRight_apply (b b₀ σ : ℝ) : ewaAsympIccRight b b₀ σ =
    Icc (ewaAsympRight b σ - ewaAsympRadius b₀ σ)
      (ewaAsympRight b σ + ewaAsympRadius b₀ σ) := by rfl

private lemma ewaAsympRadius_pos {σ b₀ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hb₀ : b₀ ∈ Ioo ((1 - σ) / (2 - σ)) (1 / 2)) : 0 < ewaAsympRadius b₀ σ := by
  rw [ewaAsympRadius_apply]
  exact div_pos (ewaPhi_pos_of_mem (by linarith) hb₀.1) (by nlinarith)

private lemma ewaPhi_le_of_mem_Icc {σ b₀ b : ℝ} (hσ1 : σ < 1) (hb : b ∈ Icc b₀ (1 - b₀)) :
    ewaPhi b₀ σ ≤ ewaPhi b σ ∧ ewaPhi b₀ σ ≤ ewaPhi (1 - b) σ := by
  simp only [ewaPhi_apply]
  exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩

/-- Inclusion $I_-(b) \subseteq (-\infty, -K]$ for $b \in [b_0, 1 - b_0]$. -/
theorem ewaAsympIccLeft_subset_Iic_neg {σ b₀ b : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hb : b ∈ Icc b₀ (1 - b₀)) : ewaAsympIccLeft b b₀ σ ⊆ Iic (-ewaAsympRadius b₀ σ) := by
  intro x hx; rw [ewaAsympIccLeft_apply] at hx
  have hφ := (ewaPhi_le_of_mem_Icc hσ1 hb).1
  have hden : 0 < σ * (2 - σ) := mul_pos hσ0 (by linarith)
  have hEq : ewaAsympLeft b σ + 2 * ewaAsympRadius b₀ σ =
      (ewaPhi b₀ σ - ewaPhi b σ) / (σ * (2 - σ)) := by
    simp only [ewaAsympLeft_apply, ewaAsympRadius_apply]; field_simp [hden.ne']; ring
  have hle : (ewaPhi b₀ σ - ewaPhi b σ) / (σ * (2 - σ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  exact mem_Iic.mpr (by linarith [hx.2, hEq, hle])

/-- Inclusion $I_+(b) \subseteq [K, \infty)$ for $b \in [b_0, 1 - b_0]$. -/
theorem ewaAsympIccRight_subset_Ici {σ b₀ b : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hb : b ∈ Icc b₀ (1 - b₀)) : ewaAsympIccRight b b₀ σ ⊆ Ici (ewaAsympRadius b₀ σ) := by
  intro x hx; rw [ewaAsympIccRight_apply] at hx
  have hφ := (ewaPhi_le_of_mem_Icc hσ1 hb).2
  have hden : 0 < σ * (2 - σ) := mul_pos hσ0 (by linarith)
  have hEq : ewaAsympRight b σ - 2 * ewaAsympRadius b₀ σ =
      (ewaPhi (1 - b) σ - ewaPhi b₀ σ) / (σ * (2 - σ)) := by
    simp only [ewaAsympRight_apply, ewaAsympRadius_apply]; field_simp [hden.ne']
  have hge : 0 ≤ (ewaPhi (1 - b) σ - ewaPhi b₀ σ) / (σ * (2 - σ)) :=
    div_nonneg (by linarith) hden.le
  exact mem_Ici.mpr (by linarith [hx.1, hEq, hge])

/-- Disjointness of $I_-(b)$ and $I_+(b)$ for $\sigma \in (0, 1)$,
$b_0 \in ((1 - \sigma)/(2 - \sigma), 1/2)$, and $b \in [b_0, 1 - b_0]$. -/
theorem disjoint_ewaAsympIccLeft_right {σ b₀ b : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hb₀ : b₀ ∈ Ioo ((1 - σ) / (2 - σ)) (1 / 2)) (hb : b ∈ Icc b₀ (1 - b₀)) :
    Disjoint (ewaAsympIccLeft b b₀ σ) (ewaAsympIccRight b b₀ σ) :=
  have hK := ewaAsympRadius_pos hσ0 hσ1 hb₀
  Set.disjoint_left.mpr fun _ hxL hxR ↦ by
    linarith [mem_Iic.mp (ewaAsympIccLeft_subset_Iic_neg hσ0 hσ1 hb hxL),
      mem_Ici.mp (ewaAsympIccRight_subset_Ici hσ0 hσ1 hb hxR)]

/-- Uniform derivative bounds on $I_-(b) \cup I_+(b)$ for large $a$
(Lemma 4.18, `sigma-jet-arxiv.tex:1082-1085`). -/
theorem exists_threshold_deriv_Icc_asymp {σ b₀ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hb₀ : b₀ ∈ Ioo ((1 - σ) / (2 - σ)) (1 / 2)) :
    ∃ a₀ > 0, ∀ a ≥ a₀, ∀ b ∈ Icc b₀ (1 - b₀),
      ∀ x ∈ ewaAsympIccLeft b b₀ σ ∪ ewaAsympIccRight b b₀ σ,
        0 ≤ deriv (ewaConjugateMap a b σ) x ∧ deriv (ewaConjugateMap a b σ) x < 1 - σ := by
  have hK := ewaAsympRadius_pos hσ0 hσ1 hb₀
  obtain ⟨a₀, ha₀, hderiv⟩ := exists_threshold_deriv_ewaConjugateMap_nonneg hσ1 hK
  refine ⟨a₀, ha₀, fun a ha b hb x hx ↦ hderiv a ha b x ?_⟩
  rcases hx with hxL | hxR
  · have := mem_Iic.mp (ewaAsympIccLeft_subset_Iic_neg hσ0 hσ1 hb hxL)
    rw [abs_of_neg (by linarith)]; linarith
  · have := mem_Ici.mp (ewaAsympIccRight_subset_Ici hσ0 hσ1 hb hxR)
    rw [abs_of_pos (by linarith)]; exact this

private lemma abs_sub_le_mul_of_deriv_nonneg_lt {f : ℝ → ℝ} {u v C x y : ℝ}
    (hcont : Continuous f) (hdiff : Differentiable ℝ f)
    (hbound : ∀ z ∈ Icc u v, 0 ≤ deriv f z ∧ deriv f z ≤ C)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) : |f x - f y| ≤ C * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (f x) (f y)]; exact this hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_eq_slope f hlt hcont.continuousOn hdiff.differentiableOn
    have hc_mem : c ∈ Icc u v := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
    have hEq : f y - f x = deriv f c * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm (f x), hEq, abs_of_nonneg (mul_nonneg (hbound c hc_mem).1
      (sub_pos.mpr hlt).le), abs_of_neg (sub_neg.mpr hlt), neg_sub]
    exact mul_le_mul_of_nonneg_right (hbound c hc_mem).2 (sub_pos.mpr hlt).le

private lemma differentiable_ewaConjugateMap (a b σ : ℝ) :
    Differentiable ℝ (ewaConjugateMap a b σ) := fun y ↦
  (hasDerivAt_ewaConjugateMap a b σ y).differentiableAt

private lemma inv_mul_asymp_le {a σ K φ₀ φ : ℝ} (ha : 0 < a) (hσ0 : 0 < σ) (hσ2 : σ < 2)
    (hφ0 : 0 < φ₀) (hK : 0 < K) (hφ : φ₀ ≤ φ) (ha_ge : (2 - σ) / (K * φ₀) ≤ a) :
    1 / (a * (φ / (σ * (2 - σ)))) ≤ σ * K := by
  have h1 : 2 - σ ≠ 0 := (sub_pos.mpr hσ2).ne'
  have h2 : φ ≠ 0 := (lt_of_lt_of_le hφ0 hφ).ne'
  rw [show 1 / (a * (φ / (σ * (2 - σ)))) = σ * ((2 - σ) / (a * φ)) by
    field_simp [hσ0.ne', h1, ha.ne', h2]]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (mul_pos ha (lt_of_lt_of_le hφ0 hφ))).mpr ?_)
    hσ0.le
  have hmul : 2 - σ ≤ a * (K * φ₀) := (div_le_iff₀ (mul_pos hK hφ0)).mp ha_ge
  nlinarith [mul_le_mul_of_nonneg_left hφ hK.le]

/-- Uniform period-2 trapping $F(I_-) \subseteq I_+$ and $F(I_+) \subseteq I_-$ for large $a$
(Lemma 4.19, `sigma-jet-arxiv.tex:1109-1113`). -/
theorem exists_threshold_mapsTo_Icc_asymp {σ b₀ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hb₀ : b₀ ∈ Ioo ((1 - σ) / (2 - σ)) (1 / 2)) :
    ∃ a₀ > 0, ∀ a ≥ a₀, ∀ b ∈ Icc b₀ (1 - b₀),
      (∀ x ∈ ewaAsympIccLeft b b₀ σ ∪ ewaAsympIccRight b b₀ σ,
        0 ≤ deriv (ewaConjugateMap a b σ) x ∧ deriv (ewaConjugateMap a b σ) x < 1 - σ) ∧
      MapsTo (ewaConjugateMap a b σ) (ewaAsympIccLeft b b₀ σ) (ewaAsympIccRight b b₀ σ) ∧
      MapsTo (ewaConjugateMap a b σ) (ewaAsympIccRight b b₀ σ) (ewaAsympIccLeft b b₀ σ) := by
  obtain ⟨a₀, ha₀, hderiv⟩ := exists_threshold_deriv_Icc_asymp hσ0 hσ1 hb₀
  have hK := ewaAsympRadius_pos hσ0 hσ1 hb₀
  have hφ0 := ewaPhi_pos_of_mem (by linarith) hb₀.1
  have hσ2 : σ < 2 := by linarith
  refine ⟨max a₀ ((2 - σ) / (ewaAsympRadius b₀ σ * ewaPhi b₀ σ)),
    lt_of_lt_of_le ha₀ (le_max_left _ _), fun a ha b hb ↦ ?_⟩
  have ha_pos : 0 < a := lt_of_lt_of_le (lt_of_lt_of_le ha₀ (le_max_left _ _)) ha
  have ha_ge : (2 - σ) / (ewaAsympRadius b₀ σ * ewaPhi b₀ σ) ≤ a := (le_max_right _ _).trans ha
  have hd := hderiv a ((le_max_left _ _).trans ha) b hb
  have hφ := ewaPhi_le_of_mem_Icc hσ1 hb
  refine ⟨hd, fun x hxL ↦ ?_, fun x hxR ↦ ?_⟩
  · have hxm_mem : ewaAsympLeft b σ ∈ ewaAsympIccLeft b b₀ σ := by
      rw [ewaAsympIccLeft_apply]; exact ⟨by linarith, by linarith⟩
    have hdiff := abs_sub_le_mul_of_deriv_nonneg_lt (continuous_ewaConjugateMap a b σ)
      (differentiable_ewaConjugateMap a b σ)
      (fun z hz ↦ ⟨(hd z (Or.inl hz)).1, (hd z (Or.inl hz)).2.le⟩) hxL hxm_mem
    rw [ewaAsympIccLeft_apply] at hxL
    have hx_le : |x - ewaAsympLeft b σ| ≤ ewaAsympRadius b₀ σ :=
      abs_le.mpr ⟨by linarith [hxL.1], by linarith [hxL.2]⟩
    have hbd := abs_le.mp
      (hdiff.trans (mul_le_mul_of_nonneg_left hx_le (by linarith : 0 ≤ 1 - σ)))
    have hF_low := ewaLinLeft_add_inv_lt_ewaConjugateMap (b := b) (σ := σ) ha_pos
      (by linarith [mem_Iic.mp (ewaAsympIccLeft_subset_Iic_neg hσ0 hσ1 hb hxm_mem)] :
        ewaAsympLeft b σ < 0)
    have hF_high := ewaConjugateMap_lt_ewaLinLeft a b σ (ewaAsympLeft b σ)
    rw [ewaLinLeft_ewaAsympLeft hσ0 hσ2] at hF_low hF_high
    have hinv := inv_mul_asymp_le ha_pos hσ0 hσ2 hφ0 hK hφ.1 ha_ge
    have hneg : 1 / (a * ewaAsympLeft b σ) = -(1 / (a * (ewaPhi b σ / (σ * (2 - σ))))) := by
      rw [ewaAsympLeft_apply]; ring
    rw [ewaAsympIccRight_apply]; exact ⟨by linarith, by linarith⟩
  · have hxp_mem : ewaAsympRight b σ ∈ ewaAsympIccRight b b₀ σ := by
      rw [ewaAsympIccRight_apply]; exact ⟨by linarith, by linarith⟩
    have hdiff := abs_sub_le_mul_of_deriv_nonneg_lt (continuous_ewaConjugateMap a b σ)
      (differentiable_ewaConjugateMap a b σ)
      (fun z hz ↦ ⟨(hd z (Or.inr hz)).1, (hd z (Or.inr hz)).2.le⟩) hxR hxp_mem
    rw [ewaAsympIccRight_apply] at hxR
    have hx_le : |x - ewaAsympRight b σ| ≤ ewaAsympRadius b₀ σ :=
      abs_le.mpr ⟨by linarith [hxR.1], by linarith [hxR.2]⟩
    have hbd := abs_le.mp
      (hdiff.trans (mul_le_mul_of_nonneg_left hx_le (by linarith : 0 ≤ 1 - σ)))
    have hF_low := ewaLinRight_lt_ewaConjugateMap a b σ (ewaAsympRight b σ)
    have hF_high := ewaConjugateMap_lt_ewaLinRight_add_inv (b := b) (σ := σ) ha_pos
      (by linarith [mem_Ici.mp (ewaAsympIccRight_subset_Ici hσ0 hσ1 hb hxp_mem)] :
        0 < ewaAsympRight b σ)
    rw [ewaLinRight_ewaAsympRight hσ0 hσ2] at hF_low hF_high
    have hinv := inv_mul_asymp_le ha_pos hσ0 hσ2 hφ0 hK hφ.2 ha_ge
    rw [← ewaAsympRight_apply] at hinv; rw [ewaAsympIccLeft_apply]
    exact ⟨by linarith, by linarith⟩

private lemma tendsto_iterate_contraction_of_mapsTo {g : ℝ → ℝ} {s : Set ℝ} {z k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (_hz : z ∈ s) (hfix : g z = z) (hmaps : MapsTo g s s)
    (hlip : ∀ x ∈ s, |g x - g z| ≤ k * |x - z|) :
    ∀ y ∈ s, Tendsto (fun n ↦ (g^[n]) y) atTop (nhds z) := fun y hy ↦ by
  have hind : ∀ n : ℕ, (g^[n]) y ∈ s ∧ |(g^[n]) y - z| ≤ k ^ n * |y - z| := fun n ↦ by
    induction n with
    | zero => simp [hy]
    | succ n ih =>
      rw [iterate_succ_apply']; have h1 := hlip _ ih.1; rw [hfix] at h1
      exact ⟨hmaps ih.1, h1.trans ((mul_le_mul_of_nonneg_left ih.2 hk0).trans_eq (by ring))⟩
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa [Real.norm_eq_abs] using (hind n).2)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const (|y - z|)))

private lemma ewaConjugateMap_lip_outer {a b σ x y : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a)
    (hside : (x ≤ ewaConjugateCritLeft a σ ∧ y ≤ ewaConjugateCritLeft a σ) ∨
      (ewaConjugateCritRight a σ ≤ x ∧ ewaConjugateCritRight a σ ≤ y)) :
    |ewaConjugateMap a b σ x - ewaConjugateMap a b σ y| ≤ (1 - σ) * |x - y| := by
  refine abs_sub_le_mul_of_deriv_nonneg_lt (u := min x y) (v := max x y)
    (continuous_ewaConjugateMap a b σ) (differentiable_ewaConjugateMap a b σ)
    (fun z hz ↦ ?_) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hc_le := ewaConjugateCritLeft_le_critRight ha hσ haσ
  refine ⟨?_, by rw [deriv_ewaConjugateMap]; linarith [div_pos (mul_pos ha
    (Real.exp_pos (a * z))) (pow_pos (exp_add_one_pos (a * z)) 2)]⟩
  rw [deriv_ewaConjugateMap_factored ha hσ haσ]
  have hden : 0 ≤ (Real.exp (a * z) + 1) ^ 2 := (pow_pos (exp_add_one_pos _) 2).le
  rcases hside with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hz.2.trans (max_le hx hy)) ha.le)
    have h2 := h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc_le ha.le))
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr h1))
      (sub_nonpos.mpr h2)) hden
  · have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_min hx hy).trans hz.1) ha.le)
    have h1 := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc_le ha.le)).trans h2
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr h1))
      (sub_nonneg.mpr h2)) hden

private lemma ewaConjugateMap_critRight_bounds {a b b₀ σ : ℝ} (ha : 0 < a) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (haσ : 4 * (1 - σ) ≤ a) (hb : b ∈ Icc b₀ (1 - b₀))
    (hc1 : ewaConjugateCritRight a σ < b₀ / 4) (hc2 : ewaConjugateCritRight a σ < ewaPhi b₀ σ / 4)
    (hinv : 1 / (Real.exp (a * ewaConjugateCritRight a σ) + 1) < b₀ / 4)
    (hexp : Real.exp (-a * (b₀ / 2)) < ewaPhi b₀ σ / 2) :
    ewaConjugateMap a b σ (ewaConjugateCritRight a σ) < -b₀ / 2 ∧
      ewaConjugateMap a b σ (ewaConjugateCritRight a σ) < ewaConjugateCritLeft a σ ∧
      ewaConjugateCritRight a σ < ((ewaConjugateMap a b σ)^[2]) (ewaConjugateCritRight a σ) := by
  set cp := ewaConjugateCritRight a σ; set y := ewaConjugateMap a b σ cp
  have hc_pos : 0 ≤ cp := by
    linarith [ewaConjugateCritLeft_le_critRight ha hσ1 haσ,
      ewaConjugateCritLeft_eq_neg_ewaConjugateCritRight ha hσ1 haσ]
  have hc_lt : (1 - σ) * cp < b₀ / 4 := by
    linarith [mul_le_of_le_one_left hc_pos (by linarith : 1 - σ ≤ 1)]
  have hF_neg : y < -b₀ / 2 := by dsimp [y]; rw [ewaConjugateMap_apply]; linarith [hb.1]
  have hF_crit : y < ewaConjugateCritLeft a σ := by
    rw [ewaConjugateCritLeft_eq_neg_ewaConjugateCritRight ha hσ1 haσ]; linarith
  have hφ := (ewaPhi_le_of_mem_Icc hσ1 hb).2
  have hsub : 1 / (Real.exp (a * y) + 1) = 1 - Real.exp (a * y) / (Real.exp (a * y) + 1) := by
    field_simp [(exp_add_one_pos (a * y)).ne']; ring
  have hexp_y : Real.exp (a * y) / (Real.exp (a * y) + 1) < ewaPhi b₀ σ / 2 :=
    (div_le_self (Real.exp_pos (a * y)).le
      (by linarith [Real.exp_pos (a * y)] : 1 ≤ Real.exp (a * y) + 1)).trans_lt
      ((Real.exp_le_exp.mpr (by nlinarith)).trans_lt hexp)
  have hId : (1 - σ) * y + 1 - b =
      ewaPhi (1 - b) σ + (1 - σ) ^ 2 * cp + (1 - σ) * (1 / (Real.exp (a * cp) + 1)) := by
    dsimp [y]; simp only [ewaConjugateMap_apply, ewaPhi_apply]; ring
  refine ⟨hF_neg, hF_crit, ?_⟩
  rw [iterate_succ_apply', iterate_one]; change cp < ewaConjugateMap a b σ y
  rw [ewaConjugateMap_apply, hsub]
  linarith [show 0 ≤ (1 - σ) ^ 2 * cp by positivity,
    mul_nonneg (by linarith : 0 ≤ 1 - σ) (one_div_pos.mpr (exp_add_one_pos (a * cp))).le]

private lemma abs_sub_ge_two_mul_of_deriv_le {f : ℝ → ℝ} {u v x y : ℝ} (hcont : Continuous f)
    (hdiff : Differentiable ℝ f) (hderiv : ∀ c ∈ Icc u v, deriv f c ≤ -2)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) : 2 * |x - y| ≤ |f x - f y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (f x) (f y)]; exact this hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_eq_slope f hlt hcont.continuousOn hdiff.differentiableOn
    have hc_mem : c ∈ Icc u v := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
    have hEq : f x - f y = -deriv f c * (y - x) := by
      rw [hslope, neg_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne'), neg_sub]
    rw [abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt), hEq,
      abs_of_nonneg (mul_nonneg (by linarith [hderiv c hc_mem]) (sub_pos.mpr hlt).le)]
    nlinarith [hderiv c hc_mem, sub_pos.mpr hlt]

private lemma first_hit_iterate {F : ℝ → ℝ} (P : ℝ → Prop) {y : ℝ} (h0 : ¬P y)
    (hex : ∃ n, P ((F^[n]) y)) : ∃ r, ¬P ((F^[r]) y) ∧ P ((F^[r + 1]) y) := by
  classical
  rcases hm : Nat.find hex with _ | r
  · exact absurd (by simpa [hm] using Nat.find_spec hex) h0
  · exact ⟨r, Nat.find_min hex (hm ▸ Nat.lt_succ_self r), hm ▸ Nat.find_spec hex⟩

private lemma exists_iterate_mem_asympJ_or_fixedPt {a b b₀ σ : ℝ} (ha : 0 < a) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (haσ : 4 * (1 - σ) < a) (hb₀ : b₀ ∈ Ioo ((1 - σ) / (2 - σ)) (1 / 2))
    (hb : b ∈ Icc b₀ (1 - b₀))
    (hFcp : ewaConjugateMap a b σ (ewaConjugateCritRight a σ) < ewaConjugateCritLeft a σ)
    (hFcm : ewaConjugateCritRight a σ < ewaConjugateMap a b σ (ewaConjugateCritLeft a σ))
    (hc_prod : (2 - σ) * ewaConjugateCritRight a σ ≤ b₀ / 2)
    (ha_slope : 3 ≤ a * (b₀ / 2) * (1 - b₀ / 2)) (y : ℝ) :
    (∃ n : ℕ, ((ewaConjugateMap a b σ)^[n]) y = ewaConjugateFixedPt a b σ) ∨
      ∃ m : ℕ, ((ewaConjugateMap a b σ)^[m]) y ∈
        Icc (ewaConjugateMap a b σ (ewaConjugateCritRight a σ)) (ewaConjugateCritLeft a σ) ∪
          Icc (ewaConjugateCritRight a σ) (ewaConjugateMap a b σ (ewaConjugateCritLeft a σ)) := by
  set F := ewaConjugateMap a b σ
  set cm := ewaConjugateCritLeft a σ; set cp := ewaConjugateCritRight a σ
  set y₀ := ewaConjugateFixedPt a b σ
  have hb₀_pos : 0 < b₀ := lt_trans (div_pos (by linarith) (by linarith)) hb₀.1
  have hb_Ioo : b ∈ Ioo 0 1 := ⟨lt_of_lt_of_le hb₀_pos hb.1, by linarith [hb.2, hb₀_pos]⟩
  have hcl_lt_cr : cm < cp := (ewaConjugateCritLeft_lt_zero ha hσ1 haσ).trans
    (zero_lt_ewaConjugateCritRight ha hσ1 haσ)
  have hy₀_fix : F y₀ = y₀ := ewaConjugateMap_fixedPt ha hb_Ioo hσ0.le
  have hy₀_Ioo : y₀ ∈ Ioo cm cp :=
    ⟨(lt_ewaConjugateMap_iff ha hb_Ioo hσ0.le).mp (hcl_lt_cr.trans hFcm),
     (ewaConjugateMap_lt_iff ha hb_Ioo hσ0.le).mp (hFcp.trans hcl_lt_cr)⟩
  have hanti : StrictAntiOn F (Icc cm cp) := strictAntiOn_ewaConjugateMap_Icc ha hσ1 haσ.le
  obtain ⟨u₀, hu₀, hFu₀⟩ := intermediate_value_Icc' hcl_lt_cr.le
    (continuous_ewaConjugateMap a b σ).continuousOn ⟨hFcp.le.trans hcl_lt_cr.le, hFcm.le⟩
  obtain ⟨v₀, hv₀, hFv₀⟩ := intermediate_value_Icc' hcl_lt_cr.le
    (continuous_ewaConjugateMap a b σ).continuousOn ⟨hFcp.le, hcl_lt_cr.le.trans hFcm.le⟩
  have hu₀_lt_y₀ : u₀ < y₀ := lt_of_not_ge fun hle ↦ by
    linarith [hanti.antitoneOn ⟨hy₀_Ioo.1.le, hy₀_Ioo.2.le⟩ hu₀ hle, hy₀_fix, hy₀_Ioo.2]
  have hy₀_lt_v₀ : y₀ < v₀ := lt_of_not_ge fun hle ↦ by
    linarith [hanti.antitoneOn hv₀ ⟨hy₀_Ioo.1.le, hy₀_Ioo.2.le⟩ hle, hy₀_fix, hy₀_Ioo.1]
  have hcm_lt_u₀ : cm < u₀ := hu₀.1.lt_of_ne' fun h ↦ by linarith [h ▸ hFu₀, hFcm]
  have hv₀_lt_cp : v₀ < cp := hv₀.2.lt_of_ne fun h ↦ by linarith [h ▸ hFv₀, hFcp]
  have hderiv_mid : ∀ x ∈ Icc u₀ v₀, deriv F x ≤ -2 := fun x hx ↦ by
    have hx_cc : x ∈ Icc cm cp := ⟨hcm_lt_u₀.le.trans hx.1, hx.2.trans hv₀_lt_cp.le⟩
    have hFx_cc : F x ∈ Icc cm cp :=
      ⟨hFv₀ ▸ hanti.antitoneOn hx_cc hv₀ hx.2, hFu₀ ▸ hanti.antitoneOn hu₀ hx_cc hx.1⟩
    have hc_sym := ewaConjugateCritLeft_eq_neg_ewaConjugateCritRight ha hσ1 haσ.le
    have hx_abs : |x| ≤ cp := abs_le.mpr ⟨by linarith [hx_cc.1], hx_cc.2⟩
    have hFx_abs : |F x| ≤ cp := abs_le.mpr ⟨by linarith [hFx_cc.1], hFx_cc.2⟩
    set p : ℝ := 1 / (Real.exp (a * x) + 1)
    have hp_diff : |p - b| ≤ b₀ / 2 := by
      rw [show p - b = F x - (1 - σ) * x by dsimp [F, p]; rw [ewaConjugateMap_apply]; ring]
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - σ)]
      nlinarith [mul_le_mul_of_nonneg_left hx_abs (by linarith : 0 ≤ 1 - σ)]
    have hp_Icc : p ∈ Icc (b₀ / 2) (1 - b₀ / 2) :=
      ⟨by linarith [(abs_le.mp hp_diff).1, hb.1], by linarith [(abs_le.mp hp_diff).2, hb.2]⟩
    have hp_mul : Real.exp (a * x) / (Real.exp (a * x) + 1) ^ 2 = p * (1 - p) := by
      dsimp [p]; field_simp [(exp_add_one_pos (a * x)).ne']; ring
    have hp_ge := mul_nonneg (sub_nonneg.mpr hp_Icc.1) (sub_nonneg.mpr hp_Icc.2)
    rw [deriv_ewaConjugateMap, mul_div_assoc, hp_mul]
    nlinarith [mul_le_mul_of_nonneg_left
      (by linarith : b₀ / 2 * (1 - b₀ / 2) ≤ p * (1 - p)) ha.le]
  have hstep_mid : ∀ w ∈ Icc cm cp, w ≠ y₀ →
      ∃ m : ℕ, (F^[m]) w ∈ Icc (F cp) cm ∪ Icc cp (F cm) := fun w hw hne ↦ by
    have hsplit : ∀ z ∈ Icc cm cp, z ∉ Ioo u₀ v₀ →
        F z ∈ Icc (F cp) cm ∪ Icc cp (F cm) := fun z hz hz_out ↦ by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz_out
      rcases hz_out with hle | hge
      · exact Or.inr
          ⟨hFu₀ ▸ hanti.antitoneOn hz hu₀ hle, hanti.antitoneOn ⟨le_rfl, hcl_lt_cr.le⟩ hz hz.1⟩
      · exact Or.inl
          ⟨hanti.antitoneOn hz ⟨hcl_lt_cr.le, le_rfl⟩ hz.2, hFv₀ ▸ hanti.antitoneOn hv₀ hz hge⟩
    by_cases hw_uv : w ∈ Ioo u₀ v₀
    · have hex : ∃ n : ℕ, (F^[n]) w ∉ Ioo u₀ v₀ := by
        by_contra! hall
        have hind : ∀ n : ℕ, 2 ^ n * |w - y₀| ≤ |(F^[n]) w - y₀| := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [iterate_succ_apply']
            have hstep := abs_sub_ge_two_mul_of_deriv_le (continuous_ewaConjugateMap a b σ)
              (differentiable_ewaConjugateMap a b σ) hderiv_mid ⟨(hall n).1.le, (hall n).2.le⟩
              ⟨hu₀_lt_y₀.le, hy₀_lt_v₀.le⟩
            rw [show ewaConjugateMap a b σ y₀ = y₀ from hy₀_fix] at hstep
            exact ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq' (by ring)).trans hstep
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
          (by norm_num : (1 : ℝ) < 2)).atTop_mul_const (abs_pos.mpr (sub_ne_zero.mpr hne)))
          (v₀ - u₀ + 1)
        have hle : |(F^[N]) w - y₀| ≤ v₀ - u₀ := abs_le.mpr
          ⟨by linarith [(hall N).1, hy₀_lt_v₀], by linarith [(hall N).2, hu₀_lt_y₀]⟩
        linarith [hind N, hN N le_rfl]
      obtain ⟨r, hr_in, hm_out⟩ :=
        first_hit_iterate (fun z ↦ z ∉ Ioo u₀ v₀) (not_not.mpr hw_uv) hex
      have hr := not_not.mp hr_in
      have hr_cc : (F^[r]) w ∈ Icc cm cp :=
        ⟨hcm_lt_u₀.le.trans hr.1.le, hr.2.le.trans hv₀_lt_cp.le⟩
      have hr_F : (F^[r + 1]) w ∈ Icc cm cp := by
        rw [iterate_succ_apply']
        exact ⟨hFv₀ ▸ hanti.antitoneOn hr_cc hv₀ hr.2.le,
          hFu₀ ▸ hanti.antitoneOn hu₀ hr_cc hr.1.le⟩
      exact ⟨r + 2, by rw [iterate_succ_apply']; exact hsplit _ hr_F hm_out⟩
    · exact ⟨1, by rw [iterate_one]; exact hsplit w hw hw_uv⟩
  have hJ_hit : ∃ k : ℕ, (F^[k]) y ∈ Icc (F cp) (F cm) := by
    by_cases hyJ : y ∈ Icc (F cp) (F cm)
    · exact ⟨0, hyJ⟩
    · rw [mem_Icc, not_and_or, not_le, not_le] at hyJ
      rcases hyJ with hlt | hgt
      · have hy_ub := hFcp.trans hy₀_Ioo.1
        have hex : ∃ n : ℕ, F cp ≤ (F^[n]) y := by
          by_contra! hall
          obtain ⟨N, hN⟩ := ((tendsto_iterate_ewaConjugateMap_of_lt ha hb_Ioo hσ0.le
            (hlt.le.trans hy_ub.le) fun n ↦ (hall n).le.trans hy_ub.le).eventually
            (Ioi_mem_nhds hy_ub)).exists
          exact (hall N).not_ge hN.le
        obtain ⟨r, hr_lt, hm_ge⟩ := first_hit_iterate (fun z ↦ F cp ≤ z) (not_le.mpr hlt) hex
        have hlt' := not_le.mp hr_lt
        exact ⟨r + 1, hm_ge, by rw [iterate_succ_apply']; exact ((strictMonoOn_ewaConjugateMap_Iic
          ha hσ1 haσ.le) (hlt'.le.trans hFcp.le) le_rfl (hlt'.trans hFcp)).le⟩
      · have hy_lb := hy₀_Ioo.2.trans hFcm
        have hex : ∃ n : ℕ, (F^[n]) y ≤ F cm := by
          by_contra! hall
          obtain ⟨N, hN⟩ := ((tendsto_iterate_ewaConjugateMap_of_gt ha hb_Ioo hσ0.le
            (hy_lb.le.trans hgt.le) fun n ↦ hy_lb.le.trans (hall n).le).eventually
            (Iio_mem_nhds hy_lb)).exists
          exact (hall N).not_ge hN.le
        obtain ⟨r, hr_gt, hm_le⟩ := first_hit_iterate (fun z ↦ z ≤ F cm) (not_le.mpr hgt) hex
        have hgt' := not_le.mp hr_gt
        exact ⟨r + 1, by rw [iterate_succ_apply']; exact ((strictMonoOn_ewaConjugateMap_Ici
          ha hσ1 haσ.le) le_rfl (hFcm.le.trans hgt'.le) (hFcm.trans hgt')).le, hm_le⟩
  obtain ⟨k, hk⟩ := hJ_hit
  rcases le_or_gt ((F^[k]) y) cm with hk_l | hk_l
  · exact Or.inr ⟨k, Or.inl ⟨hk.1, hk_l⟩⟩
  · rcases le_or_gt cp ((F^[k]) y) with hk_r | hk_r
    · exact Or.inr ⟨k, Or.inr ⟨hk_r, hk.2⟩⟩
    · by_cases h_eq : (F^[k]) y = y₀
      · exact Or.inl ⟨k, h_eq⟩
      · obtain ⟨m, hm⟩ := hstep_mid ((F^[k]) y) ⟨hk_l.le, hk_r.le⟩ h_eq
        exact Or.inr ⟨m + k, by rwa [iterate_add_apply]⟩

private lemma countable_preimage_iterate {a b σ y₀ : ℝ} (ha : 0 < a) (hσ1 : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) :
    ({y : ℝ | ∃ n : ℕ, ((ewaConjugateMap a b σ)^[n]) y = y₀}).Countable := by
  set F := ewaConjugateMap a b σ
  set cm := ewaConjugateCritLeft a σ; set cp := ewaConjugateCritRight a σ
  have hpre1 : ∀ w : ℝ, (F ⁻¹' {w}).Countable := fun w ↦ by
    have huniv : F ⁻¹' {w} ⊆ (F ⁻¹' {w} ∩ Iic cm) ∪ (F ⁻¹' {w} ∩ Icc cm cp) ∪
        (F ⁻¹' {w} ∩ Ici cp) := fun y hy ↦ (le_total y cm).elim
      (fun h1 ↦ Or.inl (Or.inl ⟨hy, h1⟩)) fun h1 ↦
        (le_total y cp).elim (fun h2 ↦ Or.inl (Or.inr ⟨hy, h1, h2⟩)) fun h2 ↦ Or.inr ⟨hy, h2⟩
    have hsub : ∀ {s : Set ℝ}, InjOn F s → (F ⁻¹' {w} ∩ s).Countable := fun hinj ↦
      Set.Subsingleton.countable fun _ hx _ hy ↦ hinj hx.2 hy.2 (hx.1.trans hy.1.symm)
    exact ((hsub (strictMonoOn_ewaConjugateMap_Iic ha hσ1 haσ).injOn).union
      (hsub (strictAntiOn_ewaConjugateMap_Icc ha hσ1 haσ).injOn)).union
      (hsub (strictMonoOn_ewaConjugateMap_Ici ha hσ1 haσ).injOn) |>.mono huniv
  have hpre : ∀ n : ℕ, ∀ w : ℝ, ((F^[n]) ⁻¹' {w}).Countable := fun n ↦ by
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [show (F^[n + 1]) ⁻¹' {w} = ⋃ u ∈ F ⁻¹' {w}, (F^[n]) ⁻¹' {u} by
        ext y; rw [mem_preimage, mem_singleton_iff, iterate_succ_apply']; simp]
      exact (hpre1 w).biUnion fun u _ ↦ ih u
  exact (countable_iUnion fun n ↦ hpre n y₀).mono fun y ⟨n, hn⟩ ↦ mem_iUnion.mpr ⟨n, hn⟩

private lemma shift_even_odd_pair {F : ℝ → ℝ} {y u v : ℝ} {m : ℕ}
    (h1 : Tendsto (fun n ↦ (F^[2 * n]) ((F^[m]) y)) atTop (nhds u))
    (h2 : Tendsto (fun n ↦ (F^[2 * n + 1]) ((F^[m]) y)) atTop (nhds v)) :
    (Tendsto (fun n ↦ (F^[2 * n]) y) atTop (nhds u) ∧
      Tendsto (fun n ↦ (F^[2 * n + 1]) y) atTop (nhds v)) ∨
    (Tendsto (fun n ↦ (F^[2 * n]) y) atTop (nhds v) ∧
      Tendsto (fun n ↦ (F^[2 * n + 1]) y) atTop (nhds u)) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl ⟨(tendsto_add_atTop_iff_nat k).mp (h1.congr fun n ↦ by
      rw [← iterate_add_apply]; congr 1; omega), (tendsto_add_atTop_iff_nat k).mp
      (h2.congr fun n ↦ by rw [← iterate_add_apply]; congr 1; omega)⟩
  · exact Or.inr ⟨(tendsto_add_atTop_iff_nat (k + 1)).mp (h2.congr fun n ↦ by
      rw [← iterate_add_apply]; congr 1; omega), (tendsto_add_atTop_iff_nat k).mp
      (h1.congr fun n ↦ by rw [← iterate_add_apply]; congr 1; omega)⟩

/-- Existence of a globally attracting period-2 orbit for $b \in [b_0, 1 - b_0]$ and
sufficiently large $a$ (Theorem 4.20, `sigma-jet-arxiv.tex:1149-1154`). -/
theorem exists_threshold_attracting_period_two_ewaConjugateMap {σ b₀ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (hb₀ : b₀ ∈ Ioo ((1 - σ) / (2 - σ)) (1 / 2)) :
    ∃ a₁ > 0, ∀ a ≥ a₁, ∀ b ∈ Icc b₀ (1 - b₀),
      ∃ zm zp : ℝ, zm < 0 ∧ 0 < zp ∧
        ewaConjugateMap a b σ zm = zp ∧ ewaConjugateMap a b σ zp = zm ∧
        IsAttractingPeriodicPtOn (ewaConjugateMap a b σ) univ 2 zm ∧
        ∃ S : Set ℝ, S.Countable ∧
          (∀ y ∈ S, ∃ n : ℕ, ((ewaConjugateMap a b σ)^[n]) y = ewaConjugateFixedPt a b σ) ∧
          ∀ y : ℝ, y ∉ S →
            (Tendsto (fun n ↦ ((ewaConjugateMap a b σ)^[2 * n]) y) atTop (nhds zm) ∧
              Tendsto (fun n ↦ ((ewaConjugateMap a b σ)^[2 * n + 1]) y) atTop (nhds zp)) ∨
            (Tendsto (fun n ↦ ((ewaConjugateMap a b σ)^[2 * n]) y) atTop (nhds zp) ∧
              Tendsto (fun n ↦ ((ewaConjugateMap a b σ)^[2 * n + 1]) y) atTop (nhds zm)) := by
  obtain ⟨a₀, ha₀, hl5⟩ := exists_threshold_mapsTo_Icc_asymp hσ0 hσ1 hb₀
  have hK := ewaAsympRadius_pos hσ0 hσ1 hb₀; have hφ0 := ewaPhi_pos_of_mem (by linarith) hb₀.1
  have hb₀_pos : 0 < b₀ := lt_trans (div_pos (by linarith) (by linarith)) hb₀.1
  have h2σ : 0 < 2 - σ := by linarith
  set δ : ℝ := min (ewaAsympRadius b₀ σ) (min (b₀ / (4 * (2 - σ))) (ewaPhi b₀ σ / 4))
  obtain ⟨a_crit, ha_crit⟩ := eventually_atTop.mp
    ((tendsto_ewaConjugateCritRight_atTop hσ1).eventually (Iio_mem_nhds (by positivity : 0 < δ)))
  obtain ⟨a_inv, ha_inv⟩ := eventually_atTop.mp ((tendsto_inv_exp_ewaConjugateCritRight_atTop
    hσ1).eventually (Iio_mem_nhds (by positivity : 0 < b₀ / 4)))
  obtain ⟨a_exp, ha_exp⟩ := eventually_atTop.mp ((Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const
      (by linarith : 0 < b₀ / 2))).eventually
    (Iio_mem_nhds (by positivity : 0 < ewaPhi b₀ σ / 2)))
  refine ⟨max (max a₀ a_crit) (max (max a_inv a_exp)
      (max (4 * (1 - σ) + 1) (3 / ((b₀ / 2) * (1 - b₀ / 2))))),
    lt_of_lt_of_le ha₀ ((le_max_left _ _).trans (le_max_left _ _)), fun a ha b hb ↦ ?_⟩
  simp only [max_le_iff] at ha
  obtain ⟨⟨ha₀', ha_crit'⟩, ⟨⟨ha_inv', ha_exp'⟩, ⟨haσ1, ha_mid1⟩⟩⟩ := ha
  have ha_pos : 0 < a := ha₀.trans_le ha₀'; have haσ : 4 * (1 - σ) < a := by linarith
  have ha_mid : 3 ≤ a * (b₀ / 2) * (1 - b₀ / 2) := by
    rw [mul_assoc]; exact (div_le_iff₀ (mul_pos (by linarith) (by linarith [hb₀.2]))).mp ha_mid1
  obtain ⟨hd_I, hmapLR, hmapRL⟩ := hl5 a ha₀' b hb
  set F := ewaConjugateMap a b σ; set G := F ∘ F
  set cm := ewaConjugateCritLeft a σ; set cp := ewaConjugateCritRight a σ
  have hc_lt_δ : cp < δ := ha_crit a ha_crit'
  have hc_lt_K : cp < ewaAsympRadius b₀ σ := hc_lt_δ.trans_le (min_le_left _ _)
  have hc_lt_φ : cp < ewaPhi b₀ σ / 4 :=
    hc_lt_δ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hc_prod : (2 - σ) * cp < b₀ / 4 := by
    have h1 := hc_lt_δ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at h1; linarith
  have hc_lt_b₀ : cp < b₀ / 4 := by nlinarith [zero_lt_ewaConjugateCritRight ha_pos hσ1 haσ]
  have hc_sym : cm = -cp := ewaConjugateCritLeft_eq_neg_ewaConjugateCritRight ha_pos hσ1 haσ.le
  have hI_L_sub : ewaAsympIccLeft b b₀ σ ⊆ Iic cm := fun x hx ↦ mem_Iic.mpr
    (by rw [hc_sym]; linarith [mem_Iic.mp (ewaAsympIccLeft_subset_Iic_neg hσ0 hσ1 hb hx)])
  have hG_lip : ∀ x ∈ Iic cm, ∀ y ∈ Iic cm, F x ∈ Ici cp → F y ∈ Ici cp →
      |G x - G y| ≤ (1 - σ) ^ 2 * |x - y| := fun x hx y hy hFx hFy ↦ by
    have h1 := ewaConjugateMap_lip_outer (b := b) ha_pos hσ1 haσ.le (Or.inl ⟨hx, hy⟩)
    have h2 := ewaConjugateMap_lip_outer (b := b) ha_pos hσ1 haσ.le (Or.inr ⟨hFx, hFy⟩)
    change |F (F x) - F (F y)| ≤ (1 - σ) ^ 2 * |x - y|
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - σ)]
  obtain ⟨zm, hzm_mem, hzm_fix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    ((continuous_ewaConjugateMap a b σ).comp (continuous_ewaConjugateMap a b σ)).continuousOn
    (by linarith : ewaAsympLeft b σ - ewaAsympRadius b₀ σ ≤
      ewaAsympLeft b σ + ewaAsympRadius b₀ σ) (fun x hx ↦ hmapRL (hmapLR hx))
  set zp : ℝ := F zm; have hzp_mem := hmapLR hzm_mem
  have hzm_neg : zm < 0 := by
    linarith [mem_Iic.mp (ewaAsympIccLeft_subset_Iic_neg hσ0 hσ1 hb hzm_mem)]
  have hzp_pos : 0 < zp := by
    linarith [mem_Ici.mp (ewaAsympIccRight_subset_Ici hσ0 hσ1 hb hzp_mem)]
  have hper : IsPeriodicPt F 2 zm := hzm_fix
  have hmin_per : minimalPeriod F zm = 2 :=
    (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two _ hper.minimalPeriod_dvd).resolve_left fun h1 ↦
      absurd (minimalPeriod_eq_one_iff_isFixedPt.mp h1) (by change F zm ≠ zm; linarith)
  have hF2_eq : F^[2] = G := funext fun x ↦ by rw [iterate_succ_apply', iterate_one]; rfl
  have hderiv_G : |deriv (F^[2]) zm| < 1 := by
    rw [hF2_eq]; change |deriv (F ∘ F) zm| < 1
    rw [deriv_comp zm (differentiable_ewaConjugateMap a b σ zp)
      (differentiable_ewaConjugateMap a b σ zm)]
    have hd1 := hd_I zm (Or.inl hzm_mem); have hd2 := hd_I zp (Or.inr hzp_mem)
    rw [abs_of_nonneg (mul_nonneg hd2.1 hd1.1)]; nlinarith
  have hattr_zm : IsAttractingPeriodicPtOn F univ 2 zm := by
    rw [isAttractingPeriodicPtOn_iff]
    exact ⟨by norm_num, hmin_per, isAttractingFixedPtOn_of_abs_deriv_lt_one (mem_univ zm) hzm_fix
      (hF2_eq ▸ (differentiable_ewaConjugateMap a b σ zp).comp zm
        (differentiable_ewaConjugateMap a b σ zm)) hderiv_G⟩
  obtain ⟨_, hFcp_lt_cm, hFFcp_gt⟩ := ewaConjugateMap_critRight_bounds ha_pos hσ0 hσ1 haσ.le
    hb hc_lt_b₀ hc_lt_φ (ha_inv a ha_inv') (ha_exp a ha_exp')
  obtain ⟨_, hFcp_sym, hFFcp_sym⟩ := ewaConjugateMap_critRight_bounds (b := 1 - b) ha_pos hσ0 hσ1
    haσ.le ⟨by linarith [hb.2], by linarith [hb.1]⟩ hc_lt_b₀ hc_lt_φ (ha_inv a ha_inv')
    (ha_exp a ha_exp')
  have hFcm_gt_cp : cp < F cm := by
    have heq := ewaConjugateMap_one_sub_neg a (1 - b) σ cp; rw [sub_sub_cancel, ← hc_sym] at heq
    change cp < ewaConjugateMap a b σ cm; rw [heq]; linarith [hc_sym, hFcp_sym]
  have hFFcm_lt : F (F cm) < cm := by
    have h1 := iterate_ewaConjugateMap_one_sub_neg a (1 - b) σ 2 cp; rw [sub_sub_cancel] at h1
    have h2 : F (F cm) = (F^[2]) (-cp) := by rw [hc_sym, iterate_succ_apply', iterate_one]
    linarith [h1, h2, hc_sym, hFFcp_sym]
  have hmonoL := (strictMonoOn_ewaConjugateMap_Iic (b := b) ha_pos hσ1 haσ.le).monotoneOn
  have hmonoR := (strictMonoOn_ewaConjugateMap_Ici (b := b) ha_pos hσ1 haσ.le).monotoneOn
  have hzp_ge_cp := hc_lt_K.trans_le (mem_Ici.mp (ewaAsympIccRight_subset_Ici hσ0 hσ1 hb hzp_mem))
  have hzm_Jm : zm ∈ Icc (F cp) cm :=
    ⟨hzm_fix ▸ (strictMonoOn_ewaConjugateMap_Ici ha_pos hσ1 haσ.le le_rfl hzp_ge_cp.le
      hzp_ge_cp).le, hI_L_sub hzm_mem⟩
  have hJm_maps : MapsTo F (Icc (F cp) cm) (Icc cp (F cm)) := fun w hw ↦
    ⟨hFFcp_gt.le.trans (by
      rw [iterate_succ_apply', iterate_one] at hFFcp_gt
      exact hmonoL hFcp_lt_cm.le hw.2 hw.1), hmonoL hw.2 le_rfl hw.2⟩
  have hJp_maps : MapsTo F (Icc cp (F cm)) (Icc (F cp) cm) := fun w hw ↦
    ⟨hmonoR le_rfl hw.1 hw.1, (hmonoR hw.1 hFcm_gt_cp.le hw.2).trans hFFcm_lt.le⟩
  have hJm_conv : ∀ w ∈ Icc (F cp) cm, Tendsto (fun n ↦ (F^[2 * n]) w) atTop (nhds zm) ∧
      Tendsto (fun n ↦ (F^[2 * n + 1]) w) atTop (nhds zp) := fun w hw ↦ by
    have h2n : Tendsto (fun n ↦ (F^[2 * n]) w) atTop (nhds zm) :=
      (tendsto_iterate_contraction_of_mapsTo (sq_nonneg _) (by nlinarith) hzm_Jm hzm_fix
        (fun x hx ↦ hJp_maps (hJm_maps hx))
        (fun x hx ↦ hG_lip x hx.2 zm hzm_Jm.2 (hJm_maps hx).1 (hJm_maps hzm_Jm).1) w hw).congr
        fun n ↦ by change ((F^[2])^[n]) w = (F^[2 * n]) w; rw [← iterate_mul]
    exact ⟨h2n, ((continuous_ewaConjugateMap a b σ).tendsto zm).comp h2n |>.congr
      fun n ↦ (iterate_succ_apply' F (2 * n) w).symm⟩
  refine ⟨zm, zp, hzm_neg, hzp_pos, rfl, hzm_fix, hattr_zm,
    {y : ℝ | ∃ n : ℕ, (F^[n]) y = ewaConjugateFixedPt a b σ},
    countable_preimage_iterate ha_pos hσ1 haσ.le, fun _ hy ↦ hy, fun y hyS ↦ ?_⟩
  rcases exists_iterate_mem_asympJ_or_fixedPt ha_pos hσ0 hσ1 haσ hb₀ hb hFcp_lt_cm hFcm_gt_cp
      (by linarith) ha_mid y with hhit | ⟨m, hmL | hmR⟩
  · exact absurd hhit hyS
  · obtain ⟨h1, h2⟩ := hJm_conv ((F^[m]) y) hmL; exact shift_even_odd_pair h1 h2
  · obtain ⟨h1, h2⟩ := hJm_conv (F ((F^[m]) y)) (hJp_maps hmR)
    rw [← iterate_succ_apply' F m y] at h1 h2; exact shift_even_odd_pair h1 h2

end LinearComparisonsAndPeriodTwo

section ChaoticRegime

/-- Exact characterization of the two critical points $c_-$ and $c_+$ of `ewaConjugateMap`
for $a > 4 (1 - \sigma)$ and $\sigma < 1$ (Lemma 4.22, `sigma-jet-arxiv.tex:1219-1223`). -/
theorem deriv_ewaConjugateMap_eq_zero_iff {a b σ y : ℝ} (hσ : σ < 1) (haσ : 4 * (1 - σ) < a) :
    deriv (ewaConjugateMap a b σ) y = 0 ↔
      y = ewaConjugateCritLeft a σ ∨ y = ewaConjugateCritRight a σ := by
  have ha : 0 < a := by linarith
  rw [deriv_ewaConjugateMap_factored ha hσ haσ.le, div_eq_zero_iff]
  simp only [(pow_pos (exp_add_one_pos _) 2).ne', or_false, mul_eq_zero,
    (by linarith : 1 - σ ≠ 0), false_or, sub_eq_zero, Real.exp_eq_exp, mul_eq_mul_left_iff,
    ha.ne']

/-- For $\sigma < 1$ and $b \in (0, \min(1, (1 - \sigma)/(2 - \sigma)))$, sufficiently large $a$
admits $x_0 \in (c_-, c_+)$ with $F(x_0) = c_-$ and $F^{[3]}(x_0) > c_+$
(Lemma 4.23, `sigma-jet-arxiv.tex:1242-1247`). -/
theorem exists_critLeft_preimage_iterate_three_gt {σ b : ℝ} (hσ1 : σ < 1)
    (hb : b ∈ Ioo 0 1) (hblt : b < (1 - σ) / (2 - σ)) :
    ∃ a₀ > 0, ∀ a > a₀, 4 * (1 - σ) < a ∧
      ∃ x₀ ∈ Ioo (ewaConjugateCritLeft a σ) (ewaConjugateCritRight a σ),
        ewaConjugateMap a b σ x₀ = ewaConjugateCritLeft a σ ∧
        ewaConjugateCritRight a σ < ((ewaConjugateMap a b σ)^[3]) x₀ := by
  have hL : 0 < (1 - σ) * (1 - b) - b := by
    have := (lt_div_iff₀ (by linarith : 0 < 2 - σ)).mp hblt; linarith
  have ht1 : Tendsto (fun a : ℝ ↦ ewaConjugateMap a b σ (ewaConjugateCritLeft a σ) -
      ewaConjugateCritLeft a σ) atTop (nhds (1 - b)) := by
    simpa using (tendsto_ewaConjugateMap_critLeft_atTop (b := b) hσ1).sub
      (tendsto_ewaConjugateCritLeft_atTop hσ1)
  have ht2 : Tendsto (fun a : ℝ ↦ ewaConjugateMap a b σ (ewaConjugateCritRight a σ) -
      ewaConjugateCritLeft a σ) atTop (nhds (-b)) := by
    simpa using (tendsto_ewaConjugateMap_critRight_atTop (b := b) hσ1).sub
      (tendsto_ewaConjugateCritLeft_atTop hσ1)
  have ht3 : Tendsto (fun a : ℝ ↦ (1 - σ) * ewaConjugateMap a b σ (ewaConjugateCritLeft a σ) -
      b - ewaConjugateCritRight a σ) atTop (nhds ((1 - σ) * (1 - b) - b)) := by
    simpa using (((tendsto_ewaConjugateMap_critLeft_atTop (b := b) hσ1).const_mul
      (1 - σ)).sub tendsto_const_nhds).sub (tendsto_ewaConjugateCritRight_atTop hσ1)
  obtain ⟨a1, ha1⟩ := eventually_atTop.mp
    (ht1.eventually (Ioi_mem_nhds (by linarith [hb.2] : (0 : ℝ) < 1 - b)))
  obtain ⟨a2, ha2⟩ := eventually_atTop.mp
    (ht2.eventually (Iio_mem_nhds (by linarith [hb.1] : -b < (0 : ℝ))))
  obtain ⟨a3, ha3⟩ := eventually_atTop.mp (ht3.eventually (Ioi_mem_nhds hL))
  refine ⟨max (max a1 a2) (max a3 (max (4 * (1 - σ)) 1)), lt_of_lt_of_le zero_lt_one
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))), fun a ha ↦ ?_⟩
  simp only [max_lt_iff] at ha; obtain ⟨⟨ha1', ha2'⟩, ⟨ha3', haσ, ha_pos0⟩⟩ := ha
  have ha_pos : 0 < a := lt_trans zero_lt_one ha_pos0
  have h1 : ewaConjugateCritLeft a σ < ewaConjugateMap a b σ (ewaConjugateCritLeft a σ) := by
    linarith [ha1 a ha1'.le]
  have h2 : ewaConjugateMap a b σ (ewaConjugateCritRight a σ) < ewaConjugateCritLeft a σ := by
    linarith [ha2 a ha2'.le]
  have h3 : ewaConjugateCritRight a σ <
      (1 - σ) * ewaConjugateMap a b σ (ewaConjugateCritLeft a σ) - b := by
    linarith [ha3 a ha3'.le]
  have hcl_lt_cr := (ewaConjugateCritLeft_lt_zero ha_pos hσ1 haσ).trans
    (zero_lt_ewaConjugateCritRight ha_pos hσ1 haσ)
  obtain ⟨x₀, hx₀_Icc, hx₀_eq⟩ := intermediate_value_Icc' hcl_lt_cr.le
    (continuous_ewaConjugateMap a b σ).continuousOn ⟨h2.le, h1.le⟩
  refine ⟨haσ, x₀, ⟨hx₀_Icc.1.lt_of_ne' fun he ↦ h1.ne (hx₀_eq.symm.trans (congrArg _ he)),
    hx₀_Icc.2.lt_of_ne fun he ↦ h2.ne (by rw [← he, hx₀_eq])⟩, hx₀_eq, ?_⟩
  rw [iterate_succ_apply', iterate_succ_apply', iterate_one, hx₀_eq, ewaConjugateMap_apply]
  linarith [one_div_pos.mpr
    (exp_add_one_pos (a * ewaConjugateMap a b σ (ewaConjugateCritLeft a σ)))]

private lemma exists_minimalPeriod_three_left {σ b : ℝ} (hσ1 : σ < 1)
    (hb : b ∈ Ioo 0 1) (hblt : b < (1 - σ) / (2 - σ)) :
    ∃ a₀ > 0, ∀ a > a₀, ∃ y₀ : ℝ, Function.minimalPeriod (ewaConjugateMap a b σ) y₀ = 3 := by
  obtain ⟨a₀, ha₀, hl3c⟩ := exists_critLeft_preimage_iterate_three_gt hσ1 hb hblt
  refine ⟨a₀, ha₀, fun a ha ↦ ?_⟩
  obtain ⟨haσ, x₀, hx₀_Ioo, hx₀_eq, hF3⟩ := hl3c a ha
  set F := ewaConjugateMap a b σ
  set cm := ewaConjugateCritLeft a σ; set cp := ewaConjugateCritRight a σ
  have hF3' : cp < F (F cm) := by
    rw [show ((ewaConjugateMap a b σ)^[3]) x₀ = F (F cm) by
      change F (F (F x₀)) = F (F cm); rw [hx₀_eq]] at hF3; exact hF3
  have hanti : StrictAntiOn F (Icc cm cp) :=
    strictAntiOn_ewaConjugateMap_Icc (lt_trans ha₀ ha) hσ1 haσ.le
  have hcm_lt_Fcm : cm < F cm := by
    nth_rw 1 [← hx₀_eq]
    exact hanti ⟨le_rfl, (hx₀_Ioo.1.trans hx₀_Ioo.2).le⟩ ⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩ hx₀_Ioo.1
  have hcp_lt_Fcm : cp < F cm := lt_of_not_ge fun hle ↦ by
    linarith [hanti.antitoneOn ⟨le_rfl, (hx₀_Ioo.1.trans hx₀_Ioo.2).le⟩
      ⟨hcm_lt_Fcm.le, hle⟩ hcm_lt_Fcm.le]
  have hx₀_lt_Fcm : x₀ < F cm := hx₀_Ioo.2.trans hcp_lt_Fcm
  let a' : ℕ → ℝ := fun k ↦ if k % 3 = 0 then x₀ else cm
  let b' : ℕ → ℝ := fun k ↦ if k % 3 = 0 then F cm else x₀
  have hcont : ∀ s : Set ℝ, ContinuousOn F s := fun _ ↦
    (continuous_ewaConjugateMap a b σ).continuousOn
  have hcov : ∀ k < 3, IntervalCovers F (a' k) (b' k) (a' (k + 1)) (b' (k + 1)) := fun k hk ↦ by
    rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl
    · simp only [a', b', Nat.zero_mod, ↓reduceIte, zero_add, Nat.one_mod, one_ne_zero]
      exact intervalCovers_of_le_of_le hx₀_lt_Fcm.le hx₀_Ioo.1.le (hcont _)
        (by rw [hx₀_eq]) (hx₀_Ioo.2.trans hF3').le
    · simp only [a', b', Nat.one_mod, one_ne_zero, ↓reduceIte,
        show (1 + 1 : ℕ) % 3 = 2 by decide, OfNat.ofNat_ne_zero]
      exact intervalCovers_of_ge_of_ge hx₀_Ioo.1.le hx₀_Ioo.1.le (hcont _)
        (by rw [hx₀_eq]) hx₀_lt_Fcm.le
    · simp only [a', b', show (2 : ℕ) % 3 = 2 by decide, OfNat.ofNat_ne_zero, ↓reduceIte,
        show (2 + 1 : ℕ) % 3 = 0 by decide]
      exact intervalCovers_of_ge_of_ge hx₀_Ioo.1.le hx₀_lt_Fcm.le (hcont _)
        (by rw [hx₀_eq]; exact hx₀_Ioo.1.le) le_rfl
  obtain ⟨y₀, hy₀_mem, hy₀_per, hy₀_itin⟩ := exists_periodic_orbit_of_cycle_intervalCovers
    (n := 3) (by norm_num) (fun _ _ ↦ hcont _) hcov rfl rfl
  refine ⟨y₀, (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three _
      hy₀_per.minimalPeriod_dvd).resolve_left fun h1 ↦ ?_⟩
  have hfix : F y₀ = y₀ := minimalPeriod_eq_one_iff_isFixedPt.mp h1
  have hy₀_I : (F^[1]) y₀ ∈ Icc cm x₀ := by
    simpa only [a', b', Nat.one_mod, one_ne_zero, ↓reduceIte] using hy₀_itin 1 (by norm_num)
  have hy₀_J : y₀ ∈ Icc x₀ (F cm) := by
    simpa only [a', b', Nat.zero_mod, ↓reduceIte] using hy₀_mem
  rw [iterate_one, hfix] at hy₀_I
  rw [le_antisymm hy₀_I.2 hy₀_J.1, hx₀_eq] at hfix; exact absurd hfix hx₀_Ioo.1.ne

/-- Existence of a periodic point of minimal period $3$ for $\sigma < 1$,
$b \in (0, 1) \setminus [\frac{1 - \sigma}{2 - \sigma}, \frac{1}{2 - \sigma}]$, and
sufficiently large $a$ (Theorem 4.24, `sigma-jet-arxiv.tex:1260-1265`). -/
theorem exists_minimalPeriod_three_ewaConjugateMap {σ b : ℝ} (hσ1 : σ < 1)
    (hb : b ∈ Ioo 0 1) (hcond : b < (1 - σ) / (2 - σ) ∨ 1 / (2 - σ) < b) :
    ∃ a₀ > 0, ∀ a > a₀, ∃ y₀ : ℝ, Function.minimalPeriod (ewaConjugateMap a b σ) y₀ = 3 := by
  rcases hcond with hblt | hbgt
  · exact exists_minimalPeriod_three_left hσ1 hb hblt
  · have h2σ : 0 < 2 - σ := by linarith
    have hblt' : 1 - b < (1 - σ) / (2 - σ) := by
      rw [div_lt_iff₀ h2σ] at hbgt; rw [lt_div_iff₀ h2σ]; linarith
    obtain ⟨a₀, ha₀, hres⟩ :=
      exists_minimalPeriod_three_left hσ1 ⟨by linarith [hb.2], by linarith [hb.1]⟩ hblt'
    refine ⟨a₀, ha₀, fun a ha ↦ ?_⟩
    obtain ⟨z₀, hz₀⟩ := hres a ha
    refine ⟨-z₀, hz₀ ▸ minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_⟩
    have hsym := iterate_ewaConjugateMap_one_sub_neg a b σ n (-z₀); rw [neg_neg] at hsym
    simp only [IsPeriodicPt, IsFixedPt] at *; constructor <;> intro h <;> linarith [hsym]

end ChaoticRegime

end Papers.arxiv_2201_10992
