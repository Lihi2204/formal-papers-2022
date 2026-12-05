module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13493.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Radial ODE Barrier Profile and Euclidean Extension

Radial ODE solution $w(r)$ of the Cauchy problem `(pl3.3.1)` on $[r_1, \infty)$, its
zero-extended radial barrier $\tilde{w}$ and gradient on $\mathbb{R}^n$, and the radial norm
Fréchet derivative helper `hasFDerivAt_norm_radial` (`arXiv:2212.13493`, Section 3, Lemma 3.3).
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2212_13493

open TauCeti

public section

/-! ### 1. Radial ODE barrier profile `radialBarrierProfile` (`main.tex:1440-1572`) -/

section RadialProfile

/-- Radial ODE barrier profile
$w(r) = \int_{r_1}^r \varphi^{-1}\!\left(\frac{\tau^n - r_1^n}{n \tau^{n-1}} \mathcal{F}\right)
d\tau$ (`main.tex:1441-1455`). -/
@[expose] noncomputable def radialBarrierProfile (n : ℕ) (φ : ℝ → ℝ) (r₁ Fcal r : ℝ) : ℝ :=
  ∫ τ in r₁..r, phiInv φ ((τ ^ n - r₁ ^ n) / (n * τ ^ (n - 1)) * Fcal)

theorem radialBarrierProfile_def (n : ℕ) (φ : ℝ → ℝ) (r₁ Fcal r : ℝ) :
    radialBarrierProfile n φ r₁ Fcal r =
      ∫ τ in r₁..r, phiInv φ ((τ ^ n - r₁ ^ n) / (n * τ ^ (n - 1)) * Fcal) := rfl

@[simp, grind =] theorem radialBarrierProfile_self (n : ℕ) (φ : ℝ → ℝ) (r₁ Fcal : ℝ) :
    radialBarrierProfile n φ r₁ Fcal r₁ = 0 := by
  simp [radialBarrierProfile]

/-- Global continuity of the zero-extended inverse $\varphi^{-1} : \mathbb{R} \to \mathbb{R}$
for any profile `IsPhiProfile n φ`. -/
theorem continuous_phiInv {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ) :
    Continuous (phiInv φ) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · exact ((continuousOn_const (c := (0 : ℝ))).congr
      (fun z hz ↦ phiInv_of_nonpos φ (le_of_lt hz))).continuousAt
      (isOpen_Iio.mem_nhds hy_neg)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨φ ε, hφ.map_pos hε, fun z hz ↦ ?_⟩
    rw [phiInv_zero, Real.dist_eq, sub_zero, abs_of_nonneg (phiInv_nonneg hφ z)]
    rw [Real.dist_eq, sub_zero] at hz
    rcases le_or_gt z 0 with hz0 | hz_pos
    · rw [phiInv_of_nonpos φ hz0]; exact hε
    · have hz_lt : z < φ ε := (le_abs_self z).trans_lt hz
      have hle : phiInv φ z ≤ phiInv φ (φ ε) :=
        (monotoneOn_phiInv hφ) (mem_Ici.mpr hz_pos.le) (mem_Ici.mpr (hφ.map_pos hε).le) hz_lt.le
      rw [phiInv_phi hφ hε] at hle
      exact lt_of_le_of_ne hle fun heq ↦ by
        have h1 := congrArg φ heq
        rw [phi_phiInv hφ hz_pos] at h1
        linarith
  · exact (continuousOn_phiInv hφ).continuousAt (isOpen_Ioi.mem_nhds hy_pos)

private lemma radialBarrierArg_nonneg {n : ℕ} {r₁ Fcal τ : ℝ}
    (hr₁ : 0 < r₁) (hτ : r₁ ≤ τ) (hF : 0 ≤ Fcal) :
    0 ≤ (τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal := by
  have hnum : 0 ≤ τ ^ n - r₁ ^ n := sub_nonneg.mpr (pow_le_pow_left₀ hr₁.le hτ n)
  have hτ_pos : 0 < τ := hr₁.trans_le hτ
  have hden : 0 ≤ (n : ℝ) * τ ^ (n - 1) := by positivity
  exact mul_nonneg (div_nonneg hnum hden) hF

theorem radialBarrierArg_le_sub {n : ℕ} [NeZero n] {r₁ τ : ℝ}
    (hr₁ : 0 < r₁) (hτ : r₁ ≤ τ) :
    (τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) ≤ τ - r₁ := by
  have hτ_pos : 0 < τ := hr₁.trans_le hτ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hden_pos : 0 < (n : ℝ) * τ ^ (n - 1) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hsum_le : ∑ i ∈ Finset.range n, τ ^ i * r₁ ^ (n - 1 - i) ≤ (n : ℝ) * τ ^ (n - 1) := by
    calc ∑ i ∈ Finset.range n, τ ^ i * r₁ ^ (n - 1 - i)
        ≤ ∑ _ ∈ Finset.range n, τ ^ (n - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < n := Finset.mem_range.mp hi
          have hpow_le : r₁ ^ (n - 1 - i) ≤ τ ^ (n - 1 - i) :=
            pow_le_pow_left₀ hr₁.le hτ _
          calc τ ^ i * r₁ ^ (n - 1 - i)
              ≤ τ ^ i * τ ^ (n - 1 - i) :=
                mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hτ_pos.le _)
            _ = τ ^ (i + (n - 1 - i)) := (pow_add τ _ _).symm
            _ = τ ^ (n - 1) := by congr 1; omega
      _ = (n : ℝ) * τ ^ (n - 1) := by simp
  calc τ ^ n - r₁ ^ n
      = (∑ i ∈ Finset.range n, τ ^ i * r₁ ^ (n - 1 - i)) * (τ - r₁) :=
        (geom_sum₂_mul τ r₁ n).symm
    _ ≤ ((n : ℝ) * τ ^ (n - 1)) * (τ - r₁) :=
        mul_le_mul_of_nonneg_right hsum_le (sub_nonneg.mpr hτ)
    _ = (τ - r₁) * ((n : ℝ) * τ ^ (n - 1)) := by ring

private lemma sub_div_pow_le_radialBarrierArg {n : ℕ} [NeZero n] {r₁ σ τ : ℝ}
    (hr₁ : 0 < r₁) (hσ : 1 < σ) (hτ_lo : r₁ ≤ τ) (hτ_hi : τ ≤ σ * r₁) :
    (τ - r₁) / σ ^ (n - 1) ≤ (τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) := by
  have hτ_pos : 0 < τ := hr₁.trans_le hτ_lo
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hden_pos : 0 < (n : ℝ) * τ ^ (n - 1) := by positivity
  have hsum_ge : (n : ℝ) * r₁ ^ (n - 1) ≤ ∑ i ∈ Finset.range n, τ ^ i * r₁ ^ (n - 1 - i) := by
    calc (n : ℝ) * r₁ ^ (n - 1)
        = ∑ _ ∈ Finset.range n, r₁ ^ (n - 1) := by simp
      _ ≤ ∑ i ∈ Finset.range n, τ ^ i * r₁ ^ (n - 1 - i) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < n := Finset.mem_range.mp hi
          calc r₁ ^ (n - 1)
              = r₁ ^ (i + (n - 1 - i)) := by congr 1; omega
            _ = r₁ ^ i * r₁ ^ (n - 1 - i) := pow_add r₁ _ _
            _ ≤ τ ^ i * r₁ ^ (n - 1 - i) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₁.le hτ_lo _)
                  (pow_nonneg hr₁.le _)
  have hpow_ge : τ ^ (n - 1) / σ ^ (n - 1) ≤ r₁ ^ (n - 1) := by
    rw [div_le_iff₀ (pow_pos hσ_pos _), ← mul_pow]
    exact pow_le_pow_left₀ hτ_pos.le (by linarith) _
  rw [div_le_div_iff₀ (pow_pos hσ_pos _) hden_pos]
  calc (τ - r₁) * ((n : ℝ) * τ ^ (n - 1))
      = (n : ℝ) * (τ ^ (n - 1) / σ ^ (n - 1)) * σ ^ (n - 1) * (τ - r₁) := by
        field_simp [hσ_pos.ne']
    _ ≤ ((n : ℝ) * r₁ ^ (n - 1)) * (τ - r₁) * σ ^ (n - 1) := by
        have h1 : (n : ℝ) * (τ ^ (n - 1) / σ ^ (n - 1)) ≤ (n : ℝ) * r₁ ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg n)
        have h2 : (n : ℝ) * (τ ^ (n - 1) / σ ^ (n - 1)) * σ ^ (n - 1) ≤
            ((n : ℝ) * r₁ ^ (n - 1)) * σ ^ (n - 1) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hσ_pos.le _)
        calc (n : ℝ) * (τ ^ (n - 1) / σ ^ (n - 1)) * σ ^ (n - 1) * (τ - r₁)
            ≤ ((n : ℝ) * r₁ ^ (n - 1)) * σ ^ (n - 1) * (τ - r₁) :=
              mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hτ_lo)
          _ = ((n : ℝ) * r₁ ^ (n - 1)) * (τ - r₁) * σ ^ (n - 1) := by ring
    _ ≤ (∑ i ∈ Finset.range n, τ ^ i * r₁ ^ (n - 1 - i)) * (τ - r₁) * σ ^ (n - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hσ_pos.le _)
        exact mul_le_mul_of_nonneg_right hsum_ge (sub_nonneg.mpr hτ_lo)
    _ = (τ ^ n - r₁ ^ n) * σ ^ (n - 1) := by
        rw [geom_sum₂_mul τ r₁ n]

private lemma continuousOn_radialBarrierIntegrand {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsPhiProfile n φ) (r₁ Fcal : ℝ) :
    ContinuousOn (fun τ ↦ phiInv φ ((τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal))
      (Ioi 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine (continuous_phiInv hφ).comp_continuousOn ?_
  refine ContinuousOn.mul ?_ continuousOn_const
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun τ hτ ↦ ?_
  have hτ_pos : 0 < τ := mem_Ioi.mp hτ
  positivity

private lemma intervalIntegrable_radialBarrierIntegrand {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsPhiProfile n φ) {r₁ a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Fcal : ℝ) :
    IntervalIntegrable (fun τ ↦ phiInv φ ((τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal))
      volume a b := by
  refine ((continuousOn_radialBarrierIntegrand hφ r₁ Fcal).mono fun x hx ↦ ?_).intervalIntegrable
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hx; exact mem_Ioi.mpr (ha.trans_le hx.1)
  · rw [uIcc_of_ge hba] at hx; exact mem_Ioi.mpr (hb.trans_le hx.1)

theorem radialBarrierProfile_nonneg {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {r₁ Fcal r : ℝ} (hr : r₁ ≤ r) :
    0 ≤ radialBarrierProfile n φ r₁ Fcal r := by
  rw [radialBarrierProfile_def]
  exact intervalIntegral.integral_nonneg hr fun _ _ ↦ phiInv_nonneg hφ _

theorem radialBarrierProfile_monotoneOn {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {r₁ Fcal : ℝ} (hr₁ : 0 < r₁) :
    MonotoneOn (radialBarrierProfile n φ r₁ Fcal) (Ici r₁) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := hr₁.trans_le (mem_Ici.mp ha)
  have hb_pos : 0 < b := hr₁.trans_le (mem_Ici.mp hb)
  rw [radialBarrierProfile_def, radialBarrierProfile_def]
  have hsub :
      (∫ τ in r₁..a, phiInv φ ((τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal)) +
      (∫ τ in a..b, phiInv φ ((τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal)) =
      ∫ τ in r₁..b, phiInv φ ((τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal) :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_radialBarrierIntegrand hφ hr₁ ha_pos Fcal)
      (intervalIntegrable_radialBarrierIntegrand hφ ha_pos hb_pos Fcal)
  have hnn : 0 ≤ ∫ τ in a..b, phiInv φ ((τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal) :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ phiInv_nonneg hφ _
  linarith

theorem hasDerivAt_radialBarrierProfile {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {r₁ Fcal r : ℝ} (hr₁ : 0 < r₁) (hr : 0 < r) :
    HasDerivAt (radialBarrierProfile n φ r₁ Fcal)
      (phiInv φ ((r ^ n - r₁ ^ n) / ((n : ℝ) * r ^ (n - 1)) * Fcal)) r := by
  refine intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_radialBarrierIntegrand hφ hr₁ hr Fcal) ?_ ?_
  · exact (continuousOn_radialBarrierIntegrand hφ r₁ Fcal).stronglyMeasurableAtFilter
      isOpen_Ioi (μ := volume) (x := r) (mem_Ioi.mpr hr)
  · exact (continuousOn_radialBarrierIntegrand hφ r₁ Fcal).continuousAt (isOpen_Ioi.mem_nhds hr)

/-- Lower bound `(pl3.3.2)` (`main.tex:1481-1571`):
$w(r_2) \ge C (r_2 - r_1) \varphi^{-1}((r_2 - r_1) \mathcal{F})$ with $C > 0$ depending only on
$(n, \sigma, \varphi)$. -/
theorem exists_const_mul_le_radialBarrierProfile {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsPhiProfile n φ) (hφInv : Subadditive.IsAlmostSemiMultiplicative (phiInv φ))
    {σ : ℝ} (hσ : 1 < σ) :
    ∃ C > 0, ∀ {r₁ r₂ Fcal : ℝ}, 0 < r₁ → r₁ < r₂ → r₂ ≤ σ * r₁ → 0 ≤ Fcal →
      C * (r₂ - r₁) * phiInv φ ((r₂ - r₁) * Fcal) ≤ radialBarrierProfile n φ r₁ Fcal r₂ := by
  have ha_pos : 0 < (2 * σ ^ (n - 1))⁻¹ := by
    have hσ_pos : 0 < σ := zero_lt_one.trans hσ
    positivity
  obtain ⟨c₁, hc₁_pos, _, _, hc₁_bound⟩ := hφInv.exists_dilation_bounds ha_pos
  refine ⟨c₁ / 2, half_pos hc₁_pos, fun {r₁ r₂ Fcal} hr₁ hr₁₂ hr₂σ hF ↦ ?_⟩
  rcases eq_or_lt_of_le hF with rfl | hF_pos
  · simp only [mul_zero, phiInv_zero]
    exact radialBarrierProfile_nonneg hφ hr₁₂.le
  · set m := (r₁ + r₂) / 2
    have hm_gt : r₁ < m := by dsimp [m]; linarith
    have hm_lt : m < r₂ := by dsimp [m]; linarith
    have hm_pos : 0 < m := hr₁.trans hm_gt
    have hr₂_pos : 0 < r₂ := hr₁.trans hr₁₂
    have hsplit :
        radialBarrierProfile n φ r₁ Fcal m +
        (∫ τ in m..r₂, phiInv φ ((τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal)) =
        radialBarrierProfile n φ r₁ Fcal r₂ :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_radialBarrierIntegrand hφ hr₁ hm_pos Fcal)
        (intervalIntegrable_radialBarrierIntegrand hφ hm_pos hr₂_pos Fcal)
    have hpart1_nn : 0 ≤ radialBarrierProfile n φ r₁ Fcal m :=
      radialBarrierProfile_nonneg hφ hm_gt.le
    set arg₀ := (2 * σ ^ (n - 1))⁻¹ * ((r₂ - r₁) * Fcal)
    have harg₀_pos : 0 < arg₀ := mul_pos ha_pos (mul_pos (sub_pos.mpr hr₁₂) hF_pos)
    have hpt : ∀ τ ∈ Icc m r₂,
        phiInv φ arg₀ ≤ phiInv φ ((τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal) := by
      intro τ hτ
      have hτ_ge : r₁ ≤ τ := hm_gt.le.trans hτ.1
      have hτ_le : τ ≤ σ * r₁ := hτ.2.trans hr₂σ
      have hsub_ge : (r₂ - r₁) / 2 ≤ τ - r₁ := by dsimp [m] at hτ; linarith [hτ.1]
      have hquot := sub_div_pow_le_radialBarrierArg (n := n) hr₁ hσ hτ_ge hτ_le
      have harg_le : arg₀ ≤ (τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal := by
        have h1 : (r₂ - r₁) / 2 / σ ^ (n - 1) ≤ (τ - r₁) / σ ^ (n - 1) :=
          div_le_div_of_nonneg_right hsub_ge (pow_nonneg (zero_lt_one.trans hσ).le _)
        have h2 : (r₂ - r₁) / 2 / σ ^ (n - 1) * Fcal ≤
            (τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal :=
          mul_le_mul_of_nonneg_right (h1.trans hquot) hF_pos.le
        calc arg₀ = (r₂ - r₁) / 2 / σ ^ (n - 1) * Fcal := by dsimp [arg₀]; ring
          _ ≤ (τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal := h2
      exact (monotoneOn_phiInv hφ) (mem_Ici.mpr harg₀_pos.le)
        (mem_Ici.mpr (harg₀_pos.le.trans harg_le)) harg_le
    have hint_ge :
        (r₂ - m) * phiInv φ arg₀ ≤
        ∫ τ in m..r₂, phiInv φ ((τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal) := by
      simpa using intervalIntegral.integral_mono_on hm_lt.le
        intervalIntegrable_const
        (intervalIntegrable_radialBarrierIntegrand hφ hm_pos hr₂_pos Fcal) hpt
    have hdil := (hc₁_bound ((r₂ - r₁) * Fcal) (mul_pos (sub_pos.mpr hr₁₂) hF_pos)).1
    have hr₂m : r₂ - m = (r₂ - r₁) / 2 := by dsimp [m]; ring
    rw [hr₂m] at hint_ge
    calc c₁ / 2 * (r₂ - r₁) * phiInv φ ((r₂ - r₁) * Fcal)
        = (r₂ - r₁) / 2 * (c₁ * phiInv φ ((r₂ - r₁) * Fcal)) := by ring
      _ ≤ (r₂ - r₁) / 2 * phiInv φ arg₀ :=
          mul_le_mul_of_nonneg_left hdil (by linarith)
      _ ≤ radialBarrierProfile n φ r₁ Fcal r₂ := by linarith

end RadialProfile

/-! ### 2. Zero-extended radial barrier `radialBarrierExt` and weak radial equation -/

section RadialBarrierExtension

/-- Zero-extended radial barrier $\tilde{w}(x) = w(|x|)$ for $|x| > r_1$ and $0$ for
$|x| \le r_1$ (`main.tex:1587-1604`). -/
@[expose] noncomputable def radialBarrierExt (n : ℕ) (φ : ℝ → ℝ) (r₁ Fcal : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if r₁ < ‖x‖ then radialBarrierProfile n φ r₁ Fcal ‖x‖ else 0

theorem radialBarrierExt_def (n : ℕ) (φ : ℝ → ℝ) (r₁ Fcal : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialBarrierExt n φ r₁ Fcal x =
      if r₁ < ‖x‖ then radialBarrierProfile n φ r₁ Fcal ‖x‖ else 0 := rfl

/-- Gradient $\nabla \tilde{w}(x)$ of the zero-extended radial barrier on $\mathbb{R}^n$. -/
@[expose] noncomputable def radialBarrierGrad (n : ℕ) (φ : ℝ → ℝ) (r₁ Fcal : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if r₁ < ‖x‖ then
    phiInv φ ((‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ (n - 1)) * Fcal) • (‖x‖⁻¹ • x)
  else 0

theorem radialBarrierGrad_def (n : ℕ) (φ : ℝ → ℝ) (r₁ Fcal : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialBarrierGrad n φ r₁ Fcal x =
      if r₁ < ‖x‖ then
        phiInv φ ((‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ (n - 1)) * Fcal) • (‖x‖⁻¹ • x)
      else 0 := rfl

theorem radialBarrierExt_of_norm_le {n : ℕ} {φ : ℝ → ℝ} {r₁ Fcal : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ r₁) :
    radialBarrierExt n φ r₁ Fcal x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

theorem radialBarrierExt_of_lt_norm {n : ℕ} {φ : ℝ → ℝ} {r₁ Fcal : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : r₁ < ‖x‖) :
    radialBarrierExt n φ r₁ Fcal x = radialBarrierProfile n φ r₁ Fcal ‖x‖ :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem radialBarrierExt_nonneg {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (r₁ Fcal : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ radialBarrierExt n φ r₁ Fcal x := by
  rw [radialBarrierExt_def]
  split_ifs with hx
  · exact radialBarrierProfile_nonneg hφ hx.le
  · exact le_rfl

theorem radialBarrierExt_le_of_norm_le {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {r₁ Fcal r : ℝ} (hr₁ : 0 < r₁) (hr₁r : r₁ ≤ r)
    {x : EuclideanSpace ℝ (Fin n)} (hxr : ‖x‖ ≤ r) :
    radialBarrierExt n φ r₁ Fcal x ≤ radialBarrierProfile n φ r₁ Fcal r := by
  rw [radialBarrierExt_def]
  split_ifs with hx
  · exact radialBarrierProfile_monotoneOn hφ hr₁ (mem_Ici.mpr hx.le) (mem_Ici.mpr hr₁r) hxr
  · exact radialBarrierProfile_nonneg hφ hr₁r

theorem continuous_radialBarrierExt {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (Fcal : ℝ) :
    Continuous (radialBarrierExt n φ r₁ Fcal) := by
  have heq : radialBarrierExt n φ r₁ Fcal =
      fun x ↦ radialBarrierProfile n φ r₁ Fcal (max ‖x‖ r₁) := by
    ext x
    rw [radialBarrierExt_def]
    by_cases hx : r₁ < ‖x‖
    · simp [hx, max_eq_left hx.le]
    · simp [hx, max_eq_right (not_lt.mp hx)]
  rw [heq]
  have hcont_prof : ContinuousOn (radialBarrierProfile n φ r₁ Fcal) (Ioi 0) := fun r hr ↦
    (hasDerivAt_radialBarrierProfile hφ hr₁ (mem_Ioi.mp hr)).continuousAt.continuousWithinAt
  exact hcont_prof.comp_continuous (continuous_norm.max continuous_const)
    fun x ↦ mem_Ioi.mpr (hr₁.trans_le (le_max_right _ _))

theorem continuous_radialBarrierGrad {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (Fcal : ℝ) :
    Continuous (radialBarrierGrad n φ r₁ Fcal) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have heq : radialBarrierGrad n φ r₁ Fcal = fun x ↦
      phiInv φ (((max ‖x‖ r₁) ^ n - r₁ ^ n) / ((n : ℝ) * (max ‖x‖ r₁) ^ (n - 1)) * Fcal) •
        ((max ‖x‖ r₁)⁻¹ • x) := by
    ext x
    rw [radialBarrierGrad_def]
    by_cases hx : r₁ < ‖x‖
    · simp [hx, max_eq_left hx.le]
    · have hmax : max ‖x‖ r₁ = r₁ := max_eq_right (not_lt.mp hx)
      simp [hx, hmax]
  rw [heq]
  have hmax_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ max ‖x‖ r₁) :=
    continuous_norm.max continuous_const
  have hmax_ne : ∀ x : EuclideanSpace ℝ (Fin n), max ‖x‖ r₁ ≠ 0 :=
    fun x ↦ (hr₁.trans_le (le_max_right _ _)).ne'
  refine Continuous.smul ((continuous_phiInv hφ).comp ?_)
    ((hmax_cont.inv₀ hmax_ne).smul continuous_id)
  refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_) continuous_const
  have hmx_pos : 0 < max ‖x‖ r₁ := hr₁.trans_le (le_max_right _ _)
  positivity

theorem hasFDerivAt_norm_radial {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x :=
  TauCeti.hasFDerivAt_norm_of_ne hx

private lemma hasDerivAt_radialBarrierExt_at_r1 {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsPhiProfile n φ) {r₁ Fcal : ℝ} (hr₁ : 0 < r₁) (hF : 0 ≤ Fcal) :
    HasDerivAt (fun r ↦ if r₁ < r then radialBarrierProfile n φ r₁ Fcal r else 0) 0 r₁ := by
  let wExt : ℝ → ℝ := fun r ↦ if r₁ < r then radialBarrierProfile n φ r₁ Fcal r else 0
  change HasDerivAt wExt 0 r₁
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hw_r₁ : wExt r₁ = 0 := by simp [wExt]
  have h_upper : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ‖t⁻¹ • (wExt (r₁ + t) - wExt r₁)‖ ≤ phiInv φ (|t| * Fcal) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hw_r₁, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
    · have hle : r₁ + t ≤ r₁ := by linarith
      have h0 : wExt (r₁ + t) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd hle (not_le.mpr h)
      rw [h0, abs_zero, mul_zero]
      exact phiInv_nonneg hφ _
    · have hgt : r₁ < r₁ + t := by linarith
      have hval : wExt (r₁ + t) = radialBarrierProfile n φ r₁ Fcal (r₁ + t) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hgt h
      rw [hval, abs_of_nonneg (radialBarrierProfile_nonneg hφ hgt.le),
        abs_of_pos ht_pos, inv_mul_le_iff₀ ht_pos, radialBarrierProfile_def]
      have hpt : ∀ τ ∈ Icc r₁ (r₁ + t),
          phiInv φ ((τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal) ≤
            phiInv φ (t * Fcal) := by
        intro τ hτ
        have harg_nn := radialBarrierArg_nonneg (n := n) hr₁ hτ.1 hF
        have harg_le : (τ ^ n - r₁ ^ n) / ((n : ℝ) * τ ^ (n - 1)) * Fcal ≤ t * Fcal :=
          mul_le_mul_of_nonneg_right
            ((radialBarrierArg_le_sub (n := n) hr₁ hτ.1).trans (by linarith [hτ.2])) hF
        exact (monotoneOn_phiInv hφ) (mem_Ici.mpr harg_nn)
          (mem_Ici.mpr (harg_nn.trans harg_le)) harg_le
      simpa using intervalIntegral.integral_mono_on hgt.le
        (intervalIntegrable_radialBarrierIntegrand hφ hr₁ (hr₁.trans hgt) Fcal)
        intervalIntegrable_const hpt
  have hlim : Tendsto (fun t : ℝ ↦ phiInv φ (|t| * Fcal)) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ phiInv φ (|t| * Fcal)) (𝓝 0)
        (𝓝 (phiInv φ (|0| * Fcal))) :=
      ((continuous_phiInv hφ).continuousAt.comp
        (continuous_abs.mul continuous_const).continuousAt).tendsto
    rw [abs_zero, zero_mul, phiInv_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' h_upper hlim

theorem hasFDerivAt_radialBarrierExt {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {r₁ Fcal : ℝ} (hr₁ : 0 < r₁) (hF : 0 ≤ Fcal) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (radialBarrierExt n φ r₁ Fcal)
      (innerSL ℝ (radialBarrierGrad n φ r₁ Fcal x)) x := by
  rcases lt_trichotomy ‖x‖ r₁ with hx_lt | hx_eq | hx_gt
  · have hgrad0 : radialBarrierGrad n φ r₁ Fcal x = 0 := by
      rw [radialBarrierGrad_def, ite_eq_right_iff.mpr fun h ↦ absurd hx_lt (not_lt.mpr h.le)]
    rw [hgrad0, map_zero]
    refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx_lt] with y hy
    exact radialBarrierExt_of_norm_le hy.le
  · have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hx_eq ▸ hr₁.ne')
    have hgrad0 : radialBarrierGrad n φ r₁ Fcal x = 0 := by
      rw [radialBarrierGrad_def, ite_eq_right_iff.mpr fun h ↦ absurd hx_eq h.ne']
    rw [hgrad0, map_zero]
    have hderiv_r1 : HasDerivAt (fun r ↦ if r₁ < r then radialBarrierProfile n φ r₁ Fcal r else 0)
        0 ‖x‖ := by
      rw [hx_eq]; exact hasDerivAt_radialBarrierExt_at_r1 hφ hr₁ hF
    have hcomp := hderiv_r1.comp_hasFDerivAt x (hasFDerivAt_norm_radial hx_ne)
    rwa [zero_smul] at hcomp
  · have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hr₁.trans hx_gt).ne'
    have hgrad : radialBarrierGrad n φ r₁ Fcal x =
        phiInv φ ((‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ (n - 1)) * Fcal) • (‖x‖⁻¹ • x) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hx_gt h
    rw [hgrad, map_smul, map_smul]
    have hderiv_r : HasDerivAt (radialBarrierProfile n φ r₁ Fcal)
        (phiInv φ ((‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ (n - 1)) * Fcal)) ‖x‖ :=
      hasDerivAt_radialBarrierProfile hφ hr₁ (hr₁.trans hx_gt)
    refine (hderiv_r.comp_hasFDerivAt x (hasFDerivAt_norm_radial hx_ne)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx_gt] with y hy
    exact radialBarrierExt_of_lt_norm hy

theorem memW11loc_radialBarrierExt {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {r₁ Fcal : ℝ} (hr₁ : 0 < r₁) (hF : 0 ≤ Fcal) :
    MemW11loc (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      (radialBarrierExt n φ r₁ Fcal) (radialBarrierGrad n φ r₁ Fcal) := by
  intro r _
  have hmem_u : MemLp (radialBarrierExt n φ r₁ Fcal) 1
      (volume.restrict (omegaBall (⊤ : Opens (EuclideanSpace ℝ (Fin n))) r)) := by
    rw [memLp_one_iff_integrable]
    exact ((continuous_radialBarrierExt hφ hr₁ Fcal).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set fun _ hx ↦ Metric.ball_subset_closedBall hx.2
  have hcont_g : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      innerSL ℝ (radialBarrierGrad n φ r₁ Fcal x)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
      (continuous_radialBarrierGrad hφ hr₁ Fcal)
  have hmem_g : MemLp (fun x ↦ innerSL ℝ (radialBarrierGrad n φ r₁ Fcal x)) 1
      (volume.restrict (omegaBall (⊤ : Opens (EuclideanSpace ℝ (Fin n))) r)) := by
    rw [memLp_one_iff_integrable]
    exact (hcont_g.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      fun _ hx ↦ Metric.ball_subset_closedBall hx.2
  have hfderiv : fderiv ℝ (radialBarrierExt n φ r₁ Fcal) =
      fun x ↦ innerSL ℝ (radialBarrierGrad n φ r₁ Fcal x) := by
    ext x y; rw [(hasFDerivAt_radialBarrierExt hφ hr₁ hF x).fderiv]
  have hweak : HasWeakFDerivOn volume (omegaBall (⊤ : Opens (EuclideanSpace ℝ (Fin n))) r)
      (radialBarrierExt n φ r₁ Fcal) (fun x ↦ innerSL ℝ (radialBarrierGrad n φ r₁ Fcal x)) := by
    rw [← hfderiv]
    refine hasWeakFDerivOn_of_differentiableOn ?_ fun x _ ↦
      (hasFDerivAt_radialBarrierExt hφ hr₁ hF x).differentiableAt
    rw [hfderiv]; exact hcont_g.locallyIntegrable.locallyIntegrableOn _
  obtain ⟨v, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hmem_u hmem_g hweak
  refine ⟨v, hv, hg.mono fun x hx ↦ ?_⟩
  rw [hx]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply _

theorem phiLaplaceVec_radialBarrierGrad {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {r₁ Fcal : ℝ} (hr₁ : 0 < r₁) (hF : 0 ≤ Fcal) (x : EuclideanSpace ℝ (Fin n)) :
    phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x) =
      if r₁ < ‖x‖ then ((‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ n) * Fcal) • x else 0 := by
  rw [radialBarrierGrad_def]
  split_ifs with hx
  · have hx_pos : 0 < ‖x‖ := hr₁.trans hx
    set α := (‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ (n - 1)) * Fcal
    have hα_nn : 0 ≤ α := radialBarrierArg_nonneg (n := n) hr₁ hx.le hF
    set s := phiInv φ α
    have hs_nn : 0 ≤ s := phiInv_nonneg hφ α
    have hpow : ‖x‖ ^ (n - 1) * ‖x‖ = ‖x‖ ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
    have hα_div : α * ‖x‖⁻¹ = (‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ n) * Fcal := by
      dsimp [α]
      calc ((‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ (n - 1)) * Fcal) * ‖x‖⁻¹
          = (‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * (‖x‖ ^ (n - 1) * ‖x‖)) * Fcal := by ring
        _ = (‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ n) * Fcal := by rw [hpow]
    have hnorm : ‖s • (‖x‖⁻¹ • x)‖ = s := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs_nn,
        Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne', mul_one]
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · have hα0 : α = 0 := by
        rw [← phi_phiInv_of_nonneg hφ hα_nn]; change φ s = 0; rw [← hs0, hφ.map_zero]
      have hnum0 : (‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ n) * Fcal = 0 := by
        rw [← hα_div, hα0, zero_mul]
      rw [← hs0, zero_smul, phiLaplaceVec_zero, hnum0, zero_smul]
    · rw [phiLaplaceVec_def, hnorm, smul_smul, smul_smul, phi_phiInv_of_nonneg hφ hα_nn]
      congr 1
      calc α / s * s * ‖x‖⁻¹ = α * ‖x‖⁻¹ := by field_simp [hs_pos.ne']
        _ = (‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ n) * Fcal := hα_div
  · exact phiLaplaceVec_zero φ


end RadialBarrierExtension

end

end Papers.arxiv_2212_13493
