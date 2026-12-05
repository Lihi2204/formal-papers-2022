module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caggio, Filippo Dell'Oro, "Gevrey
   regularity for the Euler-Bernoulli beam equation with localized structural damping",
   arXiv:2212.07110 (arXiv:2212.07110v1), https://arxiv.org/abs/2212.07110. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07110.ResolventLeftBdry
public import Papers.arxiv_2212_07110.ResolventMultiplier

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Order.LiminfLimsup

/-!
# Undamped Energy Estimate and High-Frequency Resolvent Decay (`arXiv:2212.07110v1`, §5)

Under standard Lean axioms, this module combines the damped-segment estimates (`ResolventDamped`),
the left-boundary curvature estimate (`ResolventLeftBdry`), and the multiplier reduction and
shear-force bound (`ResolventMultiplier`) to prove:
1. Lemma 5.6: `‖v_{xx}‖² + ‖V‖² ≤ c / |λ|^{1/12} * (‖z‖² + ‖ẑ‖²)` for `|λ|` large.
2. The high-frequency resolvent decay `‖(i λ - 𝒜)⁻¹‖ ≤ C / |λ|^{1/24}` along the imaginary axis
   and the `limsup < ∞` condition `\eqref{limsup}` with `μ = 1 / 24`.

## Main declarations

* `Papers.arxiv_2212_07110.undamped_energy_resolvent_bound`,
  `Papers.arxiv_2212_07110.undamped_v_d2_add_vVel_resolvent_bound`: Lemma 5.6.
* `Papers.arxiv_2212_07110.beamOperator_resolvent_imag_decay`: explicit polynomial resolvent
  decay `‖(i λ - 𝒜)⁻¹‖ ≤ C / |λ|^{1/24}` for `Λ₁ ≤ |λ|`.
* `Papers.arxiv_2212_07110.beamOperator_resolvent_isBoundedUnder`,
  `Papers.arxiv_2212_07110.beamOperator_resolvent_limsup_lt_top`: `\eqref{limsup}` with
  `μ = 1 / 24` along `Filter.cocompact ℝ`.

## Source correspondence

* `main.tex` (`arXiv:2212.07110v1`, §5):
  * Lemma 5.6 (`\label{vV}`, L1090–1193): `undamped_energy_resolvent_bound`,
    `undamped_v_d2_add_vVel_resolvent_bound`.
  * High-frequency resolvent assembly (`\|\z\|_\H \le c |\lambda|^{-1/24} \|\hat{\z}\|_\H` and
    `\eqref{limsup}` with `μ = 1 / 24`, L1195–1209): `beamOperator_resolvent_imag_decay`,
    `beamOperator_resolvent_isBoundedUnder`, `beamOperator_resolvent_limsup_lt_top`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_07110

open Filter MeasureTheory Set Sobolev TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### 1. Elementary Power-Ratio Helpers -/

private lemma div_rpow_ge_of_rpow_le {x c p q : ℝ} (hc : 0 ≤ c) (hx : 1 ≤ x)
    (hpq : q ≤ p) {A : ℝ} (hA : 0 ≤ A) :
    c / x ^ p * A ≤ c / x ^ q * A := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx0 q
  have hle : x ^ q ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le hx hpq
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc hxq hle) hA

private lemma rpow_mul_div_self_eq {x p : ℝ} (hx : 0 < x) :
    x ^ p / x = x ^ (p - 1) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx, sub_eq_add_neg]

/-! ### 2. Lemma 5.6: Undamped Segment Resolvent Estimate -/

/-- **Lemma 5.6**: for every `|λ|` sufficiently large (`Λ₀ ≤ |λ|`), the undamped
beam deflection and velocity satisfy
`‖v‖²_{H²_l(0, ℓ₀)} + ‖V‖²_{L²(0, ℓ₀)} ≤ c / |λ|^{1/12} * (‖z‖²_ℋ + ‖ẑ‖²_ℋ)`
for a structural constant `c > 0` independent of `λ` and `ẑ`. -/
theorem undamped_energy_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧
      ∀ (lam : ℝ), Λ₀ ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
        let z := beamResolventSol hℓ₀ hℓ lam zHat
        ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v‖ ^ 2 + ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel‖ ^ 2 ≤
          c / |lam| ^ (1 / 12 : ℝ) *
            (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c₁, hc₁, Λ₀, hΛ₀, hbd_d2⟩ := left_d2_zero_resolvent_bound hℓ₀ hℓ
  obtain ⟨c₂, hc₂, hbd_d3⟩ := left_d3_zero_sq_resolvent_bound hℓ₀ hℓ
  obtain ⟨c₃, hc₃, hmul⟩ := undamped_energy_le_d2_zero_add_resolvent hℓ₀ hℓ
  let C : ℝ := ℓ₀ * (2 * c₁ ^ 2 * c₂ + 8 * c₁ ^ 2) + c₃
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, Λ₀, hΛ₀, fun lam hlam zHat ↦ ?_⟩
  dsimp only
  set z := beamResolventSol hℓ₀ hℓ lam zHat
  have hlam1 : 1 ≤ |lam| := hΛ₀.trans hlam
  have hlam_pos : 0 < |lam| := lt_of_lt_of_le zero_lt_one hlam1
  have hQ : 0 ≤ ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2 := by positivity
  set Q : ℝ := ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2
  set d2 := ‖hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀) (domainV4 z)‖
  set d3 := ‖hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀) (domainV4 z)‖
  have hd2_bd : d2 ≤ c₁ / |lam| ^ (1 / 2 : ℝ) * d3 +
      c₁ / |lam| ^ (3 / 4 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) :=
    hbd_d2 lam hlam zHat
  have hp1 : 0 < |lam| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
  have hp2 : 0 < |lam| ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
  have hd2_sq : d2 ^ 2 ≤ 2 * (c₁ / |lam| ^ (1 / 2 : ℝ) * d3) ^ 2 +
      2 * (c₁ / |lam| ^ (3 / 4 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hd2_bd 2
    have h2 : (c₁ / |lam| ^ (1 / 2 : ℝ) * d3 +
        c₁ / |lam| ^ (3 / 4 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖)) ^ 2 ≤
        2 * (c₁ / |lam| ^ (1 / 2 : ℝ) * d3) ^ 2 +
          2 * (c₁ / |lam| ^ (3 / 4 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖)) ^ 2 := by
      nlinarith [sq_nonneg (c₁ / |lam| ^ (1 / 2 : ℝ) * d3 -
        c₁ / |lam| ^ (3 / 4 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖))]
    exact h1.trans h2
  have hrp_half_sq : (|lam| ^ (1 / 2 : ℝ)) ^ 2 = |lam| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]; norm_num
  have hrp_34_sq : (|lam| ^ (3 / 4 : ℝ)) ^ 2 = |lam| ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]; norm_num
  have ht1 : 2 * (c₁ / |lam| ^ (1 / 2 : ℝ) * d3) ^ 2 ≤
      2 * c₁ ^ 2 * c₂ / |lam| ^ (1 / 6 : ℝ) * Q := by
    have hd3_bd : d3 ^ 2 ≤ c₂ * |lam| ^ (5 / 6 : ℝ) * Q := hbd_d3 lam hlam1 zHat
    have hrew1 : 2 * (c₁ / |lam| ^ (1 / 2 : ℝ) * d3) ^ 2 = 2 * c₁ ^ 2 / |lam| * d3 ^ 2 := by
      rw [mul_pow, div_pow, hrp_half_sq]; ring
    have hmul_le : 2 * c₁ ^ 2 / |lam| * d3 ^ 2 ≤
        2 * c₁ ^ 2 / |lam| * (c₂ * |lam| ^ (5 / 6 : ℝ) * Q) :=
      mul_le_mul_of_nonneg_left hd3_bd (by positivity)
    have hrew2 : 2 * c₁ ^ 2 / |lam| * (c₂ * |lam| ^ (5 / 6 : ℝ) * Q) =
        2 * c₁ ^ 2 * c₂ * (|lam| ^ (5 / 6 : ℝ) / |lam|) * Q := by ring
    have hratio : |lam| ^ (5 / 6 : ℝ) / |lam| = 1 / |lam| ^ (1 / 6 : ℝ) := by
      rw [rpow_mul_div_self_eq hlam_pos, show (5 / 6 : ℝ) - 1 = -(1 / 6 : ℝ) by norm_num,
        Real.rpow_neg hlam_pos.le, ← one_div]
    rw [hrew1]; refine hmul_le.trans_eq ?_; rw [hrew2, hratio]; ring
  have ht1' : 2 * (c₁ / |lam| ^ (1 / 2 : ℝ) * d3) ^ 2 ≤
      2 * c₁ ^ 2 * c₂ / |lam| ^ (1 / 12 : ℝ) * Q :=
    ht1.trans (div_rpow_ge_of_rpow_le (by positivity) hlam1 (by norm_num : (1 / 12 : ℝ) ≤ 1 / 6) hQ)
  have ht2 : 2 * (c₁ / |lam| ^ (3 / 4 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖)) ^ 2 ≤
      8 * c₁ ^ 2 / |lam| ^ (1 / 12 : ℝ) * Q := by
    have hsum_sq : (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) ^ 2 ≤ 2 * Q := by
      nlinarith [sq_nonneg (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ - ‖zHat‖)]
    have hrew : 2 * (c₁ / |lam| ^ (3 / 4 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖)) ^ 2 =
        2 * c₁ ^ 2 / |lam| ^ (3 / 2 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) ^ 2 := by
      rw [mul_pow, div_pow, hrp_34_sq]; ring
    have hbound1 : 2 * c₁ ^ 2 / |lam| ^ (3 / 2 : ℝ) *
        (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) ^ 2 ≤
        2 * c₁ ^ 2 / |lam| ^ (3 / 2 : ℝ) * (2 * Q) :=
      mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    have hrew2 : 2 * c₁ ^ 2 / |lam| ^ (3 / 2 : ℝ) * (2 * Q) =
        4 * c₁ ^ 2 / |lam| ^ (3 / 2 : ℝ) * Q := by ring
    have h4le : 4 * c₁ ^ 2 / |lam| ^ (3 / 2 : ℝ) * Q ≤
        8 * c₁ ^ 2 / |lam| ^ (1 / 12 : ℝ) * Q := by
      refine (div_rpow_ge_of_rpow_le (by positivity) hlam1
        (by norm_num : (1 / 12 : ℝ) ≤ 3 / 2) hQ).trans ?_
      have hp12 : 0 < |lam| ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith [sq_nonneg c₁]) hp12.le) hQ
    exact (hrew ▸ hbound1).trans (hrew2 ▸ h4le)
  have hd2_fin : d2 ^ 2 ≤ (2 * c₁ ^ 2 * c₂ + 8 * c₁ ^ 2) / |lam| ^ (1 / 12 : ℝ) * Q := by
    linarith [show (2 * c₁ ^ 2 * c₂) / |lam| ^ (1 / 12 : ℝ) * Q +
      (8 * c₁ ^ 2) / |lam| ^ (1 / 12 : ℝ) * Q =
      (2 * c₁ ^ 2 * c₂ + 8 * c₁ ^ 2) / |lam| ^ (1 / 12 : ℝ) * Q by ring]
  have hmul_step := hmul lam hlam1 zHat
  dsimp only at hmul_step
  have hℓ₀d2 : ℓ₀ * d2 ^ 2 ≤
      ℓ₀ * (2 * c₁ ^ 2 * c₂ + 8 * c₁ ^ 2) / |lam| ^ (1 / 12 : ℝ) * Q := by
    have h := mul_le_mul_of_nonneg_left hd2_fin hℓ₀.le
    linarith [show ℓ₀ * ((2 * c₁ ^ 2 * c₂ + 8 * c₁ ^ 2) / |lam| ^ (1 / 12 : ℝ) * Q) =
      ℓ₀ * (2 * c₁ ^ 2 * c₂ + 8 * c₁ ^ 2) / |lam| ^ (1 / 12 : ℝ) * Q by ring]
  exact hmul_step.trans ((add_le_add_left hℓ₀d2 _).trans_eq (by dsimp only [C]; ring))

/-- Explicit `L²(0, ℓ₀)` second-derivative form of Lemma 5.6. -/
theorem undamped_v_d2_add_vVel_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧
      ∀ (lam : ℝ), Λ₀ ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
        let z := beamResolventSol hℓ₀ hℓ lam zHat
        ‖hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl
              (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val‖ ^ 2 +
            ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel‖ ^ 2 ≤
          c / |lam| ^ (1 / 12 : ℝ) *
            (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c, hc, Λ₀, hΛ₀, hbd⟩ := undamped_energy_resolvent_bound hℓ₀ hℓ
  refine ⟨c, hc, Λ₀, hΛ₀, fun lam hlam zHat ↦ ?_⟩
  dsimp only
  simpa only [← H2Left.norm_def] using hbd lam hlam zHat

/-! ### 3. High-Frequency Resolvent Decay and `\eqref{limsup}` with `μ = 1 / 24` -/

/-- **Combined high-frequency resolvent decay (`arXiv:2212.07110v1`, L1195–1208)**:
combining Lemmas 5.2 and 5.6 yields structural constants `Λ₁ ≥ 1` and `C > 0` such that
`(lam : ℂ) * i ∈ ρ(𝒜)` and `‖(i λ - 𝒜)⁻¹‖ ≤ C / |λ|^{1/24}` for all `|λ| ≥ Λ₁`. -/
theorem beamOperator_resolvent_imag_decay {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ Λ₁ : ℝ, 1 ≤ Λ₁ ∧ ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, Λ₁ ≤ |lam| →
      (lam : ℂ) * Complex.I ∈ (beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolventSet ∧
        ‖(beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolvent ((lam : ℂ) * Complex.I)‖ ≤
          C / |lam| ^ (1 / 24 : ℝ) := by
  obtain ⟨c_w, hc_w, hw⟩ := damped_energy_resolvent_bound hℓ₀ hℓ
  obtain ⟨c_v, hc_v, Λ₀, hΛ₀, hv⟩ := undamped_energy_resolvent_bound hℓ₀ hℓ
  let C₁ : ℝ := c_w + c_v
  have hC₁_pos : 0 < C₁ := add_pos hc_w hc_v
  let Λ₁ : ℝ := max Λ₀ ((2 * C₁) ^ 12)
  have hΛ₁_ge1 : 1 ≤ Λ₁ := hΛ₀.trans (le_max_left _ _)
  let C : ℝ := Real.sqrt (2 * C₁)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by linarith)
  refine ⟨Λ₁, hΛ₁_ge1, C, hC_pos, fun lam hlam ↦ ?_⟩
  refine ⟨imag_mem_resolventSet_beamOperator hℓ₀ hℓ lam, ?_⟩
  have hlamΛ₀ : Λ₀ ≤ |lam| := (le_max_left _ _).trans hlam
  have hlam1 : 1 ≤ |lam| := hΛ₀.trans hlamΛ₀
  have hlam_pos : 0 < |lam| := lt_of_lt_of_le zero_lt_one hlam1
  have hlam_pow : (2 * C₁) ^ 12 ≤ |lam| := (le_max_right _ _).trans hlam
  have hlam12_ge : 2 * C₁ ≤ |lam| ^ (1 / 12 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 * C₁) ^ 12) hlam_pow
      (by norm_num : (0 : ℝ) ≤ 1 / 12)
    have hpowL : ((2 * C₁) ^ 12 : ℝ) ^ (1 / 12 : ℝ) = 2 * C₁ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    exact hpowL ▸ hpow
  have hrp12_pos : 0 < |lam| ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
  have hrp24_pos : 0 < |lam| ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
  have hC₁_div_half : C₁ / |lam| ^ (1 / 12 : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hrp12_pos]; linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hC_pos.le hrp24_pos.le) fun zHat ↦ ?_
  rw [mul_comm (lam : ℂ) Complex.I, ← beamResolventSol_coe hℓ₀ hℓ lam zHat]
  set z := beamResolventSol hℓ₀ hℓ lam zHat
  have hz_sq_eq : ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 =
      (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v‖ ^ 2 + ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel‖ ^ 2) +
        (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).w‖ ^ 2 + ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).wVel‖ ^ 2) := by
    rw [norm_sq_beamState]; ring
  have hQ : 0 ≤ ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2 := by positivity
  have hv_le := hv lam hlamΛ₀ zHat
  have hw_le := (hw lam hlam1 zHat).trans
    (div_rpow_ge_of_rpow_le hc_w.le hlam1 (by norm_num : (1 / 12 : ℝ) ≤ 2 / 3) hQ)
  dsimp only at hv_le hw_le
  have htot_sq : ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 ≤
      C₁ / |lam| ^ (1 / 12 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
    have hadd := add_le_add hv_le hw_le
    rw [← hz_sq_eq] at hadd
    refine hadd.trans_eq ?_
    dsimp only [C₁]; ring
  have hhalf_sq : ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 ≤
      (1 / 2) * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + C₁ / |lam| ^ (1 / 12 : ℝ) * ‖zHat‖ ^ 2 := by
    rw [mul_add] at htot_sq
    exact htot_sq.trans (add_le_add
      (mul_le_mul_of_nonneg_right hC₁_div_half (sq_nonneg _)) le_rfl)
  have hz_sq_bd : ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 ≤
      (2 * C₁) / |lam| ^ (1 / 12 : ℝ) * ‖zHat‖ ^ 2 := by
    linarith [show 2 * (C₁ / |lam| ^ (1 / 12 : ℝ) * ‖zHat‖ ^ 2) =
      (2 * C₁) / |lam| ^ (1 / 12 : ℝ) * ‖zHat‖ ^ 2 by ring]
  have hrp24_sq : (|lam| ^ (1 / 24 : ℝ)) ^ 2 = |lam| ^ (1 / 12 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]; norm_num
  have hrhs_sq : (C / |lam| ^ (1 / 24 : ℝ) * ‖zHat‖) ^ 2 =
      (2 * C₁) / |lam| ^ (1 / 12 : ℝ) * ‖zHat‖ ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), hrp24_sq]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hz_sq_bd.trans_eq hrhs_sq.symm)

/-- Eventual boundedness of `|λ|^{1/24} ‖(i λ - 𝒜)⁻¹‖` along `Filter.cocompact ℝ`. -/
theorem beamOperator_resolvent_isBoundedUnder {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    Filter.IsBoundedUnder (· ≤ ·) (Filter.cocompact ℝ)
      (fun lam : ℝ ↦
        |lam| ^ (1 / 24 : ℝ) *
          ‖(beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolvent ((lam : ℂ) * Complex.I)‖) := by
  obtain ⟨Λ₁, hΛ₁, C, hC, hdec⟩ := beamOperator_resolvent_imag_decay hℓ₀ hℓ
  refine ⟨C, Filter.eventually_map.mpr ?_⟩
  have hmem : (Metric.closedBall (0 : ℝ) Λ₁)ᶜ ∈ Filter.cocompact ℝ := by
    rw [Filter.mem_cocompact]
    exact ⟨Metric.closedBall 0 Λ₁, isCompact_closedBall 0 Λ₁, Set.Subset.rfl⟩
  refine Filter.mem_of_superset hmem fun lam hnot ↦ ?_
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnot
  have hlam_pos : 0 < |lam| := lt_trans (lt_of_lt_of_le zero_lt_one hΛ₁) hnot
  have hrp_pos : 0 < |lam| ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
  exact (mul_le_mul_of_nonneg_left (hdec lam hnot.le).2 hrp_pos.le).trans_eq
    (mul_div_cancel₀ C hrp_pos.ne')

/-- **Resolvent growth condition `\eqref{limsup}` with `μ = 1 / 24`**:
`limsup_{|λ| → ∞} |λ|^{1/24} ‖(i λ - 𝒜)⁻¹‖ < ∞`. -/
theorem beamOperator_resolvent_limsup_lt_top {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    Filter.limsup (fun lam : ℝ ↦ ENNReal.ofReal
      (|lam| ^ (1 / 24 : ℝ) *
        ‖(beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolvent ((lam : ℂ) * Complex.I)‖))
      (Filter.cocompact ℝ) < ⊤ := by
  obtain ⟨Λ₁, hΛ₁, C, hC, hdec⟩ := beamOperator_resolvent_imag_decay hℓ₀ hℓ
  have hev : ∀ᶠ lam : ℝ in Filter.cocompact ℝ,
      ENNReal.ofReal (|lam| ^ (1 / 24 : ℝ) *
        ‖(beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolvent ((lam : ℂ) * Complex.I)‖) ≤ ENNReal.ofReal C := by
    have hmem : (Metric.closedBall (0 : ℝ) Λ₁)ᶜ ∈ Filter.cocompact ℝ := by
      rw [Filter.mem_cocompact]
      exact ⟨Metric.closedBall 0 Λ₁, isCompact_closedBall 0 Λ₁, Set.Subset.rfl⟩
    refine Filter.mem_of_superset hmem fun lam hnot ↦ ?_
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnot
    have hlam_pos : 0 < |lam| := lt_trans (lt_of_lt_of_le zero_lt_one hΛ₁) hnot
    have hrp_pos : 0 < |lam| ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
    refine ENNReal.ofReal_le_ofReal ?_
    exact (mul_le_mul_of_nonneg_left (hdec lam hnot.le).2 hrp_pos.le).trans_eq
      (mul_div_cancel₀ C hrp_pos.ne')
  exact (Filter.limsup_le_of_le (h := hev)).trans_lt ENNReal.ofReal_lt_top

end Papers.arxiv_2212_07110

end
