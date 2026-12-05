module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2203_02950.TorqueIdentity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Single-Arch Torque Integrals and Multi-Arch Precession Separation

Formalizes the trigonometric identities, single-arch angular-momentum torque integrals
`rtbpArchIntegral` and `hillArchIntegral`, their uniform `O(|ξ| ^ 8)` leading asymptotics and
Lipschitz remainder bounds, and the quantitative `ξ ^ 9` multi-arch precession separation between
`k`-arch and `n`-arch averages that rules out intermediate collisions at `1 ≤ k < n` uniformly for
all `μ ∈ (0, 1)` and `n ≥ 2` (Sections 5, 7–8 and Appendix A of `arXiv:2203.02950v1`).

## Main declarations

- `Papers.arxiv_2203_02950.integral_sin_pow_six`,
  `Papers.arxiv_2203_02950.four_mul_cos_sin_mul_cos_sq_sub_sin_sq`,
  `Papers.arxiv_2203_02950.cos_mul_quintic_sub_sin_mul_quintic`,
  `Papers.arxiv_2203_02950.cos_sq_mul_quintic_add_sin_sq_mul_quintic`.
- `Papers.arxiv_2203_02950.rtbpArchIntegral`, `Papers.arxiv_2203_02950.hillArchIntegral`,
  `Papers.arxiv_2203_02950.abs_hillArchIntegral_sub_le`,
  `Papers.arxiv_2203_02950.abs_rtbpArchIntegral_sub_le`,
  `Papers.arxiv_2203_02950.abs_hillArchIntegral_sub_lip`,
  `Papers.arxiv_2203_02950.abs_rtbpArchIntegral_sub_lip`.
- `Papers.arxiv_2203_02950.abs_hillArchIntegral_avg_sub_le`,
  `Papers.arxiv_2203_02950.abs_rtbpArchIntegral_avg_sub_le`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Lemma 7 (`main.tex:1636–1687`): `rtbpArchIntegral`, `hillArchIntegral`,
  `abs_rtbpArchIntegral_sub_le`, `abs_rtbpArchIntegral_sub_lip`,
  `abs_hillArchIntegral_sub_le`, `abs_hillArchIntegral_sub_lip`.
- Equations `\eqref{Maordre10}` (`main.tex:900–903, 1980–1984`):
  `abs_rtbpArchIntegral_avg_sub_le`, `abs_hillArchIntegral_avg_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

noncomputable section

/-! ### Trigonometric identities and single-arch angular-momentum integrals -/

/-- Exact integral `∫ σ in 0..π, sin σ ^ 6 = 5 * π / 16`. -/
theorem integral_sin_pow_six : (∫ σ in (0 : ℝ)..Real.pi, Real.sin σ ^ 6) = 5 * Real.pi / 16 := by
  have h := integral_sin_pow_even (n := 3); norm_num [Finset.prod_range_succ] at h; linarith

/-- Quadruple-angle sine identity in product form. -/
theorem four_mul_cos_sin_mul_cos_sq_sub_sin_sq (α : ℝ) :
    4 * (Real.cos α * Real.sin α) * (Real.cos α ^ 2 - Real.sin α ^ 2) = Real.sin (4 * α) := by
  have h2c : Real.cos (2 * α) = Real.cos α ^ 2 - Real.sin α ^ 2 := by
    rw [Real.cos_two_mul]; linear_combination Real.cos_sq_add_sin_sq α
  rw [show (4 * α : ℝ) = 2 * (2 * α) by ring, Real.sin_two_mul, Real.sin_two_mul, h2c]; ring

/-- Trigonometric projection identity along `(-sin α, cos α)` at order `6`. -/
theorem cos_mul_quintic_sub_sin_mul_quintic (α : ℝ) :
    Real.cos α * (2 * Real.cos α ^ 4 - 1) * Real.sin α -
        Real.sin α * (2 * Real.sin α ^ 4 - 1) * Real.cos α = (1 / 2) * Real.sin (4 * α) := by
  have hsc := Real.cos_sq_add_sin_sq α; have h4 := four_mul_cos_sin_mul_cos_sq_sub_sin_sq α
  calc Real.cos α * (2 * Real.cos α ^ 4 - 1) * Real.sin α -
          Real.sin α * (2 * Real.sin α ^ 4 - 1) * Real.cos α
      = (1 / 2) * (4 * (Real.cos α * Real.sin α) * (Real.cos α ^ 2 - Real.sin α ^ 2)) *
          (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
    _ = (1 / 2) * Real.sin (4 * α) := by rw [hsc, h4, mul_one]

/-- Trigonometric projection identity along `(cos α, sin α)` at order `6`. -/
theorem cos_sq_mul_quintic_add_sin_sq_mul_quintic (α : ℝ) :
    Real.cos α ^ 2 * (2 * Real.cos α ^ 4 - 1) + Real.sin α ^ 2 * (2 * Real.sin α ^ 4 - 1) =
      (3 * Real.cos (4 * α) + 1) / 4 := by
  have hsc := Real.cos_sq_add_sin_sq α
  have h2c : Real.cos (2 * α) = Real.cos α ^ 2 - Real.sin α ^ 2 := by
    rw [Real.cos_two_mul]; linear_combination hsc
  rw [show Real.cos (4 * α) = 2 * (Real.cos α ^ 2 - Real.sin α ^ 2) ^ 2 - 1 by
    rw [show (4 * α : ℝ) = 2 * (2 * α) by ring, Real.cos_two_mul, h2c]]
  linear_combination (2 * (Real.cos α ^ 2 + Real.sin α ^ 2) ^ 2 +
    (1 / 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) - 1 / 2 -
    6 * Real.cos α ^ 2 * Real.sin α ^ 2) * hsc

/-- Single-arch RTBP torque integral over `σ ∈ [0, π]`. -/
@[expose] def rtbpArchIntegral (μ : ℝ) (n : ℕ) (ξ α : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..Real.pi,
    rtbpTorqueW μ n ξ (Real.sin σ * Real.cos (α - (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3))
      (Real.sin σ * Real.sin (α - (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3))

theorem rtbpArchIntegral_def (μ : ℝ) (n : ℕ) (ξ α : ℝ) :
    rtbpArchIntegral μ n ξ α = ∫ σ in (0 : ℝ)..Real.pi,
      rtbpTorqueW μ n ξ
        (Real.sin σ * Real.cos (α - (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3))
        (Real.sin σ * Real.sin (α - (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3)) := rfl

/-- Single-arch Hill torque integral over `σ ∈ [0, π]`. -/
@[expose] def hillArchIntegral (n : ℕ) (ξ α : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..Real.pi,
    hillTorqueW ξ (Real.sin σ * Real.cos (α - (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3))
      (Real.sin σ * Real.sin (α - (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3))

theorem hillArchIntegral_def (n : ℕ) (ξ α : ℝ) :
    hillArchIntegral n ξ α = ∫ σ in (0 : ℝ)..Real.pi,
      hillTorqueW ξ
        (Real.sin σ * Real.cos (α - (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3))
        (Real.sin σ * Real.sin (α - (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3)) := rfl

private def archPhase (n : ℕ) (ξ α σ : ℝ) : ℝ :=
  α - (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3
private def archU (n : ℕ) (ξ α σ : ℝ) : ℝ := Real.sin σ * Real.cos (archPhase n ξ α σ)
private def archV (n : ℕ) (ξ α σ : ℝ) : ℝ := Real.sin σ * Real.sin (archPhase n ξ α σ)

private lemma arch_coords_norm_sq_le_four (n : ℕ) (ξ α σ : ℝ) :
    archU n ξ α σ ^ 2 + archV n ξ α σ ^ 2 ≤ 4 := by
  have htrig : archU n ξ α σ ^ 2 + archV n ξ α σ ^ 2 = Real.sin σ ^ 2 := by
    dsimp [archU, archV]
    linear_combination Real.sin σ ^ 2 * Real.cos_sq_add_sin_sq (archPhase n ξ α σ)
  rw [htrig]; nlinarith [Real.sin_sq_le_one σ]

private lemma hillTorqueW_polar (ξ r φ : ℝ) :
    hillTorqueW ξ (r * Real.cos φ) (r * Real.sin φ) = -12 * ξ ^ 6 * r ^ 6 * Real.sin (4 * φ) := by
  rw [hillTorqueW_def]
  linear_combination (-12 * ξ ^ 6 * r ^ 6) * four_mul_cos_sin_mul_cos_sq_sub_sin_sq φ +
    (-48 * ξ ^ 6 * r ^ 6 * Real.cos φ * Real.sin φ * (Real.cos φ ^ 2 - Real.sin φ ^ 2)) *
      Real.cos_sq_add_sin_sq φ

private lemma abs_archDelta_le {n : ℕ} {ξ σ : ℝ} (hn : 1 ≤ n) (hσ : σ ∈ Set.Icc (0 : ℝ) Real.pi) :
    |(σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3| ≤ 5 * |ξ| ^ 3 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := Real.pi_lt_four
  have hcs : |Real.cos σ * Real.sin σ| ≤ 1 := by
    rw [abs_mul]; nlinarith [Real.abs_cos_le_one σ, Real.abs_sin_le_one σ, abs_nonneg (Real.sin σ)]
  have hσ_abs : |σ| ≤ 4 := by rw [abs_of_nonneg hσ.1]; linarith [hσ.2]
  have hnum : |σ - Real.cos σ * Real.sin σ| ≤ 5 := (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n), abs_pow]
  exact mul_le_mul_of_nonneg_right ((div_le_self (abs_nonneg _) hn1).trans hnum) (by positivity)

private lemma intervalIntegrable_rtbpArch {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) (α : ℝ) :
    IntervalIntegrable (fun σ ↦ rtbpTorqueW μ n ξ (archU n ξ α σ) (archV n ξ α σ))
      MeasureTheory.volume 0 Real.pi := by
  have hφ : Continuous (archPhase n ξ α) := by unfold archPhase; fun_prop
  have hu : Continuous (archU n ξ α) := by unfold archU; fun_prop
  have hv : Continuous (archV n ξ α) := by unfold archV; fun_prop
  have hr2sq : Continuous (fun σ ↦ scaledR2Sq μ n ξ (archU n ξ α σ) (archV n ξ α σ)) :=
    continuous_scaledR2Sq_comp μ n ξ hu hv
  have hr2_ne : ∀ σ, scaledR2 μ n ξ (archU n ξ α σ) (archV n ξ α σ) ≠ 0 :=
    fun σ ↦ (scaledR2_pos hμ hn (arch_coords_norm_sq_le_four n ξ α σ) hξ).ne'
  have hr2_inv : Continuous (fun σ ↦ (scaledR2 μ n ξ (archU n ξ α σ) (archV n ξ α σ))⁻¹) := by
    have h := hr2sq.sqrt.inv₀ hr2_ne; rw [Pi.inv_def] at h; simpa only [scaledR2_def] using h
  simp_rw [rtbpTorqueW_def]
  exact (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi

private lemma intervalIntegrable_hillArch (n : ℕ) (ξ α : ℝ) :
    IntervalIntegrable (fun σ ↦ hillTorqueW ξ (archU n ξ α σ) (archV n ξ α σ))
      MeasureTheory.volume 0 Real.pi := by
  simp_rw [hillTorqueW_def]
  exact (by unfold archU archV archPhase; fun_prop : Continuous _).intervalIntegrable 0 Real.pi

private lemma abs_integral_pi_le {f : ℝ → ℝ} (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ σ ∈ Set.Icc (0 : ℝ) Real.pi, |f σ| ≤ C) : |∫ σ in (0 : ℝ)..Real.pi, f σ| ≤ 4 * C :=
  have hpt : ∀ σ ∈ Set.uIoc (0 : ℝ) Real.pi, ‖f σ‖ ≤ C := fun σ hσ ↦ by
    rw [Set.uIoc_of_le Real.pi_pos.le] at hσ
    exact (Real.norm_eq_abs _).le.trans (hf σ ⟨hσ.1.le, hσ.2⟩)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  by rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg Real.pi_pos.le] at hint
     exact hint.trans ((mul_le_mul_of_nonneg_left Real.pi_lt_four.le hC).trans_eq (mul_comm C 4))

private lemma hillArch_sub_lead_eq (n : ℕ) (ξ α : ℝ) :
    hillArchIntegral n ξ α - (-15 * Real.pi / 4 * Real.sin (4 * α) * ξ ^ 6) =
      ∫ σ in (0 : ℝ)..Real.pi, hillTorqueW ξ (archU n ξ α σ) (archV n ξ α σ) -
        (-12 * ξ ^ 6 * Real.sin σ ^ 6 * Real.sin (4 * α)) := by
  have hlead : (∫ σ in (0 : ℝ)..Real.pi, -12 * ξ ^ 6 * Real.sin σ ^ 6 * Real.sin (4 * α)) =
      -15 * Real.pi / 4 * Real.sin (4 * α) * ξ ^ 6 := by
    rw [show (fun σ ↦ -12 * ξ ^ 6 * Real.sin σ ^ 6 * Real.sin (4 * α)) =
      (fun σ ↦ (-12 * ξ ^ 6 * Real.sin (4 * α)) * Real.sin σ ^ 6) from by ext; ring,
      intervalIntegral.integral_const_mul, integral_sin_pow_six]; ring
  rw [show hillArchIntegral n ξ α = ∫ σ in (0 : ℝ)..Real.pi,
      hillTorqueW ξ (archU n ξ α σ) (archV n ξ α σ) from rfl,
    ← hlead, intervalIntegral.integral_sub (intervalIntegrable_hillArch n ξ α)
      ((by fun_prop : Continuous fun σ ↦
        -12 * ξ ^ 6 * Real.sin σ ^ 6 * Real.sin (4 * α)).intervalIntegrable 0 Real.pi)]

private lemma hillTorqueW_arch_sub_lead (n : ℕ) (ξ α σ : ℝ) :
    hillTorqueW ξ (archU n ξ α σ) (archV n ξ α σ) -
        (-12 * ξ ^ 6 * Real.sin σ ^ 6 * Real.sin (4 * α)) =
      -12 * ξ ^ 6 * Real.sin σ ^ 6 * (Real.sin (4 * archPhase n ξ α σ) - Real.sin (4 * α)) := by
  dsimp only [archU, archV]; rw [hillTorqueW_polar]; ring

private lemma abs_hillArchIntegral_sub_le_tight {n : ℕ} {ξ α : ℝ} (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 5) :
    |hillArchIntegral n ξ α - (-15 * Real.pi / 4 * Real.sin (4 * α) * ξ ^ 6)| ≤ 200 * |ξ| ^ 8 := by
  rw [hillArch_sub_lead_eq]
  have hnonneg : 0 ≤ |ξ| ^ 8 := by positivity
  refine (abs_integral_pi_le (48 * |ξ| ^ 8) (by positivity) fun σ hσ ↦ ?_).trans (by linarith)
  rw [hillTorqueW_arch_sub_lead, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_pow, abs_pow]
  have hs6 : |Real.sin σ| ^ 6 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one σ)
  have hδ := abs_archDelta_le (ξ := ξ) hn hσ
  have hsin_diff : |Real.sin (4 * archPhase n ξ α σ) - Real.sin (4 * α)| ≤ 20 * |ξ| ^ 3 :=
    (Real.abs_sin_sub_sin_le _ _).trans <| by
      rw [show 4 * archPhase n ξ α σ - 4 * α =
        -(4 * ((σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3)) by rw [archPhase]; ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have hξ_b : 240 * |ξ| ^ 9 ≤ 48 * |ξ| ^ 8 := by
    rw [show |ξ| ^ 9 = |ξ| * |ξ| ^ 8 by ring]; nlinarith [pow_nonneg (abs_nonneg ξ) 8]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs6 (by positivity)) hsin_diff (abs_nonneg _)
    (by positivity)).trans (by linarith)

/-- Uniform `O(|ξ| ^ 8)` leading approximation of `hillArchIntegral n ξ α`. -/
theorem abs_hillArchIntegral_sub_le {n : ℕ} {ξ α : ℝ} (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 5) :
    |hillArchIntegral n ξ α - (-15 * Real.pi / 4 * Real.sin (4 * α) * ξ ^ 6)| ≤
      5000000 * |ξ| ^ 8 := by
  have h200 := abs_hillArchIntegral_sub_le_tight (α := α) hn hξ
  have hnonneg : 0 ≤ |ξ| ^ 8 := by positivity
  linarith

private lemma rtbpArch_sub_hillArch_eq {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) (α : ℝ) :
    rtbpArchIntegral μ n ξ α - hillArchIntegral n ξ α =
      ∫ σ in (0 : ℝ)..Real.pi, rtbpTorqueW μ n ξ (archU n ξ α σ) (archV n ξ α σ) -
        hillTorqueW ξ (archU n ξ α σ) (archV n ξ α σ) :=
  (intervalIntegral.integral_sub (intervalIntegrable_rtbpArch hμ hn hξ α)
    (intervalIntegrable_hillArch n ξ α)).symm

/-- Uniform `O(|ξ| ^ 8)` leading approximation of `rtbpArchIntegral μ n ξ α`. -/
theorem abs_rtbpArchIntegral_sub_le {μ ξ α : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) :
    |rtbpArchIntegral μ n ξ α - (-15 * Real.pi / 4 * Real.sin (4 * α) * ξ ^ 6)| ≤
      5000000 * |ξ| ^ 8 := by
  have hhill := abs_hillArchIntegral_sub_le_tight (n := n) (α := α) hn hξ
  have hnonneg : 0 ≤ |ξ| ^ 8 := by positivity
  have hr_sub : |rtbpArchIntegral μ n ξ α - hillArchIntegral n ξ α| ≤ 4800000 * |ξ| ^ 8 := by
    rw [rtbpArch_sub_hillArch_eq hμ hn hξ α]
    refine (abs_integral_pi_le (1200000 * |ξ| ^ 8) (by positivity) fun σ _ ↦ ?_).trans
      (by linarith)
    exact (abs_rtbpTorqueW_sub_hillTorqueW_le hμ hn (arch_coords_norm_sq_le_four n ξ α σ) hξ).trans
      (div_le_self (by positivity) (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)))
  have htri := abs_add_le (rtbpArchIntegral μ n ξ α - hillArchIntegral n ξ α)
    (hillArchIntegral n ξ α - (-15 * Real.pi / 4 * Real.sin (4 * α) * ξ ^ 6))
  rw [sub_add_sub_cancel] at htri; linarith

private lemma abs_sin_four_shift_lip (α₁ α₂ δ : ℝ) :
    |(Real.sin (4 * (α₁ - δ)) - Real.sin (4 * α₁)) -
        (Real.sin (4 * (α₂ - δ)) - Real.sin (4 * α₂))| ≤ 32 * |δ| * |α₁ - α₂| := by
  have hid : ∀ α : ℝ, Real.sin (4 * (α - δ)) - Real.sin (4 * α) =
      (Real.cos (4 * δ) - 1) * Real.sin (4 * α) - Real.sin (4 * δ) * Real.cos (4 * α) :=
    fun α ↦ by rw [show 4 * (α - δ) = 4 * α - 4 * δ by ring, Real.sin_sub]; ring
  rw [hid α₁, hid α₂,
    show (Real.cos (4 * δ) - 1) * Real.sin (4 * α₁) - Real.sin (4 * δ) * Real.cos (4 * α₁) -
      ((Real.cos (4 * δ) - 1) * Real.sin (4 * α₂) - Real.sin (4 * δ) * Real.cos (4 * α₂)) =
      (Real.cos (4 * δ) - 1) * (Real.sin (4 * α₁) - Real.sin (4 * α₂)) -
        Real.sin (4 * δ) * (Real.cos (4 * α₁) - Real.cos (4 * α₂)) by ring]
  have hc0 : |Real.cos (4 * δ) - 1| ≤ 4 * |δ| := by
    simpa [Real.cos_zero, abs_mul] using Real.abs_cos_sub_cos_le (4 * δ) 0
  have hs0 : |Real.sin (4 * δ)| ≤ 4 * |δ| := by
    simpa [abs_mul] using Real.abs_sin_le_abs (x := 4 * δ)
  have hsα : |Real.sin (4 * α₁) - Real.sin (4 * α₂)| ≤ 4 * |α₁ - α₂| := by
    simpa [← mul_sub, abs_mul] using Real.abs_sin_sub_sin_le (4 * α₁) (4 * α₂)
  have hcα : |Real.cos (4 * α₁) - Real.cos (4 * α₂)| ≤ 4 * |α₁ - α₂| := by
    simpa [← mul_sub, abs_mul] using Real.abs_cos_sub_cos_le (4 * α₁) (4 * α₂)
  have ht := abs_sub ((Real.cos (4 * δ) - 1) * (Real.sin (4 * α₁) - Real.sin (4 * α₂)))
    (Real.sin (4 * δ) * (Real.cos (4 * α₁) - Real.cos (4 * α₂)))
  rw [abs_mul, abs_mul] at ht
  exact ht.trans ((add_le_add (mul_le_mul hc0 hsα (abs_nonneg _) (by positivity))
    (mul_le_mul hs0 hcα (abs_nonneg _) (by positivity))).trans_eq (by ring))

private lemma abs_hillArchIntegral_sub_lip_tight {n : ℕ} {ξ α₁ α₂ : ℝ} (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) :
    |(hillArchIntegral n ξ α₁ - hillArchIntegral n ξ α₂) -
        (-15 * Real.pi / 4 * (Real.sin (4 * α₁) - Real.sin (4 * α₂)) * ξ ^ 6)| ≤
      2000 * |ξ| ^ 8 * |α₁ - α₂| := by
  rw [show (hillArchIntegral n ξ α₁ - hillArchIntegral n ξ α₂) -
      (-15 * Real.pi / 4 * (Real.sin (4 * α₁) - Real.sin (4 * α₂)) * ξ ^ 6) =
      (hillArchIntegral n ξ α₁ - (-15 * Real.pi / 4 * Real.sin (4 * α₁) * ξ ^ 6)) -
        (hillArchIntegral n ξ α₂ - (-15 * Real.pi / 4 * Real.sin (4 * α₂) * ξ ^ 6)) by ring,
    hillArch_sub_lead_eq n ξ α₁, hillArch_sub_lead_eq n ξ α₂, ← intervalIntegral.integral_sub
    ((intervalIntegrable_hillArch n ξ α₁).sub ((by fun_prop : Continuous fun σ ↦
      -12 * ξ ^ 6 * Real.sin σ ^ 6 * Real.sin (4 * α₁)).intervalIntegrable 0 Real.pi))
    ((intervalIntegrable_hillArch n ξ α₂).sub ((by fun_prop : Continuous fun σ ↦
      -12 * ξ ^ 6 * Real.sin σ ^ 6 * Real.sin (4 * α₂)).intervalIntegrable 0 Real.pi))]
  have hnonneg : 0 ≤ |ξ| ^ 8 * |α₁ - α₂| := by positivity
  refine (abs_integral_pi_le (384 * |ξ| ^ 8 * |α₁ - α₂|) (by positivity) fun σ hσ ↦ ?_).trans
    (by linarith)
  rw [hillTorqueW_arch_sub_lead, hillTorqueW_arch_sub_lead, ← mul_sub, abs_mul, abs_mul, abs_mul,
    abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_pow, abs_pow]
  have hs6 : |Real.sin σ| ^ 6 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one σ)
  have hδ := abs_archDelta_le (ξ := ξ) hn hσ
  have h32δ : 32 * |(σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3| ≤ 160 * |ξ| ^ 3 := by linarith
  have hshift := (abs_sin_four_shift_lip α₁ α₂
    ((σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3)).trans
    (mul_le_mul_of_nonneg_right h32δ (abs_nonneg _))
  have hξ_b : 1920 * |ξ| ^ 9 ≤ 384 * |ξ| ^ 8 := by
    rw [show |ξ| ^ 9 = |ξ| * |ξ| ^ 8 by ring]; nlinarith [pow_nonneg (abs_nonneg ξ) 8]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs6 (by positivity)) hshift (abs_nonneg _)
    (by positivity)).trans (by nlinarith [mul_le_mul_of_nonneg_right hξ_b (abs_nonneg (α₁ - α₂))])

/-- Uniform `O(|ξ| ^ 8)` Lipschitz remainder bound for `hillArchIntegral n ξ α`. -/
theorem abs_hillArchIntegral_sub_lip {n : ℕ} {ξ α₁ α₂ : ℝ} (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 5) :
    |(hillArchIntegral n ξ α₁ - hillArchIntegral n ξ α₂) -
        (-15 * Real.pi / 4 * (Real.sin (4 * α₁) - Real.sin (4 * α₂)) * ξ ^ 6)| ≤
      250000000 * |ξ| ^ 8 * |α₁ - α₂| := by
  have h2000 := abs_hillArchIntegral_sub_lip_tight (α₁ := α₁) (α₂ := α₂) hn hξ
  have hnonneg : 0 ≤ |ξ| ^ 8 * |α₁ - α₂| := by positivity
  linarith

private lemma abs_arch_coords_lip (n : ℕ) (ξ α₁ α₂ σ : ℝ) :
    |archU n ξ α₁ σ - archU n ξ α₂ σ| + |archV n ξ α₁ σ - archV n ξ α₂ σ| ≤ 2 * |α₁ - α₂| := by
  have hφ : |archPhase n ξ α₁ σ - archPhase n ξ α₂ σ| = |α₁ - α₂| := by
    congr 1; simp only [archPhase]; ring
  have hdu : |archU n ξ α₁ σ - archU n ξ α₂ σ| ≤ |α₁ - α₂| := by
    dsimp only [archU]; rw [← mul_sub, abs_mul, ← hφ]
    exact (mul_le_mul (Real.abs_sin_le_one σ) (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _)
      (by norm_num)).trans (one_mul _).le
  have hdv : |archV n ξ α₁ σ - archV n ξ α₂ σ| ≤ |α₁ - α₂| := by
    dsimp only [archV]; rw [← mul_sub, abs_mul, ← hφ]
    exact (mul_le_mul (Real.abs_sin_le_one σ) (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)
      (by norm_num)).trans (one_mul _).le
  linarith

/-- Uniform `O(|ξ| ^ 8)` Lipschitz remainder bound for `rtbpArchIntegral μ n ξ α`. -/
theorem abs_rtbpArchIntegral_sub_lip {μ ξ α₁ α₂ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) :
    |(rtbpArchIntegral μ n ξ α₁ - rtbpArchIntegral μ n ξ α₂) -
        (-15 * Real.pi / 4 * (Real.sin (4 * α₁) - Real.sin (4 * α₂)) * ξ ^ 6)| ≤
      250000000 * |ξ| ^ 8 * |α₁ - α₂| := by
  have hk0 := pertKappa_pos hμ hn; have hk1 := (pertKappa_lt_one hμ hn).le
  have hw := isDiskBoundLip_torqueRemFactor hμ hn hξ
  have hhill := abs_hillArchIntegral_sub_lip_tight (n := n) (α₁ := α₁) (α₂ := α₂) hn hξ
  have hnonneg : 0 ≤ |ξ| ^ 8 * |α₁ - α₂| := by positivity
  have hrem_bound : |(rtbpArchIntegral μ n ξ α₁ - hillArchIntegral n ξ α₁) -
      (rtbpArchIntegral μ n ξ α₂ - hillArchIntegral n ξ α₂)| ≤ 240000000 * |ξ| ^ 8 * |α₁ - α₂| := by
    rw [rtbpArch_sub_hillArch_eq hμ hn hξ α₁, rtbpArch_sub_hillArch_eq hμ hn hξ α₂,
      ← intervalIntegral.integral_sub
      ((intervalIntegrable_rtbpArch hμ hn hξ α₁).sub (intervalIntegrable_hillArch n ξ α₁))
      ((intervalIntegrable_rtbpArch hμ hn hξ α₂).sub (intervalIntegrable_hillArch n ξ α₂))]
    refine (abs_integral_pi_le (60000000 * |ξ| ^ 8 * |α₁ - α₂|) (by positivity) fun σ _ ↦ ?_).trans
      (by linarith)
    have h₁ := arch_coords_norm_sq_le_four n ξ α₁ σ; have h₂ := arch_coords_norm_sq_le_four n ξ α₂ σ
    rw [rtbpTorqueW_sub_hillTorqueW_eq hμ hn h₁ hξ, rtbpTorqueW_sub_hillTorqueW_eq hμ hn h₂ hξ,
      ← mul_sub, abs_mul, abs_mul, abs_of_pos hk0, abs_pow]
    have hl : pertKappa μ n * |ξ| ^ 8 *
        |torqueRemFactor μ n ξ (archU n ξ α₁ σ) (archV n ξ α₁ σ) -
          torqueRemFactor μ n ξ (archU n ξ α₂ σ) (archV n ξ α₂ σ)| ≤
        1 * |ξ| ^ 8 * (30000000 * (|archU n ξ α₁ σ - archU n ξ α₂ σ| +
          |archV n ξ α₁ σ - archV n ξ α₂ σ|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hk1 (by positivity)) (hw.lip h₁ h₂)
        (abs_nonneg _) (by positivity)
    have huv := abs_arch_coords_lip n ξ α₁ α₂ σ
    nlinarith [pow_nonneg (abs_nonneg ξ) 8]
  have htri := abs_add_le
    ((rtbpArchIntegral μ n ξ α₁ - hillArchIntegral n ξ α₁) -
      (rtbpArchIntegral μ n ξ α₂ - hillArchIntegral n ξ α₂))
    ((hillArchIntegral n ξ α₁ - hillArchIntegral n ξ α₂) -
      (-15 * Real.pi / 4 * (Real.sin (4 * α₁) - Real.sin (4 * α₂)) * ξ ^ 6))
  rw [show (rtbpArchIntegral μ n ξ α₁ - hillArchIntegral n ξ α₁) -
      (rtbpArchIntegral μ n ξ α₂ - hillArchIntegral n ξ α₂) +
      ((hillArchIntegral n ξ α₁ - hillArchIntegral n ξ α₂) -
        (-15 * Real.pi / 4 * (Real.sin (4 * α₁) - Real.sin (4 * α₂)) * ξ ^ 6)) =
    (rtbpArchIntegral μ n ξ α₁ - rtbpArchIntegral μ n ξ α₂) -
      (-15 * Real.pi / 4 * (Real.sin (4 * α₁) - Real.sin (4 * α₂)) * ξ ^ 6) by ring] at htri
  linarith

/-! ### Arch-precession $\xi^9$ separation between $k$-arch and $n$-arch averages -/

private lemma hasDerivAt_archUV (n : ℕ) (ξ σ α : ℝ) :
    HasDerivAt (fun β ↦ archU n ξ β σ) (-archV n ξ α σ) α ∧
      HasDerivAt (fun β ↦ archV n ξ β σ) (archU n ξ α σ) α := by
  have hφ : HasDerivAt (fun β ↦ archPhase n ξ β σ) 1 α := by
    unfold archPhase; exact (hasDerivAt_id α).sub_const _
  exact ⟨by convert hφ.cos.const_mul (Real.sin σ) using 1 <;> simp only [archU, archV]; ring,
    by convert hφ.sin.const_mul (Real.sin σ) using 1 <;> simp only [archU, archV]; ring⟩

private lemma taylor_two_arch_of_grad_lip {W Gu Gv : ℝ → ℝ → ℝ} {n : ℕ} {ξ B L α δ : ℝ}
    (hGu : IsDiskBoundLip B L Gu) (hGv : IsDiskBoundLip B L Gv)
    (hW_int : ∀ β, IntervalIntegrable (fun σ ↦ W (archU n ξ β σ) (archV n ξ β σ))
      MeasureTheory.volume 0 Real.pi)
    (hGu_cont : Continuous (fun σ ↦ Gu (archU n ξ α σ) (archV n ξ α σ)))
    (hGv_cont : Continuous (fun σ ↦ Gv (archU n ξ α σ) (archV n ξ α σ)))
    (hd : ∀ σ β, HasDerivAt (fun γ ↦ W (archU n ξ γ σ) (archV n ξ γ σ))
      (ξ ^ 6 * (-Gu (archU n ξ β σ) (archV n ξ β σ) * archV n ξ β σ +
        Gv (archU n ξ β σ) (archV n ξ β σ) * archU n ξ β σ)) β) :
    |(∫ σ in (0 : ℝ)..Real.pi, W (archU n ξ (α - δ) σ) (archV n ξ (α - δ) σ)) -
      (∫ σ in (0 : ℝ)..Real.pi, W (archU n ξ α σ) (archV n ξ α σ)) +
      δ * (∫ σ in (0 : ℝ)..Real.pi, ξ ^ 6 *
        (-Gu (archU n ξ α σ) (archV n ξ α σ) * archV n ξ α σ +
          Gv (archU n ξ α σ) (archV n ξ α σ) * archU n ξ α σ))| ≤
      8 * (4 * L + 2 * B) * |ξ| ^ 6 * δ ^ 2 := by
  have hu_cont : Continuous (archU n ξ α) := by unfold archU archPhase; fun_prop
  have hv_cont : Continuous (archV n ξ α) := by unfold archV archPhase; fun_prop
  have hd_int : IntervalIntegrable (fun σ ↦ ξ ^ 6 *
      (-Gu (archU n ξ α σ) (archV n ξ α σ) * archV n ξ α σ +
        Gv (archU n ξ α σ) (archV n ξ α σ) * archU n ξ α σ)) MeasureTheory.volume 0 Real.pi := by
    let gu := fun σ ↦ Gu (archU n ξ α σ) (archV n ξ α σ)
    let gv := fun σ ↦ Gv (archU n ξ α σ) (archV n ξ α σ)
    have hgu : Continuous gu := hGu_cont
    have hgv : Continuous gv := hGv_cont
    exact (by change Continuous (fun σ ↦ ξ ^ 6 * (-gu σ * archV n ξ α σ + gv σ * archU n ξ α σ))
              fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hW_int (α - δ))
    (hW_int α), ← intervalIntegral.integral_add ((hW_int (α - δ)).sub (hW_int α))
    (hd_int.const_mul δ)]
  have hrot : IsDiskBoundLip (4 * B) (4 * L + 2 * B)
      (fun u v ↦ -Gu u v * v + Gv u v * u) :=
    ((hGu.neg.mul IsDiskBoundLip.coord_u.swap).add (hGv.mul IsDiskBoundLip.coord_u)).congr
      (by linarith [hGu.nonneg_B]) (by linarith [hGu.nonneg_L, hGu.nonneg_B]) (fun _ _ ↦ rfl)
  have hK : 0 ≤ 2 * (4 * L + 2 * B) * |ξ| ^ 6 * δ ^ 2 := by
    positivity [hGu.nonneg_L, hGu.nonneg_B]
  refine (abs_integral_pi_le (2 * (4 * L + 2 * B) * |ξ| ^ 6 * δ ^ 2) hK fun σ _ ↦ ?_).trans_eq
    (by ring)
  let g : ℝ → ℝ := fun t ↦ W (archU n ξ (α - t * δ) σ) (archV n ξ (α - t * δ) σ) -
    W (archU n ξ α σ) (archV n ξ α σ) + t * δ * (ξ ^ 6 *
      (-Gu (archU n ξ α σ) (archV n ξ α σ) * archV n ξ α σ +
        Gv (archU n ξ α σ) (archV n ξ α σ) * archU n ξ α σ))
  let f' : ℝ → ℝ := fun β ↦ ξ ^ 6 *
    (-Gu (archU n ξ β σ) (archV n ξ β σ) * archV n ξ β σ +
      Gv (archU n ξ β σ) (archV n ξ β σ) * archU n ξ β σ)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (-δ * (f' (α - t * δ) - f' α)) (Set.Icc 0 1) t := by
    intro t _
    have ht' : HasDerivAt (fun s ↦ α - s * δ) (-δ) t := by
      simpa [one_mul] using ((hasDerivAt_id t).mul_const δ).const_sub α
    have hcomp := (hd σ (α - t * δ)).comp t ht'
    have hlin : HasDerivAt (fun s ↦ s * δ * f' α) (δ * f' α) t := by
      simpa [one_mul, mul_assoc] using ((hasDerivAt_id t).mul_const δ).mul_const (f' α)
    convert ((hcomp.sub_const (W (archU n ξ α σ) (archV n ξ α σ))).add hlin).hasDerivWithinAt
      using 1
    · ext s; simp only [g, f', Pi.add_apply, Function.comp_def]
    · simp only [f']; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖-δ * (f' (α - t * δ) - f' α)‖ ≤
      2 * (4 * L + 2 * B) * |ξ| ^ 6 * δ ^ 2 := by
    intro t ht
    have h1 := arch_coords_norm_sq_le_four n ξ (α - t * δ) σ
    have h2 := arch_coords_norm_sq_le_four n ξ α σ
    have hlip := hrot.lip h1 h2
    have huv := abs_arch_coords_lip n ξ (α - t * δ) α σ
    rw [show (α - t * δ) - α = -(t * δ) by ring, abs_neg, abs_mul, abs_of_nonneg ht.1] at huv
    have ht1 : t * |δ| ≤ |δ| := mul_le_of_le_one_left (abs_nonneg δ) ht.2.le
    have h4L2B : 0 ≤ 4 * L + 2 * B := by linarith [hGu.nonneg_L, hGu.nonneg_B]
    have huv2 : |archU n ξ (α - t * δ) σ - archU n ξ α σ| +
        |archV n ξ (α - t * δ) σ - archV n ξ α σ| ≤ 2 * |δ| := huv.trans (by linarith)
    have hl' : |(-Gu (archU n ξ (α - t * δ) σ) (archV n ξ (α - t * δ) σ) *
          archV n ξ (α - t * δ) σ +
        Gv (archU n ξ (α - t * δ) σ) (archV n ξ (α - t * δ) σ) *
          archU n ξ (α - t * δ) σ) -
        (-Gu (archU n ξ α σ) (archV n ξ α σ) * archV n ξ α σ +
          Gv (archU n ξ α σ) (archV n ξ α σ) * archU n ξ α σ)| ≤
        2 * (4 * L + 2 * B) * |δ| :=
      hlip.trans ((mul_le_mul_of_nonneg_left huv2 h4L2B).trans_eq (by ring))
    rw [Real.norm_eq_abs]; dsimp only [f']
    rw [← mul_sub, abs_mul, abs_neg, abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl' (by positivity))
      (abs_nonneg δ)).trans_eq (by rw [← sq_abs]; ring)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  rw [Real.norm_eq_abs, show g 1 - g 0 =
    W (archU n ξ (α - δ) σ) (archV n ξ (α - δ) σ) - W (archU n ξ α σ) (archV n ξ α σ) +
      δ * f' α by simp only [g, f', one_mul, zero_mul, sub_zero]; ring] at hmvt
  exact hmvt

private lemma avg_arch_diff_of_taylor {I : ℝ → ℝ} {ξ α I₁ CQ CL : ℝ} {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hξ : |ξ| ≤ 1 / 5)
    (htay : ∀ δ : ℝ, |I (α - δ) - I α + δ * I₁| ≤ CQ * |ξ| ^ 6 * δ ^ 2)
    (hder : |I₁ - (-15 * Real.pi * Real.cos (4 * α) * ξ ^ 6)| ≤ CL * |ξ| ^ 8) (hCQ : 0 ≤ CQ) :
    |(1 / (k : ℝ)) * (∑ j ∈ Finset.range k, I (α - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)) -
      (1 / (n : ℝ)) * (∑ j ∈ Finset.range n, I (α - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)) -
      15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * Real.cos (4 * α) * ξ ^ 9| ≤
      (2 * CL + 7 * CQ) * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 11 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_trans hk hkn.le))
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkn)
  let δ : ℕ → ℝ := fun j ↦ (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3
  let R : ℕ → ℝ := fun j ↦ I (α - δ j) - I α + δ j * I₁
  have hsum_id : ∀ m : ℕ, 1 ≤ m →
      (1 / (m : ℝ)) * (∑ j ∈ Finset.range m, δ j) =
        ((m : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) * ξ ^ 3 := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hid : (∑ j ∈ Finset.range m, (j : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ j ∈ Finset.range m, j = m * (m - 1) := by
        rw [← Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd, Finset.sum_range_id]
      have hcast : ((2 * ∑ j ∈ Finset.range m, j : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_sub hm, Nat.cast_one] at hcast
      linarith
    have hpull : (∑ j ∈ Finset.range m, δ j) =
        (∑ j ∈ Finset.range m, (j : ℝ)) * (Real.pi / (n : ℝ) * ξ ^ 3) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [δ]; ring
    rw [hpull, hid]; field_simp [hm_pos.ne', hn_pos.ne']
  have havg_eq : ∀ m : ℕ, 1 ≤ m →
      (1 / (m : ℝ)) * (∑ j ∈ Finset.range m, I (α - δ j)) =
        I α - (((m : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) * ξ ^ 3) * I₁ +
          (1 / (m : ℝ)) * (∑ j ∈ Finset.range m, R j) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hpt : ∀ j, I (α - δ j) = I α - δ j * I₁ + R j := fun j ↦ by dsimp [R]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
    have hsid := hsum_id m hm
    calc (1 / (m : ℝ)) * ((m : ℝ) * I α - (∑ x ∈ Finset.range m, δ x) * I₁ +
            ∑ x ∈ Finset.range m, R x)
        = ((1 / (m : ℝ)) * (m : ℝ)) * I α -
            ((1 / (m : ℝ)) * ∑ x ∈ Finset.range m, δ x) * I₁ +
            (1 / (m : ℝ)) * ∑ x ∈ Finset.range m, R x := by ring
      _ = I α - (((m : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) * ξ ^ 3) * I₁ +
            (1 / (m : ℝ)) * ∑ x ∈ Finset.range m, R x := by
            rw [one_div_mul_cancel hm_pos.ne', one_mul, hsid]
  rw [havg_eq k hk, havg_eq n (le_trans hk hkn.le)]
  have hR_bound : ∀ j < n, |R j| ≤ 16 * CQ * |ξ| ^ 12 := by
    intro j hj
    have hj_le : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    have hδ_le : |δ j| ≤ 4 * |ξ| ^ 3 := by
      dsimp [δ]; rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg j),
        abs_of_pos Real.pi_pos, abs_of_pos hn_pos, abs_pow]
      have hjn : (j : ℝ) * Real.pi / (n : ℝ) ≤ 4 := by
        rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_lt_four]
      exact mul_le_mul_of_nonneg_right hjn (by positivity)
    have hδ2 : (δ j) ^ 2 ≤ 16 * |ξ| ^ 6 := by
      have hsq := mul_self_le_mul_self (abs_nonneg _) hδ_le
      rw [← sq, sq_abs] at hsq; linarith [show (4 * |ξ| ^ 3) ^ 2 = 16 * |ξ| ^ 6 by ring]
    exact (htay (δ j)).trans ((mul_le_mul_of_nonneg_left hδ2 (by positivity)).trans_eq (by ring))
  have hsplit := (Finset.sum_range_add_sum_Ico R hkn.le).symm
  have hrem_diff : |(1 / (k : ℝ)) * (∑ j ∈ Finset.range k, R j) -
      (1 / (n : ℝ)) * (∑ j ∈ Finset.range n, R j)| ≤
      7 * CQ * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 11 := by
    rw [hsplit, show (1 / (k : ℝ)) * (∑ j ∈ Finset.range k, R j) -
        (1 / (n : ℝ)) * ((∑ j ∈ Finset.range k, R j) + ∑ j ∈ Finset.Ico k n, R j) =
        (((n : ℝ) - (k : ℝ)) / ((k : ℝ) * (n : ℝ))) * (∑ j ∈ Finset.range k, R j) -
          (1 / (n : ℝ)) * (∑ j ∈ Finset.Ico k n, R j) by
        field_simp [hk_pos.ne', hn_pos.ne']; ring]
    have hs1 : |∑ j ∈ Finset.range k, R j| ≤ (k : ℝ) * (16 * CQ * |ξ| ^ 12) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.range k) _ _
        fun j hj ↦ hR_bound j (lt_trans (Finset.mem_range.mp hj) hkn)
    have hs2 : |∑ j ∈ Finset.Ico k n, R j| ≤ ((n : ℝ) - (k : ℝ)) * (16 * CQ * |ξ| ^ 12) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hc := Finset.sum_le_card_nsmul (Finset.Ico k n) _ (16 * CQ * |ξ| ^ 12)
        fun j hj ↦ hR_bound j (Finset.mem_Ico.mp hj).2
      rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hkn.le] at hc; exact hc
    have ht := abs_sub
      ((((n : ℝ) - (k : ℝ)) / ((k : ℝ) * (n : ℝ))) * (∑ j ∈ Finset.range k, R j))
      ((1 / (n : ℝ)) * (∑ j ∈ Finset.Ico k n, R j))
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hn_sub_pos (mul_pos hk_pos hn_pos)),
      abs_of_pos (one_div_pos.mpr hn_pos)] at ht
    have h12_11 : 32 * |ξ| ^ 12 ≤ 7 * |ξ| ^ 11 := by
      rw [show |ξ| ^ 12 = |ξ| * |ξ| ^ 11 by ring]; nlinarith [pow_nonneg (abs_nonneg ξ) 11]
    have hsum12 : (((n : ℝ) - (k : ℝ)) / ((k : ℝ) * (n : ℝ))) * |∑ j ∈ Finset.range k, R j| +
        (1 / (n : ℝ)) * |∑ j ∈ Finset.Ico k n, R j| ≤
        (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * (32 * CQ * |ξ| ^ 12) := by
      calc (((n : ℝ) - (k : ℝ)) / ((k : ℝ) * (n : ℝ))) * |∑ j ∈ Finset.range k, R j| +
              (1 / (n : ℝ)) * |∑ j ∈ Finset.Ico k n, R j|
          ≤ (((n : ℝ) - (k : ℝ)) / ((k : ℝ) * (n : ℝ))) * ((k : ℝ) * (16 * CQ * |ξ| ^ 12)) +
              (1 / (n : ℝ)) * (((n : ℝ) - (k : ℝ)) * (16 * CQ * |ξ| ^ 12)) :=
            add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity))
              (mul_le_mul_of_nonneg_left hs2 (by positivity))
        _ = (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * (32 * CQ * |ξ| ^ 12) := by
            field_simp [hk_pos.ne', hn_pos.ne']; ring
    have h32 : 32 * CQ * |ξ| ^ 12 ≤ 7 * CQ * |ξ| ^ 11 := by
      nlinarith [mul_le_mul_of_nonneg_left h12_11 hCQ]
    exact (ht.trans hsum12).trans
      ((mul_le_mul_of_nonneg_left h32 (div_nonneg hn_sub_pos.le hn_pos.le)).trans_eq (by ring))
  have hlin_diff : |(-(((k : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) * ξ ^ 3) * I₁ +
      (((n : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) * ξ ^ 3) * I₁) -
      15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * Real.cos (4 * α) * ξ ^ 9| ≤
      2 * CL * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 11 := by
    rw [show (-(((k : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) * ξ ^ 3) * I₁ +
        (((n : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) * ξ ^ 3) * I₁) -
        15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * Real.cos (4 * α) * ξ ^ 9 =
        (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * (Real.pi / 2 * ξ ^ 3) *
          (I₁ - (-15 * Real.pi * Real.cos (4 * α) * ξ ^ 6)) by ring,
      abs_mul, abs_mul, abs_of_pos (div_pos hn_sub_pos hn_pos), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2), abs_pow]
    have hpi2 : Real.pi / 2 * |ξ| ^ 3 ≤ 2 * |ξ| ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
    have hprod2 : (Real.pi / 2 * |ξ| ^ 3) * |I₁ - (-15 * Real.pi * Real.cos (4 * α) * ξ ^ 6)| ≤
        2 * CL * |ξ| ^ 11 :=
      (mul_le_mul hpi2 hder (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hprod2 (div_nonneg hn_sub_pos.le hn_pos.le)).trans_eq ?_
    ring
  have htot := abs_add_le
    ((-(((k : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) * ξ ^ 3) * I₁ +
      (((n : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) * ξ ^ 3) * I₁) -
      15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * Real.cos (4 * α) * ξ ^ 9)
    ((1 / (k : ℝ)) * (∑ j ∈ Finset.range k, R j) - (1 / (n : ℝ)) * (∑ j ∈ Finset.range n, R j))
  refine (le_of_eq_of_le (by congr 1; ring) htot).trans ?_
  exact (add_le_add hlin_diff hrem_diff).trans_eq (by ring)

private lemma deriv_approx_from_taylor_and_lip {I : ℝ → ℝ} {ξ α I₁ CQ CL : ℝ}
    (htay : ∀ δ : ℝ, |I (α - δ) - I α + δ * I₁| ≤ CQ * |ξ| ^ 6 * δ ^ 2)
    (hlip : ∀ δ : ℝ, |(I (α - δ) - I α) -
      (-15 * Real.pi / 4 * (Real.sin (4 * (α - δ)) - Real.sin (4 * α)) * ξ ^ 6)| ≤
      CL * |ξ| ^ 8 * |δ|) :
    |I₁ - (-15 * Real.pi * Real.cos (4 * α) * ξ ^ 6)| ≤ (CL + CQ + 240) * |ξ| ^ 8 := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have h1 := htay 1; have hl1 := hlip 1
    norm_num at h1 hl1 ⊢
    linarith
  · let δ := |ξ| ^ 2
    have hδ_pos : 0 < δ := pow_pos (abs_pos.mpr hξ0) 2
    have ht := htay δ
    have hl := hlip δ
    rw [abs_of_pos hδ_pos] at hl
    have htrig : |-15 * Real.pi / 4 * (Real.sin (4 * (α - δ)) - Real.sin (4 * α)) * ξ ^ 6 -
        (-δ * (-15 * Real.pi * Real.cos (4 * α) * ξ ^ 6))| ≤ 240 * |ξ| ^ 8 * δ := by
      have hsin_tay : |(Real.sin (4 * (α - δ)) - Real.sin (4 * α)) + 4 * δ * Real.cos (4 * α)| ≤
          16 * δ ^ 2 := by
        let s : ℝ → ℝ := fun t ↦ Real.sin (4 * (α - t * δ)) - Real.sin (4 * α) +
          4 * t * δ * Real.cos (4 * α)
        have hds : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt s
            (-4 * δ * (Real.cos (4 * (α - t * δ)) - Real.cos (4 * α))) (Set.Icc 0 1) t := by
          intro t _
          have ht' : HasDerivAt (fun r ↦ 4 * (α - r * δ)) (-4 * δ) t := by
            convert (((hasDerivAt_id t).mul_const δ).const_sub α).const_mul 4 using 1
            · ext r; dsimp
            · ring
          have hlin : HasDerivAt (fun r ↦ 4 * r * δ * Real.cos (4 * α))
              (4 * δ * Real.cos (4 * α)) t := by
            convert (((hasDerivAt_id t).mul_const δ).const_mul 4).mul_const (Real.cos (4 * α))
              using 1
            · ext r; dsimp; ring
            · ring
          convert ((ht'.sin.sub_const (Real.sin (4 * α))).add hlin).hasDerivWithinAt using 1
          ring
        have hbs : ∀ t ∈ Set.Ico (0 : ℝ) 1,
            ‖-4 * δ * (Real.cos (4 * (α - t * δ)) - Real.cos (4 * α))‖ ≤ 16 * δ ^ 2 := by
          intro t ht
          rw [Real.norm_eq_abs,
            show -4 * δ * (Real.cos (4 * (α - t * δ)) - Real.cos (4 * α)) =
              -(4 * δ * (Real.cos (4 * (α - t * δ)) - Real.cos (4 * α))) by ring,
            abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hδ_pos]
          have hc4 : |Real.cos (4 * (α - t * δ)) - Real.cos (4 * α)| ≤ 4 * δ :=
            (Real.abs_cos_sub_cos_le (4 * (α - t * δ)) (4 * α)).trans <| by
              rw [show 4 * (α - t * δ) - 4 * α = -(4 * t * δ) by ring, abs_neg, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg ht.1, abs_of_pos hδ_pos]
              nlinarith [ht.2.le]
          nlinarith
        have hm := norm_image_sub_le_of_norm_deriv_le_segment_01' hds hbs
        rw [Real.norm_eq_abs, show s 1 - s 0 =
          (Real.sin (4 * (α - δ)) - Real.sin (4 * α)) + 4 * δ * Real.cos (4 * α) by
          simp only [s, one_mul, zero_mul, sub_zero]; ring] at hm
        exact hm
      rw [show -15 * Real.pi / 4 * (Real.sin (4 * (α - δ)) - Real.sin (4 * α)) * ξ ^ 6 -
          (-δ * (-15 * Real.pi * Real.cos (4 * α) * ξ ^ 6)) =
          -(15 * Real.pi / 4 * ξ ^ 6 *
            ((Real.sin (4 * (α - δ)) - Real.sin (4 * α)) + 4 * δ * Real.cos (4 * α))) by ring,
        abs_neg, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15),
        abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
      have hpi : 15 * Real.pi / 4 ≤ 15 := by linarith [Real.pi_lt_four]
      have hd2 : δ ^ 2 = |ξ| ^ 2 * δ := by dsimp [δ]; ring
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hpi (by positivity)) hsin_tay
        (abs_nonneg _) (by positivity)).trans_eq (by rw [hd2]; ring)
    have ht' : |I (α - δ) - I α + δ * I₁| ≤ CQ * |ξ| ^ 8 * δ := by
      have hd2 : |ξ| ^ 6 * δ ^ 2 = |ξ| ^ 8 * δ := by dsimp [δ]; ring
      exact ht.trans_eq (by rw [mul_assoc, hd2, ← mul_assoc])
    have hcomb : |δ * (I₁ - (-15 * Real.pi * Real.cos (4 * α) * ξ ^ 6))| ≤
        (CL + CQ + 240) * |ξ| ^ 8 * δ := by
      have htri1 := abs_add_le (I (α - δ) - I α + δ * I₁)
        (-((I (α - δ) - I α) -
          (-15 * Real.pi / 4 * (Real.sin (4 * (α - δ)) - Real.sin (4 * α)) * ξ ^ 6)))
      rw [abs_neg] at htri1
      have htri2 := abs_add_le
        ((I (α - δ) - I α + δ * I₁) +
          -((I (α - δ) - I α) -
            (-15 * Real.pi / 4 * (Real.sin (4 * (α - δ)) - Real.sin (4 * α)) * ξ ^ 6)))
        (-(-15 * Real.pi / 4 * (Real.sin (4 * (α - δ)) - Real.sin (4 * α)) * ξ ^ 6 -
          (-δ * (-15 * Real.pi * Real.cos (4 * α) * ξ ^ 6))))
      rw [abs_neg] at htri2
      refine (le_of_eq_of_le (by congr 1; ring) htri2).trans ?_
      linarith [htri1]
    rw [abs_mul, abs_of_pos hδ_pos] at hcomb
    exact le_of_mul_le_mul_right (by linarith) hδ_pos

/-- Quantitative $\xi^9$ arch-precession separation between the $k$-arch and $n$-arch averages of
`hillArchIntegral n ξ` for $1 \le k < n$. -/
theorem abs_hillArchIntegral_avg_sub_le {ξ α : ℝ} {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hξ : |ξ| ≤ 1 / 5) :
    |(1 / (k : ℝ)) * (∑ j ∈ Finset.range k,
        hillArchIntegral n ξ (α - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)) -
      (1 / (n : ℝ)) * (∑ j ∈ Finset.range n,
        hillArchIntegral n ξ (α - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)) -
      15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * Real.cos (4 * α) * ξ ^ 9| ≤
      25000000000 * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 11 := by
  have hg := isDiskBoundLip_hillTorqueGrad
  have hn1 : 1 ≤ n := le_trans hk hkn.le
  have htay : ∀ δ : ℝ, |hillArchIntegral n ξ (α - δ) - hillArchIntegral n ξ α +
      δ * (∫ σ in (0 : ℝ)..Real.pi, ξ ^ 6 *
        (-hillTorqueGradU (archU n ξ α σ) (archV n ξ α σ) * archV n ξ α σ +
          hillTorqueGradV (archU n ξ α σ) (archV n ξ α σ) * archU n ξ α σ))| ≤
      1440000 * |ξ| ^ 6 * δ ^ 2 := fun δ ↦ by
    have h := taylor_two_arch_of_grad_lip (n := n) (ξ := ξ) (α := α) (δ := δ) hg.1 hg.2
      (intervalIntegrable_hillArch n ξ)
      (by simp_rw [hillTorqueGradU_def]; unfold archU archV archPhase; fun_prop)
      (by simp_rw [hillTorqueGradV_def]; unfold archU archV archPhase; fun_prop)
      (fun σ β ↦ by
        have huv := hasDerivAt_archUV n ξ σ β
        convert hasDerivAt_hillTorqueW_comp ξ huv.1 huv.2 using 1; ring)
    exact h.trans_eq (by ring)
  have hder := deriv_approx_from_taylor_and_lip (I := hillArchIntegral n ξ) htay
    (fun δ ↦ by
      simpa [show (α - δ) - α = -δ by ring, abs_neg] using
        abs_hillArchIntegral_sub_lip (α₁ := α - δ) (α₂ := α) hn1 hξ)
  have havg := avg_arch_diff_of_taylor hk hkn hξ htay hder (by norm_num)
  have hfac : 0 ≤ (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 11 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hkn.le)) (Nat.cast_nonneg n))
      (by positivity)
  linarith

/-- Quantitative $\xi^9$ arch-precession separation between the $k$-arch and $n$-arch averages of
`rtbpArchIntegral μ n ξ` for $\mu \in (0, 1)$ and $1 \le k < n$. -/
theorem abs_rtbpArchIntegral_avg_sub_le {μ ξ α : ℝ} {k n : ℕ} (hμ : μ ∈ Set.Ioo 0 1)
    (hk : 1 ≤ k) (hkn : k < n) (hξ : |ξ| ≤ 1 / 5) :
    |(1 / (k : ℝ)) * (∑ j ∈ Finset.range k,
        rtbpArchIntegral μ n ξ (α - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)) -
      (1 / (n : ℝ)) * (∑ j ∈ Finset.range n,
        rtbpArchIntegral μ n ξ (α - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)) -
      15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * Real.cos (4 * α) * ξ ^ 9| ≤
      25000000000 * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 11 := by
  have hn1 : 1 ≤ n := le_trans hk hkn.le
  have hg := isDiskBoundLip_rtbpTorqueGrad hμ hn1 hξ
  have hu_cont : Continuous (archU n ξ α) := by unfold archU archPhase; fun_prop
  have hv_cont : Continuous (archV n ξ α) := by unfold archV archPhase; fun_prop
  have hr2_inv_cont : Continuous (fun σ ↦ (scaledR2 μ n ξ (archU n ξ α σ) (archV n ξ α σ))⁻¹) := by
    have hr2sq := continuous_scaledR2Sq_comp μ n ξ hu_cont hv_cont
    have hr2_ne : ∀ σ, scaledR2 μ n ξ (archU n ξ α σ) (archV n ξ α σ) ≠ 0 :=
      fun σ ↦ (scaledR2_pos hμ hn1 (arch_coords_norm_sq_le_four n ξ α σ) hξ).ne'
    have h := hr2sq.sqrt.inv₀ hr2_ne; rw [Pi.inv_def] at h; simpa only [scaledR2_def] using h
  have hwrem_cont : Continuous (fun σ ↦ wRemBracket μ n ξ (archU n ξ α σ) (archV n ξ α σ)) := by
    have hlip := isDiskBoundLip_wRemBracket hμ hn1 hξ
    rw [continuous_iff_continuousAt]; intro σ₀
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δu, hδu, hcu⟩ := Metric.continuousAt_iff.mp hu_cont.continuousAt (ε / 500000)
      (by positivity)
    obtain ⟨δv, hδv, hcv⟩ := Metric.continuousAt_iff.mp hv_cont.continuousAt (ε / 500000)
      (by positivity)
    refine ⟨min δu δv, lt_min hδu hδv, fun σ hσ ↦ ?_⟩
    have hdu : |archU n ξ α σ - archU n ξ α σ₀| < ε / 500000 := by
      simpa [Real.dist_eq] using hcu (lt_of_lt_of_le hσ (min_le_left _ _))
    have hdv : |archV n ξ α σ - archV n ξ α σ₀| < ε / 500000 := by
      simpa [Real.dist_eq] using hcv (lt_of_lt_of_le hσ (min_le_right _ _))
    rw [Real.dist_eq]
    exact (hlip.lip (arch_coords_norm_sq_le_four n ξ α σ)
      (arch_coords_norm_sq_le_four n ξ α σ₀)).trans_lt (by linarith)
  have htay : ∀ δ : ℝ, |rtbpArchIntegral μ n ξ (α - δ) - rtbpArchIntegral μ n ξ α +
      δ * (∫ σ in (0 : ℝ)..Real.pi, ξ ^ 6 *
        (-rtbpTorqueGradU μ n ξ (archU n ξ α σ) (archV n ξ α σ) * archV n ξ α σ +
          rtbpTorqueGradV μ n ξ (archU n ξ α σ) (archV n ξ α σ) * archU n ξ α σ))| ≤
      2592000000 * |ξ| ^ 6 * δ ^ 2 := fun δ ↦ by
    have h := taylor_two_arch_of_grad_lip (n := n) (ξ := ξ) (α := α) (δ := δ) hg.1 hg.2
      (intervalIntegrable_rtbpArch hμ hn1 hξ)
      (by simp_rw [rtbpTorqueGradU_def]; fun_prop)
      (by simp_rw [rtbpTorqueGradV_def]; fun_prop)
      (fun σ β ↦ by
        have huv := hasDerivAt_archUV n ξ σ β
        convert hasDerivAt_rtbpTorqueW_comp (u := fun γ ↦ archU n ξ γ σ)
          (v := fun γ ↦ archV n ξ γ σ) hμ hn1 (arch_coords_norm_sq_le_four n ξ β σ) hξ
          huv.1 huv.2 using 1; ring)
    exact h.trans_eq (by ring)
  have hder := deriv_approx_from_taylor_and_lip (I := rtbpArchIntegral μ n ξ) htay
    (fun δ ↦ by
      simpa [show (α - δ) - α = -δ by ring, abs_neg] using
        abs_rtbpArchIntegral_sub_lip (α₁ := α - δ) (α₂ := α) hμ hn1 hξ)
  have havg := avg_arch_diff_of_taylor hk hkn hξ htay hder (by norm_num)
  have hfac : 0 ≤ (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 11 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hkn.le)) (Nat.cast_nonneg n))
      (by positivity)
  linarith

end

end Papers.arxiv_2203_02950
