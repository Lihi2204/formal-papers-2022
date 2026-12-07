module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.ZeroPicard

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scaling Constants and Weighted-Norm Helpers for Zero-Mass Initial Velocity

Defines the Section 5 scaling constants (`zeroN`, `zeroK0`) and auxiliary coefficient combinations
(`zeroLp`, `zeroLq1`, `zeroL1p`, `zeroL1q`, `zeroLpm1`, `zeroLqm1`), proves the three-regime
exponent inequalities (`zero_exponent_ineqs`) and the scaled smallness inequalities
(`zero_scaled_smallness`), and provides `InLightConeOn` and 4-term `normThree` / `normFour`
Duhamel estimates for the Picard contraction in `LowerBoundZeroIterates` and
`LowerBoundZeroContraction`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_07198.zero_exponent_ineqs`: exponent relations across the three lifespan
  regimes `p ≤ (q + 1)/2`, `(q + 1)/2 < p ≤ q`, and `q < p`.
- `Papers.arxiv_2205_07198.zeroN`, `Papers.arxiv_2205_07198.zeroK0`: Section 5 data and
  lifespan-scaling constants.
- `Papers.arxiv_2205_07198.zeroK0_bounds`, `Papers.arxiv_2205_07198.zero_scaled_smallness`:
  smallness bounds on `(T + R)` and `ε`.
- `Papers.arxiv_2205_07198.zero_normFour_duhamelDt_le_sum4`,
  `Papers.arxiv_2205_07198.zero_normThree_duhamelOp_le_sum4`,
  `Papers.arxiv_2205_07198.zero_normThree_duhamelDx_le_sum4`: 4-term Duhamel norm bounds.

## Source correspondence

- Section 5 (`Proof of Theorem \ref{thm:lower-bound_zero}`, equations (5.6)–(5.20),
  lines 1294–1969) in `MST_arXiv3.tex` (`arXiv:2205.07198v4`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-! ### Scaling Algebra and Three-Regime Exponent Inequalities -/

/-- Auxiliary inverse-power bound `L * (K₀⁻¹)^δ ≤ τ` from `(L / τ)^(1 / δ) ≤ K₀`. -/
theorem const_mul_inv_rpow_le {L τ δ K₀ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ) (hδ : 0 < δ)
    (hK : (L / τ) ^ (1 / δ) ≤ K₀) (hKpos : 0 < K₀) :
    L * (K₀⁻¹) ^ δ ≤ τ := by
  have h1 : ((L / τ) ^ (1 / δ)) ^ δ ≤ K₀ ^ δ :=
    Real.rpow_le_rpow (by positivity) hK (le_of_lt hδ)
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one] at h1
  have h2 : L ≤ K₀ ^ δ * τ := (div_le_iff₀ hτ).mp h1
  rw [Real.inv_rpow (le_of_lt hKpos), ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos hKpos δ)]
  linarith

/-- Transfers `T + R ≤ K₀⁻¹ * ε ^ (-α)` into `ε ^ γ * (T + R) ^ δ ≤ (K₀⁻¹) ^ δ` when
`δ * α ≤ γ` and `0 < ε ≤ 1`. -/
theorem rpow_mul_TR_rpow_le {ε TR K₀ α δ γ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hTR0 : 0 ≤ TR) (hK0 : 0 < K₀) (hδ : 0 ≤ δ) (hTR_bd : TR ≤ K₀⁻¹ * ε ^ (-α))
    (h_exp : δ * α ≤ γ) :
    ε ^ γ * TR ^ δ ≤ (K₀⁻¹) ^ δ := by
  have h1 : TR ^ δ ≤ (K₀⁻¹ * ε ^ (-α)) ^ δ := Real.rpow_le_rpow hTR0 hTR_bd hδ
  rw [Real.mul_rpow (inv_nonneg.mpr (le_of_lt hK0)) (Real.rpow_nonneg (le_of_lt hε0) (-α)),
    ← Real.rpow_mul (le_of_lt hε0)] at h1
  have h2 : ε ^ γ * ε ^ ((-α) * δ) ≤ 1 := by
    rw [← Real.rpow_add hε0]
    exact Real.rpow_le_one (le_of_lt hε0) hε1 (by linarith)
  calc ε ^ γ * TR ^ δ
      ≤ ε ^ γ * ((K₀⁻¹) ^ δ * ε ^ ((-α) * δ)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt hε0) γ)
    _ = (K₀⁻¹) ^ δ * (ε ^ γ * ε ^ ((-α) * δ)) := by ring
    _ ≤ (K₀⁻¹) ^ δ * 1 :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (inv_nonneg.mpr (le_of_lt hK0)) δ)
    _ = (K₀⁻¹) ^ δ := mul_one _

/-- Three-regime exponent inequalities comparing `α` against all Section 5 lifespan powers. -/
theorem zero_exponent_ineqs {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    let μ := min p q
    let α := if p ≤ (q + 1) / 2 then p - 1
      else if p ≤ q then p * (q - 1) / (q + 1)
      else q * (q - 1) / (q + 1)
    0 < α ∧
    p * α ≤ μ * (p - 1) ∧
    (q + 1) * α ≤ μ * (q - 1) ∧
    α ≤ p - 1 ∧
    α ≤ q - 1 ∧
    (p - 1) * α ≤ μ * (p - 2) + 1 ∧
    (q - 1) * α ≤ μ * (q - 2) + 1 := by
  intro μ α
  have hq1 : 0 < q + 1 := by linarith
  by_cases h1 : p ≤ (q + 1) / 2
  · have hpq : p ≤ q := by linarith
    have hμ : μ = p := min_eq_left hpq
    have hα : α = p - 1 := ite_eq_left_iff.mpr fun h ↦ absurd h1 h
    rw [hμ, hα]
    refine ⟨by linarith, le_rfl, ?_, le_rfl, by linarith, by nlinarith, by nlinarith⟩
    nlinarith
  · push Not at h1
    by_cases h2 : p ≤ q
    · have hμ : μ = p := min_eq_left h2
      have hα : α = p * (q - 1) / (q + 1) := by
        dsimp only [α]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h1),
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      rw [hμ, hα]
      have hα_pos : 0 < p * (q - 1) / (q + 1) :=
        div_pos (mul_pos (by linarith) (by linarith)) hq1
      have hα_p1 : p * (q - 1) / (q + 1) ≤ p - 1 := by
        rw [div_le_iff₀ hq1]; nlinarith
      have hα_q1 : p * (q - 1) / (q + 1) ≤ q - 1 := by
        rw [div_le_iff₀ hq1]; nlinarith
      have h_qm1 : (q - 1) * (p * (q - 1) / (q + 1)) ≤ p * (q - 2) + 1 := by
        rw [← mul_div_assoc, div_le_iff₀ hq1]
        have hsq : 0 ≤ (p - 1) ^ 2 := sq_nonneg (p - 1)
        have hqp : q * (p + 1) ≥ p * (p + 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
        nlinarith
      refine ⟨hα_pos, ?_, ?_, hα_p1, hα_q1, ?_, h_qm1⟩
      · exact mul_le_mul_of_nonneg_left hα_p1 (by linarith)
      · rw [← mul_div_assoc, div_le_iff₀ hq1]; nlinarith
      · have hsq : p * (p - 2) + 1 = (p - 1) ^ 2 := by ring
        rw [hsq, sq]
        exact mul_le_mul_of_nonneg_left hα_p1 (by linarith)
    · push Not at h2
      have hμ : μ = q := min_eq_right (le_of_lt h2)
      have hα : α = q * (q - 1) / (q + 1) := by
        dsimp only [α]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h1),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h2)]
      rw [hμ, hα]
      have hα_pos : 0 < q * (q - 1) / (q + 1) :=
        div_pos (mul_pos (by linarith) (by linarith)) hq1
      have hα_q1 : q * (q - 1) / (q + 1) ≤ q - 1 := by
        rw [div_le_iff₀ hq1]; nlinarith
      have hα_p1 : q * (q - 1) / (q + 1) ≤ p - 1 := le_trans hα_q1 (by linarith)
      have h_p : p * (q * (q - 1) / (q + 1)) ≤ q * (p - 1) := by
        rw [← mul_div_assoc, div_le_iff₀ hq1]; nlinarith
      have h_pm1 : (p - 1) * (q * (q - 1) / (q + 1)) ≤ q * (p - 2) + 1 := by
        rw [← mul_div_assoc, div_le_iff₀ hq1]
        have hsq : 0 ≤ (q - 1) ^ 2 := sq_nonneg (q - 1)
        have hpq : q * q ≤ p * q := mul_le_mul_of_nonneg_right (le_of_lt h2) (by linarith)
        nlinarith
      have h_qm1 : (q - 1) * (q * (q - 1) / (q + 1)) ≤ q * (q - 2) + 1 := by
        have hsq : q * (q - 2) + 1 = (q - 1) ^ 2 := by ring
        rw [hsq, sq]
        exact mul_le_mul_of_nonneg_left hα_q1 (by linarith)
      refine ⟨hα_pos, h_p, ?_, hα_p1, hα_q1, h_pm1, h_qm1⟩
      rw [← mul_div_assoc, div_le_iff₀ hq1]; nlinarith

/-! ### Lightcone Support and Weighted-Norm Duhamel Helpers -/

theorem zero_inLightConeOn_add' {R T : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (h₁ : InLightConeOn R T f₁) (h₂ : InLightConeOn R T f₂) :
    InLightConeOn R T (fun r ↦ f₁ r + f₂ r) :=
  inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    rw [inLightConeOn_iff.mp h₁ x t ht hgt, inLightConeOn_iff.mp h₂ x t ht hgt, add_zero]

theorem zero_inLightConeOn_sub' {R T : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (h₁ : InLightConeOn R T f₁) (h₂ : InLightConeOn R T f₂) :
    InLightConeOn R T (fun r ↦ f₁ r - f₂ r) :=
  inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    rw [inLightConeOn_iff.mp h₁ x t ht hgt, inLightConeOn_iff.mp h₂ x t ht hgt, sub_zero]

theorem zero_inLightConeOn_smul' {R T : ℝ} (c : ℝ) {f : ℝ × ℝ → ℝ}
    (h : InLightConeOn R T f) : InLightConeOn R T (fun r ↦ c * f r) :=
  inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    rw [inLightConeOn_iff.mp h x t ht hgt, mul_zero]

theorem zero_inLightConeOn_abs_mul {R T a : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (h₂ : InLightConeOn R T f₂) :
    InLightConeOn R T (fun r ↦ |f₁ r| ^ a * |f₂ r|) :=
  inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    rw [inLightConeOn_iff.mp h₂ x t ht hgt, abs_zero, mul_zero]

theorem zero_inLightConeOn_mul_abs {R T a : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (h₁ : InLightConeOn R T f₁) :
    InLightConeOn R T (fun r ↦ |f₁ r| * |f₂ r| ^ a) :=
  inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    rw [inLightConeOn_iff.mp h₁ x t ht hgt, abs_zero, zero_mul]

theorem zero_inLightConeOn_abs_rpow {R T r : ℝ} (hr : 0 < r) {f : ℝ × ℝ → ℝ}
    (hf : InLightConeOn R T f) : InLightConeOn R T (fun z ↦ |f z| ^ r) :=
  inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    rw [inLightConeOn_iff.mp hf x t ht hgt, abs_zero, Real.zero_rpow (ne_of_gt hr)]

theorem zero_normFour_duhamelDt_smul_le {R T c : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (hc : 0 ≤ c) {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hgs : InLightConeOn R T g) :
    normFour R T (fun r ↦ duhamelDt (fun z ↦ c * g z) r.1 r.2) ≤
      c * normFour R T (fun r ↦ duhamelDt g r.1 r.2) := by
  have h1 : (fun r : ℝ × ℝ ↦ duhamelDt (fun z ↦ c * g z) r.1 r.2) =
      fun r ↦ c * duhamelDt g r.1 r.2 := by
    ext r; exact duhamelDt_smul c g r.1 r.2
  rw [h1]
  simpa only [abs_of_nonneg hc] using
    zero_normFour_smul_le hR hT c (continuous_duhamelDt hg).continuousOn
      (duhamelDt_inLightConeOn hgs)

theorem zero_normFour_duhamelDt_le_sum4 {R T c : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (hc : 0 ≤ c) {v g₁ g₂ g₃ g₄ : ℝ × ℝ → ℝ} (hv : Continuous v)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hg₃ : Continuous g₃) (hg₄ : Continuous g₄)
    (hs₁ : InLightConeOn R T g₁) (hs₂ : InLightConeOn R T g₂)
    (hs₃ : InLightConeOn R T g₃) (hs₄ : InLightConeOn R T g₄)
    (hn₁ : ∀ z, 0 ≤ g₁ z) (hn₂ : ∀ z, 0 ≤ g₂ z) (hn₃ : ∀ z, 0 ≤ g₃ z) (hn₄ : ∀ z, 0 ≤ g₄ z)
    (hle : ∀ x t, t ∈ Icc (0 : ℝ) T →
      |v (x, t)| ≤ c * (g₁ (x, t) + g₂ (x, t) + g₃ (x, t) + g₄ (x, t))) :
    normFour R T (fun r ↦ duhamelDt v r.1 r.2) ≤
      c * (normFour R T (fun r ↦ duhamelDt g₁ r.1 r.2) +
        normFour R T (fun r ↦ duhamelDt g₂ r.1 r.2) +
        normFour R T (fun r ↦ duhamelDt g₃ r.1 r.2) +
        normFour R T (fun r ↦ duhamelDt g₄ r.1 r.2)) := by
  have h12 : Continuous (fun z ↦ c * (g₁ z + g₂ z)) :=
    continuous_const.mul (hg₁.add hg₂)
  have h34 : Continuous (fun z ↦ c * (g₃ z + g₄ z)) :=
    continuous_const.mul (hg₃.add hg₄)
  have hs12 : InLightConeOn R T (fun z ↦ c * (g₁ z + g₂ z)) :=
    zero_inLightConeOn_smul' c (zero_inLightConeOn_add' hs₁ hs₂)
  have hs34 : InLightConeOn R T (fun z ↦ c * (g₃ z + g₄ z)) :=
    zero_inLightConeOn_smul' c (zero_inLightConeOn_add' hs₃ hs₄)
  have htop := zero_normFour_duhamelDt_le_add hR hT hv h12 h34 hs12 hs34 fun x t ht ↦ by
    have := hle x t ht
    linarith
  have ha := zero_normFour_duhamelDt_smul_le hR hT hc
    (show Continuous (fun z ↦ g₁ z + g₂ z) from hg₁.add hg₂) (zero_inLightConeOn_add' hs₁ hs₂)
  have hb := zero_normFour_duhamelDt_smul_le hR hT hc
    (show Continuous (fun z ↦ g₃ z + g₄ z) from hg₃.add hg₄) (zero_inLightConeOn_add' hs₃ hs₄)
  have ha' := zero_normFour_duhamelDt_le_add hR hT
    (show Continuous (fun z ↦ g₁ z + g₂ z) from hg₁.add hg₂) hg₁ hg₂ hs₁ hs₂
    fun x t _ ↦ by rw [abs_of_nonneg (add_nonneg (hn₁ _) (hn₂ _))]
  have hb' := zero_normFour_duhamelDt_le_add hR hT
    (show Continuous (fun z ↦ g₃ z + g₄ z) from hg₃.add hg₄) hg₃ hg₄ hs₃ hs₄
    fun x t _ ↦ by rw [abs_of_nonneg (add_nonneg (hn₃ _) (hn₄ _))]
  have ha'' := le_trans ha (mul_le_mul_of_nonneg_left ha' hc)
  have hb'' := le_trans hb (mul_le_mul_of_nonneg_left hb' hc)
  linarith

theorem zero_normFour_duhamelDt_ext_rpow1_le {b R T D : ℝ} (hR : 1 ≤ R) (hT : 0 < T)
    (hb : 0 ≤ b) (hD : 0 ≤ D) {U0 V0 : ℝ × ℝ → ℝ}
    (hV0 : Continuous V0) (hsuppV0 : InExteriorConeOn R T V0)
    (hU0_bd : ∀ x t, t ∈ Icc (0 : ℝ) T → |U0 (x, t)| ≤ D)
    (hV0_bd : normSupOn T V0 ≤ D) :
    normFour R T (fun r ↦ duhamelDt (fun z ↦ D ^ b * |V0 z|) r.1 r.2) ≤
      R * D ^ (b + 1) ∧
    ∀ z, z.2 ∈ Icc (0 : ℝ) T → |U0 z| ^ b * |V0 z| ≤ D ^ b * |V0 z| := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have hV0_1 : normFour R T (fun r ↦ duhamelDt (fun z ↦ |V0 z|) r.1 r.2) ≤
        R * normSupOn T V0 := by
      have hm := (prop_apriori_linear_m0 (p := 1) (q := 1) zero_lt_one zero_lt_one hR hT
        hV0.continuousOn hsuppV0).2.2.1
      simpa only [Real.rpow_one] using hm
    have hV0_abs_supp : InLightConeOn R T (fun z ↦ |V0 z|) :=
      abs_inLightConeOn (inExteriorConeOn_to_inLightConeOn hsuppV0)
    have hsm := zero_normFour_duhamelDt_smul_le (R := R) (by linarith) (le_of_lt hT)
      (Real.rpow_nonneg hD b) hV0.abs hV0_abs_supp
    have hD1 : D ^ b * D = D ^ (b + 1) := by
      rcases eq_or_lt_of_le hD with rfl | hDpos
      · rcases eq_or_lt_of_le hb with rfl | hbpos
        · simp
        · simp [Real.zero_rpow (ne_of_gt hbpos), Real.zero_rpow (by linarith : b + 1 ≠ 0)]
      · conv_lhs => rhs; rw [← Real.rpow_one D]
        rw [← Real.rpow_add hDpos]
    calc normFour R T (fun r ↦ duhamelDt (fun z ↦ D ^ b * |V0 z|) r.1 r.2)
        ≤ D ^ b * normFour R T (fun r ↦ duhamelDt (fun z ↦ |V0 z|) r.1 r.2) := hsm
      _ ≤ D ^ b * (R * normSupOn T V0) :=
          mul_le_mul_of_nonneg_left hV0_1 (Real.rpow_nonneg hD b)
      _ ≤ D ^ b * (R * D) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV0_bd (by linarith))
            (Real.rpow_nonneg hD b)
      _ = R * (D ^ b * D) := by ring
      _ = R * D ^ (b + 1) := by rw [hD1]
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hU0_bd z.1 z.2 hz) hb) (abs_nonneg _)

theorem zero_normThree_duhamelOp_smul_le {R T c : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (hc : 0 ≤ c) {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hgs : InLightConeOn R T g) :
    normThree R T (fun r ↦ duhamelOp (fun z ↦ c * g z) r.1 r.2) ≤
      c * normThree R T (fun r ↦ duhamelOp g r.1 r.2) := by
  have h1 : (fun r : ℝ × ℝ ↦ duhamelOp (fun z ↦ c * g z) r.1 r.2) =
      fun r ↦ c * duhamelOp g r.1 r.2 := by
    ext r; exact duhamelOp_smul c g r.1 r.2
  rw [h1]
  simpa only [abs_of_nonneg hc] using
    zero_normThree_smul_le hR hT c (continuous_duhamelOp hg).continuousOn
      (duhamelOp_inLightConeOn hgs)

theorem zero_normThree_duhamelOp_le_sum4 {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {v g₁ g₂ g₃ g₄ : ℝ × ℝ → ℝ} (hv : Continuous v)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hg₃ : Continuous g₃) (hg₄ : Continuous g₄)
    (hs₁ : InLightConeOn R T g₁) (hs₂ : InLightConeOn R T g₂)
    (hs₃ : InLightConeOn R T g₃) (hs₄ : InLightConeOn R T g₄)
    (hn₁ : ∀ z, 0 ≤ g₁ z) (hn₂ : ∀ z, 0 ≤ g₂ z) (hn₃ : ∀ z, 0 ≤ g₃ z) (hn₄ : ∀ z, 0 ≤ g₄ z)
    (hle : ∀ x t, t ∈ Icc (0 : ℝ) T →
      |v (x, t)| ≤ g₁ (x, t) + g₂ (x, t) + g₃ (x, t) + g₄ (x, t)) :
    normThree R T (fun r ↦ duhamelOp v r.1 r.2) ≤
      normThree R T (fun r ↦ duhamelOp g₁ r.1 r.2) +
        normThree R T (fun r ↦ duhamelOp g₂ r.1 r.2) +
        normThree R T (fun r ↦ duhamelOp g₃ r.1 r.2) +
        normThree R T (fun r ↦ duhamelOp g₄ r.1 r.2) := by
  have h12 : Continuous (fun z ↦ g₁ z + g₂ z) := hg₁.add hg₂
  have h34 : Continuous (fun z ↦ g₃ z + g₄ z) := hg₃.add hg₄
  have hs12 : InLightConeOn R T (fun z ↦ g₁ z + g₂ z) := zero_inLightConeOn_add' hs₁ hs₂
  have hs34 : InLightConeOn R T (fun z ↦ g₃ z + g₄ z) := zero_inLightConeOn_add' hs₃ hs₄
  have htop := zero_normThree_duhamelOp_le_add hR hT hv h12 h34 hs12 hs34 fun x t ht ↦ by
    have := hle x t ht; linarith
  have ha := zero_normThree_duhamelOp_le_add hR hT h12 hg₁ hg₂ hs₁ hs₂
    fun x t _ ↦ by rw [abs_of_nonneg (add_nonneg (hn₁ _) (hn₂ _))]
  have hb := zero_normThree_duhamelOp_le_add hR hT h34 hg₃ hg₄ hs₃ hs₄
    fun x t _ ↦ by rw [abs_of_nonneg (add_nonneg (hn₃ _) (hn₄ _))]
  linarith

theorem zero_normThree_duhamelDt_le_add {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {v g₁ g₂ : ℝ × ℝ → ℝ} (hv : Continuous v) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hs₁ : InLightConeOn R T g₁) (hs₂ : InLightConeOn R T g₂)
    (hle : ∀ x t, t ∈ Icc (0 : ℝ) T → |v (x, t)| ≤ g₁ (x, t) + g₂ (x, t)) :
    normThree R T (fun r ↦ duhamelDt v r.1 r.2) ≤
      normThree R T (fun r ↦ duhamelDt g₁ r.1 r.2) +
        normThree R T (fun r ↦ duhamelDt g₂ r.1 r.2) := by
  have hc₁ : ContinuousOn (fun r ↦ duhamelDt g₁ r.1 r.2) (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuous_duhamelDt hg₁).continuousOn
  have hc₂ : ContinuousOn (fun r ↦ duhamelDt g₂ r.1 r.2) (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuous_duhamelDt hg₂).continuousOn
  have hl₁ := duhamelDt_inLightConeOn hs₁
  have hl₂ := duhamelDt_inLightConeOn hs₂
  refine le_trans (zero_normThree_mono_abs hR hT (hc₁.add hc₂)
    (zero_inLightConeOn_add' hl₁ hl₂) fun x t ht ↦ ?_)
    (zero_normThree_add_le hR hT hc₁ hl₁ hc₂ hl₂)
  have hm := duhamelDt_mono hv.abs (show Continuous (fun p ↦ g₁ p + g₂ p) from hg₁.add hg₂)
    (x := x) ht.1 fun y s hs ↦ hle y s ⟨hs.1, le_trans hs.2 ht.2⟩
  rw [duhamelDt_add hg₁ hg₂] at hm
  exact le_trans (abs_duhamelDt_le hv ht.1) (le_trans hm (le_abs_self _))

theorem zero_normThree_duhamelDt_smul_le {R T c : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (hc : 0 ≤ c) {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hgs : InLightConeOn R T g) :
    normThree R T (fun r ↦ duhamelDt (fun z ↦ c * g z) r.1 r.2) ≤
      c * normThree R T (fun r ↦ duhamelDt g r.1 r.2) := by
  have h1 : (fun r : ℝ × ℝ ↦ duhamelDt (fun z ↦ c * g z) r.1 r.2) =
      fun r ↦ c * duhamelDt g r.1 r.2 := by
    ext r; exact duhamelDt_smul c g r.1 r.2
  rw [h1]
  simpa only [abs_of_nonneg hc] using
    zero_normThree_smul_le hR hT c (continuous_duhamelDt hg).continuousOn
      (duhamelDt_inLightConeOn hgs)

theorem zero_normThree_duhamelDt_le_sum4 {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {v g₁ g₂ g₃ g₄ : ℝ × ℝ → ℝ} (hv : Continuous v)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hg₃ : Continuous g₃) (hg₄ : Continuous g₄)
    (hs₁ : InLightConeOn R T g₁) (hs₂ : InLightConeOn R T g₂)
    (hs₃ : InLightConeOn R T g₃) (hs₄ : InLightConeOn R T g₄)
    (hn₁ : ∀ z, 0 ≤ g₁ z) (hn₂ : ∀ z, 0 ≤ g₂ z) (hn₃ : ∀ z, 0 ≤ g₃ z) (hn₄ : ∀ z, 0 ≤ g₄ z)
    (hle : ∀ x t, t ∈ Icc (0 : ℝ) T →
      |v (x, t)| ≤ g₁ (x, t) + g₂ (x, t) + g₃ (x, t) + g₄ (x, t)) :
    normThree R T (fun r ↦ duhamelDt v r.1 r.2) ≤
      normThree R T (fun r ↦ duhamelDt g₁ r.1 r.2) +
        normThree R T (fun r ↦ duhamelDt g₂ r.1 r.2) +
        normThree R T (fun r ↦ duhamelDt g₃ r.1 r.2) +
        normThree R T (fun r ↦ duhamelDt g₄ r.1 r.2) := by
  have h12 : Continuous (fun z ↦ g₁ z + g₂ z) := hg₁.add hg₂
  have h34 : Continuous (fun z ↦ g₃ z + g₄ z) := hg₃.add hg₄
  have hs12 : InLightConeOn R T (fun z ↦ g₁ z + g₂ z) := zero_inLightConeOn_add' hs₁ hs₂
  have hs34 : InLightConeOn R T (fun z ↦ g₃ z + g₄ z) := zero_inLightConeOn_add' hs₃ hs₄
  have htop := zero_normThree_duhamelDt_le_add hR hT hv h12 h34 hs12 hs34 fun x t ht ↦ by
    have := hle x t ht; linarith
  have ha := zero_normThree_duhamelDt_le_add hR hT h12 hg₁ hg₂ hs₁ hs₂
    fun x t _ ↦ by rw [abs_of_nonneg (add_nonneg (hn₁ _) (hn₂ _))]
  have hb := zero_normThree_duhamelDt_le_add hR hT h34 hg₃ hg₄ hs₃ hs₄
    fun x t _ ↦ by rw [abs_of_nonneg (add_nonneg (hn₃ _) (hn₄ _))]
  linarith

/-! ### Scaling Constants `zeroN`, `zeroK0`, and Smallness Bounds -/

/-- Combined initial-data threshold constant `N ≥ 1` for the Section 5 Picard iterates. -/
noncomputable def zeroN (A B p q R : ℝ) (f g : ℝ → ℝ) : ℝ :=
  let M := zeroDataBound R f g
  max 1 (max (2 ^ p * A * (2 * R) * M ^ p + 2 ^ q * B * (2 * R) * M ^ q)
    (A * p * (2 : ℝ) ^ (p - 1) * R * M ^ p + B * q * (2 : ℝ) ^ (q - 1) * R * M ^ q))

theorem zeroN_def (A B p q R : ℝ) (f g : ℝ → ℝ) :
    zeroN A B p q R f g =
      let M := zeroDataBound R f g
      max 1 (max (2 ^ p * A * (2 * R) * M ^ p + 2 ^ q * B * (2 * R) * M ^ q)
        (A * p * (2 : ℝ) ^ (p - 1) * R * M ^ p + B * q * (2 : ℝ) ^ (q - 1) * R * M ^ q)) := by
  unfold zeroN; rfl

theorem one_le_zeroN (A B p q R : ℝ) (f g : ℝ → ℝ) :
    1 ≤ zeroN A B p q R f g :=
  le_max_left _ _

theorem zeroN_m0_ge (A B p q R : ℝ) (f g : ℝ → ℝ) :
    2 ^ p * A * (2 * R) * (zeroDataBound R f g) ^ p +
      2 ^ q * B * (2 * R) * (zeroDataBound R f g) ^ q ≤ zeroN A B p q R f g :=
  le_trans (le_max_left _ _) (le_max_right _ _)

theorem zeroN_dx_ge (A B p q R : ℝ) (f g : ℝ → ℝ) :
    A * p * (2 : ℝ) ^ (p - 1) * R * (zeroDataBound R f g) ^ p +
      B * q * (2 : ℝ) ^ (q - 1) * R * (zeroDataBound R f g) ^ q ≤ zeroN A B p q R f g :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Combined `(T + R)^p` contraction coefficient in the zero-mass iteration. -/
noncomputable def zeroLp (A p R C N : ℝ) : ℝ :=
  2 ^ p * A * C * (3 : ℝ) ^ p * N ^ (p - 1) +
    3 * (A * p * (2 : ℝ) ^ (p - 1) * (1 + R * 2 ^ p) * (3 : ℝ) ^ p * N ^ (p - 1)) +
    16 * (p * A * (2 : ℝ) ^ (p - 1) * (1 + 2 * R * 2 ^ p) * (3 : ℝ) ^ (p - 1) * N ^ (p - 1))

theorem zeroLp_def (A p R C N : ℝ) :
    zeroLp A p R C N =
      2 ^ p * A * C * (3 : ℝ) ^ p * N ^ (p - 1) +
        3 * (A * p * (2 : ℝ) ^ (p - 1) * (1 + R * 2 ^ p) * (3 : ℝ) ^ p * N ^ (p - 1)) +
        16 * (p * A * (2 : ℝ) ^ (p - 1) * (1 + 2 * R * 2 ^ p) *
          (3 : ℝ) ^ (p - 1) * N ^ (p - 1)) := by
  unfold zeroLp; rfl

/-- Combined `(T + R)^{q+1}` contraction coefficient in the zero-mass iteration. -/
noncomputable def zeroLq1 (B q C N : ℝ) : ℝ :=
  2 ^ q * B * C * (3 : ℝ) ^ q * N ^ (q - 1) +
    3 * (B * q * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ q * N ^ (q - 1)) +
    16 * (q * B * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ (q - 1) * N ^ (q - 1))

theorem zeroLq1_def (B q C N : ℝ) :
    zeroLq1 B q C N =
      2 ^ q * B * C * (3 : ℝ) ^ q * N ^ (q - 1) +
        3 * (B * q * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ q * N ^ (q - 1)) +
        16 * (q * B * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ (q - 1) * N ^ (q - 1)) := by
  unfold zeroLq1; rfl

/-- Combined linear `(T + R)` coefficient for the `p`-nonlinearity in the zero-mass iteration. -/
noncomputable def zeroL1p (A p R M : ℝ) : ℝ :=
  3 * (A * p * (2 : ℝ) ^ (p - 1) * (2 * R) * M ^ (p - 1) * 3) +
    16 * (p * A * (2 : ℝ) ^ (p - 1) * (4 * R) * M ^ (p - 1))

theorem zeroL1p_def (A p R M : ℝ) :
    zeroL1p A p R M =
      3 * (A * p * (2 : ℝ) ^ (p - 1) * (2 * R) * M ^ (p - 1) * 3) +
        16 * (p * A * (2 : ℝ) ^ (p - 1) * (4 * R) * M ^ (p - 1)) := by
  unfold zeroL1p; rfl

/-- Combined linear `(T + R)` coefficient for the `q`-nonlinearity in the zero-mass iteration. -/
noncomputable def zeroL1q (B q R M : ℝ) : ℝ :=
  3 * (B * q * (2 : ℝ) ^ (q - 1) * (2 * R) * M ^ (q - 1) * 3) +
    16 * (q * B * (2 : ℝ) ^ (q - 1) * (4 * R) * M ^ (q - 1))

theorem zeroL1q_def (B q R M : ℝ) :
    zeroL1q B q R M =
      3 * (B * q * (2 : ℝ) ^ (q - 1) * (2 * R) * M ^ (q - 1) * 3) +
        16 * (q * B * (2 : ℝ) ^ (q - 1) * (4 * R) * M ^ (q - 1)) := by
  unfold zeroL1q; rfl

/-- Exterior-cone `(T + R)^{p-1}` coefficient for `(W_j)_x` bounds. -/
noncomputable def zeroLpm1 (A p R M N : ℝ) : ℝ :=
  3 * (A * p * (2 : ℝ) ^ (p - 1) * (R * (2 : ℝ) ^ (p - 1)) *
    M * (3 : ℝ) ^ (p - 1) * N ^ (p - 2))

theorem zeroLpm1_def (A p R M N : ℝ) :
    zeroLpm1 A p R M N =
      3 * (A * p * (2 : ℝ) ^ (p - 1) * (R * (2 : ℝ) ^ (p - 1)) *
        M * (3 : ℝ) ^ (p - 1) * N ^ (p - 2)) := by
  unfold zeroLpm1; rfl

/-- Exterior-cone `(T + R)^{q-1}` coefficient for `(W_j)_x` bounds. -/
noncomputable def zeroLqm1 (B q R M N : ℝ) : ℝ :=
  3 * (B * q * (2 : ℝ) ^ (q - 1) * (R * (2 : ℝ) ^ (q - 1)) *
    M * (3 : ℝ) ^ (q - 1) * N ^ (q - 2))

theorem zeroLqm1_def (B q R M N : ℝ) :
    zeroLqm1 B q R M N =
      3 * (B * q * (2 : ℝ) ^ (q - 1) * (R * (2 : ℝ) ^ (q - 1)) *
        M * (3 : ℝ) ^ (q - 1) * N ^ (q - 2)) := by
  unfold zeroLqm1; rfl

/-- Master lifespan-scaling constant `K₀ ≥ 1` for the Section 5 contraction argument. -/
noncomputable def zeroK0 (A B p q R C : ℝ) (f g : ℝ → ℝ) : ℝ :=
  let M := zeroDataBound R f g
  let N := zeroN A B p q R f g
  1 + (zeroLp A p R C N) ^ (1 / p) + (zeroLq1 B q C N) ^ (1 / (q + 1)) +
    zeroL1p A p R M + zeroL1q B q R M +
    (zeroLpm1 A p R M N) ^ (1 / (p - 1)) + (zeroLqm1 B q R M N) ^ (1 / (q - 1))

theorem zeroK0_def (A B p q R C : ℝ) (f g : ℝ → ℝ) :
    zeroK0 A B p q R C f g =
      let M := zeroDataBound R f g
      let N := zeroN A B p q R f g
      1 + (zeroLp A p R C N) ^ (1 / p) + (zeroLq1 B q C N) ^ (1 / (q + 1)) +
        zeroL1p A p R M + zeroL1q B q R M +
        (zeroLpm1 A p R M N) ^ (1 / (p - 1)) + (zeroLqm1 B q R M N) ^ (1 / (q - 1)) := by
  unfold zeroK0; rfl

/-- Master inequalities satisfied by `zeroK0` against all six Section 5 scaling coefficients. -/
theorem zeroK0_bounds {A B p q R C : ℝ} {f g : ℝ → ℝ} (hA : 0 < A) (hB : 0 < B)
    (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) (hC : 0 < C) :
    let M := zeroDataBound R f g
    let N := zeroN A B p q R f g
    let K₀ := zeroK0 A B p q R C f g
    1 ≤ K₀ ∧
    zeroLp A p R C N * (K₀⁻¹) ^ p ≤ 1 ∧
    zeroLq1 B q C N * (K₀⁻¹) ^ (q + 1) ≤ 1 ∧
    zeroL1p A p R M * K₀⁻¹ ≤ 1 ∧
    zeroL1q B q R M * K₀⁻¹ ≤ 1 ∧
    zeroLpm1 A p R M N * (K₀⁻¹) ^ (p - 1) ≤ 1 ∧
    zeroLqm1 B q R M N * (K₀⁻¹) ^ (q - 1) ≤ 1 := by
  intro M N K₀
  have hM : 1 ≤ M := one_le_zeroDataBound (by linarith) f g
  have hN : 1 ≤ N := one_le_zeroN A B p q R f g
  have hLp_nn : 0 ≤ zeroLp A p R C N := by unfold zeroLp; positivity
  have hLq1_nn : 0 ≤ zeroLq1 B q C N := by unfold zeroLq1; positivity
  have hL1p_nn : 0 ≤ zeroL1p A p R M := by unfold zeroL1p; positivity
  have hL1q_nn : 0 ≤ zeroL1q B q R M := by unfold zeroL1q; positivity
  have hLpm1_nn : 0 ≤ zeroLpm1 A p R M N := by unfold zeroLpm1; positivity
  have hLqm1_nn : 0 ≤ zeroLqm1 B q R M N := by unfold zeroLqm1; positivity
  have hK1 : 1 ≤ K₀ := by
    dsimp only [K₀, zeroK0]
    have ha := Real.rpow_nonneg hLp_nn (1 / p)
    have hb := Real.rpow_nonneg hLq1_nn (1 / (q + 1))
    have hc := Real.rpow_nonneg hLpm1_nn (1 / (p - 1))
    have hd := Real.rpow_nonneg hLqm1_nn (1 / (q - 1))
    linarith
  have hKpos : 0 < K₀ := by linarith
  refine ⟨hK1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine const_mul_inv_rpow_le hLp_nn zero_lt_one (by linarith) ?_ hKpos
    rw [div_one]; dsimp only [K₀, zeroK0]
    linarith [Real.rpow_nonneg hLq1_nn (1 / (q + 1)), Real.rpow_nonneg hLpm1_nn (1 / (p - 1)),
      Real.rpow_nonneg hLqm1_nn (1 / (q - 1))]
  · refine const_mul_inv_rpow_le hLq1_nn zero_lt_one (by linarith) ?_ hKpos
    rw [div_one]; dsimp only [K₀, zeroK0]
    linarith [Real.rpow_nonneg hLp_nn (1 / p), Real.rpow_nonneg hLpm1_nn (1 / (p - 1)),
      Real.rpow_nonneg hLqm1_nn (1 / (q - 1))]
  · have hle : zeroL1p A p R M ≤ K₀ := by
      dsimp only [K₀, zeroK0]
      linarith [Real.rpow_nonneg hLp_nn (1 / p), Real.rpow_nonneg hLq1_nn (1 / (q + 1)),
        Real.rpow_nonneg hLpm1_nn (1 / (p - 1)), Real.rpow_nonneg hLqm1_nn (1 / (q - 1))]
    rw [← div_eq_mul_inv, div_le_one hKpos]; exact hle
  · have hle : zeroL1q B q R M ≤ K₀ := by
      dsimp only [K₀, zeroK0]
      linarith [Real.rpow_nonneg hLp_nn (1 / p), Real.rpow_nonneg hLq1_nn (1 / (q + 1)),
        Real.rpow_nonneg hLpm1_nn (1 / (p - 1)), Real.rpow_nonneg hLqm1_nn (1 / (q - 1))]
    rw [← div_eq_mul_inv, div_le_one hKpos]; exact hle
  · refine const_mul_inv_rpow_le hLpm1_nn zero_lt_one (by linarith) ?_ hKpos
    rw [div_one]; dsimp only [K₀, zeroK0]
    linarith [Real.rpow_nonneg hLp_nn (1 / p), Real.rpow_nonneg hLq1_nn (1 / (q + 1)),
      Real.rpow_nonneg hLqm1_nn (1 / (q - 1))]
  · refine const_mul_inv_rpow_le hLqm1_nn zero_lt_one (by linarith) ?_ hKpos
    rw [div_one]; dsimp only [K₀, zeroK0]
    linarith [Real.rpow_nonneg hLp_nn (1 / p), Real.rpow_nonneg hLq1_nn (1 / (q + 1)),
      Real.rpow_nonneg hLpm1_nn (1 / (p - 1))]

theorem zeroK0_pos {A B p q R C : ℝ} {f g : ℝ → ℝ} (hA : 0 < A) (hB : 0 < B)
    (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) (hC : 0 < C) :
    0 < zeroK0 A B p q R C f g :=
  lt_of_lt_of_le zero_lt_one (zeroK0_bounds hA hB hp hq hR hC).1

/-- Twelve smallness inequalities used across `zero_iterate_bounds`, `zero_diff_UW_Ux`, and
`zero_diff_Wx` under the Section 5 lifespan condition `T + R ≤ K₀⁻¹ * ε ^ (-α)`. -/
theorem zero_scaled_smallness {A B p q R C ε T : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) (hC : 0 < C)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 0 < T)
    (hTR_bd : T + R ≤ (zeroK0 A B p q R C f g)⁻¹ *
      ε ^ (-(if p ≤ (q + 1) / 2 then p - 1
             else if p ≤ q then p * (q - 1) / (q + 1)
             else q * (q - 1) / (q + 1)))) :
    let M := zeroDataBound R f g
    let N := zeroN A B p q R f g
    let μ := min p q
    (2 ^ p * A * C * (3 : ℝ) ^ p * N ^ (p - 1)) * (ε ^ (μ * (p - 1)) * (T + R) ^ p) ≤ 1 ∧
    3 * (A * p * (2 : ℝ) ^ (p - 1) * (1 + R * 2 ^ p) * (3 : ℝ) ^ p * N ^ (p - 1)) *
      (ε ^ (μ * (p - 1)) * (T + R) ^ p) ≤ 1 ∧
    16 * (p * A * (2 : ℝ) ^ (p - 1) * (1 + 2 * R * 2 ^ p) * (3 : ℝ) ^ (p - 1) * N ^ (p - 1)) *
      (ε ^ (μ * (p - 1)) * (T + R) ^ p) ≤ 1 ∧
    (2 ^ q * B * C * (3 : ℝ) ^ q * N ^ (q - 1)) * (ε ^ (μ * (q - 1)) * (T + R) ^ (q + 1)) ≤ 1 ∧
    3 * (B * q * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ q * N ^ (q - 1)) *
      (ε ^ (μ * (q - 1)) * (T + R) ^ (q + 1)) ≤ 1 ∧
    16 * (q * B * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ (q - 1) * N ^ (q - 1)) *
      (ε ^ (μ * (q - 1)) * (T + R) ^ (q + 1)) ≤ 1 ∧
    3 * (A * p * (2 : ℝ) ^ (p - 1) * (2 * R) * M ^ (p - 1) * 3) * (ε ^ (p - 1) * (T + R)) ≤ 1 ∧
    16 * (p * A * (2 : ℝ) ^ (p - 1) * (4 * R) * M ^ (p - 1)) * (ε ^ (p - 1) * (T + R)) ≤ 1 ∧
    3 * (B * q * (2 : ℝ) ^ (q - 1) * (2 * R) * M ^ (q - 1) * 3) * (ε ^ (q - 1) * (T + R)) ≤ 1 ∧
    16 * (q * B * (2 : ℝ) ^ (q - 1) * (4 * R) * M ^ (q - 1)) * (ε ^ (q - 1) * (T + R)) ≤ 1 ∧
    3 * (A * p * (2 : ℝ) ^ (p - 1) * (R * (2 : ℝ) ^ (p - 1)) * M * (3 : ℝ) ^ (p - 1) *
      N ^ (p - 2)) * (ε ^ (μ * (p - 2) + 1) * (T + R) ^ (p - 1)) ≤ 1 ∧
    3 * (B * q * (2 : ℝ) ^ (q - 1) * (R * (2 : ℝ) ^ (q - 1)) * M * (3 : ℝ) ^ (q - 1) *
      N ^ (q - 2)) * (ε ^ (μ * (q - 2) + 1) * (T + R) ^ (q - 1)) ≤ 1 := by
  intro M N μ
  set K₀ := zeroK0 A B p q R C f g
  set α := if p ≤ (q + 1) / 2 then p - 1
    else if p ≤ q then p * (q - 1) / (q + 1)
    else q * (q - 1) / (q + 1)
  obtain ⟨_, hexp_p, hexp_q1, hexp_p1, hexp_q1', hexp_pm1, hexp_qm1⟩ :=
    zero_exponent_ineqs hp hq
  obtain ⟨hK1, hKp, hKq1, hK1p, hK1q, hKpm1, hKqm1⟩ :=
    zeroK0_bounds (f := f) (g := g) hA hB hp hq hR hC
  have hKpos : 0 < K₀ := by linarith
  have hTR0 : 0 ≤ T + R := by linarith
  have hM : 1 ≤ M := one_le_zeroDataBound (by linarith) f g
  have hN : 1 ≤ N := one_le_zeroN A B p q R f g
  have hp_bd : ε ^ (μ * (p - 1)) * (T + R) ^ p ≤ (K₀⁻¹) ^ p :=
    rpow_mul_TR_rpow_le hε0 hε1 hTR0 hKpos (by linarith) hTR_bd hexp_p
  have hq1_bd : ε ^ (μ * (q - 1)) * (T + R) ^ (q + 1) ≤ (K₀⁻¹) ^ (q + 1) :=
    rpow_mul_TR_rpow_le hε0 hε1 hTR0 hKpos (by linarith) hTR_bd hexp_q1
  have h1p_bd : ε ^ (p - 1) * (T + R) ≤ K₀⁻¹ := by
    have h := rpow_mul_TR_rpow_le hε0 hε1 hTR0 hKpos zero_le_one hTR_bd
      (by simpa only [one_mul] using hexp_p1)
    simpa only [Real.rpow_one] using h
  have h1q_bd : ε ^ (q - 1) * (T + R) ≤ K₀⁻¹ := by
    have h := rpow_mul_TR_rpow_le hε0 hε1 hTR0 hKpos zero_le_one hTR_bd
      (by simpa only [one_mul] using hexp_q1')
    simpa only [Real.rpow_one] using h
  have hpm1_bd : ε ^ (μ * (p - 2) + 1) * (T + R) ^ (p - 1) ≤ (K₀⁻¹) ^ (p - 1) :=
    rpow_mul_TR_rpow_le hε0 hε1 hTR0 hKpos (by linarith) hTR_bd hexp_pm1
  have hqm1_bd : ε ^ (μ * (q - 2) + 1) * (T + R) ^ (q - 1) ≤ (K₀⁻¹) ^ (q - 1) :=
    rpow_mul_TR_rpow_le hε0 hε1 hTR0 hKpos (by linarith) hTR_bd hexp_qm1
  have hLp_sub1 : 2 ^ p * A * C * (3 : ℝ) ^ p * N ^ (p - 1) ≤ zeroLp A p R C N := by
    unfold zeroLp
    have : 0 ≤ 3 * (A * p * (2 : ℝ) ^ (p - 1) * (1 + R * 2 ^ p) * (3 : ℝ) ^ p *
        N ^ (p - 1)) + 16 * (p * A * (2 : ℝ) ^ (p - 1) * (1 + 2 * R * 2 ^ p) * (3 : ℝ) ^ (p - 1) *
        N ^ (p - 1)) := by positivity
    linarith
  have hLp_sub2 :
      3 * (A * p * (2 : ℝ) ^ (p - 1) * (1 + R * 2 ^ p) * (3 : ℝ) ^ p * N ^ (p - 1)) ≤
        zeroLp A p R C N := by
    unfold zeroLp
    have : 0 ≤ 2 ^ p * A * C * (3 : ℝ) ^ p * N ^ (p - 1) := by positivity
    have : 0 ≤ 16 * (p * A * (2 : ℝ) ^ (p - 1) * (1 + 2 * R * 2 ^ p) * (3 : ℝ) ^ (p - 1) *
        N ^ (p - 1)) := by positivity
    linarith
  have hLp_sub3 :
      16 * (p * A * (2 : ℝ) ^ (p - 1) * (1 + 2 * R * 2 ^ p) * (3 : ℝ) ^ (p - 1) * N ^ (p - 1)) ≤
        zeroLp A p R C N := by
    unfold zeroLp
    have : 0 ≤ 2 ^ p * A * C * (3 : ℝ) ^ p * N ^ (p - 1) +
        3 * (A * p * (2 : ℝ) ^ (p - 1) * (1 + R * 2 ^ p) * (3 : ℝ) ^ p *
          N ^ (p - 1)) := by positivity
    linarith
  have hLq1_sub1 : 2 ^ q * B * C * (3 : ℝ) ^ q * N ^ (q - 1) ≤ zeroLq1 B q C N := by
    unfold zeroLq1
    have : 0 ≤ 3 * (B * q * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ q *
        N ^ (q - 1)) + 16 * (q * B * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ (q - 1) *
        N ^ (q - 1)) := by positivity
    linarith
  have hLq1_sub2 :
      3 * (B * q * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ q * N ^ (q - 1)) ≤
        zeroLq1 B q C N := by
    unfold zeroLq1
    have : 0 ≤ 2 ^ q * B * C * (3 : ℝ) ^ q * N ^ (q - 1) := by positivity
    have : 0 ≤ 16 * (q * B * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ (q - 1) *
        N ^ (q - 1)) := by positivity
    linarith
  have hLq1_sub3 :
      16 * (q * B * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ (q - 1) * N ^ (q - 1)) ≤
        zeroLq1 B q C N := by
    unfold zeroLq1
    have : 0 ≤ 2 ^ q * B * C * (3 : ℝ) ^ q * N ^ (q - 1) +
        3 * (B * q * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ q * N ^ (q - 1)) := by positivity
    linarith
  have hL1p_sub1 : 3 * (A * p * (2 : ℝ) ^ (p - 1) * (2 * R) * M ^ (p - 1) * 3) ≤
      zeroL1p A p R M := by
    unfold zeroL1p
    have : 0 ≤ 16 * (p * A * (2 : ℝ) ^ (p - 1) * (4 * R) * M ^ (p - 1)) := by positivity
    linarith
  have hL1p_sub2 : 16 * (p * A * (2 : ℝ) ^ (p - 1) * (4 * R) * M ^ (p - 1)) ≤
      zeroL1p A p R M := by
    unfold zeroL1p
    have : 0 ≤ 3 * (A * p * (2 : ℝ) ^ (p - 1) * (2 * R) * M ^ (p - 1) * 3) := by positivity
    linarith
  have hL1q_sub1 : 3 * (B * q * (2 : ℝ) ^ (q - 1) * (2 * R) * M ^ (q - 1) * 3) ≤
      zeroL1q B q R M := by
    unfold zeroL1q
    have : 0 ≤ 16 * (q * B * (2 : ℝ) ^ (q - 1) * (4 * R) * M ^ (q - 1)) := by positivity
    linarith
  have hL1q_sub2 : 16 * (q * B * (2 : ℝ) ^ (q - 1) * (4 * R) * M ^ (q - 1)) ≤
      zeroL1q B q R M := by
    unfold zeroL1q
    have : 0 ≤ 3 * (B * q * (2 : ℝ) ^ (q - 1) * (2 * R) * M ^ (q - 1) * 3) := by positivity
    linarith
  have hLp_nn : 0 ≤ zeroLp A p R C N := by unfold zeroLp; positivity
  have hLq1_nn : 0 ≤ zeroLq1 B q C N := by unfold zeroLq1; positivity
  have hL1p_nn : 0 ≤ zeroL1p A p R M := by unfold zeroL1p; positivity
  have hL1q_nn : 0 ≤ zeroL1q B q R M := by unfold zeroL1q; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (mul_le_mul hLp_sub1 hp_bd (by positivity) hLp_nn) hKp
  · exact le_trans (mul_le_mul hLp_sub2 hp_bd (by positivity) hLp_nn) hKp
  · exact le_trans (mul_le_mul hLp_sub3 hp_bd (by positivity) hLp_nn) hKp
  · exact le_trans (mul_le_mul hLq1_sub1 hq1_bd (by positivity) hLq1_nn) hKq1
  · exact le_trans (mul_le_mul hLq1_sub2 hq1_bd (by positivity) hLq1_nn) hKq1
  · exact le_trans (mul_le_mul hLq1_sub3 hq1_bd (by positivity) hLq1_nn) hKq1
  · exact le_trans (mul_le_mul hL1p_sub1 h1p_bd (by positivity) hL1p_nn) hK1p
  · exact le_trans (mul_le_mul hL1p_sub2 h1p_bd (by positivity) hL1p_nn) hK1p
  · exact le_trans (mul_le_mul hL1q_sub1 h1q_bd (by positivity) hL1q_nn) hK1q
  · exact le_trans (mul_le_mul hL1q_sub2 h1q_bd (by positivity) hL1q_nn) hK1q
  · exact le_trans (mul_le_mul_of_nonneg_left hpm1_bd (by positivity)) hKpm1
  · exact le_trans (mul_le_mul_of_nonneg_left hqm1_bd (by positivity)) hKqm1

end

end Papers.arxiv_2205_07198
