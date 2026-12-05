module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Na Sirendaoreji, "A method for constructing
   Weierstrass elliptic function solutions and their degenerated solutions of the mKdV
   equation", arXiv:2210.03302 (v1), https://arxiv.org/abs/2210.03302. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03302.MkdVEquation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 3 Case (2): Weierstrass and Degenerate mKdV Solutions

This module formalizes Section 3 Case (2) (–, `SD40.tex:308-375`)
and the parameter instances of Figures 2(a)–(b) and 3(a)–(b) (`SD40.tex:560-561, 575-577`) of
`arXiv:2210.03302v1`, using standard Lean axioms only.

## Main declarations

- `mkdvCase2_params_satisfy_system`: verification that the Case (2) parameter solution
  annihilates all seven algebraic equations of
  `mkdvODE_of_projectiveRiccati_poly`.
- `mkdvCase2_g₂_eq`, `mkdvCase2_g₃_eq`: degenerate Weierstrass invariants.
- `mkdvCase2_weierstrassProfile`, `mkdvCase2_weierstrass`: Weierstrass traveling-wave solution,
  with ansatz equivalence, ODE, and PDE verification.
- `mkdvCase2_u1`–`mkdvCase2_u4` (and `*_profile`): the four degenerate solitary-like and periodic
  solutions `u₁⁽²⁾`, `u₂⁽²⁾`, `u₃⁽²⁾`, `u₄⁽²⁾` obtained via the conversion formulas
  (–) with `θ = -16 ω / (9 β)`. For `u₂⁽²⁾`, `u₃⁽²⁾`, and `u₄⁽²⁾`,
  isolated removable singularities of the degenerate Weierstrass substitution are bridged by
  `C³`-continuity and density to prove global ODE and PDE validity on `ℝ` and `ℝ × ℝ`, together
  with exact periodicity of `u₃⁽²⁾` and `u₄⁽²⁾`.
- `mkdvCase2_fig2a_nonvacuity`, `mkdvCase2_fig2b_nonvacuity`, `mkdvCase2_fig3a_nonvacuity`,
  `mkdvCase2_fig3b_nonvacuity`: unconditional non-vacuity and non-constancy witnesses.

## Source correspondence

-  (`SD40.tex:312-333`): `mkdvCase2_params_satisfy_system`.
- – (`SD40.tex:337-346`): `mkdvCase2_g₂_eq`, `mkdvCase2_g₃_eq`,
  `mkdvCase2_weierstrassProfile`, `mkdvCase2_weierstrass`,
  `mkdvCase2_weierstrassProfile_eq_ansatz`, `mkdvCase2_weierstrass_isMKdVTravelingWaveODE`,
  `mkdvCase2_weierstrass_isMKdVPDE`.
- `u₁⁽²⁾`–`u₄⁽²⁾` (`SD40.tex:351-375`): `mkdvCase2_u1`–`mkdvCase2_u4` and associated theorems.
- Figures 2(a)–(b), 3(a)–(b) (`SD40.tex:560-561, 575-577`): `mkdvCase2_fig2a_nonvacuity`,
  `mkdvCase2_fig2b_nonvacuity`, `mkdvCase2_fig3a_nonvacuity`, `mkdvCase2_fig3b_nonvacuity`.

## Formalization notes

- In  (`SD40.tex:345`), the second invariant is printed as
  `g_2 = 512 ω³ / (19683 β³)`, a minor typographical repetition of the symbol `g_2` for `g_3`.
-/

public section

namespace Papers.arxiv_2210_03302

private lemma isMKdVTravelingWaveODE_congr₂ {α β ω : ℝ} {φ₁ φ₂ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (heq : Set.EqOn φ₁ φ₂ s) (h₁ : IsMKdVTravelingWaveODE α β ω φ₁ s) :
    IsMKdVTravelingWaveODE α β ω φ₂ s := by
  have hev0 : ∀ ξ ∈ s, φ₁ =ᶠ[nhds ξ] φ₂ := fun ξ hξ ↦
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hξ, heq⟩
  have hev1 : ∀ ξ ∈ s, deriv φ₁ =ᶠ[nhds ξ] deriv φ₂ := fun ξ hξ ↦ by
    filter_upwards [hs.mem_nhds hξ] with x hx using (hev0 x hx).deriv_eq
  have hev2 : ∀ ξ ∈ s, deriv (deriv φ₁) =ᶠ[nhds ξ] deriv (deriv φ₂) := fun ξ hξ ↦ by
    filter_upwards [hs.mem_nhds hξ] with x hx using (hev1 x hx).deriv_eq
  refine
    { differentiableOn := fun ξ hξ ↦
        ((h₁.differentiableOn.differentiableAt (hs.mem_nhds hξ)).congr_of_eventuallyEq
          (hev0 ξ hξ).symm).differentiableWithinAt
      differentiableOn_deriv := fun ξ hξ ↦
        ((h₁.differentiableOn_deriv.differentiableAt (hs.mem_nhds hξ)).congr_of_eventuallyEq
          (hev1 ξ hξ).symm).differentiableWithinAt
      differentiableOn_deriv2 := fun ξ hξ ↦
        ((h₁.differentiableOn_deriv2.differentiableAt (hs.mem_nhds hξ)).congr_of_eventuallyEq
          (hev2 ξ hξ).symm).differentiableWithinAt
      ode := fun ξ hξ ↦ ?_ }
  have h0 : φ₂ ξ = φ₁ ξ := (heq hξ).symm
  have h1 : deriv φ₂ ξ = deriv φ₁ ξ := (hev0 ξ hξ).deriv_eq.symm
  have h3 : deriv3 φ₂ ξ = deriv3 φ₁ ξ := by
    rw [deriv3_def, deriv3_def]
    exact (hev2 ξ hξ).deriv_eq.symm
  rw [h0, h1, h3]
  exact h₁.ode ξ hξ

private lemma isMKdVTravelingWaveODE_of_dense {α β ω : ℝ} {φ : ℝ → ℝ} {U : Set ℝ}
    (hφ : ContDiff ℝ 3 φ) (hU : Dense U) (hODE : IsMKdVTravelingWaveODE α β ω φ U) :
    IsMKdVTravelingWaveODE α β ω φ Set.univ := by
  have h01 : Differentiable ℝ φ ∧ ContDiff ℝ 2 (deriv φ) := by
    have h := (contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hφ
    exact ⟨h.1, h.2.2⟩
  have h12 : Differentiable ℝ (deriv φ) ∧ ContDiff ℝ 1 (deriv (deriv φ)) := by
    have h := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp h01.2
    exact ⟨h.1, h.2.2⟩
  have h23 : Differentiable ℝ (deriv (deriv φ)) ∧ ContDiff ℝ 0 (deriv (deriv (deriv φ))) := by
    have h := (contDiff_succ_iff_deriv (n := (0 : ℕ))).mp h12.2
    exact ⟨h.1, h.2.2⟩
  have hcont0 : Continuous φ := h01.1.continuous
  have hcont1 : Continuous (deriv φ) := h12.1.continuous
  have hcont3 : Continuous (deriv3 φ) := by
    have hfn : deriv3 φ = deriv (deriv (deriv φ)) := funext fun ξ ↦ deriv3_def φ ξ
    rw [hfn]
    exact h23.2.continuous
  have hres_cont :
      Continuous (fun ξ ↦ -ω * deriv φ ξ + α * φ ξ ^ 2 * deriv φ ξ + β * deriv3 φ ξ) :=
    ((continuous_const.mul hcont1).add
      ((continuous_const.mul (hcont0.pow 2)).mul hcont1)).add (continuous_const.mul hcont3)
  have hres_eq : (fun ξ ↦ -ω * deriv φ ξ + α * φ ξ ^ 2 * deriv φ ξ + β * deriv3 φ ξ) =
      fun _ ↦ (0 : ℝ) :=
    hres_cont.ext_on hU continuous_const fun ξ hξ ↦ hODE.ode ξ hξ
  refine
    { differentiableOn := h01.1.differentiableOn
      differentiableOn_deriv := h12.1.differentiableOn
      differentiableOn_deriv2 := h23.1.differentiableOn
      ode := fun ξ _ ↦ congrFun hres_eq ξ }

private lemma dense_cos_mul_ne_zero {k : ℝ} (hk : 0 < k) :
    Dense {ξ : ℝ | Real.cos (k * ξ) ≠ 0} := by
  rw [Metric.dense_iff]
  intro x r hr
  by_cases hcx : Real.cos (k * x) = 0
  · set δ : ℝ := min (r / 2) (Real.pi / (4 * k))
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (div_pos Real.pi_pos (by positivity))
    have hδ_lt : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hkδ_pos : 0 < k * δ := mul_pos hk hδ_pos
    have hkδ_le : k * δ ≤ Real.pi / 4 := by
      have hle : δ ≤ Real.pi / (4 * k) := min_le_right _ _
      calc
        k * δ ≤ k * (Real.pi / (4 * k)) := mul_le_mul_of_nonneg_left hle hk.le
        _ = Real.pi / 4 := by field_simp [hk.ne']
    have hkδ_lt_pi : k * δ < Real.pi := by linarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (k * δ) := Real.sin_pos_of_pos_of_lt_pi hkδ_pos hkδ_lt_pi
    have hsinx_ne : Real.sin (k * x) ≠ 0 := by
      intro h0
      have h1 := Real.sin_sq_add_cos_sq (k * x)
      rw [h0, hcx] at h1
      norm_num at h1
    refine ⟨x + δ, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      simp only [add_sub_cancel_left, abs_of_pos hδ_pos]
      exact hδ_lt
    · change Real.cos (k * (x + δ)) ≠ 0
      have hadd : k * (x + δ) = k * x + k * δ := by ring
      rw [hadd, Real.cos_add, hcx]
      simp only [zero_mul, zero_sub, neg_ne_zero]
      exact mul_ne_zero hsinx_ne hsin_pos.ne'
  · exact ⟨x, Metric.mem_ball_self hr, hcx⟩

private lemma dense_sin_mul_ne_zero {k : ℝ} (hk : 0 < k) :
    Dense {ξ : ℝ | Real.sin (k * ξ) ≠ 0} := by
  rw [Metric.dense_iff]
  intro x r hr
  by_cases hsx : Real.sin (k * x) = 0
  · set δ : ℝ := min (r / 2) (Real.pi / (4 * k))
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (div_pos Real.pi_pos (by positivity))
    have hδ_lt : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hkδ_pos : 0 < k * δ := mul_pos hk hδ_pos
    have hkδ_le : k * δ ≤ Real.pi / 4 := by
      have hle : δ ≤ Real.pi / (4 * k) := min_le_right _ _
      calc
        k * δ ≤ k * (Real.pi / (4 * k)) := mul_le_mul_of_nonneg_left hle hk.le
        _ = Real.pi / 4 := by field_simp [hk.ne']
    have hkδ_lt_pi : k * δ < Real.pi := by linarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (k * δ) := Real.sin_pos_of_pos_of_lt_pi hkδ_pos hkδ_lt_pi
    have hcosx_ne : Real.cos (k * x) ≠ 0 := by
      intro h0
      have h1 := Real.sin_sq_add_cos_sq (k * x)
      rw [hsx, h0] at h1
      norm_num at h1
    refine ⟨x + δ, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      simp only [add_sub_cancel_left, abs_of_pos hδ_pos]
      exact hδ_lt
    · change Real.sin (k * (x + δ)) ≠ 0
      have hadd : k * (x + δ) = k * x + k * δ := by ring
      rw [hadd, Real.sin_add, hsx]
      simp only [zero_mul, zero_add]
      exact mul_ne_zero hcosx_ne hsin_pos.ne'
  · exact ⟨x, Metric.mem_ball_self hr, hsx⟩

private lemma dense_ne_zero : Dense {ξ : ℝ | ξ ≠ 0} := by
  rw [Metric.dense_iff]
  intro x r hr
  by_cases hx : x = 0
  · refine ⟨r / 2, ?_, (half_pos hr).ne'⟩
    rw [hx, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  · exact ⟨x, Metric.mem_ball_self hr, hx⟩

private lemma div_pos_of_mul_pos {a b : ℝ} (hab : 0 < a * b) : 0 < b / a := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab.ne'
  rcases lt_or_gt_of_ne ha with h | h
  · exact div_pos_of_neg_of_neg (by nlinarith) h
  · exact div_pos (by nlinarith) h

private lemma neg_div_pos_of_mul_neg {a b : ℝ} (hab : a * b < 0) : 0 < -b / a := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab.ne
  rcases lt_or_gt_of_ne ha with h | h
  · exact div_pos_of_neg_of_neg (by nlinarith) h
  · exact div_pos (by nlinarith) h

private lemma sqrt_case2_neg {β ω : ℝ} (hβω : β * ω < 0) :
    Real.sqrt (-16 * ω / (9 * β)) / 2 = 2 / 3 * Real.sqrt (-ω / β) := by
  have h1 : 0 ≤ -ω / β := (neg_div_pos_of_mul_neg hβω).le
  have hrew : -16 * ω / (9 * β) = (16 / 9 : ℝ) * (-ω / β) := by ring
  rw [hrew, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16 / 9)]
  have hsq : Real.sqrt (16 / 9 : ℝ) = 4 / 3 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [hsq]; ring

private lemma sqrt_case2_pos {β ω : ℝ} (hβω : 0 < β * ω) :
    Real.sqrt (-(-16 * ω / (9 * β))) / 2 = 2 / 3 * Real.sqrt (ω / β) := by
  have h1 : 0 ≤ ω / β := (div_pos_of_mul_pos hβω).le
  have hrew : -(-16 * ω / (9 * β)) = (16 / 9 : ℝ) * (ω / β) := by ring
  rw [hrew, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16 / 9)]
  have hsq : Real.sqrt (16 / 9 : ℝ) = 4 / 3 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [hsq]; ring

/-! ### Algebraic system, parameter solution, and invariants -/

/-- The Case (2) parameter solution:
`a₀ = 5 ε √(α ω) / (3 α)`, `b₁ = 0`, `q = 16 ω / (9 p β)`,
`r = -5 a₁ ε √(α ω) / (9 p β)`, `c₂ = -24 r² / (25 p q)`
annihilates all seven algebraic equations of `mkdvODE_of_projectiveRiccati_poly`
whenever `α ω > 0`, `β ≠ 0`, `p ≠ 0`, and `ε² = 1`. -/
theorem mkdvCase2_params_satisfy_system {α β ω p a₁ ε : ℝ} (hαω : 0 < α * ω) (hβ : β ≠ 0)
    (hp : p ≠ 0) (hε : ε ^ 2 = 1) :
    let a₀ : ℝ := 5 * ε * Real.sqrt (α * ω) / (3 * α)
    let b₁ : ℝ := 0
    let q : ℝ := 16 * ω / (9 * p * β)
    let r : ℝ := -5 * a₁ * ε * Real.sqrt (α * ω) / (9 * p * β)
    let c₂ : ℝ := -24 * r ^ 2 / (25 * p * q)
    b₁ * (-ω * r - β * p * q * r + α * a₀ ^ 2 * r - 2 * α * a₀ * a₁ * q -
        α * b₁ ^ 2 * q * r / p) = 0 ∧
      b₁ * ((-ω + α * a₀ ^ 2 - 4 * β * p * q - α * b₁ ^ 2 * q / p) * p * c₂ +
        3 * β * p * r ^ 2 + 2 * α * b₁ ^ 2 * r ^ 2 / p +
        6 * α * a₀ * a₁ * r - 2 * α * a₁ ^ 2 * q) = 0 ∧
      5 * α * a₁ ^ 2 * b₁ * r + p * b₁ * c₂ *
        (12 * β * p * r + 3 * α * b₁ ^ 2 * r / p + 4 * α * a₀ * a₁) = 0 ∧
      6 * β * p ^ 3 * b₁ * c₂ ^ 2 + α * p * b₁ ^ 3 * c₂ ^ 2 +
        3 * α * p * a₁ ^ 2 * b₁ * c₂ = 0 ∧
      a₁ * (α * a₀ ^ 2 * p - ω * p - β * p ^ 2 * q - α * b₁ ^ 2 * q) +
        2 * α * a₀ * b₁ ^ 2 * r = 0 ∧
      a₁ * (6 * β * p ^ 2 * r + 4 * α * b₁ ^ 2 * r + 2 * α * a₀ * a₁ * p) +
        2 * α * p * a₀ * b₁ ^ 2 * c₂ = 0 ∧
      a₁ * (6 * β * p ^ 3 * c₂ + 3 * α * p * b₁ ^ 2 * c₂ + α * p * a₁ ^ 2) = 0 := by
  intro a₀ b₁ q r c₂
  have hα : α ≠ 0 := left_ne_zero_of_mul hαω.ne'
  have hω : ω ≠ 0 := right_ne_zero_of_mul hαω.ne'
  have ha0_sq : a₀ ^ 2 = 25 * ω / (9 * α) := by
    dsimp [a₀]
    rw [div_pow, mul_pow, mul_pow, hε, Real.sq_sqrt hαω.le]
    field_simp [hα]
    ring
  have hr_sq : r ^ 2 = 25 * a₁ ^ 2 * α * ω / (81 * p ^ 2 * β ^ 2) := by
    dsimp [r]
    rw [div_pow, mul_pow, mul_pow, mul_pow, hε, Real.sq_sqrt hαω.le]
    field_simp [hp, hβ]
    ring
  have hc2_eq : c₂ = -a₁ ^ 2 * α / (6 * p ^ 2 * β) := by
    dsimp [c₂]
    rw [hr_sq]
    dsimp [q]
    field_simp [hp, hβ, hω]
    ring
  refine ⟨by simp [b₁], by simp [b₁], by simp [b₁], by simp [b₁], ?_, ?_, ?_⟩
  · dsimp [b₁]
    rw [ha0_sq]
    dsimp [q]
    field_simp [hα, hβ, hp]
    ring
  · dsimp [b₁, a₀, r]
    field_simp [hα, hβ, hp]
    ring
  · dsimp [b₁]
    rw [hc2_eq]
    field_simp [hβ, hp]
    ring

/-- First degenerate Weierstrass invariant for Case (2) (, `SD40.tex:345`):
`g₂ = 64 ω² / (243 β²)`. -/
theorem mkdvCase2_g₂_eq {p ω β : ℝ} (hp : p ≠ 0) :
    weierstrassG₂ p (16 * ω / (9 * p * β)) = 64 * ω ^ 2 / (243 * β ^ 2) := by
  rw [weierstrassG₂_def]
  by_cases hβ : β = 0
  · simp [hβ]
  · field_simp [hp, hβ]
    ring

/-- Second degenerate Weierstrass invariant for Case (2) (, `SD40.tex:345`,
where the source prints `g_2` a second time for `g_3`): `g₃ = 512 ω³ / (19683 β³)`. -/
theorem mkdvCase2_g₃_eq {p ω β : ℝ} (hp : p ≠ 0) :
    weierstrassG₃ p (16 * ω / (9 * p * β)) = 512 * ω ^ 3 / (19683 * β ^ 3) := by
  rw [weierstrassG₃_def]
  by_cases hβ : β = 0
  · simp [hβ]
  · field_simp [hp, hβ]
    ring

/-! ### Weierstrass elliptic traveling-wave solution -/

/-- Traveling-wave profile for the Case (2) Weierstrass solution:
`φ(ξ) = -(ε ω (32 ω + 81 β w(ξ))) / (81 β √(α ω) w(ξ))`. -/
noncomputable def mkdvCase2_weierstrassProfile (α β ω ε : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -(ε * ω * (32 * ω + 81 * β * w ξ)) / (81 * β * Real.sqrt (α * ω) * w ξ)

@[simp]
lemma mkdvCase2_weierstrassProfile_apply (α β ω ε : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    mkdvCase2_weierstrassProfile α β ω ε w ξ =
      -(ε * ω * (32 * ω + 81 * β * w ξ)) / (81 * β * Real.sqrt (α * ω) * w ξ) := by
  unfold mkdvCase2_weierstrassProfile; rfl

/-- Case (2) Weierstrass traveling-wave solution of the mKdV equation:
`u(x, t) = φ(x - ω t)`. -/
noncomputable def mkdvCase2_weierstrass (α β ω ε : ℝ) (w : ℝ → ℝ) (x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase2_weierstrassProfile α β ω ε w) x t

@[simp]
lemma mkdvCase2_weierstrass_apply (α β ω ε : ℝ) (w : ℝ → ℝ) (x t : ℝ) :
    mkdvCase2_weierstrass α β ω ε w x t =
      mkdvCase2_weierstrassProfile α β ω ε w (x - ω * t) := by
  unfold mkdvCase2_weierstrass; simp

/-- Wherever `w(ξ) ≠ 0`, `mkdvCase2_weierstrassProfile` coincides with the projective Riccati
ansatz `mkdvAnsatz a₀ a₁ 0 (riccatiSol2_F p q r w) (riccatiSol2_G p q w)` for all `α ω > 0`. -/
theorem mkdvCase2_weierstrassProfile_eq_ansatz {α β ω p a₁ ε : ℝ} (hαω : 0 < α * ω) (hβ : β ≠ 0)
    (hp : p ≠ 0) (ha₁ : a₁ ≠ 0) (hε : ε ^ 2 = 1) {w : ℝ → ℝ} {ξ : ℝ} (hwξ : w ξ ≠ 0) :
    mkdvCase2_weierstrassProfile α β ω ε w ξ =
      mkdvAnsatz (5 * ε * Real.sqrt (α * ω) / (3 * α)) a₁ 0
        (riccatiSol2_F p (16 * ω / (9 * p * β))
          (-5 * a₁ * ε * Real.sqrt (α * ω) / (9 * p * β)) w)
        (riccatiSol2_G p (16 * ω / (9 * p * β)) w) ξ := by
  have hα : α ≠ 0 := left_ne_zero_of_mul hαω.ne'
  have hε0 : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
  set s : ℝ := Real.sqrt (α * ω)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hαω).ne'
  have hs2 : s ^ 2 = α * ω := Real.sq_sqrt hαω.le
  simp only [mkdvCase2_weierstrassProfile_apply, mkdvAnsatz_apply, riccatiSol2_F_apply,
    zero_mul, add_zero]
  change -(ε * ω * (32 * ω + 81 * β * w ξ)) / (81 * β * s * w ξ) =
    5 * ε * s / (3 * α) +
      a₁ * (5 * (16 * ω / (9 * p * β)) / (6 * (-5 * a₁ * ε * s / (9 * p * β))) +
        5 * (16 * ω / (9 * p * β)) ^ 2 * p / (72 * (-5 * a₁ * ε * s / (9 * p * β)) * w ξ))
  field_simp [hα, hβ, hp, ha₁, hε0, hs0, hwξ]
  rw [hs2, hε]
  ring

/-- Case (2) Weierstrass profile solves the traveling-wave mKdV ODE on any open
set `s` where `w` solves the Weierstrass ODE with invariants and `w(ξ) ≠ 0`. -/
theorem mkdvCase2_weierstrass_isMKdVTravelingWaveODE {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβ : β ≠ 0)
    (hε : ε ^ 2 = 1) {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE (64 * ω ^ 2 / (243 * β ^ 2)) (512 * ω ^ 3 / (19683 * β ^ 3)) w s)
    (hw0 : ∀ ξ ∈ s, w ξ ≠ 0) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase2_weierstrassProfile α β ω ε w) s := by
  set sq : ℝ := Real.sqrt (α * ω)
  have hsq0 : sq ≠ 0 := (Real.sqrt_pos.mpr hαω).ne'
  have hsq2 : sq ^ 2 = α * ω := Real.sq_sqrt hαω.le
  set A : ℝ := -(ε * ω / sq)
  set B : ℝ := -(32 * ε * ω ^ 2 / (81 * β * sq))
  set g₂ : ℝ := 64 * ω ^ 2 / (243 * β ^ 2)
  set g₃ : ℝ := 512 * ω ^ 3 / (19683 * β ^ 3)
  have hprof : ∀ ξ ∈ s, mkdvCase2_weierstrassProfile α β ω ε w ξ = A + B / w ξ := by
    intro ξ hξ
    have hwξ := hw0 ξ hξ
    simp only [mkdvCase2_weierstrassProfile_apply]
    dsimp [A, B, sq]
    field_simp [hβ, hsq0, hwξ]
    ring
  have hw1 : ∀ ξ ∈ s, HasDerivAt w (deriv w ξ) ξ := fun ξ hξ ↦
    (hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
  have hw2 : ∀ ξ ∈ s, HasDerivAt (deriv w) (deriv (deriv w) ξ) ξ := fun ξ hξ ↦
    (hw.differentiableOn_deriv.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
  have hw3 : ∀ ξ ∈ s, HasDerivAt (deriv (deriv w)) (12 * w ξ * deriv w ξ) ξ := by
    intro ξ hξ
    have hev : deriv (deriv w) =ᶠ[nhds ξ] fun x ↦ 6 * w x ^ 2 - g₂ / 2 := by
      filter_upwards [hs.mem_nhds hξ] with x hx using hw.ode_second x hx
    have hsqw : HasDerivAt (fun x ↦ w x ^ 2) (2 * w ξ * deriv w ξ) ξ := by
      convert (hw1 ξ hξ).mul (hw1 ξ hξ) using 1
      · ext x; simp only [Pi.mul_apply]; ring
      · ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert (hsqw.const_mul 6).sub_const (g₂ / 2) using 1; ring
  have hw_pow2 : ∀ ξ ∈ s, HasDerivAt (fun x ↦ w x ^ 2) (2 * w ξ * deriv w ξ) ξ := by
    intro ξ hξ
    convert (hw1 ξ hξ).mul (hw1 ξ hξ) using 1
    · ext x; simp only [Pi.mul_apply]; ring
    · ring
  have hw_pow3 : ∀ ξ ∈ s, HasDerivAt (fun x ↦ w x ^ 3) (3 * w ξ ^ 2 * deriv w ξ) ξ := by
    intro ξ hξ
    convert ((hw1 ξ hξ).mul (hw1 ξ hξ)).mul (hw1 ξ hξ) using 1
    · ext x; simp only [Pi.mul_apply]; ring
    · simp only [Pi.mul_apply]; ring
  set φ : ℝ → ℝ := fun ξ ↦ A + B / w ξ
  have hφ1 : ∀ ξ ∈ s, HasDerivAt φ (-B * deriv w ξ / w ξ ^ 2) ξ := by
    intro ξ hξ
    convert ((hasDerivAt_const ξ B).div (hw1 ξ hξ) (hw0 ξ hξ)).const_add A using 1
    ring
  have hφ1_ev : ∀ ξ ∈ s, deriv φ =ᶠ[nhds ξ] fun x ↦ -B * deriv w x / w x ^ 2 := fun ξ hξ ↦ by
    filter_upwards [hs.mem_nhds hξ] with x hx using (hφ1 x hx).deriv
  have hφ2 : ∀ ξ ∈ s,
      HasDerivAt (deriv φ) (-B * (deriv (deriv w) ξ * w ξ - 2 * deriv w ξ ^ 2) / w ξ ^ 3) ξ := by
    intro ξ hξ
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hφ1_ev ξ hξ)
    convert ((hw2 ξ hξ).const_mul (-B)).div (hw_pow2 ξ hξ) (pow_ne_zero 2 (hw0 ξ hξ)) using 1
    have hwξ := hw0 ξ hξ
    rw [show (w ξ ^ 2) ^ 2 = w ξ ^ 4 by ring]
    field_simp [hwξ]
    ring
  have hφ2_ev : ∀ ξ ∈ s, deriv (deriv φ) =ᶠ[nhds ξ]
      fun x ↦ -B * (deriv (deriv w) x * w x - 2 * deriv w x ^ 2) / w x ^ 3 := fun ξ hξ ↦ by
    filter_upwards [hs.mem_nhds hξ] with x hx using (hφ2 x hx).deriv
  have hφ3 : ∀ ξ ∈ s, HasDerivAt (deriv (deriv φ))
      (-B * deriv w ξ *
        ((12 * w ξ ^ 2 - 6 * deriv (deriv w) ξ) * w ξ + 6 * deriv w ξ ^ 2) / w ξ ^ 4) ξ := by
    intro ξ hξ
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hφ2_ev ξ hξ)
    have hwp_sq : HasDerivAt (fun x ↦ deriv w x ^ 2) (2 * deriv w ξ * deriv (deriv w) ξ) ξ := by
      convert (hw2 ξ hξ).mul (hw2 ξ hξ) using 1
      · ext x; simp only [Pi.mul_apply]; ring
      · ring
    have hnum := (((hw3 ξ hξ).mul (hw1 ξ hξ)).sub (hwp_sq.const_mul 2)).const_mul (-B)
    convert hnum.div (hw_pow3 ξ hξ) (pow_ne_zero 3 (hw0 ξ hξ)) using 1
    have hwξ := hw0 ξ hξ
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [show (w ξ ^ 3) ^ 2 = w ξ ^ 6 by ring]
    field_simp [hwξ]
    ring
  have hφ_ode : IsMKdVTravelingWaveODE α β ω φ s := by
    refine
      { differentiableOn := fun ξ hξ ↦ (hφ1 ξ hξ).differentiableAt.differentiableWithinAt
        differentiableOn_deriv := fun ξ hξ ↦ (hφ2 ξ hξ).differentiableAt.differentiableWithinAt
        differentiableOn_deriv2 := fun ξ hξ ↦ (hφ3 ξ hξ).differentiableAt.differentiableWithinAt
        ode := ?_ }
    intro ξ hξ
    have hwξ := hw0 ξ hξ
    rw [deriv3_def, (hφ1 ξ hξ).deriv, (hφ3 ξ hξ).deriv, hw.ode_second ξ hξ, hw.ode_sq ξ hξ]
    have hpoly : -ω * w ξ ^ 2 + α * (A * w ξ + B) ^ 2 +
        β * ((12 * w ξ ^ 2 - 6 * (6 * w ξ ^ 2 - g₂ / 2)) * w ξ +
          6 * (4 * w ξ ^ 3 - g₂ * w ξ - g₃)) = 0 := by
      dsimp [A, B, g₂, g₃]
      field_simp [hβ, hsq0]
      rw [hsq2, hε]
      ring
    have hcomb : -ω * (-B * deriv w ξ / w ξ ^ 2) + α * φ ξ ^ 2 * (-B * deriv w ξ / w ξ ^ 2) +
        β * (-B * deriv w ξ * ((12 * w ξ ^ 2 - 6 * (6 * w ξ ^ 2 - g₂ / 2)) * w ξ +
          6 * (4 * w ξ ^ 3 - g₂ * w ξ - g₃)) / w ξ ^ 4) =
        (-B * deriv w ξ / w ξ ^ 4) * (-ω * w ξ ^ 2 + α * (A * w ξ + B) ^ 2 +
          β * ((12 * w ξ ^ 2 - 6 * (6 * w ξ ^ 2 - g₂ / 2)) * w ξ +
            6 * (4 * w ξ ^ 3 - g₂ * w ξ - g₃))) := by
      dsimp [φ]
      field_simp [hwξ]
      ring
    rw [hcomb, hpoly, mul_zero]
  exact isMKdVTravelingWaveODE_congr₂ hs (fun ξ hξ ↦ (hprof ξ hξ).symm) hφ_ode

/-- Case (2) Weierstrass traveling-wave solution solves the mKdV PDE on `{(x, t) | x - ω t ∈ s}`. -/
theorem mkdvCase2_weierstrass_isMKdVPDE {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβ : β ≠ 0)
    (hε : ε ^ 2 = 1) {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE (64 * ω ^ 2 / (243 * β ^ 2)) (512 * ω ^ 3 / (19683 * β ^ 3)) w s)
    (hw0 : ∀ ξ ∈ s, w ξ ≠ 0) :
    IsMKdVPDE α β (mkdvCase2_weierstrass α β ω ε w) {v : ℝ × ℝ | v.1 - ω * v.2 ∈ s} :=
  isMKdVPDE_of_travelingWaveODE hs
    (mkdvCase2_weierstrass_isMKdVTravelingWaveODE hαω hβ hε hs hw hw0)

/-! ### Degenerate solution `u₁⁽²⁾` (`SD40.tex:352-356`) -/

/-- Profile for the degenerate hyperbolic solution `u₁⁽²⁾` (`SD40.tex:352-356`). -/
noncomputable def mkdvCase2_u1_profile (α β ω ε ξ : ℝ) : ℝ :=
  ε * ω * (5 * Real.cosh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 + 9) /
    (3 * Real.sqrt (α * ω) * (Real.cosh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 - 3))

@[simp]
lemma mkdvCase2_u1_profile_apply (α β ω ε ξ : ℝ) :
    mkdvCase2_u1_profile α β ω ε ξ =
      ε * ω * (5 * Real.cosh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 + 9) /
        (3 * Real.sqrt (α * ω) * (Real.cosh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 - 3)) := by
  unfold mkdvCase2_u1_profile; rfl

/-- Degenerate hyperbolic solution `u₁⁽²⁾(x, t)` (`SD40.tex:352-356`). -/
noncomputable def mkdvCase2_u1 (α β ω ε x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase2_u1_profile α β ω ε) x t

@[simp]
lemma mkdvCase2_u1_apply (α β ω ε x t : ℝ) :
    mkdvCase2_u1 α β ω ε x t = mkdvCase2_u1_profile α β ω ε (x - ω * t) := by
  unfold mkdvCase2_u1; simp

/-- Degeneration identity for `u₁⁽²⁾`: substituting `degWeierstrassSech (-16 ω / (9 β))` into
`mkdvCase2_weierstrassProfile` yields `mkdvCase2_u1_profile` wherever
`cosh²((2 / 3) √(-ω / β) ξ) - 3 ≠ 0`. -/
theorem mkdvCase2_u1_profile_eq_weierstrass {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : β * ω < 0)
    {ξ : ℝ} (hden : Real.cosh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 - 3 ≠ 0) :
    mkdvCase2_weierstrassProfile α β ω ε (degWeierstrassSech (-16 * ω / (9 * β))) ξ =
      mkdvCase2_u1_profile α β ω ε ξ := by
  have hβ : β ≠ 0 := left_ne_zero_of_mul hβω.ne
  have hω : ω ≠ 0 := right_ne_zero_of_mul hβω.ne
  have hsq0 : Real.sqrt (α * ω) ≠ 0 := (Real.sqrt_pos.mpr hαω).ne'
  set C : ℝ := Real.cosh (2 / 3 * Real.sqrt (-ω / β) * ξ)
  have hC0 : C ≠ 0 := (Real.cosh_pos _).ne'
  have hw_eq : degWeierstrassSech (-16 * ω / (9 * β)) ξ =
      -4 * ω * (C ^ 2 - 3) / (27 * β * C ^ 2) := by
    simp only [degWeierstrassSech_apply, sqrt_case2_neg hβω]
    change -16 * ω / (9 * β) / 12 - -16 * ω / (9 * β) / 4 / C ^ 2 = _
    field_simp [hβ, hC0]
    ring
  simp only [mkdvCase2_weierstrassProfile_apply, mkdvCase2_u1_profile_apply, hw_eq]
  change -(ε * ω * (32 * ω + 81 * β * (-4 * ω * (C ^ 2 - 3) / (27 * β * C ^ 2)))) /
      (81 * β * Real.sqrt (α * ω) * (-4 * ω * (C ^ 2 - 3) / (27 * β * C ^ 2))) =
    ε * ω * (5 * C ^ 2 + 9) / (3 * Real.sqrt (α * ω) * (C ^ 2 - 3))
  field_simp [hβ, hω, hsq0, hC0, hden]
  ring

/-- `u₁⁽²⁾` solves the traveling-wave mKdV ODE on `{ξ | cosh²((2 / 3) √(-ω / β) ξ) - 3 ≠ 0}`. -/
theorem mkdvCase2_u1_isMKdVTravelingWaveODE {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : β * ω < 0)
    (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase2_u1_profile α β ω ε)
      {ξ : ℝ | Real.cosh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 - 3 ≠ 0} := by
  have hβ : β ≠ 0 := left_ne_zero_of_mul hβω.ne
  have hω : ω ≠ 0 := right_ne_zero_of_mul hβω.ne
  set θ : ℝ := -16 * ω / (9 * β)
  have hθ : 0 < θ := by
    have h1 : 0 < -ω / β := neg_div_pos_of_mul_neg hβω
    have h2 : θ = (16 / 9 : ℝ) * (-ω / β) := by dsimp [θ]; ring
    rw [h2]; positivity
  set s : Set ℝ := {ξ : ℝ | Real.cosh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 - 3 ≠ 0}
  have hs : IsOpen s := isOpen_ne.preimage
    (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2).sub continuous_const)
  have hw_univ := degWeierstrassSech_isWeierstrassODE hθ
  have hg2 : θ ^ 2 / 12 = 64 * ω ^ 2 / (243 * β ^ 2) := by dsimp [θ]; field_simp [hβ]; ring
  have hg3 : -θ ^ 3 / 216 = 512 * ω ^ 3 / (19683 * β ^ 3) := by dsimp [θ]; field_simp [hβ]; ring
  rw [hg2, hg3] at hw_univ
  have hw : IsWeierstrassODE (64 * ω ^ 2 / (243 * β ^ 2)) (512 * ω ^ 3 / (19683 * β ^ 3))
      (degWeierstrassSech θ) s :=
    { differentiableOn := hw_univ.differentiableOn.mono (Set.subset_univ _)
      differentiableOn_deriv := hw_univ.differentiableOn_deriv.mono (Set.subset_univ _)
      ode_sq := fun ξ _ ↦ hw_univ.ode_sq ξ trivial
      ode_second := fun ξ _ ↦ hw_univ.ode_second ξ trivial }
  have hw0 : ∀ ξ ∈ s, degWeierstrassSech θ ξ ≠ 0 := by
    intro ξ hξ
    have hC0 : Real.cosh (2 / 3 * Real.sqrt (-ω / β) * ξ) ≠ 0 := (Real.cosh_pos _).ne'
    have heq : degWeierstrassSech θ ξ =
        -4 * ω * (Real.cosh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 - 3) /
          (27 * β * Real.cosh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2) := by
      simp only [degWeierstrassSech_apply, θ, sqrt_case2_neg hβω]
      field_simp [hβ, hC0]; ring
    rw [heq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hω) hξ)
      (mul_ne_zero (mul_ne_zero (by norm_num) hβ) (pow_ne_zero 2 hC0))
  have hode := mkdvCase2_weierstrass_isMKdVTravelingWaveODE hαω hβ hε hs hw hw0
  exact isMKdVTravelingWaveODE_congr₂ hs
    (fun ξ hξ ↦ mkdvCase2_u1_profile_eq_weierstrass hαω hβω hξ) hode

/-- `u₁⁽²⁾` solves the mKdV PDE wherever
`cosh²((2 / 3) √(-ω / β) (x - ω t)) - 3 ≠ 0`. -/
theorem mkdvCase2_u1_isMKdVPDE {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : β * ω < 0)
    (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase2_u1 α β ω ε)
      {v : ℝ × ℝ | Real.cosh (2 / 3 * Real.sqrt (-ω / β) * (v.1 - ω * v.2)) ^ 2 - 3 ≠ 0} := by
  have hs : IsOpen {ξ : ℝ | Real.cosh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 - 3 ≠ 0} :=
    isOpen_ne.preimage
      (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2).sub
        continuous_const)
  exact isMKdVPDE_of_travelingWaveODE hs (mkdvCase2_u1_isMKdVTravelingWaveODE hαω hβω hε)

/-! ### Degenerate solution `u₂⁽²⁾` (bell / anti-bell solitary wave, `SD40.tex:359-363`) -/

/-- Profile for the degenerate bell/anti-bell solitary-wave solution `u₂⁽²⁾`
(`SD40.tex:359-363`). -/
noncomputable def mkdvCase2_u2_profile (α β ω ε ξ : ℝ) : ℝ :=
  ε * ω * (5 * Real.sinh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 - 9) /
    (3 * Real.sqrt (α * ω) * (Real.sinh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 + 3))

@[simp]
lemma mkdvCase2_u2_profile_apply (α β ω ε ξ : ℝ) :
    mkdvCase2_u2_profile α β ω ε ξ =
      ε * ω * (5 * Real.sinh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 - 9) /
        (3 * Real.sqrt (α * ω) * (Real.sinh (2 / 3 * Real.sqrt (-ω / β) * ξ) ^ 2 + 3)) := by
  unfold mkdvCase2_u2_profile; rfl

/-- Degenerate bell/anti-bell solitary-wave solution `u₂⁽²⁾(x, t)` (`SD40.tex:359-363`). -/
noncomputable def mkdvCase2_u2 (α β ω ε x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase2_u2_profile α β ω ε) x t

@[simp]
lemma mkdvCase2_u2_apply (α β ω ε x t : ℝ) :
    mkdvCase2_u2 α β ω ε x t = mkdvCase2_u2_profile α β ω ε (x - ω * t) := by
  unfold mkdvCase2_u2; simp

/-- Degeneration identity for `u₂⁽²⁾`: substituting `degWeierstrassCsch (-16 ω / (9 β))` into
`mkdvCase2_weierstrassProfile` yields `mkdvCase2_u2_profile` for all `ξ ≠ 0`. -/
theorem mkdvCase2_u2_profile_eq_weierstrass {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : β * ω < 0)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    mkdvCase2_weierstrassProfile α β ω ε (degWeierstrassCsch (-16 * ω / (9 * β))) ξ =
      mkdvCase2_u2_profile α β ω ε ξ := by
  have hβ : β ≠ 0 := left_ne_zero_of_mul hβω.ne
  have hω : ω ≠ 0 := right_ne_zero_of_mul hβω.ne
  have hsq0 : Real.sqrt (α * ω) ≠ 0 := (Real.sqrt_pos.mpr hαω).ne'
  have hk_pos : 0 < 2 / 3 * Real.sqrt (-ω / β) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (neg_div_pos_of_mul_neg hβω))
  set S : ℝ := Real.sinh (2 / 3 * Real.sqrt (-ω / β) * ξ)
  have hS0 : S ≠ 0 := fun h ↦ (mul_ne_zero hk_pos.ne' hξ) (Real.sinh_eq_zero.mp h)
  have hS3 : S ^ 2 + 3 ≠ 0 := by positivity
  have hw_eq : degWeierstrassCsch (-16 * ω / (9 * β)) ξ =
      -4 * ω * (S ^ 2 + 3) / (27 * β * S ^ 2) := by
    simp only [degWeierstrassCsch_apply, sqrt_case2_neg hβω]
    change -16 * ω / (9 * β) / 12 + -16 * ω / (9 * β) / 4 / S ^ 2 = _
    field_simp [hβ, hS0]
    ring
  simp only [mkdvCase2_weierstrassProfile_apply, mkdvCase2_u2_profile_apply, hw_eq]
  change -(ε * ω * (32 * ω + 81 * β * (-4 * ω * (S ^ 2 + 3) / (27 * β * S ^ 2)))) /
      (81 * β * Real.sqrt (α * ω) * (-4 * ω * (S ^ 2 + 3) / (27 * β * S ^ 2))) =
    ε * ω * (5 * S ^ 2 - 9) / (3 * Real.sqrt (α * ω) * (S ^ 2 + 3))
  field_simp [hβ, hω, hsq0, hS0, hS3]
  ring

/-- `u₂⁽²⁾` solves the traveling-wave mKdV ODE globally on `ℝ` whenever `α ω > 0`, `β ω < 0`,
and `ε² = 1` (extending across the removable `ξ = 0` singularity by `C³`-continuity). -/
theorem mkdvCase2_u2_isMKdVTravelingWaveODE {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : β * ω < 0)
    (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase2_u2_profile α β ω ε) Set.univ := by
  have hβ : β ≠ 0 := left_ne_zero_of_mul hβω.ne
  have hω : ω ≠ 0 := right_ne_zero_of_mul hβω.ne
  have hsq0 : Real.sqrt (α * ω) ≠ 0 := (Real.sqrt_pos.mpr hαω).ne'
  set k : ℝ := 2 / 3 * Real.sqrt (-ω / β)
  have hk_pos : 0 < k := mul_pos (by norm_num) (Real.sqrt_pos.mpr (neg_div_pos_of_mul_neg hβω))
  set θ : ℝ := -16 * ω / (9 * β)
  have hθ : 0 < θ := by
    have h1 : 0 < -ω / β := neg_div_pos_of_mul_neg hβω
    have h2 : θ = (16 / 9 : ℝ) * (-ω / β) := by dsimp [θ]; ring
    rw [h2]; positivity
  have hw := degWeierstrassCsch_isWeierstrassODE hθ
  have hg2 : θ ^ 2 / 12 = 64 * ω ^ 2 / (243 * β ^ 2) := by dsimp [θ]; field_simp [hβ]; ring
  have hg3 : -θ ^ 3 / 216 = 512 * ω ^ 3 / (19683 * β ^ 3) := by dsimp [θ]; field_simp [hβ]; ring
  rw [hg2, hg3] at hw
  have hw0 : ∀ ξ ∈ ({ξ : ℝ | ξ ≠ 0} : Set ℝ), degWeierstrassCsch θ ξ ≠ 0 := by
    intro ξ hξ
    set S : ℝ := Real.sinh (k * ξ)
    have hS0 : S ≠ 0 := fun h ↦ (mul_ne_zero hk_pos.ne' hξ) (Real.sinh_eq_zero.mp h)
    have hS3 : S ^ 2 + 3 ≠ 0 := by positivity
    have heq : degWeierstrassCsch θ ξ = -4 * ω * (S ^ 2 + 3) / (27 * β * S ^ 2) := by
      simp only [degWeierstrassCsch_apply, θ, sqrt_case2_neg hβω]
      change -16 * ω / (9 * β) / 12 + -16 * ω / (9 * β) / 4 / S ^ 2 = _
      field_simp [hβ, hS0]; ring
    rw [heq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hω) hS3)
      (mul_ne_zero (mul_ne_zero (by norm_num) hβ) (pow_ne_zero 2 hS0))
  have hode_ne := isMKdVTravelingWaveODE_congr₂ isOpen_ne
    (fun ξ hξ ↦ mkdvCase2_u2_profile_eq_weierstrass hαω hβω hξ)
    (mkdvCase2_weierstrass_isMKdVTravelingWaveODE hαω hβ hε isOpen_ne hw hw0)
  have hsmooth : ContDiff ℝ 3 (mkdvCase2_u2_profile α β ω ε) := by
    have hfn : mkdvCase2_u2_profile α β ω ε =
        fun ξ ↦ (ε * ω * (5 * Real.sinh (k * ξ) ^ 2 - 9)) /
          (3 * Real.sqrt (α * ω) * (Real.sinh (k * ξ) ^ 2 + 3)) :=
      funext fun ξ ↦ mkdvCase2_u2_profile_apply α β ω ε ξ
    rw [hfn]
    have hs : ContDiff ℝ 3 (fun ξ ↦ Real.sinh (k * ξ) ^ 2) :=
      (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).pow 2
    have hnum : ContDiff ℝ 3 (fun ξ ↦ ε * ω * (5 * Real.sinh (k * ξ) ^ 2 - 9)) :=
      contDiff_const.mul ((contDiff_const.mul hs).sub contDiff_const)
    have hden_sm : ContDiff ℝ 3 (fun ξ ↦ 3 * Real.sqrt (α * ω) * (Real.sinh (k * ξ) ^ 2 + 3)) :=
      contDiff_const.mul (hs.add contDiff_const)
    refine hnum.div hden_sm fun ξ ↦ ?_
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsq0) (by positivity)
  exact isMKdVTravelingWaveODE_of_dense hsmooth dense_ne_zero hode_ne

/-- `u₂⁽²⁾` solves the mKdV PDE globally on `ℝ × ℝ` whenever `α ω > 0`,
`β ω < 0`, and `ε² = 1`. -/
theorem mkdvCase2_u2_isMKdVPDE {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : β * ω < 0)
    (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase2_u2 α β ω ε) Set.univ := by
  have hfn : mkdvCase2_u2 α β ω ε = travelingWave ω (mkdvCase2_u2_profile α β ω ε) := by
    funext x t; simp
  rw [hfn]
  exact isMKdVPDE_of_travelingWaveODE isOpen_univ (mkdvCase2_u2_isMKdVTravelingWaveODE hαω hβω hε)

/-! ### Degenerate solution `u₃⁽²⁾` (smooth periodic wave, `SD40.tex:364-368`) -/

/-- Profile for the degenerate smooth periodic solution `u₃⁽²⁾` (`SD40.tex:364-368`). -/
noncomputable def mkdvCase2_u3_profile (α β ω ε ξ : ℝ) : ℝ :=
  ε * ω * (5 * Real.cos (2 / 3 * Real.sqrt (ω / β) * ξ) ^ 2 + 9) /
    (3 * Real.sqrt (α * ω) * (Real.cos (2 / 3 * Real.sqrt (ω / β) * ξ) ^ 2 - 3))

@[simp]
lemma mkdvCase2_u3_profile_apply (α β ω ε ξ : ℝ) :
    mkdvCase2_u3_profile α β ω ε ξ =
      ε * ω * (5 * Real.cos (2 / 3 * Real.sqrt (ω / β) * ξ) ^ 2 + 9) /
        (3 * Real.sqrt (α * ω) * (Real.cos (2 / 3 * Real.sqrt (ω / β) * ξ) ^ 2 - 3)) := by
  unfold mkdvCase2_u3_profile; rfl

/-- Degenerate smooth periodic solution `u₃⁽²⁾(x, t)` (`SD40.tex:364-368`). -/
noncomputable def mkdvCase2_u3 (α β ω ε x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase2_u3_profile α β ω ε) x t

@[simp]
lemma mkdvCase2_u3_apply (α β ω ε x t : ℝ) :
    mkdvCase2_u3 α β ω ε x t = mkdvCase2_u3_profile α β ω ε (x - ω * t) := by
  unfold mkdvCase2_u3; simp

/-- Degeneration identity for `u₃⁽²⁾`: substituting `degWeierstrassSec (-16 ω / (9 β))` into
`mkdvCase2_weierstrassProfile` yields `mkdvCase2_u3_profile` wherever
`cos((2 / 3) √(ω / β) ξ) ≠ 0`. -/
theorem mkdvCase2_u3_profile_eq_weierstrass {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : 0 < β * ω)
    {ξ : ℝ} (hcos0 : Real.cos (2 / 3 * Real.sqrt (ω / β) * ξ) ≠ 0) :
    mkdvCase2_weierstrassProfile α β ω ε (degWeierstrassSec (-16 * ω / (9 * β))) ξ =
      mkdvCase2_u3_profile α β ω ε ξ := by
  have hβ : β ≠ 0 := left_ne_zero_of_mul hβω.ne'
  have hω : ω ≠ 0 := right_ne_zero_of_mul hβω.ne'
  have hsq0 : Real.sqrt (α * ω) ≠ 0 := (Real.sqrt_pos.mpr hαω).ne'
  set C : ℝ := Real.cos (2 / 3 * Real.sqrt (ω / β) * ξ)
  have hC3 : C ^ 2 - 3 ≠ 0 := by nlinarith [Real.cos_sq_le_one (2 / 3 * Real.sqrt (ω / β) * ξ)]
  have hw_eq : degWeierstrassSec (-16 * ω / (9 * β)) ξ =
      -4 * ω * (C ^ 2 - 3) / (27 * β * C ^ 2) := by
    simp only [degWeierstrassSec_apply, sqrt_case2_pos hβω]
    change -16 * ω / (9 * β) / 12 - -16 * ω / (9 * β) / 4 / C ^ 2 = _
    field_simp [hβ, hcos0]
    ring
  simp only [mkdvCase2_weierstrassProfile_apply, mkdvCase2_u3_profile_apply, hw_eq]
  change -(ε * ω * (32 * ω + 81 * β * (-4 * ω * (C ^ 2 - 3) / (27 * β * C ^ 2)))) /
      (81 * β * Real.sqrt (α * ω) * (-4 * ω * (C ^ 2 - 3) / (27 * β * C ^ 2))) =
    ε * ω * (5 * C ^ 2 + 9) / (3 * Real.sqrt (α * ω) * (C ^ 2 - 3))
  field_simp [hβ, hω, hsq0, hcos0, hC3]
  ring

/-- `u₃⁽²⁾` solves the traveling-wave mKdV ODE globally on `ℝ` whenever `α ω > 0`, `β ω > 0`,
and `ε² = 1`. -/
theorem mkdvCase2_u3_isMKdVTravelingWaveODE {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : 0 < β * ω)
    (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase2_u3_profile α β ω ε) Set.univ := by
  have hβ : β ≠ 0 := left_ne_zero_of_mul hβω.ne'
  have hω : ω ≠ 0 := right_ne_zero_of_mul hβω.ne'
  have hsq0 : Real.sqrt (α * ω) ≠ 0 := (Real.sqrt_pos.mpr hαω).ne'
  set k : ℝ := 2 / 3 * Real.sqrt (ω / β)
  have hk_pos : 0 < k := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos_of_mul_pos hβω))
  set θ : ℝ := -16 * ω / (9 * β)
  have hθ : θ < 0 := by
    have h1 : 0 < ω / β := div_pos_of_mul_pos hβω
    have h2 : θ = -(16 / 9 : ℝ) * (ω / β) := by dsimp [θ]; ring
    rw [h2]; nlinarith
  set U : Set ℝ := {ξ : ℝ | Real.cos (k * ξ) ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hw := degWeierstrassSec_isWeierstrassODE hθ
  have hg2 : θ ^ 2 / 12 = 64 * ω ^ 2 / (243 * β ^ 2) := by dsimp [θ]; field_simp [hβ]; ring
  have hg3 : -θ ^ 3 / 216 = 512 * ω ^ 3 / (19683 * β ^ 3) := by dsimp [θ]; field_simp [hβ]; ring
  rw [hg2, hg3, sqrt_case2_pos hβω] at hw
  have hw0 : ∀ ξ ∈ U, degWeierstrassSec θ ξ ≠ 0 := by
    intro ξ hcos0
    set C : ℝ := Real.cos (k * ξ)
    have hC0 : C ≠ 0 := hcos0
    have hC3 : C ^ 2 - 3 ≠ 0 := by nlinarith [Real.cos_sq_le_one (k * ξ)]
    have heq : degWeierstrassSec θ ξ = -4 * ω * (C ^ 2 - 3) / (27 * β * C ^ 2) := by
      simp only [degWeierstrassSec_apply, θ, sqrt_case2_pos hβω]
      change -16 * ω / (9 * β) / 12 - -16 * ω / (9 * β) / 4 / C ^ 2 = _
      field_simp [hβ, hC0]; ring
    rw [heq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hω) hC3)
      (mul_ne_zero (mul_ne_zero (by norm_num) hβ) (pow_ne_zero 2 hC0))
  have hode_U := isMKdVTravelingWaveODE_congr₂ hU_open
    (fun ξ hξ ↦ mkdvCase2_u3_profile_eq_weierstrass hαω hβω hξ)
    (mkdvCase2_weierstrass_isMKdVTravelingWaveODE hαω hβ hε hU_open hw hw0)
  have hsmooth : ContDiff ℝ 3 (mkdvCase2_u3_profile α β ω ε) := by
    have hfn : mkdvCase2_u3_profile α β ω ε =
        fun ξ ↦ (ε * ω * (5 * Real.cos (k * ξ) ^ 2 + 9)) /
          (3 * Real.sqrt (α * ω) * (Real.cos (k * ξ) ^ 2 - 3)) :=
      funext fun ξ ↦ mkdvCase2_u3_profile_apply α β ω ε ξ
    rw [hfn]
    have hc : ContDiff ℝ 3 (fun ξ ↦ Real.cos (k * ξ) ^ 2) :=
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).pow 2
    have hnum : ContDiff ℝ 3 (fun ξ ↦ ε * ω * (5 * Real.cos (k * ξ) ^ 2 + 9)) :=
      contDiff_const.mul ((contDiff_const.mul hc).add contDiff_const)
    have hden_sm : ContDiff ℝ 3 (fun ξ ↦ 3 * Real.sqrt (α * ω) * (Real.cos (k * ξ) ^ 2 - 3)) :=
      contDiff_const.mul (hc.sub contDiff_const)
    refine hnum.div hden_sm fun ξ ↦ ?_
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsq0)
      (by nlinarith [Real.cos_sq_le_one (k * ξ)])
  exact isMKdVTravelingWaveODE_of_dense hsmooth (dense_cos_mul_ne_zero hk_pos) hode_U

/-- `u₃⁽²⁾` solves the mKdV PDE globally on `ℝ × ℝ` whenever `α ω > 0`,
`β ω > 0`, and `ε² = 1`. -/
theorem mkdvCase2_u3_isMKdVPDE {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : 0 < β * ω)
    (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase2_u3 α β ω ε) Set.univ := by
  have hfn : mkdvCase2_u3 α β ω ε = travelingWave ω (mkdvCase2_u3_profile α β ω ε) := by
    funext x t; simp
  rw [hfn]
  exact isMKdVPDE_of_travelingWaveODE isOpen_univ (mkdvCase2_u3_isMKdVTravelingWaveODE hαω hβω hε)

/-- Periodicity of `u₃⁽²⁾`: `mkdvCase2_u3_profile` is periodic with period
`3 π / (2 √(ω / β))` whenever `β ω > 0`. -/
theorem mkdvCase2_u3_profile_periodic {α β ω ε : ℝ} (hβω : 0 < β * ω) :
    Function.Periodic (mkdvCase2_u3_profile α β ω ε) (3 * Real.pi / (2 * Real.sqrt (ω / β))) := by
  intro ξ
  have hsq0 : Real.sqrt (ω / β) ≠ 0 := (Real.sqrt_pos.mpr (div_pos_of_mul_pos hβω)).ne'
  have harg : 2 / 3 * Real.sqrt (ω / β) * (ξ + 3 * Real.pi / (2 * Real.sqrt (ω / β))) =
      2 / 3 * Real.sqrt (ω / β) * ξ + Real.pi := by
    field_simp [hsq0]
  simp only [mkdvCase2_u3_profile_apply, harg, Real.cos_add_pi, neg_sq]

/-! ### Degenerate solution `u₄⁽²⁾` (smooth periodic wave, `SD40.tex:369-374`) -/

/-- Profile for the degenerate smooth periodic solution `u₄⁽²⁾` (`SD40.tex:369-374`). -/
noncomputable def mkdvCase2_u4_profile (α β ω ε ξ : ℝ) : ℝ :=
  ε * ω * (5 * Real.sin (2 / 3 * Real.sqrt (ω / β) * ξ) ^ 2 + 9) /
    (3 * Real.sqrt (α * ω) * (Real.sin (2 / 3 * Real.sqrt (ω / β) * ξ) ^ 2 - 3))

@[simp]
lemma mkdvCase2_u4_profile_apply (α β ω ε ξ : ℝ) :
    mkdvCase2_u4_profile α β ω ε ξ =
      ε * ω * (5 * Real.sin (2 / 3 * Real.sqrt (ω / β) * ξ) ^ 2 + 9) /
        (3 * Real.sqrt (α * ω) * (Real.sin (2 / 3 * Real.sqrt (ω / β) * ξ) ^ 2 - 3)) := by
  unfold mkdvCase2_u4_profile; rfl

/-- Degenerate smooth periodic solution `u₄⁽²⁾(x, t)` (`SD40.tex:369-374`). -/
noncomputable def mkdvCase2_u4 (α β ω ε x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase2_u4_profile α β ω ε) x t

@[simp]
lemma mkdvCase2_u4_apply (α β ω ε x t : ℝ) :
    mkdvCase2_u4 α β ω ε x t = mkdvCase2_u4_profile α β ω ε (x - ω * t) := by
  unfold mkdvCase2_u4; simp

/-- Degeneration identity for `u₄⁽²⁾`: substituting `degWeierstrassCsc (-16 ω / (9 β))` into
`mkdvCase2_weierstrassProfile` yields `mkdvCase2_u4_profile` wherever
`sin((2 / 3) √(ω / β) ξ) ≠ 0`. -/
theorem mkdvCase2_u4_profile_eq_weierstrass {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : 0 < β * ω)
    {ξ : ℝ} (hsin0 : Real.sin (2 / 3 * Real.sqrt (ω / β) * ξ) ≠ 0) :
    mkdvCase2_weierstrassProfile α β ω ε (degWeierstrassCsc (-16 * ω / (9 * β))) ξ =
      mkdvCase2_u4_profile α β ω ε ξ := by
  have hβ : β ≠ 0 := left_ne_zero_of_mul hβω.ne'
  have hω : ω ≠ 0 := right_ne_zero_of_mul hβω.ne'
  have hsq0 : Real.sqrt (α * ω) ≠ 0 := (Real.sqrt_pos.mpr hαω).ne'
  set S : ℝ := Real.sin (2 / 3 * Real.sqrt (ω / β) * ξ)
  have hS3 : S ^ 2 - 3 ≠ 0 := by nlinarith [Real.sin_sq_le_one (2 / 3 * Real.sqrt (ω / β) * ξ)]
  have hw_eq : degWeierstrassCsc (-16 * ω / (9 * β)) ξ =
      -4 * ω * (S ^ 2 - 3) / (27 * β * S ^ 2) := by
    simp only [degWeierstrassCsc_apply, sqrt_case2_pos hβω]
    change -16 * ω / (9 * β) / 12 - -16 * ω / (9 * β) / 4 / S ^ 2 = _
    field_simp [hβ, hsin0]
    ring
  simp only [mkdvCase2_weierstrassProfile_apply, mkdvCase2_u4_profile_apply, hw_eq]
  change -(ε * ω * (32 * ω + 81 * β * (-4 * ω * (S ^ 2 - 3) / (27 * β * S ^ 2)))) /
      (81 * β * Real.sqrt (α * ω) * (-4 * ω * (S ^ 2 - 3) / (27 * β * S ^ 2))) =
    ε * ω * (5 * S ^ 2 + 9) / (3 * Real.sqrt (α * ω) * (S ^ 2 - 3))
  field_simp [hβ, hω, hsq0, hsin0, hS3]
  ring

/-- `u₄⁽²⁾` solves the traveling-wave mKdV ODE globally on `ℝ` whenever `α ω > 0`, `β ω > 0`,
and `ε² = 1`. -/
theorem mkdvCase2_u4_isMKdVTravelingWaveODE {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : 0 < β * ω)
    (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase2_u4_profile α β ω ε) Set.univ := by
  have hβ : β ≠ 0 := left_ne_zero_of_mul hβω.ne'
  have hω : ω ≠ 0 := right_ne_zero_of_mul hβω.ne'
  have hsq0 : Real.sqrt (α * ω) ≠ 0 := (Real.sqrt_pos.mpr hαω).ne'
  set k : ℝ := 2 / 3 * Real.sqrt (ω / β)
  have hk_pos : 0 < k := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos_of_mul_pos hβω))
  set θ : ℝ := -16 * ω / (9 * β)
  have hθ : θ < 0 := by
    have h1 : 0 < ω / β := div_pos_of_mul_pos hβω
    have h2 : θ = -(16 / 9 : ℝ) * (ω / β) := by dsimp [θ]; ring
    rw [h2]; nlinarith
  set U : Set ℝ := {ξ : ℝ | Real.sin (k * ξ) ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hw := degWeierstrassCsc_isWeierstrassODE hθ
  have hg2 : θ ^ 2 / 12 = 64 * ω ^ 2 / (243 * β ^ 2) := by dsimp [θ]; field_simp [hβ]; ring
  have hg3 : -θ ^ 3 / 216 = 512 * ω ^ 3 / (19683 * β ^ 3) := by dsimp [θ]; field_simp [hβ]; ring
  rw [hg2, hg3, sqrt_case2_pos hβω] at hw
  have hw0 : ∀ ξ ∈ U, degWeierstrassCsc θ ξ ≠ 0 := by
    intro ξ hsin0
    set S : ℝ := Real.sin (k * ξ)
    have hS0 : S ≠ 0 := hsin0
    have hS3 : S ^ 2 - 3 ≠ 0 := by nlinarith [Real.sin_sq_le_one (k * ξ)]
    have heq : degWeierstrassCsc θ ξ = -4 * ω * (S ^ 2 - 3) / (27 * β * S ^ 2) := by
      simp only [degWeierstrassCsc_apply, θ, sqrt_case2_pos hβω]
      change -16 * ω / (9 * β) / 12 - -16 * ω / (9 * β) / 4 / S ^ 2 = _
      field_simp [hβ, hS0]; ring
    rw [heq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hω) hS3)
      (mul_ne_zero (mul_ne_zero (by norm_num) hβ) (pow_ne_zero 2 hS0))
  have hode_U := isMKdVTravelingWaveODE_congr₂ hU_open
    (fun ξ hξ ↦ mkdvCase2_u4_profile_eq_weierstrass hαω hβω hξ)
    (mkdvCase2_weierstrass_isMKdVTravelingWaveODE hαω hβ hε hU_open hw hw0)
  have hsmooth : ContDiff ℝ 3 (mkdvCase2_u4_profile α β ω ε) := by
    have hfn : mkdvCase2_u4_profile α β ω ε =
        fun ξ ↦ (ε * ω * (5 * Real.sin (k * ξ) ^ 2 + 9)) /
          (3 * Real.sqrt (α * ω) * (Real.sin (k * ξ) ^ 2 - 3)) :=
      funext fun ξ ↦ mkdvCase2_u4_profile_apply α β ω ε ξ
    rw [hfn]
    have hs : ContDiff ℝ 3 (fun ξ ↦ Real.sin (k * ξ) ^ 2) :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2
    have hnum : ContDiff ℝ 3 (fun ξ ↦ ε * ω * (5 * Real.sin (k * ξ) ^ 2 + 9)) :=
      contDiff_const.mul ((contDiff_const.mul hs).add contDiff_const)
    have hden_sm : ContDiff ℝ 3 (fun ξ ↦ 3 * Real.sqrt (α * ω) * (Real.sin (k * ξ) ^ 2 - 3)) :=
      contDiff_const.mul (hs.sub contDiff_const)
    refine hnum.div hden_sm fun ξ ↦ ?_
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsq0)
      (by nlinarith [Real.sin_sq_le_one (k * ξ)])
  exact isMKdVTravelingWaveODE_of_dense hsmooth (dense_sin_mul_ne_zero hk_pos) hode_U

/-- `u₄⁽²⁾` solves the mKdV PDE globally on `ℝ × ℝ` whenever `α ω > 0`,
`β ω > 0`, and `ε² = 1`. -/
theorem mkdvCase2_u4_isMKdVPDE {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : 0 < β * ω)
    (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase2_u4 α β ω ε) Set.univ := by
  have hfn : mkdvCase2_u4 α β ω ε = travelingWave ω (mkdvCase2_u4_profile α β ω ε) := by
    funext x t; simp
  rw [hfn]
  exact isMKdVPDE_of_travelingWaveODE isOpen_univ (mkdvCase2_u4_isMKdVTravelingWaveODE hαω hβω hε)

/-- Periodicity of `u₄⁽²⁾`: `mkdvCase2_u4_profile` is periodic with period
`3 π / (2 √(ω / β))` whenever `β ω > 0`. -/
theorem mkdvCase2_u4_profile_periodic {α β ω ε : ℝ} (hβω : 0 < β * ω) :
    Function.Periodic (mkdvCase2_u4_profile α β ω ε) (3 * Real.pi / (2 * Real.sqrt (ω / β))) := by
  intro ξ
  have hsq0 : Real.sqrt (ω / β) ≠ 0 := (Real.sqrt_pos.mpr (div_pos_of_mul_pos hβω)).ne'
  have harg : 2 / 3 * Real.sqrt (ω / β) * (ξ + 3 * Real.pi / (2 * Real.sqrt (ω / β))) =
      2 / 3 * Real.sqrt (ω / β) * ξ + Real.pi := by
    field_simp [hsq0]
  simp only [mkdvCase2_u4_profile_apply, harg, Real.sin_add_pi, neg_sq]

/-! ### Non-vacuity witnesses (Figures 2(a)–(b) and 3(a)–(b), `SD40.tex:560-561, 575-577`) -/

private lemma mkdvCase2_u2_nonconst {α β ω ε : ℝ} (hαω : 0 < α * ω) (hβω : β * ω < 0)
    (hε : ε ^ 2 = 1) :
    mkdvCase2_u2 α β ω ε 0 0 ≠ mkdvCase2_u2 α β ω ε 1 0 := by
  have hε0 : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
  have hω0 : ω ≠ 0 := right_ne_zero_of_mul hαω.ne'
  have hsq0 : Real.sqrt (α * ω) ≠ 0 := (Real.sqrt_pos.mpr hαω).ne'
  have hk_pos : 0 < 2 / 3 * Real.sqrt (-ω / β) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (neg_div_pos_of_mul_neg hβω))
  have hS0 : Real.sinh (2 / 3 * Real.sqrt (-ω / β)) ≠ 0 := Real.sinh_ne_zero.mpr hk_pos.ne'
  have hS3 : Real.sinh (2 / 3 * Real.sqrt (-ω / β)) ^ 2 + 3 ≠ 0 := by positivity
  simp only [mkdvCase2_u2_apply, mkdvCase2_u2_profile_apply, mul_zero, sub_zero, Real.sinh_zero,
    mul_one]
  intro heq
  have hdiff : ε * ω * (5 * Real.sinh (2 / 3 * Real.sqrt (-ω / β)) ^ 2 - 9) /
      (3 * Real.sqrt (α * ω) * (Real.sinh (2 / 3 * Real.sqrt (-ω / β)) ^ 2 + 3)) -
      ε * ω * (5 * 0 ^ 2 - 9) / (3 * Real.sqrt (α * ω) * (0 ^ 2 + 3)) = 0 :=
    sub_eq_zero.mpr heq.symm
  have hfac : ε * ω * (5 * Real.sinh (2 / 3 * Real.sqrt (-ω / β)) ^ 2 - 9) /
      (3 * Real.sqrt (α * ω) * (Real.sinh (2 / 3 * Real.sqrt (-ω / β)) ^ 2 + 3)) -
      ε * ω * (5 * 0 ^ 2 - 9) / (3 * Real.sqrt (α * ω) * (0 ^ 2 + 3)) =
      8 * ε * ω * Real.sinh (2 / 3 * Real.sqrt (-ω / β)) ^ 2 /
        (3 * Real.sqrt (α * ω) * (Real.sinh (2 / 3 * Real.sqrt (-ω / β)) ^ 2 + 3)) := by
    field_simp [hsq0, hS3]
    ring
  rw [hfac] at hdiff
  have hne : 8 * ε * ω * Real.sinh (2 / 3 * Real.sqrt (-ω / β)) ^ 2 /
      (3 * Real.sqrt (α * ω) * (Real.sinh (2 / 3 * Real.sqrt (-ω / β)) ^ 2 + 3)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hε0) hω0) (pow_ne_zero 2 hS0))
      (mul_ne_zero (mul_ne_zero (by norm_num) hsq0) hS3)
  exact hne hdiff

/-- Non-vacuity and non-constancy witness for Figure 2(a) (`SD40.tex:560`):
bell-type solution `u₂⁽²⁾` with `α = 1, β = -5/4, ω = 41/40, ε = -1`. -/
theorem mkdvCase2_fig2a_nonvacuity :
    IsMKdVPDE 1 (-5 / 4) (mkdvCase2_u2 1 (-5 / 4) (41 / 40) (-1)) Set.univ ∧
      mkdvCase2_u2 1 (-5 / 4) (41 / 40) (-1) 0 0 ≠
        mkdvCase2_u2 1 (-5 / 4) (41 / 40) (-1) 1 0 :=
  ⟨mkdvCase2_u2_isMKdVPDE (by norm_num) (by norm_num) (by norm_num),
   mkdvCase2_u2_nonconst (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity and non-constancy witness for Figure 2(b) (`SD40.tex:561`):
anti-bell-type solution `u₂⁽²⁾` with `α = 1, β = -5/4, ω = 41/40, ε = 1`. -/
theorem mkdvCase2_fig2b_nonvacuity :
    IsMKdVPDE 1 (-5 / 4) (mkdvCase2_u2 1 (-5 / 4) (41 / 40) 1) Set.univ ∧
      mkdvCase2_u2 1 (-5 / 4) (41 / 40) 1 0 0 ≠
        mkdvCase2_u2 1 (-5 / 4) (41 / 40) 1 1 0 :=
  ⟨mkdvCase2_u2_isMKdVPDE (by norm_num) (by norm_num) (by norm_num),
   mkdvCase2_u2_nonconst (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity and non-constancy witness for Figure 3(a) (`SD40.tex:575-576`):
periodic solution `u₃⁽²⁾` with `α = 1/4, β = 1/2, ω = 199/200, ε = 1`. -/
theorem mkdvCase2_fig3a_nonvacuity :
    IsMKdVPDE (1 / 4) (1 / 2) (mkdvCase2_u3 (1 / 4) (1 / 2) (199 / 200) 1) Set.univ ∧
      mkdvCase2_u3 (1 / 4) (1 / 2) (199 / 200) 1 0 0 ≠
        mkdvCase2_u3 (1 / 4) (1 / 2) (199 / 200) 1
          (3 * Real.pi / (4 * Real.sqrt ((199 / 200 : ℝ) / (1 / 2)))) 0 := by
  refine ⟨mkdvCase2_u3_isMKdVPDE (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hsq1 : Real.sqrt ((199 / 200 : ℝ) / (1 / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt ((1 / 4 : ℝ) * (199 / 200)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num)).ne'
  have harg : 2 / 3 * Real.sqrt ((199 / 200 : ℝ) / (1 / 2)) *
      (3 * Real.pi / (4 * Real.sqrt ((199 / 200 : ℝ) / (1 / 2)))) = Real.pi / 2 := by
    field_simp [hsq1]
    ring
  simp only [mkdvCase2_u3_apply, mkdvCase2_u3_profile_apply, mul_zero, sub_zero, Real.cos_zero,
    harg, Real.cos_pi_div_two]
  intro heq
  have hval : (1 : ℝ) * (199 / 200) * (5 * 1 ^ 2 + 9) /
      (3 * Real.sqrt (1 / 4 * (199 / 200)) * (1 ^ 2 - 3)) -
      1 * (199 / 200) * (5 * 0 ^ 2 + 9) /
      (3 * Real.sqrt (1 / 4 * (199 / 200)) * (0 ^ 2 - 3)) = 0 := sub_eq_zero.mpr heq
  have hred : (1 : ℝ) * (199 / 200) * (5 * 1 ^ 2 + 9) /
      (3 * Real.sqrt (1 / 4 * (199 / 200)) * (1 ^ 2 - 3)) -
      1 * (199 / 200) * (5 * 0 ^ 2 + 9) /
      (3 * Real.sqrt (1 / 4 * (199 / 200)) * (0 ^ 2 - 3)) =
      -199 / (150 * Real.sqrt (1 / 4 * (199 / 200))) := by
    field_simp [hsq2]
    ring
  rw [hred] at hval
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hsq2) hval

/-- Non-vacuity and non-constancy witness for Figure 3(b) (`SD40.tex:575, 577`):
periodic solution `u₄⁽²⁾` with `α = 1/4, β = 1/2, ω = 199/200, ε = 1`. -/
theorem mkdvCase2_fig3b_nonvacuity :
    IsMKdVPDE (1 / 4) (1 / 2) (mkdvCase2_u4 (1 / 4) (1 / 2) (199 / 200) 1) Set.univ ∧
      mkdvCase2_u4 (1 / 4) (1 / 2) (199 / 200) 1 0 0 ≠
        mkdvCase2_u4 (1 / 4) (1 / 2) (199 / 200) 1
          (3 * Real.pi / (4 * Real.sqrt ((199 / 200 : ℝ) / (1 / 2)))) 0 := by
  refine ⟨mkdvCase2_u4_isMKdVPDE (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hsq1 : Real.sqrt ((199 / 200 : ℝ) / (1 / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt ((1 / 4 : ℝ) * (199 / 200)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num)).ne'
  have harg : 2 / 3 * Real.sqrt ((199 / 200 : ℝ) / (1 / 2)) *
      (3 * Real.pi / (4 * Real.sqrt ((199 / 200 : ℝ) / (1 / 2)))) = Real.pi / 2 := by
    field_simp [hsq1]
    ring
  simp only [mkdvCase2_u4_apply, mkdvCase2_u4_profile_apply, mul_zero, sub_zero, Real.sin_zero,
    harg, Real.sin_pi_div_two]
  intro heq
  have hval : (1 : ℝ) * (199 / 200) * (5 * 0 ^ 2 + 9) /
      (3 * Real.sqrt (1 / 4 * (199 / 200)) * (0 ^ 2 - 3)) -
      1 * (199 / 200) * (5 * 1 ^ 2 + 9) /
      (3 * Real.sqrt (1 / 4 * (199 / 200)) * (1 ^ 2 - 3)) = 0 := sub_eq_zero.mpr heq
  have hred : (1 : ℝ) * (199 / 200) * (5 * 0 ^ 2 + 9) /
      (3 * Real.sqrt (1 / 4 * (199 / 200)) * (0 ^ 2 - 3)) -
      1 * (199 / 200) * (5 * 1 ^ 2 + 9) /
      (3 * Real.sqrt (1 / 4 * (199 / 200)) * (1 ^ 2 - 3)) =
      199 / (150 * Real.sqrt (1 / 4 * (199 / 200))) := by
    field_simp [hsq2]
    ring
  rw [hred] at hval
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hsq2) hval

end Papers.arxiv_2210_03302
