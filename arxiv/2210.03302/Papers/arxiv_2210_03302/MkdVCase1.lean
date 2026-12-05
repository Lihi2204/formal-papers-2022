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

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 3 Case (1): Weierstrass and Degenerate mKdV Solutions

This module formalizes Section 3 Case (1) (–, `SD40.tex:261-307`)
and the parameter instances of Figure 1(a)–(b) (`SD40.tex:544-545`) of `arXiv:2210.03302v1`,
using standard Lean axioms only.

## Main declarations

- `mkdvCase1_params_satisfy_system`: verification that the Case (1) parameter solution
  annihilates all seven algebraic equations of the projective Riccati reduction.
- `mkdvCase1_weierstrassProfile`, `mkdvCase1_weierstrass`: Weierstrass traveling-wave solution,
  with ODE and PDE verification (`mkdvCase1_weierstrass_isMKdVTravelingWaveODE`,
  `mkdvCase1_weierstrass_isMKdVPDE`).
- `mkdvCase1_u1`–`mkdvCase1_u4` (and `*_profile`): the four degenerate solitary and periodic wave
  solutions `u₁⁽¹⁾`, `u₂⁽¹⁾`, `u₃⁽¹⁾`, `u₄⁽¹⁾` obtained by substituting the hyperbolic and
  trigonometric conversion formulas (–) with `θ = -p q`,
  together with exact degeneration identities and ODE/PDE proofs.
- `mkdvCase1_fig1a_nonvacuity`, `mkdvCase1_fig1b_nonvacuity`: unconditional non-vacuity and
  non-constancy witnesses at the Figure 1(a)–(b) parameters.

## Source correspondence

-  (`SD40.tex:264-279`): `mkdvCase1_params_satisfy_system`.
-  (`SD40.tex:283-286`): `mkdvCase1_weierstrassProfile`, `mkdvCase1_weierstrass`,
  `mkdvCase1_weierstrassProfile_eq_ansatz`, `mkdvCase1_weierstrass_isMKdVTravelingWaveODE`,
  `mkdvCase1_weierstrass_isMKdVPDE`.
- `u₁⁽¹⁾`–`u₄⁽¹⁾` (`SD40.tex:291-307`): `mkdvCase1_u1`–`mkdvCase1_u4` and associated theorems.
- Figure 1(a)–(b) (`SD40.tex:544-545`): `mkdvCase1_fig1a_nonvacuity`,
  `mkdvCase1_fig1b_nonvacuity`.

## Formalization notes

None in Section 3 Case (1).
-/

public section

namespace Papers.arxiv_2210_03302

private lemma isMKdVTravelingWaveODE_congr {α β ω : ℝ} {φ₁ φ₂ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (heq : Set.EqOn φ₁ φ₂ s) (h₁ : IsMKdVTravelingWaveODE α β ω φ₁ s) :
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

private lemma weierstrassG₂_of_neg_mul (p q : ℝ) :
    (-p * q) ^ 2 / 12 = weierstrassG₂ p q := by
  rw [weierstrassG₂_def]; ring

private lemma weierstrassG₃_of_neg_mul (p q : ℝ) :
    -(-p * q) ^ 3 / 216 = weierstrassG₃ p q := by
  rw [weierstrassG₃_def]; ring

private lemma neg_three_beta_div_two_alpha_pos {α β : ℝ} (hαβ : α * β < 0) :
    0 < -3 * β / (2 * α) := by
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ.ne
  rcases lt_or_gt_of_ne hα with h | h
  · exact div_pos_of_neg_of_neg (by nlinarith) (by linarith)
  · exact div_pos (by nlinarith) (by linarith)

private lemma sqrt_case1_neg {α β p q : ℝ} (hαβ : α * β < 0) :
    Real.sqrt (-3 * β / (2 * α)) * Real.sqrt (-p * q) =
      Real.sqrt (6 * β * p * q / α) / 2 := by
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ.ne
  have h1 : 0 ≤ -3 * β / (2 * α) := (neg_three_beta_div_two_alpha_pos hαβ).le
  have h3 : (-3 * β / (2 * α)) * (-p * q) = (1 / 4 : ℝ) * (6 * β * p * q / α) := by
    field_simp [hα]; ring
  rw [← Real.sqrt_mul h1, h3, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [h4]; ring

private lemma sqrt_case1_pos {α β p q : ℝ} (hαβ : α * β < 0) :
    Real.sqrt (-3 * β / (2 * α)) * Real.sqrt (p * q) =
      Real.sqrt (-6 * β * p * q / α) / 2 := by
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ.ne
  have h1 : 0 ≤ -3 * β / (2 * α) := (neg_three_beta_div_two_alpha_pos hαβ).le
  have h3 : (-3 * β / (2 * α)) * (p * q) = (1 / 4 : ℝ) * (-6 * β * p * q / α) := by
    field_simp [hα]; ring
  rw [← Real.sqrt_mul h1, h3, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [h4]; ring

/-! ### Algebraic system and parameter solution -/

/-- The Case (1) parameter solution:
`a₀ = 0`, `a₁ = 0`, `b₁ = ε p √(-3 β / (2 α))`, `ω = β p q / 2`, `c₂ = 0`
satisfies all seven algebraic equations of `mkdvODE_of_projectiveRiccati_poly`
whenever `α β < 0`, `p ≠ 0`, and `ε² = 1`. -/
theorem mkdvCase1_params_satisfy_system {α β p q r ε : ℝ} (hαβ : α * β < 0) (hp : p ≠ 0)
    (hε : ε ^ 2 = 1) :
    let a₀ : ℝ := 0
    let a₁ : ℝ := 0
    let b₁ : ℝ := ε * p * Real.sqrt (-3 * β / (2 * α))
    let ω : ℝ := β * p * q / 2
    let c₂ : ℝ := 0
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
  intro a₀ a₁ b₁ ω c₂
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ.ne
  have hrad : 0 ≤ -3 * β / (2 * α) := (neg_three_beta_div_two_alpha_pos hαβ).le
  have hb1_sq : b₁ ^ 2 = -3 * β * p ^ 2 / (2 * α) := by
    dsimp [b₁]
    rw [mul_pow, mul_pow, hε, Real.sq_sqrt hrad]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [a₀, a₁, ω]
    rw [hb1_sq]
    have hdiv : α * (-3 * β * p ^ 2 / (2 * α)) * q * r / p = -3 * β * p * q * r / 2 := by
      field_simp [hα, hp]
    rw [hdiv]
    ring
  · dsimp [a₀, a₁, ω, c₂]
    rw [hb1_sq]
    have hdiv : 2 * α * (-3 * β * p ^ 2 / (2 * α)) * r ^ 2 / p = -3 * β * p * r ^ 2 := by
      field_simp [hα, hp]
    rw [hdiv]
    ring
  · dsimp [a₀, a₁, c₂]; ring
  · dsimp [a₀, a₁, c₂]; ring
  · dsimp [a₀, a₁]; ring
  · dsimp [a₀, a₁, c₂]; ring
  · dsimp [a₀, a₁]; ring

/-! ### Weierstrass elliptic traveling-wave solution -/

/-- Traveling-wave profile for the Case (1) Weierstrass solution:
`φ(ξ) = 12 ε √(-3 β / (2 α)) w'(ξ) / (p q + 12 w(ξ))`. -/
noncomputable def mkdvCase1_weierstrassProfile (α β p q ε : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  12 * ε * Real.sqrt (-3 * β / (2 * α)) * deriv w ξ / (p * q + 12 * w ξ)

@[simp]
lemma mkdvCase1_weierstrassProfile_apply (α β p q ε : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    mkdvCase1_weierstrassProfile α β p q ε w ξ =
      12 * ε * Real.sqrt (-3 * β / (2 * α)) * deriv w ξ / (p * q + 12 * w ξ) := by
  unfold mkdvCase1_weierstrassProfile; rfl

/-- Case (1) Weierstrass traveling-wave solution of the mKdV equation:
`u(x, t) = φ(x - (β p q / 2) t)`. -/
noncomputable def mkdvCase1_weierstrass (α β p q ε : ℝ) (w : ℝ → ℝ) (x t : ℝ) : ℝ :=
  travelingWave (β * p * q / 2) (mkdvCase1_weierstrassProfile α β p q ε w) x t

@[simp]
lemma mkdvCase1_weierstrass_apply (α β p q ε : ℝ) (w : ℝ → ℝ) (x t : ℝ) :
    mkdvCase1_weierstrass α β p q ε w x t =
      mkdvCase1_weierstrassProfile α β p q ε w (x - β * p * q / 2 * t) := by
  unfold mkdvCase1_weierstrass; simp

/-- For `p ≠ 0`, `mkdvCase1_weierstrassProfile` coincides with the projective Riccati ansatz
`mkdvAnsatz 0 0 (ε p √(-3 β / (2 α))) (riccatiSol1_F p q 1 w) (riccatiSol1_G p q w)`. -/
theorem mkdvCase1_weierstrassProfile_eq_ansatz {α β p q ε : ℝ} (hp : p ≠ 0) (w : ℝ → ℝ)
    (ξ : ℝ) :
    mkdvCase1_weierstrassProfile α β p q ε w ξ =
      mkdvAnsatz 0 0 (ε * p * Real.sqrt (-3 * β / (2 * α)))
        (riccatiSol1_F p q 1 w) (riccatiSol1_G p q w) ξ := by
  simp only [mkdvCase1_weierstrassProfile_apply, mkdvAnsatz_apply, riccatiSol1_G_apply,
    zero_mul, add_zero, zero_add]
  by_cases hden : p * q + 12 * w ξ = 0
  · simp [hden]
  · field_simp [hp, hden]

/-- Case (1) Weierstrass profile solves the traveling-wave mKdV ODE with wave
speed `ω = β p q / 2` on any open set `s` where `w` solves the degenerate Weierstrass ODE and
`p q + 12 w(ξ) ≠ 0`. -/
theorem mkdvCase1_weierstrass_isMKdVTravelingWaveODE {α β p q ε : ℝ} (hαβ : α * β < 0)
    (hε : ε ^ 2 = 1) {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s)
    (hden : ∀ ξ ∈ s, p * q + 12 * w ξ ≠ 0) :
    IsMKdVTravelingWaveODE α β (β * p * q / 2)
      (mkdvCase1_weierstrassProfile α β p q ε w) s := by
  by_cases hp : p = 0
  · subst hp
    set C : ℝ := ε * Real.sqrt (-3 * β / (2 * α))
    have hα : α ≠ 0 := left_ne_zero_of_mul hαβ.ne
    have hneg : 0 ≤ -3 * β / (2 * α) := by
      have h1 : -3 * β / (2 * α) = -3 * (α * β) / (2 * α ^ 2) := by field_simp [hα]
      rw [h1]
      exact div_nonneg (by linarith) (by positivity)
    have hC2 : C ^ 2 = -3 * β / (2 * α) := by
      dsimp [C]
      rw [mul_pow, hε, one_mul, Real.sq_sqrt hneg]
    have hw0 : ∀ ξ ∈ s, w ξ ≠ 0 := fun ξ hξ h ↦ hden ξ hξ (by simp [h])
    have hw1 : ∀ ξ ∈ s, HasDerivAt w (deriv w ξ) ξ := fun ξ hξ ↦
      (hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
    have hw2 : ∀ ξ ∈ s, HasDerivAt (deriv w) (deriv (deriv w) ξ) ξ := fun ξ hξ ↦
      (hw.differentiableOn_deriv.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
    have hw_sq : ∀ ξ ∈ s, deriv w ξ ^ 2 = 4 * w ξ ^ 3 := fun ξ hξ ↦ by
      have h := hw.ode_sq ξ hξ
      simp only [weierstrassG₂_def, weierstrassG₃_def] at h
      linarith
    have hw_sec : ∀ ξ ∈ s, deriv (deriv w) ξ = 6 * w ξ ^ 2 := fun ξ hξ ↦ by
      have h := hw.ode_second ξ hξ
      simp only [weierstrassG₂_def] at h
      linarith
    have hprof : ∀ ξ, mkdvCase1_weierstrassProfile α β 0 q ε w ξ = C * (deriv w ξ / w ξ) := by
      intro ξ
      simp only [mkdvCase1_weierstrassProfile_apply, zero_mul, zero_add]
      dsimp [C]
      by_cases h : w ξ = 0
      · simp [h]
      · field_simp [h]
    have hφ1 : ∀ ξ ∈ s, HasDerivAt (mkdvCase1_weierstrassProfile α β 0 q ε w) (2 * C * w ξ) ξ := by
      intro ξ hξ
      have hrew : mkdvCase1_weierstrassProfile α β 0 q ε w = fun x ↦ C * (deriv w x / w x) :=
        funext hprof
      rw [hrew]
      convert ((hw2 ξ hξ).div (hw1 ξ hξ) (hw0 ξ hξ)).const_mul C using 1
      have hsq : deriv w ξ * deriv w ξ = 4 * w ξ ^ 3 := by
        rw [← sq]; exact hw_sq ξ hξ
      rw [hw_sec ξ hξ, hsq]
      field_simp [hw0 ξ hξ]
      ring
    have hφ1_ev : ∀ ξ ∈ s,
        deriv (mkdvCase1_weierstrassProfile α β 0 q ε w) =ᶠ[nhds ξ] fun x ↦ 2 * C * w x := by
      intro ξ hξ
      filter_upwards [hs.mem_nhds hξ] with x hx using (hφ1 x hx).deriv
    have hφ2 : ∀ ξ ∈ s,
        HasDerivAt (deriv (mkdvCase1_weierstrassProfile α β 0 q ε w)) (2 * C * deriv w ξ) ξ := by
      intro ξ hξ
      refine HasDerivAt.congr_of_eventuallyEq ?_ (hφ1_ev ξ hξ)
      exact (hw1 ξ hξ).const_mul (2 * C)
    have hφ2_ev : ∀ ξ ∈ s,
        deriv (deriv (mkdvCase1_weierstrassProfile α β 0 q ε w)) =ᶠ[nhds ξ]
          fun x ↦ 2 * C * deriv w x := by
      intro ξ hξ
      filter_upwards [hs.mem_nhds hξ] with x hx using (hφ2 x hx).deriv
    have hφ3 : ∀ ξ ∈ s,
        HasDerivAt (deriv (deriv (mkdvCase1_weierstrassProfile α β 0 q ε w)))
          (12 * C * w ξ ^ 2) ξ := by
      intro ξ hξ
      refine HasDerivAt.congr_of_eventuallyEq ?_ (hφ2_ev ξ hξ)
      convert (hw2 ξ hξ).const_mul (2 * C) using 1
      rw [hw_sec ξ hξ]
      ring
    refine
      { differentiableOn := fun ξ hξ ↦ (hφ1 ξ hξ).differentiableAt.differentiableWithinAt
        differentiableOn_deriv := fun ξ hξ ↦ (hφ2 ξ hξ).differentiableAt.differentiableWithinAt
        differentiableOn_deriv2 := fun ξ hξ ↦ (hφ3 ξ hξ).differentiableAt.differentiableWithinAt
        ode := ?_ }
    intro ξ hξ
    rw [deriv3_def, (hφ1 ξ hξ).deriv, (hφ3 ξ hξ).deriv, hprof ξ]
    have hpow : (C * (deriv w ξ / w ξ)) ^ 2 = C ^ 2 * (4 * w ξ ^ 3) / w ξ ^ 2 := by
      rw [mul_pow, div_pow, hw_sq ξ hξ]; ring
    rw [hpow, hC2]
    field_simp [hα, hw0 ξ hξ]
    ring
  · have hfn : mkdvCase1_weierstrassProfile α β p q ε w =
        mkdvAnsatz 0 0 (ε * p * Real.sqrt (-3 * β / (2 * α)))
          (riccatiSol1_F p q 1 w) (riccatiSol1_G p q w) :=
      funext fun ξ ↦ mkdvCase1_weierstrassProfile_eq_ansatz hp w ξ
    rw [hfn]
    have hFG := riccatiSol1_isProjectiveRiccati (r := (1 : ℝ)) hp one_ne_zero hs hw hden
    have hquad : ∀ ξ ∈ s, riccatiSol1_G p q w ξ ^ 2 =
        -q / p + 2 * 1 / p * riccatiSol1_F p q 1 w ξ + 0 * riccatiSol1_F p q 1 w ξ ^ 2 := by
      intro ξ hξ
      simpa using riccatiSol1_quad (r := (1 : ℝ)) hp one_ne_zero hw hden ξ hξ
    obtain ⟨hc10, hc20, hc30, hc40, hc11, hc21, hc31⟩ :=
      mkdvCase1_params_satisfy_system (q := q) (r := (1 : ℝ)) hαβ hp hε
    exact mkdvODE_of_projectiveRiccati_poly hp hs hFG hquad hc10 hc20 hc30 hc40 hc11 hc21 hc31

/-- Case (1) Weierstrass traveling-wave solution solves the mKdV PDE on `{(x, t) | x - (β p q /
2) t ∈ s}`. -/
theorem mkdvCase1_weierstrass_isMKdVPDE {α β p q ε : ℝ} (hαβ : α * β < 0)
    (hε : ε ^ 2 = 1) {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s)
    (hden : ∀ ξ ∈ s, p * q + 12 * w ξ ≠ 0) :
    IsMKdVPDE α β (mkdvCase1_weierstrass α β p q ε w)
      {v : ℝ × ℝ | v.1 - β * p * q / 2 * v.2 ∈ s} :=
  isMKdVPDE_of_travelingWaveODE hs
    (mkdvCase1_weierstrass_isMKdVTravelingWaveODE hαβ hε hs hw hden)

/-! ### Degenerate solution `u₁⁽¹⁾` (kink / anti-kink solitary wave) -/

/-- Profile for the degenerate kink/anti-kink solution `u₁⁽¹⁾` (`SD40.tex:292-294`):
`φ(ξ) = -(ε / 2) √(6 β p q / α) tanh((√(-p q) / 2) ξ)`. -/
noncomputable def mkdvCase1_u1_profile (α β p q ε ξ : ℝ) : ℝ :=
  -(ε / 2) * Real.sqrt (6 * β * p * q / α) * Real.tanh (Real.sqrt (-p * q) / 2 * ξ)

@[simp]
lemma mkdvCase1_u1_profile_apply (α β p q ε ξ : ℝ) :
    mkdvCase1_u1_profile α β p q ε ξ =
      -(ε / 2) * Real.sqrt (6 * β * p * q / α) * Real.tanh (Real.sqrt (-p * q) / 2 * ξ) := by
  unfold mkdvCase1_u1_profile; rfl

/-- Degenerate kink/anti-kink solitary wave solution `u₁⁽¹⁾(x, t)` (`SD40.tex:292-294`). -/
noncomputable def mkdvCase1_u1 (α β p q ε x t : ℝ) : ℝ :=
  travelingWave (β * p * q / 2) (mkdvCase1_u1_profile α β p q ε) x t

@[simp]
lemma mkdvCase1_u1_apply (α β p q ε x t : ℝ) :
    mkdvCase1_u1 α β p q ε x t =
      mkdvCase1_u1_profile α β p q ε (x - β * p * q / 2 * t) := by
  unfold mkdvCase1_u1; simp

/-- Degeneration identity for `u₁⁽¹⁾`: substituting `degWeierstrassSech (-p q)` into
`mkdvCase1_weierstrassProfile` yields `mkdvCase1_u1_profile` for all `ξ ∈ ℝ`. -/
theorem mkdvCase1_u1_profile_eq_weierstrass {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : p * q < 0)
    (ξ : ℝ) :
    mkdvCase1_weierstrassProfile α β p q ε (degWeierstrassSech (-p * q)) ξ =
      mkdvCase1_u1_profile α β p q ε ξ := by
  have hp : p ≠ 0 := left_ne_zero_of_mul hpq.ne
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq.ne
  set k : ℝ := Real.sqrt (-p * q) / 2
  have hch0 : Real.cosh (k * ξ) ≠ 0 := (Real.cosh_pos _).ne'
  have hderiv : deriv (degWeierstrassSech (-p * q)) ξ =
      (-p * q) / 2 * k * Real.sinh (k * ξ) / Real.cosh (k * ξ) ^ 3 :=
    (degWeierstrassSech_hasDerivAt ξ).deriv
  have hden : p * q + 12 * degWeierstrassSech (-p * q) ξ =
      -3 * (-p * q) / Real.cosh (k * ξ) ^ 2 := by
    simp only [degWeierstrassSech_apply]
    change p * q + 12 * (-p * q / 12 - -p * q / 4 / Real.cosh (k * ξ) ^ 2) = _
    ring
  simp only [mkdvCase1_weierstrassProfile_apply, mkdvCase1_u1_profile_apply, hderiv, hden,
    Real.tanh_eq_sinh_div_cosh]
  have hsqrt := sqrt_case1_neg hαβ (p := p) (q := q)
  have hcore : 12 * ((-p * q) / 2 * k * Real.sinh (k * ξ) / Real.cosh (k * ξ) ^ 3) /
      (-3 * (-p * q) / Real.cosh (k * ξ) ^ 2) =
      -Real.sqrt (-p * q) * (Real.sinh (k * ξ) / Real.cosh (k * ξ)) := by
    dsimp [k]
    field_simp [hp, hq, hch0]
    ring
  calc
    12 * ε * Real.sqrt (-3 * β / (2 * α)) *
        (-p * q / 2 * k * Real.sinh (k * ξ) / Real.cosh (k * ξ) ^ 3) /
        (-3 * (-p * q) / Real.cosh (k * ξ) ^ 2)
      = ε * Real.sqrt (-3 * β / (2 * α)) *
          (12 * (-p * q / 2 * k * Real.sinh (k * ξ) / Real.cosh (k * ξ) ^ 3) /
            (-3 * (-p * q) / Real.cosh (k * ξ) ^ 2)) := by ring
    _ = ε * Real.sqrt (-3 * β / (2 * α)) *
          (-Real.sqrt (-p * q) * (Real.sinh (k * ξ) / Real.cosh (k * ξ))) := by rw [hcore]
    _ = -ε * (Real.sqrt (-3 * β / (2 * α)) * Real.sqrt (-p * q)) *
          (Real.sinh (k * ξ) / Real.cosh (k * ξ)) := by ring
    _ = -ε * (Real.sqrt (6 * β * p * q / α) / 2) *
          (Real.sinh (k * ξ) / Real.cosh (k * ξ)) := by rw [hsqrt]
    _ = -(ε / 2) * Real.sqrt (6 * β * p * q / α) *
          (Real.sinh (k * ξ) / Real.cosh (k * ξ)) := by ring

/-- `u₁⁽¹⁾` solves the traveling-wave mKdV ODE on all of `ℝ` whenever `α β < 0`, `p q < 0`,
and `ε² = 1`. -/
theorem mkdvCase1_u1_isMKdVTravelingWaveODE {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : p * q < 0)
    (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β (β * p * q / 2) (mkdvCase1_u1_profile α β p q ε) Set.univ := by
  have hθ : 0 < -p * q := by linarith
  have hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q)
      (degWeierstrassSech (-p * q)) Set.univ := by
    have h := degWeierstrassSech_isWeierstrassODE hθ
    rwa [weierstrassG₂_of_neg_mul, weierstrassG₃_of_neg_mul] at h
  have hden : ∀ ξ ∈ (Set.univ : Set ℝ), p * q + 12 * degWeierstrassSech (-p * q) ξ ≠ 0 := by
    intro ξ _
    have hch0 : Real.cosh (Real.sqrt (-p * q) / 2 * ξ) ≠ 0 := (Real.cosh_pos _).ne'
    have hrew : p * q + 12 * degWeierstrassSech (-p * q) ξ =
        -3 * (-p * q) / Real.cosh (Real.sqrt (-p * q) / 2 * ξ) ^ 2 := by
      simp only [degWeierstrassSech_apply]; ring
    rw [hrew]
    exact div_ne_zero (mul_ne_zero (by norm_num) hθ.ne') (pow_ne_zero 2 hch0)
  have hode := mkdvCase1_weierstrass_isMKdVTravelingWaveODE hαβ hε isOpen_univ hw hden
  exact isMKdVTravelingWaveODE_congr isOpen_univ
    (fun ξ _ ↦ mkdvCase1_u1_profile_eq_weierstrass hαβ hpq ξ) hode

/-- `u₁⁽¹⁾` solves the mKdV PDE globally on `ℝ × ℝ` whenever `α β < 0`,
`p q < 0`, and `ε² = 1`. -/
theorem mkdvCase1_u1_isMKdVPDE {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : p * q < 0)
    (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase1_u1 α β p q ε) Set.univ := by
  have hfn : mkdvCase1_u1 α β p q ε =
      travelingWave (β * p * q / 2) (mkdvCase1_u1_profile α β p q ε) := by
    funext x t; simp
  rw [hfn]
  exact isMKdVPDE_of_travelingWaveODE isOpen_univ (mkdvCase1_u1_isMKdVTravelingWaveODE hαβ hpq hε)

/-! ### Degenerate solution `u₂⁽¹⁾` (singular hyperbolic wave) -/

/-- Profile for the degenerate singular hyperbolic solution `u₂⁽¹⁾` (`SD40.tex:295-297`):
`φ(ξ) = -(ε / 2) √(6 β p q / α) (cosh((√(-p q) / 2) ξ) / sinh((√(-p q) / 2) ξ))`. -/
noncomputable def mkdvCase1_u2_profile (α β p q ε ξ : ℝ) : ℝ :=
  -(ε / 2) * Real.sqrt (6 * β * p * q / α) *
    (Real.cosh (Real.sqrt (-p * q) / 2 * ξ) / Real.sinh (Real.sqrt (-p * q) / 2 * ξ))

@[simp]
lemma mkdvCase1_u2_profile_apply (α β p q ε ξ : ℝ) :
    mkdvCase1_u2_profile α β p q ε ξ =
      -(ε / 2) * Real.sqrt (6 * β * p * q / α) *
        (Real.cosh (Real.sqrt (-p * q) / 2 * ξ) / Real.sinh (Real.sqrt (-p * q) / 2 * ξ)) := by
  unfold mkdvCase1_u2_profile; rfl

/-- Degenerate singular hyperbolic solution `u₂⁽¹⁾(x, t)` (`SD40.tex:295-297`). -/
noncomputable def mkdvCase1_u2 (α β p q ε x t : ℝ) : ℝ :=
  travelingWave (β * p * q / 2) (mkdvCase1_u2_profile α β p q ε) x t

@[simp]
lemma mkdvCase1_u2_apply (α β p q ε x t : ℝ) :
    mkdvCase1_u2 α β p q ε x t =
      mkdvCase1_u2_profile α β p q ε (x - β * p * q / 2 * t) := by
  unfold mkdvCase1_u2; simp

/-- Degeneration identity for `u₂⁽¹⁾`: substituting `degWeierstrassCsch (-p q)` into
`mkdvCase1_weierstrassProfile` yields `mkdvCase1_u2_profile` for all `ξ ≠ 0`. -/
theorem mkdvCase1_u2_profile_eq_weierstrass {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : p * q < 0)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    mkdvCase1_weierstrassProfile α β p q ε (degWeierstrassCsch (-p * q)) ξ =
      mkdvCase1_u2_profile α β p q ε ξ := by
  have hp : p ≠ 0 := left_ne_zero_of_mul hpq.ne
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq.ne
  have hθ : 0 < -p * q := by linarith
  set k : ℝ := Real.sqrt (-p * q) / 2
  have hk_pos : 0 < k := div_pos (Real.sqrt_pos.mpr hθ) (by norm_num)
  have hsh0 : Real.sinh (k * ξ) ≠ 0 := fun h ↦
    (mul_ne_zero hk_pos.ne' hξ) (Real.sinh_eq_zero.mp h)
  have hderiv : deriv (degWeierstrassCsch (-p * q)) ξ =
      -(-p * q) / 2 * k * Real.cosh (k * ξ) / Real.sinh (k * ξ) ^ 3 :=
    (degWeierstrassCsch_hasDerivAt hθ hξ).deriv
  have hden : p * q + 12 * degWeierstrassCsch (-p * q) ξ =
      3 * (-p * q) / Real.sinh (k * ξ) ^ 2 := by
    simp only [degWeierstrassCsch_apply]
    change p * q + 12 * (-p * q / 12 + -p * q / 4 / Real.sinh (k * ξ) ^ 2) = _
    ring
  simp only [mkdvCase1_weierstrassProfile_apply, mkdvCase1_u2_profile_apply, hderiv, hden]
  have hsqrt := sqrt_case1_neg hαβ (p := p) (q := q)
  have hcore : 12 * (-(-p * q) / 2 * k * Real.cosh (k * ξ) / Real.sinh (k * ξ) ^ 3) /
      (3 * (-p * q) / Real.sinh (k * ξ) ^ 2) =
      -Real.sqrt (-p * q) * (Real.cosh (k * ξ) / Real.sinh (k * ξ)) := by
    dsimp [k]
    field_simp [hp, hq, hsh0]
    ring
  calc
    12 * ε * Real.sqrt (-3 * β / (2 * α)) *
        (-(-p * q) / 2 * k * Real.cosh (k * ξ) / Real.sinh (k * ξ) ^ 3) /
        (3 * (-p * q) / Real.sinh (k * ξ) ^ 2)
      = ε * Real.sqrt (-3 * β / (2 * α)) *
          (12 * (-(-p * q) / 2 * k * Real.cosh (k * ξ) / Real.sinh (k * ξ) ^ 3) /
            (3 * (-p * q) / Real.sinh (k * ξ) ^ 2)) := by ring
    _ = ε * Real.sqrt (-3 * β / (2 * α)) *
          (-Real.sqrt (-p * q) * (Real.cosh (k * ξ) / Real.sinh (k * ξ))) := by rw [hcore]
    _ = -ε * (Real.sqrt (-3 * β / (2 * α)) * Real.sqrt (-p * q)) *
          (Real.cosh (k * ξ) / Real.sinh (k * ξ)) := by ring
    _ = -ε * (Real.sqrt (6 * β * p * q / α) / 2) *
          (Real.cosh (k * ξ) / Real.sinh (k * ξ)) := by rw [hsqrt]
    _ = -(ε / 2) * Real.sqrt (6 * β * p * q / α) *
          (Real.cosh (k * ξ) / Real.sinh (k * ξ)) := by ring

/-- `u₂⁽¹⁾` solves the traveling-wave mKdV ODE on `{ξ | ξ ≠ 0}` whenever `α β < 0`, `p q < 0`,
and `ε² = 1`. -/
theorem mkdvCase1_u2_isMKdVTravelingWaveODE {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : p * q < 0)
    (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β (β * p * q / 2) (mkdvCase1_u2_profile α β p q ε)
      {ξ : ℝ | ξ ≠ 0} := by
  have hθ : 0 < -p * q := by linarith
  have hk_pos : 0 < Real.sqrt (-p * q) / 2 := div_pos (Real.sqrt_pos.mpr hθ) (by norm_num)
  have hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q)
      (degWeierstrassCsch (-p * q)) {ξ : ℝ | ξ ≠ 0} := by
    have h := degWeierstrassCsch_isWeierstrassODE hθ
    rwa [weierstrassG₂_of_neg_mul, weierstrassG₃_of_neg_mul] at h
  have hden : ∀ ξ ∈ ({ξ : ℝ | ξ ≠ 0} : Set ℝ),
      p * q + 12 * degWeierstrassCsch (-p * q) ξ ≠ 0 := by
    intro ξ hξ
    have hsh0 : Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ≠ 0 := fun h ↦
      (mul_ne_zero hk_pos.ne' hξ) (Real.sinh_eq_zero.mp h)
    have hrew : p * q + 12 * degWeierstrassCsch (-p * q) ξ =
        3 * (-p * q) / Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ^ 2 := by
      simp only [degWeierstrassCsch_apply]; ring
    rw [hrew]
    exact div_ne_zero (mul_ne_zero (by norm_num) hθ.ne') (pow_ne_zero 2 hsh0)
  have hode := mkdvCase1_weierstrass_isMKdVTravelingWaveODE hαβ hε isOpen_ne hw hden
  exact isMKdVTravelingWaveODE_congr isOpen_ne
    (fun ξ hξ ↦ mkdvCase1_u2_profile_eq_weierstrass hαβ hpq hξ) hode

/-- `u₂⁽¹⁾` solves the mKdV PDE on `{(x, t) | x - (β p q / 2) t ≠ 0}` whenever
`α β < 0`, `p q < 0`, and `ε² = 1`. -/
theorem mkdvCase1_u2_isMKdVPDE {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : p * q < 0)
    (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase1_u2 α β p q ε)
      {v : ℝ × ℝ | v.1 - β * p * q / 2 * v.2 ≠ 0} :=
  isMKdVPDE_of_travelingWaveODE isOpen_ne (mkdvCase1_u2_isMKdVTravelingWaveODE hαβ hpq hε)

/-! ### Degenerate solution `u₃⁽¹⁾` (tangent periodic wave) -/

/-- Profile for the degenerate tangent periodic solution `u₃⁽¹⁾` (`SD40.tex:300-302`):
`φ(ξ) = (ε / 2) √(-6 β p q / α) tan((√(p q) / 2) ξ)`. -/
noncomputable def mkdvCase1_u3_profile (α β p q ε ξ : ℝ) : ℝ :=
  (ε / 2) * Real.sqrt (-6 * β * p * q / α) * Real.tan (Real.sqrt (p * q) / 2 * ξ)

@[simp]
lemma mkdvCase1_u3_profile_apply (α β p q ε ξ : ℝ) :
    mkdvCase1_u3_profile α β p q ε ξ =
      (ε / 2) * Real.sqrt (-6 * β * p * q / α) * Real.tan (Real.sqrt (p * q) / 2 * ξ) := by
  unfold mkdvCase1_u3_profile; rfl

/-- Degenerate tangent periodic solution `u₃⁽¹⁾(x, t)` (`SD40.tex:300-302`). -/
noncomputable def mkdvCase1_u3 (α β p q ε x t : ℝ) : ℝ :=
  travelingWave (β * p * q / 2) (mkdvCase1_u3_profile α β p q ε) x t

@[simp]
lemma mkdvCase1_u3_apply (α β p q ε x t : ℝ) :
    mkdvCase1_u3 α β p q ε x t =
      mkdvCase1_u3_profile α β p q ε (x - β * p * q / 2 * t) := by
  unfold mkdvCase1_u3; simp

/-- Degeneration identity for `u₃⁽¹⁾`: substituting `degWeierstrassSec (-p q)` into
`mkdvCase1_weierstrassProfile` yields `mkdvCase1_u3_profile` wherever
`cos((√(p q) / 2) ξ) ≠ 0`. -/
theorem mkdvCase1_u3_profile_eq_weierstrass {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : 0 < p * q)
    {ξ : ℝ} (hcos0 : Real.cos (Real.sqrt (p * q) / 2 * ξ) ≠ 0) :
    mkdvCase1_weierstrassProfile α β p q ε (degWeierstrassSec (-p * q)) ξ =
      mkdvCase1_u3_profile α β p q ε ξ := by
  have hp : p ≠ 0 := left_ne_zero_of_mul hpq.ne'
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq.ne'
  have hneg : -(-p * q) = p * q := by ring
  set k : ℝ := Real.sqrt (p * q) / 2
  have hcos0' : Real.cos (Real.sqrt (-(-p * q)) / 2 * ξ) ≠ 0 := by rwa [hneg]
  have hderiv : deriv (degWeierstrassSec (-p * q)) ξ =
      p * q / 2 * k * Real.sin (k * ξ) / Real.cos (k * ξ) ^ 3 := by
    have h := (degWeierstrassSec_hasDerivAt hcos0').deriv
    rwa [hneg] at h
  have hden : p * q + 12 * degWeierstrassSec (-p * q) ξ =
      3 * (p * q) / Real.cos (k * ξ) ^ 2 := by
    simp only [degWeierstrassSec_apply, hneg]
    change p * q + 12 * (-p * q / 12 - -p * q / 4 / Real.cos (k * ξ) ^ 2) = _
    ring
  simp only [mkdvCase1_weierstrassProfile_apply, mkdvCase1_u3_profile_apply, hderiv, hden,
    Real.tan_eq_sin_div_cos]
  have hsqrt := sqrt_case1_pos hαβ (p := p) (q := q)
  have hcore : 12 * (p * q / 2 * k * Real.sin (k * ξ) / Real.cos (k * ξ) ^ 3) /
      (3 * (p * q) / Real.cos (k * ξ) ^ 2) =
      Real.sqrt (p * q) * (Real.sin (k * ξ) / Real.cos (k * ξ)) := by
    dsimp [k]
    field_simp [hp, hq, hcos0]
    ring
  calc
    12 * ε * Real.sqrt (-3 * β / (2 * α)) *
        (p * q / 2 * k * Real.sin (k * ξ) / Real.cos (k * ξ) ^ 3) /
        (3 * (p * q) / Real.cos (k * ξ) ^ 2)
      = ε * Real.sqrt (-3 * β / (2 * α)) *
          (12 * (p * q / 2 * k * Real.sin (k * ξ) / Real.cos (k * ξ) ^ 3) /
            (3 * (p * q) / Real.cos (k * ξ) ^ 2)) := by ring
    _ = ε * Real.sqrt (-3 * β / (2 * α)) *
          (Real.sqrt (p * q) * (Real.sin (k * ξ) / Real.cos (k * ξ))) := by rw [hcore]
    _ = ε * (Real.sqrt (-3 * β / (2 * α)) * Real.sqrt (p * q)) *
          (Real.sin (k * ξ) / Real.cos (k * ξ)) := by ring
    _ = ε * (Real.sqrt (-6 * β * p * q / α) / 2) *
          (Real.sin (k * ξ) / Real.cos (k * ξ)) := by rw [hsqrt]
    _ = (ε / 2) * Real.sqrt (-6 * β * p * q / α) *
          (Real.sin (k * ξ) / Real.cos (k * ξ)) := by ring

/-- `u₃⁽¹⁾` solves the traveling-wave mKdV ODE on `{ξ | cos((√(p q) / 2) ξ) ≠ 0}` whenever
`α β < 0`, `p q > 0`, and `ε² = 1`. -/
theorem mkdvCase1_u3_isMKdVTravelingWaveODE {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : 0 < p * q)
    (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β (β * p * q / 2) (mkdvCase1_u3_profile α β p q ε)
      {ξ : ℝ | Real.cos (Real.sqrt (p * q) / 2 * ξ) ≠ 0} := by
  have hθ : -p * q < 0 := by linarith
  have hneg : -(-p * q) = p * q := by ring
  have hopen : IsOpen {ξ : ℝ | Real.cos (Real.sqrt (p * q) / 2 * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q)
      (degWeierstrassSec (-p * q)) {ξ : ℝ | Real.cos (Real.sqrt (p * q) / 2 * ξ) ≠ 0} := by
    have h := degWeierstrassSec_isWeierstrassODE hθ
    rw [weierstrassG₂_of_neg_mul, weierstrassG₃_of_neg_mul, hneg] at h
    exact h
  have hden : ∀ ξ ∈ {ξ : ℝ | Real.cos (Real.sqrt (p * q) / 2 * ξ) ≠ 0},
      p * q + 12 * degWeierstrassSec (-p * q) ξ ≠ 0 := by
    intro ξ hcos0
    have hrew : p * q + 12 * degWeierstrassSec (-p * q) ξ =
        3 * (p * q) / Real.cos (Real.sqrt (p * q) / 2 * ξ) ^ 2 := by
      simp only [degWeierstrassSec_apply, hneg]; ring
    rw [hrew]
    exact div_ne_zero (mul_ne_zero (by norm_num) hpq.ne') (pow_ne_zero 2 hcos0)
  have hode := mkdvCase1_weierstrass_isMKdVTravelingWaveODE hαβ hε hopen hw hden
  exact isMKdVTravelingWaveODE_congr hopen
    (fun ξ hξ ↦ mkdvCase1_u3_profile_eq_weierstrass hαβ hpq hξ) hode

/-- `u₃⁽¹⁾` solves the mKdV PDE wherever
`cos((√(p q) / 2) (x - (β p q / 2) t)) ≠ 0`. -/
theorem mkdvCase1_u3_isMKdVPDE {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : 0 < p * q)
    (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase1_u3 α β p q ε)
      {v : ℝ × ℝ | Real.cos (Real.sqrt (p * q) / 2 * (v.1 - β * p * q / 2 * v.2)) ≠ 0} := by
  have hopen : IsOpen {ξ : ℝ | Real.cos (Real.sqrt (p * q) / 2 * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  exact isMKdVPDE_of_travelingWaveODE hopen (mkdvCase1_u3_isMKdVTravelingWaveODE hαβ hpq hε)

/-! ### Degenerate solution `u₄⁽¹⁾` (cotangent periodic wave) -/

/-- Profile for the degenerate cotangent periodic solution `u₄⁽¹⁾` (`SD40.tex:303-305`):
`φ(ξ) = -(ε / 2) √(-6 β p q / α) (cos((√(p q) / 2) ξ) / sin((√(p q) / 2) ξ))`. -/
noncomputable def mkdvCase1_u4_profile (α β p q ε ξ : ℝ) : ℝ :=
  -(ε / 2) * Real.sqrt (-6 * β * p * q / α) *
    (Real.cos (Real.sqrt (p * q) / 2 * ξ) / Real.sin (Real.sqrt (p * q) / 2 * ξ))

@[simp]
lemma mkdvCase1_u4_profile_apply (α β p q ε ξ : ℝ) :
    mkdvCase1_u4_profile α β p q ε ξ =
      -(ε / 2) * Real.sqrt (-6 * β * p * q / α) *
        (Real.cos (Real.sqrt (p * q) / 2 * ξ) / Real.sin (Real.sqrt (p * q) / 2 * ξ)) := by
  unfold mkdvCase1_u4_profile; rfl

/-- Degenerate cotangent periodic solution `u₄⁽¹⁾(x, t)` (`SD40.tex:303-305`). -/
noncomputable def mkdvCase1_u4 (α β p q ε x t : ℝ) : ℝ :=
  travelingWave (β * p * q / 2) (mkdvCase1_u4_profile α β p q ε) x t

@[simp]
lemma mkdvCase1_u4_apply (α β p q ε x t : ℝ) :
    mkdvCase1_u4 α β p q ε x t =
      mkdvCase1_u4_profile α β p q ε (x - β * p * q / 2 * t) := by
  unfold mkdvCase1_u4; simp

/-- Degeneration identity for `u₄⁽¹⁾`: substituting `degWeierstrassCsc (-p q)` into
`mkdvCase1_weierstrassProfile` yields `mkdvCase1_u4_profile` wherever
`sin((√(p q) / 2) ξ) ≠ 0`. -/
theorem mkdvCase1_u4_profile_eq_weierstrass {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : 0 < p * q)
    {ξ : ℝ} (hsin0 : Real.sin (Real.sqrt (p * q) / 2 * ξ) ≠ 0) :
    mkdvCase1_weierstrassProfile α β p q ε (degWeierstrassCsc (-p * q)) ξ =
      mkdvCase1_u4_profile α β p q ε ξ := by
  have hp : p ≠ 0 := left_ne_zero_of_mul hpq.ne'
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq.ne'
  have hneg : -(-p * q) = p * q := by ring
  set k : ℝ := Real.sqrt (p * q) / 2
  have hsin0' : Real.sin (Real.sqrt (-(-p * q)) / 2 * ξ) ≠ 0 := by rwa [hneg]
  have hderiv : deriv (degWeierstrassCsc (-p * q)) ξ =
      (-p * q) / 2 * k * Real.cos (k * ξ) / Real.sin (k * ξ) ^ 3 := by
    have h := (degWeierstrassCsc_hasDerivAt hsin0').deriv
    rwa [hneg] at h
  have hden : p * q + 12 * degWeierstrassCsc (-p * q) ξ =
      -3 * (-p * q) / Real.sin (k * ξ) ^ 2 := by
    simp only [degWeierstrassCsc_apply, hneg]
    change p * q + 12 * (-p * q / 12 - -p * q / 4 / Real.sin (k * ξ) ^ 2) = _
    ring
  simp only [mkdvCase1_weierstrassProfile_apply, mkdvCase1_u4_profile_apply, hderiv, hden]
  have hsqrt := sqrt_case1_pos hαβ (p := p) (q := q)
  have hcore : 12 * ((-p * q) / 2 * k * Real.cos (k * ξ) / Real.sin (k * ξ) ^ 3) /
      (-3 * (-p * q) / Real.sin (k * ξ) ^ 2) =
      -Real.sqrt (p * q) * (Real.cos (k * ξ) / Real.sin (k * ξ)) := by
    dsimp [k]
    field_simp [hp, hq, hsin0]
    ring
  calc
    12 * ε * Real.sqrt (-3 * β / (2 * α)) *
        (-p * q / 2 * k * Real.cos (k * ξ) / Real.sin (k * ξ) ^ 3) /
        (-3 * (-p * q) / Real.sin (k * ξ) ^ 2)
      = ε * Real.sqrt (-3 * β / (2 * α)) *
          (12 * (-p * q / 2 * k * Real.cos (k * ξ) / Real.sin (k * ξ) ^ 3) /
            (-3 * (-p * q) / Real.sin (k * ξ) ^ 2)) := by ring
    _ = ε * Real.sqrt (-3 * β / (2 * α)) *
          (-Real.sqrt (p * q) * (Real.cos (k * ξ) / Real.sin (k * ξ))) := by rw [hcore]
    _ = -ε * (Real.sqrt (-3 * β / (2 * α)) * Real.sqrt (p * q)) *
          (Real.cos (k * ξ) / Real.sin (k * ξ)) := by ring
    _ = -ε * (Real.sqrt (-6 * β * p * q / α) / 2) *
          (Real.cos (k * ξ) / Real.sin (k * ξ)) := by rw [hsqrt]
    _ = -(ε / 2) * Real.sqrt (-6 * β * p * q / α) *
          (Real.cos (k * ξ) / Real.sin (k * ξ)) := by ring

/-- `u₄⁽¹⁾` solves the traveling-wave mKdV ODE on `{ξ | sin((√(p q) / 2) ξ) ≠ 0}` whenever
`α β < 0`, `p q > 0`, and `ε² = 1`. -/
theorem mkdvCase1_u4_isMKdVTravelingWaveODE {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : 0 < p * q)
    (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β (β * p * q / 2) (mkdvCase1_u4_profile α β p q ε)
      {ξ : ℝ | Real.sin (Real.sqrt (p * q) / 2 * ξ) ≠ 0} := by
  have hθ : -p * q < 0 := by linarith
  have hneg : -(-p * q) = p * q := by ring
  have hopen : IsOpen {ξ : ℝ | Real.sin (Real.sqrt (p * q) / 2 * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q)
      (degWeierstrassCsc (-p * q)) {ξ : ℝ | Real.sin (Real.sqrt (p * q) / 2 * ξ) ≠ 0} := by
    have h := degWeierstrassCsc_isWeierstrassODE hθ
    rw [weierstrassG₂_of_neg_mul, weierstrassG₃_of_neg_mul, hneg] at h
    exact h
  have hden : ∀ ξ ∈ {ξ : ℝ | Real.sin (Real.sqrt (p * q) / 2 * ξ) ≠ 0},
      p * q + 12 * degWeierstrassCsc (-p * q) ξ ≠ 0 := by
    intro ξ hsin0
    have hrew : p * q + 12 * degWeierstrassCsc (-p * q) ξ =
        3 * (p * q) / Real.sin (Real.sqrt (p * q) / 2 * ξ) ^ 2 := by
      simp only [degWeierstrassCsc_apply, hneg]; ring
    rw [hrew]
    exact div_ne_zero (mul_ne_zero (by norm_num) hpq.ne') (pow_ne_zero 2 hsin0)
  have hode := mkdvCase1_weierstrass_isMKdVTravelingWaveODE hαβ hε hopen hw hden
  exact isMKdVTravelingWaveODE_congr hopen
    (fun ξ hξ ↦ mkdvCase1_u4_profile_eq_weierstrass hαβ hpq hξ) hode

/-- `u₄⁽¹⁾` solves the mKdV PDE wherever
`sin((√(p q) / 2) (x - (β p q / 2) t)) ≠ 0`. -/
theorem mkdvCase1_u4_isMKdVPDE {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : 0 < p * q)
    (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase1_u4 α β p q ε)
      {v : ℝ × ℝ | Real.sin (Real.sqrt (p * q) / 2 * (v.1 - β * p * q / 2 * v.2)) ≠ 0} := by
  have hopen : IsOpen {ξ : ℝ | Real.sin (Real.sqrt (p * q) / 2 * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  exact isMKdVPDE_of_travelingWaveODE hopen (mkdvCase1_u4_isMKdVTravelingWaveODE hαβ hpq hε)

/-! ### Non-vacuity witnesses (Figure 1(a)–(b), `SD40.tex:544-545`) -/

private lemma mkdvCase1_u1_nonconst {α β p q ε : ℝ} (hαβ : α * β < 0) (hpq : p * q < 0)
    (hε : ε ^ 2 = 1) :
    mkdvCase1_u1 α β p q ε 0 0 ≠ mkdvCase1_u1 α β p q ε 1 0 := by
  have hε0 : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ.ne
  have hrad : 0 < 6 * β * p * q / α := by
    have hnum : 0 < (6 * β * p * q) * α := by
      have : (6 * β * p * q) * α = 6 * (α * β) * (p * q) := by ring
      rw [this]
      nlinarith
    rcases lt_or_gt_of_ne hα with h | h
    · exact div_pos_of_neg_of_neg (by nlinarith) h
    · exact div_pos (by nlinarith) h
  have harg : 0 < Real.sqrt (-p * q) / 2 :=
    div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
  have htanh : Real.tanh (Real.sqrt (-p * q) / 2) ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.mpr harg.ne') (Real.cosh_pos _).ne'
  simp only [mkdvCase1_u1_apply, mkdvCase1_u1_profile_apply, mul_zero, sub_zero,
    Real.tanh_zero, mul_one]
  intro heq
  have hne : -(ε / 2) * Real.sqrt (6 * β * p * q / α) *
      Real.tanh (Real.sqrt (-p * q) / 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (Real.sqrt_pos.mpr hrad).ne') htanh
    exact neg_ne_zero.mpr (div_ne_zero hε0 (by norm_num))
  exact hne heq.symm

/-- Non-vacuity and non-constancy witness for Figure 1(a) (`SD40.tex:544`):
kink solution `u₁⁽¹⁾` with `p = -5/4, q = 5/4, α = -1, β = 27/20, ε = -1`. -/
theorem mkdvCase1_fig1a_nonvacuity :
    IsMKdVPDE (-1) (27 / 20) (mkdvCase1_u1 (-1) (27 / 20) (-5 / 4) (5 / 4) (-1)) Set.univ ∧
      mkdvCase1_u1 (-1) (27 / 20) (-5 / 4) (5 / 4) (-1) 0 0 ≠
        mkdvCase1_u1 (-1) (27 / 20) (-5 / 4) (5 / 4) (-1) 1 0 :=
  ⟨mkdvCase1_u1_isMKdVPDE (by norm_num) (by norm_num) (by norm_num),
   mkdvCase1_u1_nonconst (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity and non-constancy witness for Figure 1(b) (`SD40.tex:545`):
anti-kink solution `u₁⁽¹⁾` with `p = -5/4, q = 5/4, α = -1, β = 27/20, ε = 1`. -/
theorem mkdvCase1_fig1b_nonvacuity :
    IsMKdVPDE (-1) (27 / 20) (mkdvCase1_u1 (-1) (27 / 20) (-5 / 4) (5 / 4) 1) Set.univ ∧
      mkdvCase1_u1 (-1) (27 / 20) (-5 / 4) (5 / 4) 1 0 0 ≠
        mkdvCase1_u1 (-1) (27 / 20) (-5 / 4) (5 / 4) 1 1 0 :=
  ⟨mkdvCase1_u1_isMKdVPDE (by norm_num) (by norm_num) (by norm_num),
   mkdvCase1_u1_nonconst (by norm_num) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2210_03302
