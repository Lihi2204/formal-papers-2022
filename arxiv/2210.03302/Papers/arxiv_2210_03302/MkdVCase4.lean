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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Case (4) Weierstrass and Solitary-Wave Solutions of the mKdV Equation

This module formalizes Case (4) of Section 3 (`SD40.tex:441-518`, –,
and Fig. 1(c)–(d) at `SD40.tex:546-547`) of `arXiv:2210.03302v1`, using the fourth Weierstrass
solution family of the projective Riccati system (`riccatiSol4_F`, `riccatiSol4_G`) and its
repaired quadratic first integral (`riccatiSol4_quad`, matching `SD40.tex:447-460`).

## Main declarations

- `mkdvCase4_params_satisfy_system`: verifies that the parameter sets ( for
  `σ = 1` and  for `σ = -1`) annihilate all seven algebraic equations of the
  mKdV projective-Riccati reduction.
- `mkdvCase4_g₂_eq`, `mkdvCase4_g₃_eq`: Weierstrass invariants `g₂ = ω² / (3 β²)` and
  `g₃ = ω³ / (27 β³)`.
- `mkdvCase4_weierstrassProfile`, `mkdvCase4_weierstrass`, `mkdvCase4_eq3_15`,
  `mkdvCase4_eq3_16`, `mkdvCase4_weierstrassProfile_eq_ansatz`,
  `mkdvCase4_weierstrass_isMKdVTravelingWaveODE`, `mkdvCase4_weierstrass_isMKdVPDE`:
  Weierstrass-type traveling-wave solutions ( and ).
- `mkdvCase4_u1_profile` / `mkdvCase4_u1` through `mkdvCase4_u4_profile` / `mkdvCase4_u4`,
  degeneration identities, and ODE/PDE theorems for the four solitary-wave solutions
  `u₁⁽⁴⁾`–`u₄⁽⁴⁾` (`SD40.tex:497-518`).
- `mkdvCase4_fig1c_nonvacuity`, `mkdvCase4_fig1d_nonvacuity`: unconditional non-vacuity and
  non-constancy witnesses for Fig. 1(c) (`u₁⁽⁴⁾`) and Fig. 1(d) (`u₃⁽⁴⁾`).

## Source correspondence

- `SD40.tex:441-473` (–): `mkdvCase4_params_satisfy_system`.
- `SD40.tex:474-479`: `mkdvCase4_g₂_eq`, `mkdvCase4_g₃_eq`.
- `SD40.tex:480-496` (–): `mkdvCase4_weierstrassProfile`,
  `mkdvCase4_weierstrass`, `mkdvCase4_eq3_15`, `mkdvCase4_eq3_16`,
  `mkdvCase4_weierstrass_isMKdVTravelingWaveODE`, `mkdvCase4_weierstrass_isMKdVPDE`.
- `SD40.tex:497-518` (`u₁⁽⁴⁾`–`u₄⁽⁴⁾`): `mkdvCase4_u1`–`mkdvCase4_u4` and their degeneration,
  ODE, and PDE theorems.
- `SD40.tex:546-547` (Fig. 1(c)–(d)): `mkdvCase4_fig1c_nonvacuity`,
  `mkdvCase4_fig1d_nonvacuity`.

## Formalization notes

- At `SD40.tex:506` and `SD40.tex:512`, the denominators of `u₁⁽⁴⁾` and `u₃⁽⁴⁾` contain a harmless
  typographical stray closing parenthesis (`4 \cosh^2 \xi) + p^2`); the intended denominator is
  `4 \cosh^2 \xi + p^2`, as confirmed by the degeneration from –
  via .
- The algebraic system at `SD40.tex:447-460` uses the repaired denominator `q (p² + 2)²` from
  `riccatiSol4_quad` rather than the misprinted `q (p + 2)²` in .
-/

public section

namespace Papers.arxiv_2210_03302

/-! ### Private algebraic and analytic helpers -/

private lemma case4_ne_zeros {α β ω : ℝ} (hαω : 0 < α * ω) (hβω : β * ω < 0) :
    α ≠ 0 ∧ β ≠ 0 ∧ ω ≠ 0 := by
  have hα : α ≠ 0 := fun h ↦ by simp [h] at hαω
  have hω : ω ≠ 0 := fun h ↦ by simp [h] at hαω
  have hβ : β ≠ 0 := fun h ↦ by simp [h] at hβω
  exact ⟨hα, hβ, hω⟩

private lemma case4_neg_three_beta_div_two_alpha_pos {α β ω : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) :
    0 < -3 * β / (2 * α) := by
  have hω : ω ≠ 0 := (case4_ne_zeros hαω hβω).2.2
  have heq : -3 * β / (2 * α) = 3 * (-(β * ω)) / (2 * (α * ω)) := by
    field_simp [hω]
  rw [heq]
  exact div_pos (by linarith) (by linarith)

private lemma case4_neg_two_omega_div_beta_pos {α β ω : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) :
    0 < -2 * ω / β := by
  have hβ : β ≠ 0 := (case4_ne_zeros hαω hβω).2.1
  have heq : -2 * ω / β = 2 * (-(β * ω)) / β ^ 2 := by
    field_simp [hβ]
  rw [heq]
  exact div_pos (by linarith) (sq_pos_of_ne_zero hβ)

private lemma case4_denom_factor (β ω p x : ℝ) :
    36 * β ^ 2 * p ^ 2 * x ^ 2 + 12 * β * ω * (p ^ 2 + 6) * x + ω ^ 2 * (p ^ 2 + 12) =
      (6 * β * x + ω) * (6 * β * p ^ 2 * x + ω * (p ^ 2 + 12)) := by
  ring

private lemma case4_sqrt_prod_eq {α β ω p : ℝ} (hαω : 0 < α * ω) (hβω : β * ω < 0) :
    Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) =
      2 * Real.sqrt (-3 * β / (2 * α)) := by
  have hp4 : 0 < p ^ 2 + 4 := by positivity
  have h1 : 0 ≤ 3 * (p ^ 2 + 4) / (α * ω) := by positivity
  have hω : ω ≠ 0 := (case4_ne_zeros hαω hβω).2.2
  have hα : α ≠ 0 := (case4_ne_zeros hαω hβω).1
  rw [← Real.sqrt_mul h1]
  have hmul :
      3 * (p ^ 2 + 4) / (α * ω) * (-2 * β * ω / (p ^ 2 + 4)) =
        4 * (-3 * β / (2 * α)) := by
    field_simp [hα, hω, hp4.ne']
    ring
  rw [hmul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]

private lemma case4_k_mul_sqrt_eq {α β ω p : ℝ} (hαω : 0 < α * ω) (hβω : β * ω < 0) :
    1 / 2 * Real.sqrt (-2 * ω / β) * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) =
      Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) := by
  have hp4 : 0 < p ^ 2 + 4 := by positivity
  have hθ : 0 < -2 * ω / β := case4_neg_two_omega_div_beta_pos hαω hβω
  have hβ : β ≠ 0 := (case4_ne_zeros hαω hβω).2.1
  have h1 : 0 ≤ -2 * ω / β := hθ.le
  have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [mul_assoc, ← Real.sqrt_mul h1, hhalf, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  congr 1
  field_simp [hβ, hp4.ne']
  ring

private lemma isMKdVTravelingWaveODE_congr {α β ω : ℝ} {φ₁ φ₂ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (heq : ∀ ξ ∈ s, φ₁ ξ = φ₂ ξ)
    (h₁ : IsMKdVTravelingWaveODE α β ω φ₁ s) :
    IsMKdVTravelingWaveODE α β ω φ₂ s := by
  have hev0 : ∀ ξ ∈ s, φ₁ =ᶠ[nhds ξ] φ₂ := by
    intro ξ hξ
    filter_upwards [hs.mem_nhds hξ] with x hx using heq x hx
  have hev1 : ∀ ξ ∈ s, deriv φ₁ =ᶠ[nhds ξ] deriv φ₂ :=
    fun ξ hξ ↦ (hev0 ξ hξ).deriv
  have hev2 : ∀ ξ ∈ s, deriv (deriv φ₁) =ᶠ[nhds ξ] deriv (deriv φ₂) :=
    fun ξ hξ ↦ (hev1 ξ hξ).deriv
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
      ode := ?_ }
  intro ξ hξ
  have h0 : φ₂ ξ = φ₁ ξ := (heq ξ hξ).symm
  have h1 : deriv φ₂ ξ = deriv φ₁ ξ := (hev1 ξ hξ).eq_of_nhds.symm
  have h3 : deriv3 φ₂ ξ = deriv3 φ₁ ξ := by
    rw [deriv3_def, deriv3_def]
    exact (hev2 ξ hξ).deriv.eq_of_nhds.symm
  rw [h0, h1, h3]
  exact h₁.ode ξ hξ

private lemma isMKdVTravelingWaveODE_extend_zero {α β ω : ℝ} {φ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hφ : ContDiffOn ℝ 3 φ s)
    (hode_ne : IsMKdVTravelingWaveODE α β ω φ (s ∩ {ξ : ℝ | ξ ≠ 0})) :
    IsMKdVTravelingWaveODE α β ω φ s := by
  have hφ1 : ContDiffOn ℝ 2 (deriv φ) s := hφ.deriv_of_isOpen hs (by norm_num)
  have hφ2 : ContDiffOn ℝ 1 (deriv (deriv φ)) s := hφ1.deriv_of_isOpen hs (by norm_num)
  have hφ3 : ContDiffOn ℝ 0 (deriv (deriv (deriv φ))) s := hφ2.deriv_of_isOpen hs (by norm_num)
  refine
    { differentiableOn := hφ.differentiableOn (by norm_num)
      differentiableOn_deriv := hφ1.differentiableOn (by norm_num)
      differentiableOn_deriv2 := hφ2.differentiableOn (by norm_num)
      ode := ?_ }
  intro ξ hξ
  by_cases hξ0 : ξ = 0
  · subst hξ0
    let ψ : ℝ → ℝ := fun x ↦ -ω * deriv φ x + α * φ x ^ 2 * deriv φ x + β * deriv3 φ x
    have hderiv3_eq : deriv3 φ = deriv (deriv (deriv φ)) := by
      funext x
      exact deriv3_def φ x
    have hψ_cont : ContinuousOn ψ s := by
      have hc0 : ContinuousOn φ s := hφ.continuousOn
      have hc1 : ContinuousOn (deriv φ) s := hφ1.continuousOn
      have hc3 : ContinuousOn (deriv3 φ) s := by
        rw [hderiv3_eq]
        exact hφ3.continuousOn
      exact ((continuousOn_const.mul hc1).add
        ((continuousOn_const.mul (hc0.pow 2)).mul hc1)).add (continuousOn_const.mul hc3)
    have hψ0 : ContinuousAt ψ 0 := hψ_cont.continuousAt (hs.mem_nhds hξ)
    let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hu : Filter.Tendsto u Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hψ_lim : Filter.Tendsto (ψ ∘ u) Filter.atTop (nhds (ψ 0)) := hψ0.tendsto.comp hu
    have hψ_zero : Filter.Tendsto (ψ ∘ u) Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu (hs.mem_nhds hξ)] with n hn
      have hun : u n ≠ 0 := by
        dsimp [u]
        positivity
      exact (hode_ne.ode (u n) ⟨hn, hun⟩).symm
    exact tendsto_nhds_unique hψ_lim hψ_zero
  · exact hode_ne.ode ξ ⟨hξ, hξ0⟩

/-! ### Algebraic system, parameter solutions (–), and invariants -/

/-- Parameter sets ( for `σ = 1` and  for `σ = -1`) annihilate all
seven polynomial coefficients of `mkdvODE_of_projectiveRiccati_poly` using the repaired quadratic
coefficient `c₂ = -p r² (p² + 4) / (q (p² + 2)²)`. -/
theorem mkdvCase4_params_satisfy_system {α β ω p a₁ ε σ : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hp : p ≠ 0) (ha₁ : a₁ ≠ 0)
    (hε : ε ^ 2 = 1) (hσ : σ ^ 2 = 1) :
    let a₀ : ℝ := 0
    let b₁ : ℝ := σ * p * Real.sqrt (-3 * β / (2 * α))
    let q : ℝ := 2 * ω / (p * β)
    let r : ℝ := 2 * ε * (p ^ 2 + 2) * a₁ / (p ^ 2 * β) *
      Real.sqrt (α * ω / (3 * p ^ 2 + 12))
    let c₂ : ℝ := -p * r ^ 2 * (p ^ 2 + 4) / (q * (p ^ 2 + 2) ^ 2)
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
  obtain ⟨hα, hβ, hω⟩ := case4_ne_zeros hαω hβω
  have hp2 : p ^ 2 + 2 ≠ 0 := by positivity
  have hp4 : 0 < 3 * p ^ 2 + 12 := by positivity
  have hrad1 : 0 ≤ -3 * β / (2 * α) := (case4_neg_three_beta_div_two_alpha_pos hαω hβω).le
  have hrad2 : 0 ≤ α * ω / (3 * p ^ 2 + 12) := div_nonneg hαω.le hp4.le
  have hb₁_sq : b₁ ^ 2 = -3 * β * p ^ 2 / (2 * α) := by
    dsimp [b₁]
    rw [mul_pow, mul_pow, hσ, Real.sq_sqrt hrad1]
    field_simp [hα]
  have hr_sq :
      r ^ 2 = 4 * (p ^ 2 + 2) ^ 2 * a₁ ^ 2 * α * ω /
        (p ^ 4 * β ^ 2 * (3 * p ^ 2 + 12)) := by
    dsimp [r]
    rw [mul_pow, div_pow, Real.sq_sqrt hrad2]
    have hε2 : (2 * ε * (p ^ 2 + 2) * a₁) ^ 2 = 4 * (p ^ 2 + 2) ^ 2 * a₁ ^ 2 := by
      calc
        (2 * ε * (p ^ 2 + 2) * a₁) ^ 2 = 4 * ε ^ 2 * (p ^ 2 + 2) ^ 2 * a₁ ^ 2 := by ring
        _ = 4 * (p ^ 2 + 2) ^ 2 * a₁ ^ 2 := by rw [hε]; ring
    rw [hε2]
    field_simp [hp, hβ, hp4.ne']
  have hc₂_eq : c₂ = -2 * a₁ ^ 2 * α / (3 * p ^ 2 * β) := by
    dsimp [c₂]
    rw [hr_sq]
    dsimp [q]
    have h3p : 3 * p ^ 2 + 12 = 3 * (p ^ 2 + 4) := by ring
    rw [h3p]
    have hp4' : p ^ 2 + 4 ≠ 0 := by positivity
    field_simp [hp, hβ, hω, hp2, hp4']
    ring
  have hb₁_cube : b₁ ^ 3 = b₁ * (-3 * β * p ^ 2 / (2 * α)) := by
    calc
      b₁ ^ 3 = b₁ * b₁ ^ 2 := by ring
      _ = b₁ * (-3 * β * p ^ 2 / (2 * α)) := by rw [hb₁_sq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb₁_sq]
    dsimp [a₀, q]
    field_simp [hα, hβ, hp]
    ring
  · rw [hb₁_sq, hc₂_eq]
    dsimp [a₀, q]
    field_simp [hα, hβ, hp]
    ring
  · rw [hb₁_sq, hc₂_eq]
    dsimp [a₀]
    field_simp [hα, hβ, hp]
    ring
  · rw [hb₁_cube, hc₂_eq]
    field_simp [hα, hβ, hp]
    ring
  · rw [hb₁_sq]
    dsimp [a₀, q]
    field_simp [hα, hβ, hp]
    ring
  · rw [hb₁_sq]
    dsimp [a₀]
    field_simp [hα, hp]
    ring
  · rw [hb₁_sq, hc₂_eq]
    field_simp [hα, hβ, hp, ha₁]
    ring

/-- First Weierstrass invariant: `g₂ = ω² / (3 β²)`. -/
theorem mkdvCase4_g₂_eq {β ω p : ℝ} (hp : p ≠ 0) :
    weierstrassG₂ p (2 * ω / (p * β)) = ω ^ 2 / (3 * β ^ 2) := by
  rw [weierstrassG₂_def]
  by_cases hβ : β = 0
  · simp [hβ]
  · field_simp [hp, hβ]
    ring

/-- Second Weierstrass invariant: `g₃ = ω³ / (27 β³)`. -/
theorem mkdvCase4_g₃_eq {β ω p : ℝ} (hp : p ≠ 0) :
    weierstrassG₃ p (2 * ω / (p * β)) = ω ^ 3 / (27 * β ^ 3) := by
  rw [weierstrassG₃_def]
  by_cases hβ : β = 0
  · simp [hβ]
  · field_simp [hp, hβ]
    ring

/-! ### Weierstrass solutions ( and ) -/

/-- Traveling-wave profile for the Case (4) Weierstrass solutions ( for `σ = 1`
and  for `σ = -1`). -/
noncomputable def mkdvCase4_weierstrassProfile (α β ω p ε σ : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ε * ω * Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
    (σ * 36 * β * ε * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) * deriv w ξ +
      12 * β * p * (3 * β * w ξ + ω) * w ξ + ω ^ 2 * p) /
    (36 * β ^ 2 * p ^ 2 * w ξ ^ 2 + 12 * β * ω * (p ^ 2 + 6) * w ξ + ω ^ 2 * (p ^ 2 + 12))

@[simp]
lemma mkdvCase4_weierstrassProfile_apply (α β ω p ε σ : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    mkdvCase4_weierstrassProfile α β ω p ε σ w ξ =
      ε * ω * Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
        (σ * 36 * β * ε * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) * deriv w ξ +
          12 * β * p * (3 * β * w ξ + ω) * w ξ + ω ^ 2 * p) /
        (36 * β ^ 2 * p ^ 2 * w ξ ^ 2 + 12 * β * ω * (p ^ 2 + 6) * w ξ +
          ω ^ 2 * (p ^ 2 + 12)) := by
  unfold mkdvCase4_weierstrassProfile; rfl

/-- Space-time Case (4) Weierstrass traveling-wave solution ( for `σ = 1`,
 for `σ = -1`). -/
noncomputable def mkdvCase4_weierstrass (α β ω p ε σ : ℝ) (w : ℝ → ℝ) (x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase4_weierstrassProfile α β ω p ε σ w) x t

@[simp]
lemma mkdvCase4_weierstrass_apply (α β ω p ε σ : ℝ) (w : ℝ → ℝ) (x t : ℝ) :
    mkdvCase4_weierstrass α β ω p ε σ w x t =
      mkdvCase4_weierstrassProfile α β ω p ε σ w (x - ω * t) := by
  unfold mkdvCase4_weierstrass; simp

/-- Case (4) Weierstrass solution (, corresponding to `σ = 1`). -/
noncomputable abbrev mkdvCase4_eq3_15 (α β ω p ε : ℝ) (w : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  mkdvCase4_weierstrass α β ω p ε 1 w

/-- Case (4) Weierstrass solution (, corresponding to `σ = -1`). -/
noncomputable abbrev mkdvCase4_eq3_16 (α β ω p ε : ℝ) (w : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  mkdvCase4_weierstrass α β ω p ε (-1) w

/-- Algebraic identification of `mkdvCase4_weierstrassProfile` with `mkdvAnsatz` applied to the
fourth projective-Riccati Weierstrass family (`riccatiSol4_F`, `riccatiSol4_G`) with the parameter
sets  (`σ = 1`) and  (`σ = -1`). -/
theorem mkdvCase4_weierstrassProfile_eq_ansatz {α β ω p a₁ ε σ : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hp : p ≠ 0) (ha₁ : a₁ ≠ 0)
    (hε : ε ^ 2 = 1) {w : ℝ → ℝ} {ξ : ℝ}
    (hden : 36 * β ^ 2 * p ^ 2 * w ξ ^ 2 + 12 * β * ω * (p ^ 2 + 6) * w ξ +
      ω ^ 2 * (p ^ 2 + 12) ≠ 0) :
    mkdvCase4_weierstrassProfile α β ω p ε σ w ξ =
      mkdvAnsatz 0 a₁ (σ * p * Real.sqrt (-3 * β / (2 * α)))
        (riccatiSol4_F p (2 * ω / (p * β))
          (2 * ε * (p ^ 2 + 2) * a₁ / (p ^ 2 * β) *
            Real.sqrt (α * ω / (3 * p ^ 2 + 12))) w)
        (riccatiSol4_G p (2 * ω / (p * β)) w) ξ := by
  obtain ⟨hα, hβ, hω⟩ := case4_ne_zeros hαω hβω
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  have hp2 : p ^ 2 + 2 ≠ 0 := by positivity
  have hp4 : 0 < p ^ 2 + 4 := by positivity
  have h3p4 : 0 < 3 * p ^ 2 + 12 := by positivity
  set A : ℝ := 6 * β * w ξ + ω
  set B : ℝ := 6 * β * p ^ 2 * w ξ + ω * (p ^ 2 + 12)
  have hAB : 36 * β ^ 2 * p ^ 2 * w ξ ^ 2 + 12 * β * ω * (p ^ 2 + 6) * w ξ +
      ω ^ 2 * (p ^ 2 + 12) = A * B := case4_denom_factor β ω p (w ξ)
  have hAB0 : A * B ≠ 0 := hAB ▸ hden
  have hA0 : A ≠ 0 := (mul_ne_zero_iff.mp hAB0).1
  have hB0 : B ≠ 0 := (mul_ne_zero_iff.mp hAB0).2
  set sA : ℝ := Real.sqrt (3 * (p ^ 2 + 4) / (α * ω))
  set sB : ℝ := Real.sqrt (α * ω / (3 * p ^ 2 + 12))
  have hsB_pos : 0 < sB := Real.sqrt_pos.mpr (div_pos hαω h3p4)
  have hsAB : sA * sB = 1 := by
    dsimp [sA, sB]
    rw [← Real.sqrt_mul (div_nonneg (by positivity) hαω.le)]
    have hprod : 3 * (p ^ 2 + 4) / (α * ω) * (α * ω / (3 * p ^ 2 + 12)) = 1 := by
      have h3 : 3 * p ^ 2 + 12 = 3 * (p ^ 2 + 4) := by ring
      rw [h3]
      field_simp [hα, hω, hp4.ne']
    rw [hprod, Real.sqrt_one]
  have hsA_eq : sA = sB⁻¹ := eq_inv_of_mul_eq_one_left hsAB
  have hF_num : p * (2 * ω / (p * β)) + 12 * w ξ = 2 * A / β := by
    dsimp [A]
    field_simp [hp, hβ]
    ring
  have hF_den : 12 * (2 * ω / (p * β)) + p ^ 2 * (2 * ω / (p * β)) + 12 * p * w ξ =
      2 * B / (p * β) := by
    dsimp [B]
    field_simp [hp, hβ]
    ring
  have hG_den :
      (p * w ξ + 2 * ω / (p * β) / 2 + p ^ 2 * (2 * ω / (p * β)) / 12) ^ 2 -
        (2 * ω / (p * β)) ^ 2 / 4 = A * B / (36 * β ^ 2) := by
    dsimp [A, B]
    field_simp [hp, hβ]
    ring
  have hnum_poly : 12 * β * p * (3 * β * w ξ + ω) * w ξ + ω ^ 2 * p = p * A ^ 2 := by
    dsimp [A]
    ring
  have hsqrt_prod := case4_sqrt_prod_eq (p := p) hαω hβω
  simp only [mkdvCase4_weierstrassProfile_apply, mkdvAnsatz_apply, riccatiSol4_F_apply,
    riccatiSol4_G_apply]
  rw [hAB, hF_num, hF_den, hG_den]
  rw [show σ * 36 * β * ε * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) * deriv w ξ +
        12 * β * p * (3 * β * w ξ + ω) * w ξ + ω ^ 2 * p =
      σ * 36 * β * ε * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) * deriv w ξ + p * A ^ 2 by
    rw [add_assoc, hnum_poly]]
  change ε * ω * sA * (σ * 36 * β * ε * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) * deriv w ξ +
        p * A ^ 2) / (A * B) =
      0 + a₁ * (2 * ω / (p * β) * (p ^ 2 + 2) * (2 * A / β) /
          (p * (2 * ε * (p ^ 2 + 2) * a₁ / (p ^ 2 * β) * sB) * (2 * B / (p * β)))) +
        σ * p * Real.sqrt (-3 * β / (2 * α)) *
          (2 * ω / (p * β) * deriv w ξ / (A * B / (36 * β ^ 2)))
  have hLHS :
      ε * ω * sA * (σ * 36 * β * ε * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) * deriv w ξ +
          p * A ^ 2) / (A * B) =
        ε * ω * sA * p * A / B +
          σ * 72 * β * ω * Real.sqrt (-3 * β / (2 * α)) * deriv w ξ / (A * B) := by
    have hsplit :
        ε * ω * sA * (σ * 36 * β * ε * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) * deriv w ξ +
            p * A ^ 2) =
          ε * ω * sA * p * A ^ 2 +
            σ * 36 * β * ω * ε ^ 2 *
              (sA * Real.sqrt (-2 * β * ω / (p ^ 2 + 4))) * deriv w ξ := by ring
    rw [hsplit, hε, hsqrt_prod]
    field_simp [hA0, hB0]
    ring
  have hRHS1 :
      a₁ * (2 * ω / (p * β) * (p ^ 2 + 2) * (2 * A / β) /
          (p * (2 * ε * (p ^ 2 + 2) * a₁ / (p ^ 2 * β) * sB) * (2 * B / (p * β)))) =
        ε * ω * sA * p * A / B := by
    rw [hsA_eq]
    field_simp [hp, hβ, ha₁, hε0, hp2, hsB_pos.ne', hB0]
    rcases sq_eq_one_iff.mp hε with rfl | rfl <;> ring
  have hRHS2 :
      σ * p * Real.sqrt (-3 * β / (2 * α)) *
          (2 * ω / (p * β) * deriv w ξ / (A * B / (36 * β ^ 2))) =
        σ * 72 * β * ω * Real.sqrt (-3 * β / (2 * α)) * deriv w ξ / (A * B) := by
    field_simp [hp, hβ, hA0, hB0]
    ring
  rw [hLHS, zero_add, hRHS1, hRHS2]

/-- Case (4) Weierstrass traveling-wave profile ( for `σ = 1`,
for `σ = -1`) solves `IsMKdVTravelingWaveODE` on any open domain `s` where `w` solves the
Weierstrass ODE with invariants and the denominator does not vanish. -/
theorem mkdvCase4_weierstrass_isMKdVTravelingWaveODE {α β ω p ε σ : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hp : p ≠ 0) (hε : ε ^ 2 = 1) (hσ : σ ^ 2 = 1)
    {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE (ω ^ 2 / (3 * β ^ 2)) (ω ^ 3 / (27 * β ^ 3)) w s)
    (hden : ∀ ξ ∈ s, 36 * β ^ 2 * p ^ 2 * w ξ ^ 2 + 12 * β * ω * (p ^ 2 + 6) * w ξ +
      ω ^ 2 * (p ^ 2 + 12) ≠ 0) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase4_weierstrassProfile α β ω p ε σ w) s := by
  obtain ⟨_, hβ, hω⟩ := case4_ne_zeros hαω hβω
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  have hp2 : p ^ 2 + 2 ≠ 0 := by positivity
  have h3p4 : 0 < 3 * p ^ 2 + 12 := by positivity
  let a₁ : ℝ := 1
  let b₁ : ℝ := σ * p * Real.sqrt (-3 * β / (2 * α))
  let q : ℝ := 2 * ω / (p * β)
  let r : ℝ := 2 * ε * (p ^ 2 + 2) * a₁ / (p ^ 2 * β) *
    Real.sqrt (α * ω / (3 * p ^ 2 + 12))
  let c₂ : ℝ := -p * r ^ 2 * (p ^ 2 + 4) / (q * (p ^ 2 + 2) ^ 2)
  have hq : q ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hω) (mul_ne_zero hp hβ)
  have hr : r ≠ 0 := by
    dsimp [r, a₁]
    refine mul_ne_zero ?_ (Real.sqrt_pos.mpr (div_pos hαω h3p4)).ne'
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hε0) hp2) one_ne_zero)
      (mul_ne_zero (pow_ne_zero 2 hp) hβ)
  have hw' : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s := by
    rwa [mkdvCase4_g₂_eq hp, mkdvCase4_g₃_eq hp]
  have hden_ric : ∀ ξ ∈ s, (p * q + 12 * w ξ) * (12 * q + p ^ 2 * q + 12 * p * w ξ) ≠ 0 := by
    intro ξ hξ
    have hfac : (p * q + 12 * w ξ) * (12 * q + p ^ 2 * q + 12 * p * w ξ) =
        4 * (36 * β ^ 2 * p ^ 2 * w ξ ^ 2 + 12 * β * ω * (p ^ 2 + 6) * w ξ +
          ω ^ 2 * (p ^ 2 + 12)) / (p * β ^ 2) := by
      dsimp [q]
      field_simp [hp, hβ]
      ring
    rw [hfac]
    exact div_ne_zero (mul_ne_zero (by norm_num) (hden ξ hξ))
      (mul_ne_zero hp (pow_ne_zero 2 hβ))
  have hFG : IsProjectiveRiccati p q r (riccatiSol4_F p q r w) (riccatiSol4_G p q w) s :=
    riccatiSol4_isProjectiveRiccati hp hq hr hs hw' hden_ric
  have hquad : ∀ ξ ∈ s, riccatiSol4_G p q w ξ ^ 2 =
      -q / p + 2 * r / p * riccatiSol4_F p q r w ξ + c₂ * riccatiSol4_F p q r w ξ ^ 2 := by
    intro ξ hξ
    have hq4 := riccatiSol4_quad hp hq hr hw' hden_ric ξ hξ
    rw [hq4]
    dsimp [c₂]
    ring
  obtain ⟨hc10, hc20, hc30, hc40, hc11, hc21, hc31⟩ :=
    mkdvCase4_params_satisfy_system hαω hβω hp (one_ne_zero : a₁ ≠ 0) hε hσ
  have hansatz :
      IsMKdVTravelingWaveODE α β ω
        (mkdvAnsatz 0 a₁ b₁ (riccatiSol4_F p q r w) (riccatiSol4_G p q w)) s :=
    mkdvODE_of_projectiveRiccati_poly hp hs hFG hquad hc10 hc20 hc30 hc40 hc11 hc21 hc31
  refine isMKdVTravelingWaveODE_congr hs ?_ hansatz
  intro ξ hξ
  exact (mkdvCase4_weierstrassProfile_eq_ansatz hαω hβω hp one_ne_zero hε (hden ξ hξ)).symm

/-- Space-time lift of `mkdvCase4_weierstrass_isMKdVTravelingWaveODE`: `mkdvCase4_weierstrass`
( for `σ = 1`,  for `σ = -1`) solves `IsMKdVPDE`. -/
theorem mkdvCase4_weierstrass_isMKdVPDE {α β ω p ε σ : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hp : p ≠ 0) (hε : ε ^ 2 = 1) (hσ : σ ^ 2 = 1)
    {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE (ω ^ 2 / (3 * β ^ 2)) (ω ^ 3 / (27 * β ^ 3)) w s)
    (hden : ∀ ξ ∈ s, 36 * β ^ 2 * p ^ 2 * w ξ ^ 2 + 12 * β * ω * (p ^ 2 + 6) * w ξ +
      ω ^ 2 * (p ^ 2 + 12) ≠ 0) :
    IsMKdVPDE α β (mkdvCase4_weierstrass α β ω p ε σ w) {z : ℝ × ℝ | z.1 - ω * z.2 ∈ s} :=
  isMKdVPDE_of_travelingWaveODE hs
    (mkdvCase4_weierstrass_isMKdVTravelingWaveODE hαω hβω hp hε hσ hs hw hden)

/-! ### Four degenerate solitary-wave solutions (`SD40.tex:497-518`) -/

/-- Traveling-wave profile of the anti-kink solitary-wave solution `u₁⁽⁴⁾` (`SD40.tex:504-506`).
Note that the printed denominator `4 \cosh^2 \xi) + p^2` has a harmless stray closing
parenthesis. -/
noncomputable def mkdvCase4_u1_profile (α β ω p ε ξ : ℝ) : ℝ :=
  -Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
    ((4 * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) *
        Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) *
        Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) - ε * ω * p) /
      (4 * Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 + p ^ 2))

@[simp]
lemma mkdvCase4_u1_profile_apply (α β ω p ε ξ : ℝ) :
    mkdvCase4_u1_profile α β ω p ε ξ =
      -Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
        ((4 * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) *
            Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) *
            Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) - ε * ω * p) /
          (4 * Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 + p ^ 2)) := by
  unfold mkdvCase4_u1_profile; rfl

/-- Space-time anti-kink solitary-wave solution `u₁⁽⁴⁾(x, t)` (`SD40.tex:504-506`). -/
noncomputable def mkdvCase4_u1 (α β ω p ε x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase4_u1_profile α β ω p ε) x t

@[simp]
lemma mkdvCase4_u1_apply (α β ω p ε x t : ℝ) :
    mkdvCase4_u1 α β ω p ε x t = mkdvCase4_u1_profile α β ω p ε (x - ω * t) := by
  unfold mkdvCase4_u1; simp

/-- Traveling-wave profile of the singular solitary-wave solution `u₂⁽⁴⁾` (`SD40.tex:507-509`). -/
noncomputable def mkdvCase4_u2_profile (α β ω p ε ξ : ℝ) : ℝ :=
  -Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
    ((4 * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) *
        Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) *
        Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) - ε * ω * p) /
      (4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2))

@[simp]
lemma mkdvCase4_u2_profile_apply (α β ω p ε ξ : ℝ) :
    mkdvCase4_u2_profile α β ω p ε ξ =
      -Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
        ((4 * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) *
            Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) *
            Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) - ε * ω * p) /
          (4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2)) := by
  unfold mkdvCase4_u2_profile; rfl

/-- Space-time singular solitary-wave solution `u₂⁽⁴⁾(x, t)` (`SD40.tex:507-509`). -/
noncomputable def mkdvCase4_u2 (α β ω p ε x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase4_u2_profile α β ω p ε) x t

@[simp]
lemma mkdvCase4_u2_apply (α β ω p ε x t : ℝ) :
    mkdvCase4_u2 α β ω p ε x t = mkdvCase4_u2_profile α β ω p ε (x - ω * t) := by
  unfold mkdvCase4_u2; simp

/-- Traveling-wave profile of the kink solitary-wave solution `u₃⁽⁴⁾` (`SD40.tex:510-512`).
Note that the printed denominator `4 \cosh^2 \xi) + p^2` has a harmless stray closing
parenthesis. -/
noncomputable def mkdvCase4_u3_profile (α β ω p ε ξ : ℝ) : ℝ :=
  Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
    ((4 * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) *
        Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) *
        Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) + ε * ω * p) /
      (4 * Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 + p ^ 2))

@[simp]
lemma mkdvCase4_u3_profile_apply (α β ω p ε ξ : ℝ) :
    mkdvCase4_u3_profile α β ω p ε ξ =
      Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
        ((4 * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) *
            Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) *
            Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) + ε * ω * p) /
          (4 * Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 + p ^ 2)) := by
  unfold mkdvCase4_u3_profile; rfl

/-- Space-time kink solitary-wave solution `u₃⁽⁴⁾(x, t)` (`SD40.tex:510-512`). -/
noncomputable def mkdvCase4_u3 (α β ω p ε x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase4_u3_profile α β ω p ε) x t

@[simp]
lemma mkdvCase4_u3_apply (α β ω p ε x t : ℝ) :
    mkdvCase4_u3 α β ω p ε x t = mkdvCase4_u3_profile α β ω p ε (x - ω * t) := by
  unfold mkdvCase4_u3; simp

/-- Traveling-wave profile of the singular solitary-wave solution `u₄⁽⁴⁾` (`SD40.tex:513-515`). -/
noncomputable def mkdvCase4_u4_profile (α β ω p ε ξ : ℝ) : ℝ :=
  Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
    ((4 * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) *
        Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) *
        Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) + ε * ω * p) /
      (4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2))

@[simp]
lemma mkdvCase4_u4_profile_apply (α β ω p ε ξ : ℝ) :
    mkdvCase4_u4_profile α β ω p ε ξ =
      Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
        ((4 * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) *
            Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) *
            Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) + ε * ω * p) /
          (4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2)) := by
  unfold mkdvCase4_u4_profile; rfl

/-- Space-time singular solitary-wave solution `u₄⁽⁴⁾(x, t)` (`SD40.tex:513-515`). -/
noncomputable def mkdvCase4_u4 (α β ω p ε x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase4_u4_profile α β ω p ε) x t

@[simp]
lemma mkdvCase4_u4_apply (α β ω p ε x t : ℝ) :
    mkdvCase4_u4 α β ω p ε x t = mkdvCase4_u4_profile α β ω p ε (x - ω * t) := by
  unfold mkdvCase4_u4; simp

/-! ### Degeneration identities and ODE/PDE verification for `u₁⁽⁴⁾`–`u₄⁽⁴⁾` -/

private lemma case4_weierstrassSech_eval {α β ω p ε σ : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hε : ε ^ 2 = 1) (ξ : ℝ) :
    mkdvCase4_weierstrassProfile α β ω p ε σ (degWeierstrassSech (-2 * ω / β)) ξ =
      Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
        ((-σ * 4 * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) *
            Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) *
            Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) + ε * ω * p) /
          (4 * Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 + p ^ 2)) := by
  obtain ⟨_, hβ, hω⟩ := case4_ne_zeros hαω hβω
  set θ : ℝ := -2 * ω / β
  set k : ℝ := 1 / 2 * Real.sqrt θ
  have hk_eq : Real.sqrt θ / 2 = k := by dsimp [k]; ring
  set c : ℝ := Real.cosh (k * ξ)
  set s : ℝ := Real.sinh (k * ξ)
  have hc0 : c ≠ 0 := (Real.cosh_pos _).ne'
  have hden4 : 4 * c ^ 2 + p ^ 2 ≠ 0 := by positivity
  have hw_val : degWeierstrassSech θ ξ = θ / 12 - θ / 4 / c ^ 2 := by
    simp only [degWeierstrassSech_apply, hk_eq, c]
  have hdw_val : deriv (degWeierstrassSech θ) ξ = θ / 2 * k * s / c ^ 3 := by
    rw [(degWeierstrassSech_hasDerivAt (θ := θ) ξ).deriv, hk_eq]
  have hR := case4_k_mul_sqrt_eq (p := p) hαω hβω
  have hden_eval :
      36 * β ^ 2 * p ^ 2 * degWeierstrassSech θ ξ ^ 2 +
          12 * β * ω * (p ^ 2 + 6) * degWeierstrassSech θ ξ + ω ^ 2 * (p ^ 2 + 12) =
        9 * ω ^ 2 * (4 * c ^ 2 + p ^ 2) / c ^ 4 := by
    rw [hw_val]
    dsimp [θ]
    field_simp [hβ, hc0]
    ring
  have hnum_poly :
      12 * β * p * (3 * β * degWeierstrassSech θ ξ + ω) * degWeierstrassSech θ ξ + ω ^ 2 * p =
        9 * ω ^ 2 * p / c ^ 4 := by
    rw [hw_val]
    dsimp [θ]
    field_simp [hβ, hc0]
    ring
  have hnum_deriv :
      σ * 36 * β * ε * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) * deriv (degWeierstrassSech θ) ξ =
        -σ * 36 * ε * ω * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) * s * c / c ^ 4 := by
    rw [hdw_val]
    have hcoeff :
        σ * 36 * β * ε * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) * (θ / 2 * k * s / c ^ 3) =
          σ * 36 * β * (θ / 2) * ε *
            (k * Real.sqrt (-2 * β * ω / (p ^ 2 + 4))) * s / c ^ 3 := by ring
    rw [hcoeff, hR]
    dsimp [θ]
    field_simp [hβ, hc0]
  simp only [mkdvCase4_weierstrassProfile_apply]
  rw [hden_eval, add_assoc, hnum_poly, hnum_deriv]
  set S : ℝ := Real.sqrt (3 * (p ^ 2 + 4) / (α * ω))
  set R : ℝ := Real.sqrt (ω ^ 2 / (p ^ 2 + 4))
  change ε * ω * S * (-σ * 36 * ε * ω * R * s * c / c ^ 4 + 9 * ω ^ 2 * p / c ^ 4) /
      (9 * ω ^ 2 * (4 * c ^ 2 + p ^ 2) / c ^ 4) =
    S * ((-σ * 4 * R * s * c + ε * ω * p) / (4 * c ^ 2 + p ^ 2))
  field_simp [hω, hc0, hden4]
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;> ring

private lemma case4_weierstrassCsch_eval {α β ω p ε σ : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hε : ε ^ 2 = 1) {ξ : ℝ} (hξ : ξ ≠ 0)
    (hden : 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2 ≠ 0) :
    mkdvCase4_weierstrassProfile α β ω p (-ε) σ (degWeierstrassCsch (-2 * ω / β)) ξ =
      Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
        ((-σ * 4 * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) *
            Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) *
            Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) + ε * ω * p) /
          (4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2)) := by
  obtain ⟨_, hβ, hω⟩ := case4_ne_zeros hαω hβω
  set θ : ℝ := -2 * ω / β
  have hθ : 0 < θ := case4_neg_two_omega_div_beta_pos hαω hβω
  set k : ℝ := 1 / 2 * Real.sqrt θ
  have hk_pos : 0 < k := mul_pos (by norm_num) (Real.sqrt_pos.mpr hθ)
  have hk_eq : Real.sqrt θ / 2 = k := by dsimp [k]; ring
  set c : ℝ := Real.cosh (k * ξ)
  set s : ℝ := Real.sinh (k * ξ)
  have hs0 : s ≠ 0 := fun h ↦ (mul_ne_zero hk_pos.ne' hξ) (Real.sinh_eq_zero.mp h)
  have hden4 : 4 * s ^ 2 - p ^ 2 ≠ 0 := hden
  have hw_val : degWeierstrassCsch θ ξ = θ / 12 + θ / 4 / s ^ 2 := by
    simp only [degWeierstrassCsch_apply, hk_eq, s]
  have hdw_val : deriv (degWeierstrassCsch θ) ξ = -θ / 2 * k * c / s ^ 3 := by
    rw [(degWeierstrassCsch_hasDerivAt hθ hξ).deriv, hk_eq]
  have hR := case4_k_mul_sqrt_eq (p := p) hαω hβω
  have hden_eval :
      36 * β ^ 2 * p ^ 2 * degWeierstrassCsch θ ξ ^ 2 +
          12 * β * ω * (p ^ 2 + 6) * degWeierstrassCsch θ ξ + ω ^ 2 * (p ^ 2 + 12) =
        -9 * ω ^ 2 * (4 * s ^ 2 - p ^ 2) / s ^ 4 := by
    rw [hw_val]
    dsimp [θ]
    field_simp [hβ, hs0]
    ring
  have hnum_poly :
      12 * β * p * (3 * β * degWeierstrassCsch θ ξ + ω) * degWeierstrassCsch θ ξ + ω ^ 2 * p =
        9 * ω ^ 2 * p / s ^ 4 := by
    rw [hw_val]
    dsimp [θ]
    field_simp [hβ, hs0]
    ring
  have hnum_deriv :
      σ * 36 * β * (-ε) * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) * deriv (degWeierstrassCsch θ) ξ =
        -σ * 36 * ε * ω * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) * s * c / s ^ 4 := by
    rw [hdw_val]
    have hcoeff :
        σ * 36 * β * (-ε) * Real.sqrt (-2 * β * ω / (p ^ 2 + 4)) * (-θ / 2 * k * c / s ^ 3) =
          σ * 36 * β * (θ / 2) * ε *
            (k * Real.sqrt (-2 * β * ω / (p ^ 2 + 4))) * c / s ^ 3 := by ring
    rw [hcoeff, hR]
    dsimp [θ]
    field_simp [hβ, hs0]
  simp only [mkdvCase4_weierstrassProfile_apply]
  rw [hden_eval, add_assoc, hnum_poly, hnum_deriv]
  set S : ℝ := Real.sqrt (3 * (p ^ 2 + 4) / (α * ω))
  set R : ℝ := Real.sqrt (ω ^ 2 / (p ^ 2 + 4))
  change -ε * ω * S * (-σ * 36 * ε * ω * R * s * c / s ^ 4 + 9 * ω ^ 2 * p / s ^ 4) /
      (-9 * ω ^ 2 * (4 * s ^ 2 - p ^ 2) / s ^ 4) =
    S * ((-σ * 4 * R * s * c + ε * ω * p) / (4 * s ^ 2 - p ^ 2))
  field_simp [hω, hs0, hden4]
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;> ring

/-- Degeneration identity for `u₁⁽⁴⁾`: substituting `degWeierstrassSech (-2 ω / β)` into  (`σ =
1`) yields `mkdvCase4_u1_profile` for all
`ξ ∈ ℝ`. -/
theorem mkdvCase4_u1_eq_weierstrassSech {α β ω p ε : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hε : ε ^ 2 = 1) (ξ : ℝ) :
    mkdvCase4_weierstrassProfile α β ω p ε 1 (degWeierstrassSech (-2 * ω / β)) ξ =
      mkdvCase4_u1_profile α β ω p ε ξ := by
  rw [case4_weierstrassSech_eval hαω hβω hε ξ]
  simp only [mkdvCase4_u1_profile_apply]
  ring

/-- Degeneration identity for `u₃⁽⁴⁾`: substituting `degWeierstrassSech (-2 ω / β)` into  (`σ =
-1`) yields `mkdvCase4_u3_profile` for all
`ξ ∈ ℝ`. -/
theorem mkdvCase4_u3_eq_weierstrassSech {α β ω p ε : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hε : ε ^ 2 = 1) (ξ : ℝ) :
    mkdvCase4_weierstrassProfile α β ω p ε (-1) (degWeierstrassSech (-2 * ω / β)) ξ =
      mkdvCase4_u3_profile α β ω p ε ξ := by
  rw [case4_weierstrassSech_eval hαω hβω hε ξ]
  simp only [mkdvCase4_u3_profile_apply]
  ring

/-- Degeneration identity for `u₂⁽⁴⁾`: substituting `degWeierstrassCsch (-2 ω / β)` into  (`σ =
1`, with `-ε`) yields `mkdvCase4_u2_profile` away
from `ξ = 0` and `4 sinh²(k ξ) = p²`. -/
theorem mkdvCase4_u2_eq_weierstrassCsch {α β ω p ε : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hε : ε ^ 2 = 1) {ξ : ℝ} (hξ : ξ ≠ 0)
    (hden : 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2 ≠ 0) :
    mkdvCase4_weierstrassProfile α β ω p (-ε) 1 (degWeierstrassCsch (-2 * ω / β)) ξ =
      mkdvCase4_u2_profile α β ω p ε ξ := by
  rw [case4_weierstrassCsch_eval hαω hβω hε hξ hden]
  simp only [mkdvCase4_u2_profile_apply]
  ring

/-- Degeneration identity for `u₄⁽⁴⁾`: substituting `degWeierstrassCsch (-2 ω / β)` into  (`σ =
-1`, with `-ε`) yields `mkdvCase4_u4_profile` away
from `ξ = 0` and `4 sinh²(k ξ) = p²`. -/
theorem mkdvCase4_u4_eq_weierstrassCsch {α β ω p ε : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hε : ε ^ 2 = 1) {ξ : ℝ} (hξ : ξ ≠ 0)
    (hden : 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2 ≠ 0) :
    mkdvCase4_weierstrassProfile α β ω p (-ε) (-1) (degWeierstrassCsch (-2 * ω / β)) ξ =
      mkdvCase4_u4_profile α β ω p ε ξ := by
  rw [case4_weierstrassCsch_eval hαω hβω hε hξ hden]
  simp only [mkdvCase4_u4_profile_apply]
  ring

private lemma case4_degWeierstrassSech_ode {α β ω : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) :
    IsWeierstrassODE (ω ^ 2 / (3 * β ^ 2)) (ω ^ 3 / (27 * β ^ 3))
      (degWeierstrassSech (-2 * ω / β)) Set.univ := by
  have hβ : β ≠ 0 := (case4_ne_zeros hαω hβω).2.1
  have hθ : 0 < -2 * ω / β := case4_neg_two_omega_div_beta_pos hαω hβω
  have h := degWeierstrassSech_isWeierstrassODE hθ
  have hg2 : (-2 * ω / β) ^ 2 / 12 = ω ^ 2 / (3 * β ^ 2) := by
    field_simp [hβ]; ring
  have hg3 : -(-2 * ω / β) ^ 3 / 216 = ω ^ 3 / (27 * β ^ 3) := by
    field_simp [hβ]; ring
  rwa [hg2, hg3] at h

private lemma case4_degWeierstrassSech_den_ne {α β ω p : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (ξ : ℝ) :
    36 * β ^ 2 * p ^ 2 * degWeierstrassSech (-2 * ω / β) ξ ^ 2 +
        12 * β * ω * (p ^ 2 + 6) * degWeierstrassSech (-2 * ω / β) ξ +
        ω ^ 2 * (p ^ 2 + 12) ≠ 0 := by
  obtain ⟨_, hβ, hω⟩ := case4_ne_zeros hαω hβω
  set c : ℝ := Real.cosh (Real.sqrt (-2 * ω / β) / 2 * ξ)
  have hc0 : c ≠ 0 := (Real.cosh_pos _).ne'
  have hden4 : 4 * c ^ 2 + p ^ 2 ≠ 0 := by positivity
  have heq :
      36 * β ^ 2 * p ^ 2 * degWeierstrassSech (-2 * ω / β) ξ ^ 2 +
          12 * β * ω * (p ^ 2 + 6) * degWeierstrassSech (-2 * ω / β) ξ +
          ω ^ 2 * (p ^ 2 + 12) =
        9 * ω ^ 2 * (4 * c ^ 2 + p ^ 2) / c ^ 4 := by
    simp only [degWeierstrassSech_apply]
    change 36 * β ^ 2 * p ^ 2 * (-2 * ω / β / 12 - -2 * ω / β / 4 / c ^ 2) ^ 2 +
        12 * β * ω * (p ^ 2 + 6) * (-2 * ω / β / 12 - -2 * ω / β / 4 / c ^ 2) +
        ω ^ 2 * (p ^ 2 + 12) = 9 * ω ^ 2 * (4 * c ^ 2 + p ^ 2) / c ^ 4
    field_simp [hβ, hc0]
    ring
  rw [heq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hω)) hden4)
    (pow_ne_zero 4 hc0)

/-- The anti-kink profile `u₁⁽⁴⁾` solves `IsMKdVTravelingWaveODE` globally on `ℝ`. -/
theorem mkdvCase4_u1_isMKdVTravelingWaveODE {α β ω p ε : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hp : p ≠ 0) (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase4_u1_profile α β ω p ε) Set.univ := by
  have hw := mkdvCase4_weierstrass_isMKdVTravelingWaveODE (p := p) (σ := 1)
    hαω hβω hp hε (by norm_num) isOpen_univ (case4_degWeierstrassSech_ode hαω hβω)
    (fun ξ _ ↦ case4_degWeierstrassSech_den_ne hαω hβω ξ)
  exact isMKdVTravelingWaveODE_congr isOpen_univ
    (fun ξ _ ↦ mkdvCase4_u1_eq_weierstrassSech hαω hβω hε ξ) hw

/-- The anti-kink solitary wave `u₁⁽⁴⁾(x, t)` solves `IsMKdVPDE` globally on `ℝ × ℝ`. -/
theorem mkdvCase4_u1_isMKdVPDE {α β ω p ε : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hp : p ≠ 0) (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase4_u1 α β ω p ε) Set.univ := by
  have h := isMKdVPDE_of_travelingWaveODE isOpen_univ
    (mkdvCase4_u1_isMKdVTravelingWaveODE hαω hβω hp hε)
  have hdom : {p : ℝ × ℝ | p.1 - ω * p.2 ∈ (Set.univ : Set ℝ)} = Set.univ := by
    ext z; simp
  rwa [hdom] at h

/-- The kink profile `u₃⁽⁴⁾` solves `IsMKdVTravelingWaveODE` globally on `ℝ`. -/
theorem mkdvCase4_u3_isMKdVTravelingWaveODE {α β ω p ε : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hp : p ≠ 0) (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase4_u3_profile α β ω p ε) Set.univ := by
  have hw := mkdvCase4_weierstrass_isMKdVTravelingWaveODE (p := p) (σ := -1)
    hαω hβω hp hε (by norm_num) isOpen_univ (case4_degWeierstrassSech_ode hαω hβω)
    (fun ξ _ ↦ case4_degWeierstrassSech_den_ne hαω hβω ξ)
  exact isMKdVTravelingWaveODE_congr isOpen_univ
    (fun ξ _ ↦ mkdvCase4_u3_eq_weierstrassSech hαω hβω hε ξ) hw

/-- The kink solitary wave `u₃⁽⁴⁾(x, t)` solves `IsMKdVPDE` globally on `ℝ × ℝ`. -/
theorem mkdvCase4_u3_isMKdVPDE {α β ω p ε : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hp : p ≠ 0) (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase4_u3 α β ω p ε) Set.univ := by
  have h := isMKdVPDE_of_travelingWaveODE isOpen_univ
    (mkdvCase4_u3_isMKdVTravelingWaveODE hαω hβω hp hε)
  have hdom : {p : ℝ × ℝ | p.1 - ω * p.2 ∈ (Set.univ : Set ℝ)} = Set.univ := by
    ext z; simp
  rwa [hdom] at h

private lemma case4_csch_domain_isOpen (β ω p : ℝ) :
    IsOpen {ξ : ℝ | 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2 ≠ 0} := by
  have hcont : Continuous (fun ξ : ℝ ↦
      4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2) :=
    (continuous_const.mul
      ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2)).sub
      continuous_const
  exact isOpen_ne.preimage hcont

private lemma case4_csch_ode_on_punctured {α β ω p : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) :
    IsWeierstrassODE (ω ^ 2 / (3 * β ^ 2)) (ω ^ 3 / (27 * β ^ 3))
      (degWeierstrassCsch (-2 * ω / β))
      ({ξ : ℝ | 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2 ≠ 0} ∩
        {ξ : ℝ | ξ ≠ 0}) := by
  have hβ : β ≠ 0 := (case4_ne_zeros hαω hβω).2.1
  have hθ : 0 < -2 * ω / β := case4_neg_two_omega_div_beta_pos hαω hβω
  have h := degWeierstrassCsch_isWeierstrassODE hθ
  have hg2 : (-2 * ω / β) ^ 2 / 12 = ω ^ 2 / (3 * β ^ 2) := by
    field_simp [hβ]; ring
  have hg3 : -(-2 * ω / β) ^ 3 / 216 = ω ^ 3 / (27 * β ^ 3) := by
    field_simp [hβ]; ring
  rw [hg2, hg3] at h
  have hsub :
      ({ξ : ℝ | 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2 ≠ 0} ∩
          {ξ : ℝ | ξ ≠ 0}) ⊆ {ξ : ℝ | ξ ≠ 0} := Set.inter_subset_right
  exact
    { differentiableOn := h.differentiableOn.mono hsub
      differentiableOn_deriv := h.differentiableOn_deriv.mono hsub
      ode_sq := fun ξ hξ ↦ h.ode_sq ξ (hsub hξ)
      ode_second := fun ξ hξ ↦ h.ode_second ξ (hsub hξ) }

private lemma case4_degWeierstrassCsch_den_ne {α β ω p ξ : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hξ : ξ ≠ 0)
    (hden : 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2 ≠ 0) :
    36 * β ^ 2 * p ^ 2 * degWeierstrassCsch (-2 * ω / β) ξ ^ 2 +
        12 * β * ω * (p ^ 2 + 6) * degWeierstrassCsch (-2 * ω / β) ξ +
        ω ^ 2 * (p ^ 2 + 12) ≠ 0 := by
  obtain ⟨_, hβ, hω⟩ := case4_ne_zeros hαω hβω
  have hθ : 0 < -2 * ω / β := case4_neg_two_omega_div_beta_pos hαω hβω
  have hk_pos : 0 < 1 / 2 * Real.sqrt (-2 * ω / β) := mul_pos (by norm_num) (Real.sqrt_pos.mpr hθ)
  have hk_eq : Real.sqrt (-2 * ω / β) / 2 = 1 / 2 * Real.sqrt (-2 * ω / β) := by ring
  set s : ℝ := Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ)
  have hs0 : s ≠ 0 := fun h ↦ (mul_ne_zero hk_pos.ne' hξ) (Real.sinh_eq_zero.mp h)
  have heq :
      36 * β ^ 2 * p ^ 2 * degWeierstrassCsch (-2 * ω / β) ξ ^ 2 +
          12 * β * ω * (p ^ 2 + 6) * degWeierstrassCsch (-2 * ω / β) ξ +
          ω ^ 2 * (p ^ 2 + 12) =
        -9 * ω ^ 2 * (4 * s ^ 2 - p ^ 2) / s ^ 4 := by
    simp only [degWeierstrassCsch_apply, hk_eq]
    change 36 * β ^ 2 * p ^ 2 * (-2 * ω / β / 12 + -2 * ω / β / 4 / s ^ 2) ^ 2 +
        12 * β * ω * (p ^ 2 + 6) * (-2 * ω / β / 12 + -2 * ω / β / 4 / s ^ 2) +
        ω ^ 2 * (p ^ 2 + 12) = -9 * ω ^ 2 * (4 * s ^ 2 - p ^ 2) / s ^ 4
    field_simp [hβ, hs0]
    ring
  rw [heq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hω)) hden)
    (pow_ne_zero 4 hs0)

private lemma case4_sinh_rational_contDiffOn (C R D k p : ℝ) :
    ContDiffOn ℝ 3
      (fun ξ : ℝ ↦ C * ((4 * R * Real.sinh (k * ξ) * Real.cosh (k * ξ) + D) /
        (4 * Real.sinh (k * ξ) ^ 2 - p ^ 2)))
      {ξ : ℝ | 4 * Real.sinh (k * ξ) ^ 2 - p ^ 2 ≠ 0} := by
  have hlin : ContDiff ℝ 3 (fun ξ : ℝ ↦ k * ξ) := contDiff_const.mul contDiff_id
  have hsh : ContDiff ℝ 3 (fun ξ : ℝ ↦ Real.sinh (k * ξ)) := hlin.sinh
  have hch : ContDiff ℝ 3 (fun ξ : ℝ ↦ Real.cosh (k * ξ)) := hlin.cosh
  have hnum : ContDiff ℝ 3 (fun ξ : ℝ ↦ 4 * R * Real.sinh (k * ξ) * Real.cosh (k * ξ) + D) :=
    (((contDiff_const.mul hsh).mul hch).add contDiff_const)
  have hden : ContDiff ℝ 3 (fun ξ : ℝ ↦ 4 * Real.sinh (k * ξ) ^ 2 - p ^ 2) :=
    (contDiff_const.mul (hsh.pow 2)).sub contDiff_const
  exact contDiffOn_const.mul (hnum.contDiffOn.div hden.contDiffOn fun ξ hξ ↦ hξ)

/-- The singular solitary-wave profile `u₂⁽⁴⁾` solves `IsMKdVTravelingWaveODE` on its full regular
domain `{ξ | 4 sinh²(k ξ) - p² ≠ 0}` (including `ξ = 0`, where the removable singularity of
`degWeierstrassCsch` cancels). -/
theorem mkdvCase4_u2_isMKdVTravelingWaveODE {α β ω p ε : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hp : p ≠ 0) (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase4_u2_profile α β ω p ε)
      {ξ : ℝ | 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2 ≠ 0} := by
  set s : Set ℝ := {ξ : ℝ | 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2 ≠ 0}
  have hs : IsOpen s := case4_csch_domain_isOpen β ω p
  have hs_ne : IsOpen (s ∩ {ξ : ℝ | ξ ≠ 0}) := hs.inter isOpen_ne
  have hε' : (-ε) ^ 2 = 1 := by simpa using hε
  have hw := mkdvCase4_weierstrass_isMKdVTravelingWaveODE (p := p) (σ := 1)
    hαω hβω hp hε' (by norm_num) hs_ne (case4_csch_ode_on_punctured hαω hβω)
    (fun ξ hξ ↦ case4_degWeierstrassCsch_den_ne hαω hβω hξ.2 hξ.1)
  have hode_ne : IsMKdVTravelingWaveODE α β ω (mkdvCase4_u2_profile α β ω p ε)
      (s ∩ {ξ : ℝ | ξ ≠ 0}) :=
    isMKdVTravelingWaveODE_congr hs_ne
      (fun ξ hξ ↦ mkdvCase4_u2_eq_weierstrassCsch hαω hβω hε hξ.2 hξ.1) hw
  have hsmooth : ContDiffOn ℝ 3 (mkdvCase4_u2_profile α β ω p ε) s := by
    have hfun : mkdvCase4_u2_profile α β ω p ε =
        fun ξ ↦ -Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
          ((4 * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) *
              Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) *
              Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) + (-ε * ω * p)) /
            (4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2)) := by
      funext ξ; simp only [mkdvCase4_u2_profile_apply]; ring
    rw [hfun]
    exact case4_sinh_rational_contDiffOn _ _ _ _ _
  exact isMKdVTravelingWaveODE_extend_zero hs hsmooth hode_ne

/-- Space-time lift of `mkdvCase4_u2_isMKdVTravelingWaveODE`: `u₂⁽⁴⁾(x, t)` solves `IsMKdVPDE`
wherever `4 sinh²(k (x - ω t)) - p² ≠ 0`. -/
theorem mkdvCase4_u2_isMKdVPDE {α β ω p ε : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hp : p ≠ 0) (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase4_u2 α β ω p ε)
      {z : ℝ × ℝ | 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * (z.1 - ω * z.2)) ^ 2 -
        p ^ 2 ≠ 0} :=
  isMKdVPDE_of_travelingWaveODE (case4_csch_domain_isOpen β ω p)
    (mkdvCase4_u2_isMKdVTravelingWaveODE hαω hβω hp hε)

/-- The singular solitary-wave profile `u₄⁽⁴⁾` solves `IsMKdVTravelingWaveODE` on its full regular
domain `{ξ | 4 sinh²(k ξ) - p² ≠ 0}` (including `ξ = 0`, where the removable singularity of
`degWeierstrassCsch` cancels). -/
theorem mkdvCase4_u4_isMKdVTravelingWaveODE {α β ω p ε : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hp : p ≠ 0) (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase4_u4_profile α β ω p ε)
      {ξ : ℝ | 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2 ≠ 0} := by
  set s : Set ℝ := {ξ : ℝ | 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2 ≠ 0}
  have hs : IsOpen s := case4_csch_domain_isOpen β ω p
  have hs_ne : IsOpen (s ∩ {ξ : ℝ | ξ ≠ 0}) := hs.inter isOpen_ne
  have hε' : (-ε) ^ 2 = 1 := by simpa using hε
  have hw := mkdvCase4_weierstrass_isMKdVTravelingWaveODE (p := p) (σ := -1)
    hαω hβω hp hε' (by norm_num) hs_ne (case4_csch_ode_on_punctured hαω hβω)
    (fun ξ hξ ↦ case4_degWeierstrassCsch_den_ne hαω hβω hξ.2 hξ.1)
  have hode_ne : IsMKdVTravelingWaveODE α β ω (mkdvCase4_u4_profile α β ω p ε)
      (s ∩ {ξ : ℝ | ξ ≠ 0}) :=
    isMKdVTravelingWaveODE_congr hs_ne
      (fun ξ hξ ↦ mkdvCase4_u4_eq_weierstrassCsch hαω hβω hε hξ.2 hξ.1) hw
  have hsmooth : ContDiffOn ℝ 3 (mkdvCase4_u4_profile α β ω p ε) s := by
    have hfun : mkdvCase4_u4_profile α β ω p ε =
        fun ξ ↦ Real.sqrt (3 * (p ^ 2 + 4) / (α * ω)) *
          ((4 * Real.sqrt (ω ^ 2 / (p ^ 2 + 4)) *
              Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) *
              Real.cosh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) + (ε * ω * p)) /
            (4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * ξ) ^ 2 - p ^ 2)) := by
      funext ξ; simp only [mkdvCase4_u4_profile_apply]
    rw [hfun]
    exact case4_sinh_rational_contDiffOn _ _ _ _ _
  exact isMKdVTravelingWaveODE_extend_zero hs hsmooth hode_ne

/-- Space-time lift of `mkdvCase4_u4_isMKdVTravelingWaveODE`: `u₄⁽⁴⁾(x, t)` solves `IsMKdVPDE`
wherever `4 sinh²(k (x - ω t)) - p² ≠ 0`. -/
theorem mkdvCase4_u4_isMKdVPDE {α β ω p ε : ℝ}
    (hαω : 0 < α * ω) (hβω : β * ω < 0) (hp : p ≠ 0) (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase4_u4 α β ω p ε)
      {z : ℝ × ℝ | 4 * Real.sinh (1 / 2 * Real.sqrt (-2 * ω / β) * (z.1 - ω * z.2)) ^ 2 -
        p ^ 2 ≠ 0} :=
  isMKdVPDE_of_travelingWaveODE (case4_csch_domain_isOpen β ω p)
    (mkdvCase4_u4_isMKdVTravelingWaveODE hαω hβω hp hε)

/-! ### Non-vacuity witnesses (`SD40.tex:546-547`, Fig. 1(c)–(d)) -/

/-- Unconditional non-vacuity and non-constancy witness for Fig. 1(c) (`SD40.tex:546`):
`u₁⁽⁴⁾` with `p = 2`, `α = 1`, `β = -5 / 4`, `ω = 5 / 4`, `ε = -1` solves `IsMKdVPDE` globally
on `ℝ × ℝ` and is non-constant (`u 0 0 ≠ u 1 0`). -/
theorem mkdvCase4_fig1c_nonvacuity :
    IsMKdVPDE 1 (-5 / 4) (mkdvCase4_u1 1 (-5 / 4) (5 / 4) 2 (-1)) Set.univ ∧
      mkdvCase4_u1 1 (-5 / 4) (5 / 4) 2 (-1) 0 0 ≠
        mkdvCase4_u1 1 (-5 / 4) (5 / 4) 2 (-1) 1 0 := by
  refine ⟨mkdvCase4_u1_isMKdVPDE (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  intro heq
  simp only [mkdvCase4_u1_apply, mkdvCase4_u1_profile_apply, mul_zero, sub_zero, mul_one,
    Real.sinh_zero, Real.cosh_zero] at heq
  set S : ℝ := Real.sqrt (3 * ((2 : ℝ) ^ 2 + 4) / (1 * (5 / 4)))
  set R : ℝ := Real.sqrt ((5 / 4 : ℝ) ^ 2 / ((2 : ℝ) ^ 2 + 4))
  set k : ℝ := 1 / 2 * Real.sqrt (-2 * (5 / 4 : ℝ) / (-5 / 4))
  have hS : 0 < S := Real.sqrt_pos.mpr (by norm_num)
  have hR_sq : R ^ 2 = 25 / 128 := by
    dsimp [R]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hk : 0 < k := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hs : 0 < Real.sinh k := Real.sinh_pos_iff.mpr hk
  have hcs : Real.cosh k ^ 2 - Real.sinh k ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq k
  have hden1 : 4 * Real.cosh k ^ 2 + (2 : ℝ) ^ 2 ≠ 0 := by positivity
  have hfrac :
      (0 - -1 * (5 / 4) * 2) / (4 * 1 ^ 2 + 2 ^ 2) =
        (4 * R * Real.sinh k * Real.cosh k - -1 * (5 / 4) * 2) /
          (4 * Real.cosh k ^ 2 + 2 ^ 2) :=
    mul_left_cancel₀ (neg_ne_zero.mpr hS.ne') heq
  have hcross : 20 * Real.sinh k ^ 2 = 64 * R * Real.sinh k * Real.cosh k := by
    field_simp [hden1] at hfrac
    nlinarith [hfrac, hcs]
  have hlin : 20 * Real.sinh k = 64 * R * Real.cosh k := by
    nlinarith [hcross, hs]
  have hsq : (20 * Real.sinh k) ^ 2 = (64 * R * Real.cosh k) ^ 2 := by
    rw [hlin]
  nlinarith [hsq, hR_sq, hcs]

/-- Unconditional non-vacuity and non-constancy witness for Fig. 1(d) (`SD40.tex:547`):
`u₃⁽⁴⁾` with `p = 2`, `α = 1`, `β = -5 / 4`, `ω = 5 / 4`, `ε = -1` solves `IsMKdVPDE` globally
on `ℝ × ℝ` and is non-constant (`u 0 0 ≠ u 1 0`). -/
theorem mkdvCase4_fig1d_nonvacuity :
    IsMKdVPDE 1 (-5 / 4) (mkdvCase4_u3 1 (-5 / 4) (5 / 4) 2 (-1)) Set.univ ∧
      mkdvCase4_u3 1 (-5 / 4) (5 / 4) 2 (-1) 0 0 ≠
        mkdvCase4_u3 1 (-5 / 4) (5 / 4) 2 (-1) 1 0 := by
  refine ⟨mkdvCase4_u3_isMKdVPDE (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  intro heq
  simp only [mkdvCase4_u3_apply, mkdvCase4_u3_profile_apply, mul_zero, sub_zero, mul_one,
    Real.sinh_zero, Real.cosh_zero] at heq
  set S : ℝ := Real.sqrt (3 * ((2 : ℝ) ^ 2 + 4) / (1 * (5 / 4)))
  set R : ℝ := Real.sqrt ((5 / 4 : ℝ) ^ 2 / ((2 : ℝ) ^ 2 + 4))
  set k : ℝ := 1 / 2 * Real.sqrt (-2 * (5 / 4 : ℝ) / (-5 / 4))
  have hS : 0 < S := Real.sqrt_pos.mpr (by norm_num)
  have hR : 0 < R := Real.sqrt_pos.mpr (by norm_num)
  have hk : 0 < k := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hs : 0 < Real.sinh k := Real.sinh_pos_iff.mpr hk
  have hc : 0 < Real.cosh k := Real.cosh_pos k
  have hcs : Real.cosh k ^ 2 - Real.sinh k ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq k
  have hden1 : 4 * Real.cosh k ^ 2 + (2 : ℝ) ^ 2 ≠ 0 := by positivity
  have hfrac :
      (0 + -1 * (5 / 4) * 2) / (4 * 1 ^ 2 + 2 ^ 2) =
        (4 * R * Real.sinh k * Real.cosh k + -1 * (5 / 4) * 2) /
          (4 * Real.cosh k ^ 2 + 2 ^ 2) :=
    mul_left_cancel₀ hS.ne' heq
  have hcross : -20 * Real.sinh k ^ 2 = 64 * R * Real.sinh k * Real.cosh k := by
    field_simp [hden1] at hfrac
    nlinarith [hfrac, hcs]
  have hpos : 0 < 64 * R * Real.sinh k * Real.cosh k := by positivity
  nlinarith [hcross, hpos]

end Papers.arxiv_2210_03302
