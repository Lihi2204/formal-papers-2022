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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Case 3 Weierstrass and Degenerate Solutions of the mKdV Equation

This module formalizes Case (3) of `arXiv:2210.03302v1` (– and the
four degenerate solitary and periodic wave solutions `u₁⁽³⁾`–`u₄⁽³⁾`), including:
- a compiling counterexample showing that three of the seven printed algebraic equations for
  `b₁ ≠ 0` have misstated `β b₁`-coefficients compared to `mkdvODE_poly_identity`, while the
  solution branch `b₁ = 0` satisfies both the exact and printed systems;
- the Weierstrass elliptic traveling-wave solution with invariants, proved to solve
  `IsMKdVTravelingWaveODE` and `IsMKdVPDE` for all real `q`
  (including `q = -2`);
- the four degenerate solutions `u₁⁽³⁾`, `u₂⁽³⁾`, `u₃⁽³⁾`, `u₄⁽³⁾` obtained via the conversion
  formulas (–), extended smoothly across removable singularities,
  together with periodicity of `u₃⁽³⁾` and `u₄⁽³⁾`; and
- non-vacuity and non-constancy witnesses at the plotted parameter configurations.

## Main declarations

- `mkdvCase3_printed_system_counterexample`: concrete counterexample to the three misstated
  `β b₁`-coefficients in the printed algebraic system.
- `mkdvCase3_params_satisfy_system`, `mkdvCase3_g₂_eq`, `mkdvCase3_g₃_eq`: verification of the
  parameter branch and invariants.
- `mkdvCase3_weierstrassProfile`, `mkdvCase3_weierstrass`,
  `mkdvCase3_weierstrassProfile_eq_ansatz`, `mkdvCase3_weierstrass_isMKdVTravelingWaveODE`,
  `mkdvCase3_weierstrass_isMKdVPDE`: Weierstrass traveling-wave solution.
- `mkdvCase3_u1_profile`, `mkdvCase3_u1`, `mkdvCase3_u2_profile`, `mkdvCase3_u2`,
  `mkdvCase3_u3_profile`, `mkdvCase3_u3`, `mkdvCase3_u4_profile`, `mkdvCase3_u4`, with
  degeneration, ODE, PDE, global smoothness, and periodicity theorems.
- `mkdvCase3_fig2c_nonvacuity`, `mkdvCase3_fig2d_nonvacuity`, `mkdvCase3_fig2e_nonvacuity`,
  `mkdvCase3_fig2f_nonvacuity`, `mkdvCase3_fig3c_nonvacuity`, `mkdvCase3_fig3d_nonvacuity`:
  non-vacuity and non-constancy witnesses.
-/

public section

namespace Papers.arxiv_2210_03302

private lemma q_quad_pos (q : ℝ) : 0 < q ^ 2 + 4 * q + 12 := by
  nlinarith [sq_nonneg (q + 2)]

private lemma div_pos_of_mul_pos {α ω : ℝ} (hαω : 0 < α * ω) : 0 < ω / α := by
  have hα : α ≠ 0 := fun h ↦ by simp [h] at hαω
  rw [show ω / α = (α * ω) / α ^ 2 by field_simp [hα]]
  exact div_pos hαω (sq_pos_of_ne_zero hα)

private lemma mul_ne_zero_of_mul_pos {α ω : ℝ} (hαω : 0 < α * ω) : α ≠ 0 ∧ ω ≠ 0 :=
  ⟨fun h ↦ by simp [h] at hαω, fun h ↦ by simp [h] at hαω⟩

/-! ### 1. Algebraic System, Counterexample to Printed `β b₁`-Terms, and Invariants -/

/-- Counterexample refuting the three misstated `β b₁`-coefficients (`F¹ G⁰`, `F² G⁰`, `F³ G⁰`)
in the printed algebraic system for Case (3), witnessed on a genuine `IsProjectiveRiccati`
solution `(riccatiSol3_F 1 1 1 w, riccatiSol3_G 1 1 w)` with `w = degWeierstrassSec (-1)`. -/
theorem mkdvCase3_printed_system_counterexample :
    let α : ℝ := 0
    let β : ℝ := 1
    let ω : ℝ := 0
    let p : ℝ := 1
    let q : ℝ := 1
    let r : ℝ := 1
    let a₀ : ℝ := 0
    let a₁ : ℝ := 0
    let b₁ : ℝ := 1
    let c₂ : ℝ := -r ^ 2 * (q + 4) / (p * (q + 2) ^ 2)
    let w : ℝ → ℝ := degWeierstrassSec (-1)
    let s : Set ℝ :=
      {ξ : ℝ | Real.cos (Real.sqrt (-(-1 : ℝ)) / 2 * ξ) ≠ 0} ∩
        {ξ : ℝ | (p * q + 12 * w ξ) * (12 * p + p * q + 12 * w ξ) ≠ 0}
    IsOpen s ∧ (0 : ℝ) ∈ s ∧
      IsProjectiveRiccati p q r (riccatiSol3_F p q r w) (riccatiSol3_G p q w) s ∧
      (∀ ξ ∈ s, riccatiSol3_G p q w ξ ^ 2 =
        -q / p + 2 * r / p * riccatiSol3_F p q r w ξ + c₂ * riccatiSol3_F p q r w ξ ^ 2) ∧
      (b₁ * (-ω * r - β * p * q * r + α * a₀ ^ 2 * r - 2 * α * a₀ * a₁ * q -
          α * b₁ ^ 2 * q * r / p) ≠
        α * a₀ ^ 2 * b₁ * r - ω * b₁ * r - 2 * α * a₁ * a₀ * b₁ * q -
          α * b₁ ^ 3 * r * q / p - 2 * β * b₁ * p * r * q) ∧
      (b₁ * ((-ω + α * a₀ ^ 2 - 4 * β * p * q - α * b₁ ^ 2 * q / p) * p * c₂ +
          3 * β * p * r ^ 2 + 2 * α * b₁ ^ 2 * r ^ 2 / p +
          6 * α * a₀ * a₁ * r - 2 * α * a₁ ^ 2 * q) ≠
        (α * b₁ ^ 3 * r ^ 2 * q ^ 2 + 4 * α * b₁ ^ 3 * r ^ 2 * q) / (p * (q + 2) ^ 2) +
          2 * α * b₁ ^ 3 * r ^ 2 / p - 2 * α * a₁ ^ 2 * b₁ * q + 6 * β * b₁ * p * r ^ 2 +
          6 * α * a₁ * a₀ * b₁ * r +
          (4 * β * b₁ * p * r ^ 2 * q ^ 2 + 16 * β * b₁ * p * r ^ 2 * q -
            4 * α * a₀ ^ 2 * b₁ * r ^ 2 + ω * b₁ * r ^ 2 * q -
            α * a₀ ^ 2 * b₁ * r ^ 2 * q + 4 * ω * b₁ * r ^ 2) / (q + 2) ^ 2) ∧
      (5 * α * a₁ ^ 2 * b₁ * r + p * b₁ * c₂ *
          (12 * β * p * r + 3 * α * b₁ ^ 2 * r / p + 4 * α * a₀ * a₁) ≠
        5 * α * a₁ ^ 2 * b₁ * r -
          (14 * β * b₁ * p * r ^ 3 * q + 4 * α * b₁ * a₀ * a₁ * r ^ 2 * q +
            16 * α * b₁ * a₀ * a₁ * r ^ 2 + 56 * β * b₁ * p * r ^ 3) / (q + 2) ^ 2 -
          (3 * α * b₁ ^ 3 * r ^ 3 * q + 12 * α * b₁ ^ 3 * r ^ 3) / (p * (q + 2) ^ 2)) := by
  intro α β ω p q r a₀ a₁ b₁ c₂ w s
  have hs1 : IsOpen {ξ : ℝ | Real.cos (Real.sqrt (-(-1 : ℝ)) / 2 * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hw_big : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w
      {ξ : ℝ | Real.cos (Real.sqrt (-(-1 : ℝ)) / 2 * ξ) ≠ 0} := by
    have h := degWeierstrassSec_isWeierstrassODE (θ := -1) (by norm_num)
    have hg2 : ((-1 : ℝ) ^ 2 / 12) = weierstrassG₂ p q := by simp [weierstrassG₂_def, p, q]
    have hg3 : (-(-1 : ℝ) ^ 3 / 216) = weierstrassG₃ p q := by
      simp [weierstrassG₃_def, p, q]; norm_num
    rwa [hg2, hg3] at h
  have hs_open : IsOpen s := by
    have hcont : ContinuousOn (fun ξ ↦ (p * q + 12 * w ξ) * (12 * p + p * q + 12 * w ξ))
        {ξ : ℝ | Real.cos (Real.sqrt (-(-1 : ℝ)) / 2 * ξ) ≠ 0} :=
      (continuousOn_const.add (continuousOn_const.mul hw_big.differentiableOn.continuousOn)).mul
        (continuousOn_const.add (continuousOn_const.mul hw_big.differentiableOn.continuousOn))
    exact hcont.isOpen_inter_preimage hs1 isOpen_ne
  have h0_mem : (0 : ℝ) ∈ s := by
    refine ⟨by simp, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hw0 : w 0 = 1 / 6 := by
      simp only [w, degWeierstrassSec_apply, mul_zero, Real.cos_zero]; norm_num
    rw [hw0]; norm_num [p, q]
  have hw_s : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s :=
    { differentiableOn := hw_big.differentiableOn.mono Set.inter_subset_left
      differentiableOn_deriv := hw_big.differentiableOn_deriv.mono Set.inter_subset_left
      ode_sq := fun ξ hξ ↦ hw_big.ode_sq ξ hξ.1
      ode_second := fun ξ hξ ↦ hw_big.ode_second ξ hξ.1 }
  have hPR : IsProjectiveRiccati p q r (riccatiSol3_F p q r w) (riccatiSol3_G p q w) s :=
    riccatiSol3_isProjectiveRiccati (by norm_num [r]) hs_open hw_s (fun _ hξ ↦ hξ.2)
  have hquad : ∀ ξ ∈ s, riccatiSol3_G p q w ξ ^ 2 =
      -q / p + 2 * r / p * riccatiSol3_F p q r w ξ + c₂ * riccatiSol3_F p q r w ξ ^ 2 := by
    intro ξ hξ
    have hq := riccatiSol3_quad (p := p) (q := q) (r := r)
      (by norm_num [p]) (by norm_num [r]) (by norm_num [q]) hw_s (fun _ hx ↦ hx.2) ξ hξ
    dsimp [c₂]; linarith
  refine ⟨hs_open, h0_mem, hPR, hquad, ?_, ?_, ?_⟩ <;>
    · dsimp [α, β, ω, p, q, r, a₀, a₁, b₁, c₂]; norm_num

/-- Parameter branch: for `α ω > 0`, `β ≠ 0`, `q + 2 ≠ 0`, `q + 4 ≠ 0`, `r ≠ 0`,
and `ε² = 1`, all seven polynomial-coefficient equations of `mkdvODE_of_projectiveRiccati_poly`
hold (and `p ≠ 0`). -/
theorem mkdvCase3_params_satisfy_system {α β ω q r ε : ℝ}
    (hαω : 0 < α * ω) (hβ : β ≠ 0) (hq2 : q + 2 ≠ 0) (hq4 : q + 4 ≠ 0)
    (hr : r ≠ 0) (hε : ε ^ 2 = 1) :
    let Q : ℝ := q ^ 2 + 4 * q + 12
    let a₀ : ℝ := ε * (q + 2) * Real.sqrt (3 * ω / (α * Q))
    let a₁ : ℝ :=
      -(2 * Real.sqrt 3 * ε * ω * (q + 4) * r) /
        ((q + 2) * α * Real.sqrt (ω * Q / α))
    let b₁ : ℝ := 0
    let p : ℝ := 2 * ω * (q + 4) / (Q * β)
    let c₂ : ℝ := -r ^ 2 * (q + 4) / (p * (q + 2) ^ 2)
    p ≠ 0 ∧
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
  intro Q a₀ a₁ b₁ p c₂
  obtain ⟨hα, hω⟩ := mul_ne_zero_of_mul_pos hαω
  have hQ_pos : 0 < Q := q_quad_pos q
  have hQ : Q ≠ 0 := hQ_pos.ne'
  have hωα : 0 < ω / α := div_pos_of_mul_pos hαω
  have hp : p ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hω) hq4) (mul_ne_zero hQ hβ)
  have harg1 : 0 < 3 * ω / (α * Q) := by
    rw [show 3 * ω / (α * Q) = 3 * (ω / α) / Q by ring]
    exact div_pos (mul_pos (by norm_num) hωα) hQ_pos
  have harg2 : 0 < ω * Q / α := by
    rw [show ω * Q / α = (ω / α) * Q by ring]
    exact mul_pos hωα hQ_pos
  have hsqrt2_ne : Real.sqrt (ω * Q / α) ≠ 0 := (Real.sqrt_pos.mpr harg2).ne'
  have ha0_sq : a₀ ^ 2 = 3 * ω * (q + 2) ^ 2 / (α * Q) := by
    dsimp [a₀]; rw [mul_pow, mul_pow, hε, Real.sq_sqrt harg1.le]; ring
  have ha1_sq : a₁ ^ 2 = 12 * ω * (q + 4) ^ 2 * r ^ 2 / ((q + 2) ^ 2 * α * Q) := by
    dsimp [a₁]; rw [div_pow, neg_sq]
    have hnum : (2 * Real.sqrt 3 * ε * ω * (q + 4) * r) ^ 2 =
        12 * ω ^ 2 * (q + 4) ^ 2 * r ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc (2 * Real.sqrt 3 * ε * ω * (q + 4) * r) ^ 2
          = 4 * Real.sqrt 3 ^ 2 * ε ^ 2 * ω ^ 2 * (q + 4) ^ 2 * r ^ 2 := by ring
        _ = 12 * ω ^ 2 * (q + 4) ^ 2 * r ^ 2 := by rw [h3, hε]; ring
    have hden : ((q + 2) * α * Real.sqrt (ω * Q / α)) ^ 2 = (q + 2) ^ 2 * α * ω * Q := by
      calc ((q + 2) * α * Real.sqrt (ω * Q / α)) ^ 2
          = (q + 2) ^ 2 * α ^ 2 * Real.sqrt (ω * Q / α) ^ 2 := by ring
        _ = (q + 2) ^ 2 * α ^ 2 * (ω * Q / α) := by rw [Real.sq_sqrt harg2.le]
        _ = (q + 2) ^ 2 * α * ω * Q := by field_simp [hα]
    rw [hnum, hden]; field_simp [hα, hω, hQ, hq2]
  have ha01 : a₀ * a₁ = -6 * ω * (q + 4) * r / (α * Q) := by
    have hsqrt_rel : Real.sqrt (3 * ω / (α * Q)) =
        Real.sqrt 3 / Q * Real.sqrt (ω * Q / α) := by
      rw [show 3 * ω / (α * Q) = (3 / Q ^ 2) * (ω * Q / α) by field_simp [hα, hQ],
        Real.sqrt_mul (div_nonneg (by norm_num) (sq_nonneg Q)),
        Real.sqrt_div (by norm_num), Real.sqrt_sq hQ_pos.le]
    dsimp [a₀, a₁]; rw [hsqrt_rel]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt2_ne' : Real.sqrt (Q * ω / α) ≠ 0 := by rwa [mul_comm Q ω]
    field_simp [hα, hQ, hq2, hsqrt2_ne, hsqrt2_ne']
    rw [hε, hsq3]; norm_num
  refine ⟨hp, by simp [b₁], by simp [b₁], by simp [b₁], by simp [b₁], ?_, ?_, ?_⟩
  · simp only [b₁, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, sub_zero]
    rw [ha0_sq]; dsimp [p]
    field_simp [hα, hβ, hQ]; dsimp [Q]; ring
  · simp only [b₁, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
    rw [show 6 * β * p ^ 2 * r + 2 * α * a₀ * a₁ * p =
        2 * p * (3 * β * p * r + α * (a₀ * a₁)) by ring, ha01]
    dsimp [p]; field_simp [hα, hβ, hQ]; ring
  · simp only [b₁, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
    rw [ha1_sq]
    have hpc2 : p * c₂ = -r ^ 2 * (q + 4) / (q + 2) ^ 2 := by dsimp [c₂]; field_simp [hp, hq2]
    rw [show 6 * β * p ^ 3 * c₂ + α * p * (12 * ω * (q + 4) ^ 2 * r ^ 2 /
        ((q + 2) ^ 2 * α * Q)) =
        p * (6 * β * p * (p * c₂) +
          α * (12 * ω * (q + 4) ^ 2 * r ^ 2 / ((q + 2) ^ 2 * α * Q))) by ring, hpc2]
    dsimp [p]; field_simp [hα, hβ, hQ, hq2]; ring

/-- Weierstrass invariant `g₂` for Case (3). -/
theorem mkdvCase3_g₂_eq (β ω q : ℝ) :
    weierstrassG₂ (2 * ω * (q + 4) / ((q ^ 2 + 4 * q + 12) * β)) q =
      q ^ 2 * ω ^ 2 * (q + 4) ^ 2 / (3 * (q ^ 2 + 4 * q + 12) ^ 2 * β ^ 2) := by
  rw [weierstrassG₂_def]; simp only [mul_pow, div_eq_mul_inv, mul_inv, inv_pow]; ring

/-- Weierstrass invariant `g₃` for Case (3). -/
theorem mkdvCase3_g₃_eq (β ω q : ℝ) :
    weierstrassG₃ (2 * ω * (q + 4) / ((q ^ 2 + 4 * q + 12) * β)) q =
      q ^ 3 * ω ^ 3 * (q + 4) ^ 3 / (27 * (q ^ 2 + 4 * q + 12) ^ 3 * β ^ 3) := by
  rw [weierstrassG₃_def]; simp only [mul_pow, div_eq_mul_inv, mul_inv, inv_pow]; ring

/-! ### 2. Weierstrass Traveling-Wave Solution -/

/-- Weierstrass traveling-wave profile for Case (3). -/
noncomputable def mkdvCase3_weierstrassProfile (α β ω q ε : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -(Real.sqrt 3 * ω * ε *
      (6 * β * (q + 6) * (q ^ 2 + 4 * q + 12) * w ξ + ω * (q + 4) * (q ^ 2 - 6 * q - 24))) /
    (Real.sqrt (α * ω * (q ^ 2 + 4 * q + 12)) *
      (6 * (q ^ 2 + 4 * q + 12) * β * w ξ + ω * (q + 12) * (q + 4)))

@[simp]
lemma mkdvCase3_weierstrassProfile_apply (α β ω q ε : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    mkdvCase3_weierstrassProfile α β ω q ε w ξ =
      -(Real.sqrt 3 * ω * ε *
          (6 * β * (q + 6) * (q ^ 2 + 4 * q + 12) * w ξ +
            ω * (q + 4) * (q ^ 2 - 6 * q - 24))) /
        (Real.sqrt (α * ω * (q ^ 2 + 4 * q + 12)) *
          (6 * (q ^ 2 + 4 * q + 12) * β * w ξ + ω * (q + 12) * (q + 4))) := by
  unfold mkdvCase3_weierstrassProfile; rfl

/-- Weierstrass traveling-wave solution for Case (3). -/
noncomputable def mkdvCase3_weierstrass (α β ω q ε : ℝ) (w : ℝ → ℝ) (x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase3_weierstrassProfile α β ω q ε w) x t

@[simp]
lemma mkdvCase3_weierstrass_apply (α β ω q ε : ℝ) (w : ℝ → ℝ) (x t : ℝ) :
    mkdvCase3_weierstrass α β ω q ε w x t =
      mkdvCase3_weierstrassProfile α β ω q ε w (x - ω * t) := by
  simp [mkdvCase3_weierstrass]

/-- Agreement between `mkdvCase3_weierstrassProfile` and the projective Riccati
ansatz `mkdvAnsatz a₀ a₁ 0 (riccatiSol3_F p q r w) (riccatiSol3_G p q w)` under the parameter
branch when `α > 0`, `ω > 0`. -/
theorem mkdvCase3_weierstrassProfile_eq_ansatz {α β ω q r ε : ℝ}
    (hα : 0 < α) (hω : 0 < ω) (hβ : β ≠ 0) (hq2 : q + 2 ≠ 0) (hr : r ≠ 0)
    (w : ℝ → ℝ) {ξ : ℝ}
    (hden : 6 * (q ^ 2 + 4 * q + 12) * β * w ξ + ω * (q + 12) * (q + 4) ≠ 0) :
    let Q : ℝ := q ^ 2 + 4 * q + 12
    let a₀ : ℝ := ε * (q + 2) * Real.sqrt (3 * ω / (α * Q))
    let a₁ : ℝ :=
      -(2 * Real.sqrt 3 * ε * ω * (q + 4) * r) /
        ((q + 2) * α * Real.sqrt (ω * Q / α))
    let p : ℝ := 2 * ω * (q + 4) / (Q * β)
    mkdvCase3_weierstrassProfile α β ω q ε w ξ =
      mkdvAnsatz a₀ a₁ 0 (riccatiSol3_F p q r w) (riccatiSol3_G p q w) ξ := by
  intro Q a₀ a₁ p
  have hQ_pos : 0 < Q := q_quad_pos q
  have hQ : Q ≠ 0 := hQ_pos.ne'
  have hαωQ : 0 < α * ω * Q := mul_pos (mul_pos hα hω) hQ_pos
  have hsq_ne : Real.sqrt (α * ω * Q) ≠ 0 := (Real.sqrt_pos.mpr hαωQ).ne'
  have hsq1 : Real.sqrt (3 * ω / (α * Q)) = Real.sqrt 3 * ω / Real.sqrt (α * ω * Q) := by
    rw [show 3 * ω / (α * Q) = 3 * ω ^ 2 / (α * ω * Q) by field_simp [hα.ne', hω.ne', hQ],
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hω.le]
  have hsq2 : α * Real.sqrt (ω * Q / α) = Real.sqrt (α * ω * Q) := by
    calc α * Real.sqrt (ω * Q / α)
        = Real.sqrt (α ^ 2) * Real.sqrt (ω * Q / α) := by rw [Real.sqrt_sq hα.le]
      _ = Real.sqrt (α ^ 2 * (ω * Q / α)) := (Real.sqrt_mul (sq_nonneg α) _).symm
      _ = Real.sqrt (α * ω * Q) := by congr 1; field_simp [hα.ne']
  set Den : ℝ := 6 * Q * β * w ξ + ω * (q + 12) * (q + 4)
  have hdenQ : Den ≠ 0 := hden
  have hFden : 12 * p + p * q + 12 * w ξ = 2 * Den / (Q * β) := by
    dsimp [p, Den]; field_simp [hQ, hβ]; ring
  have hFnum : p * q + 12 * w ξ =
      2 * (6 * Q * β * w ξ + ω * q * (q + 4)) / (Q * β) := by
    dsimp [p]; field_simp [hQ, hβ]; ring
  simp only [mkdvCase3_weierstrassProfile_apply, mkdvAnsatz_apply, riccatiSol3_F_apply, zero_mul,
    add_zero]
  change -(Real.sqrt 3 * ω * ε *
      (6 * β * (q + 6) * Q * w ξ + ω * (q + 4) * (q ^ 2 - 6 * q - 24))) /
    (Real.sqrt (α * ω * Q) * Den) =
    a₀ + a₁ * ((2 + q) * (p * q + 12 * w ξ) / (r * (12 * p + p * q + 12 * w ξ)))
  dsimp only [a₀, a₁]
  rw [hsq1, show (q + 2) * α * Real.sqrt (ω * Q / α) = (q + 2) * (α * Real.sqrt (ω * Q / α)) by
      ring, hsq2, hFnum, hFden]
  field_simp [hQ, hβ, hq2, hr, hsq_ne, hdenQ]
  dsimp only [Den]; ring

private lemma mobius_weierstrass_isMKdVTravelingWaveODE {α β ω g₂ g₃ A B C D : ℝ}
    {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE g₂ g₃ w s)
    (hden : ∀ ξ ∈ s, C * w ξ + D ≠ 0)
    (hpoly : ∀ x : ℝ,
      -ω * (C * x + D) ^ 2 + α * (A * x + B) ^ 2 +
        β * ((12 * x * (C * x + D) - 6 * C * (6 * x ^ 2 - g₂ / 2)) * (C * x + D) +
          6 * C ^ 2 * (4 * x ^ 3 - g₂ * x - g₃)) = 0) :
    IsMKdVTravelingWaveODE α β ω (fun ξ ↦ (A * w ξ + B) / (C * w ξ + D)) s := by
  set φ : ℝ → ℝ := fun ξ ↦ (A * w ξ + B) / (C * w ξ + D)
  set Δ : ℝ := A * D - B * C
  set E : ℝ → ℝ := fun ξ ↦ C * w ξ + D
  have hE_ne : ∀ ξ ∈ s, E ξ ≠ 0 := hden
  have hw1 : ∀ ξ ∈ s, HasDerivAt w (deriv w ξ) ξ := fun ξ hξ ↦
    (hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
  have hw2 : ∀ ξ ∈ s, HasDerivAt (deriv w) (deriv (deriv w) ξ) ξ := fun ξ hξ ↦
    (hw.differentiableOn_deriv.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
  have hw3 : ∀ ξ ∈ s, HasDerivAt (deriv (deriv w)) (12 * w ξ * deriv w ξ) ξ := by
    intro ξ hξ
    have hev : deriv (deriv w) =ᶠ[nhds ξ] fun x ↦ 6 * w x ^ 2 - g₂ / 2 := by
      filter_upwards [hs.mem_nhds hξ] with x hx using hw.ode_second x hx
    have hsq : HasDerivAt (fun x ↦ w x ^ 2) (2 * w ξ * deriv w ξ) ξ := by
      convert (hw1 ξ hξ).mul (hw1 ξ hξ) using 1
      · ext x; simp only [Pi.mul_apply]; ring
      · ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert (hsq.const_mul 6).sub_const (g₂ / 2) using 1; ring
  have hE1 : ∀ ξ ∈ s, HasDerivAt E (C * deriv w ξ) ξ := fun ξ hξ ↦
    ((hw1 ξ hξ).const_mul C).add_const D
  have hE2 : ∀ ξ ∈ s, HasDerivAt (fun x ↦ E x ^ 2) (2 * E ξ * (C * deriv w ξ)) ξ := by
    intro ξ hξ
    convert (hE1 ξ hξ).mul (hE1 ξ hξ) using 1
    · ext x; simp only [Pi.mul_apply]; ring
    · ring
  have hE3 : ∀ ξ ∈ s, HasDerivAt (fun x ↦ E x ^ 3) (3 * E ξ ^ 2 * (C * deriv w ξ)) ξ := by
    intro ξ hξ
    convert ((hE1 ξ hξ).mul (hE1 ξ hξ)).mul (hE1 ξ hξ) using 1
    · ext x; simp only [Pi.mul_apply]; ring
    · simp only [Pi.mul_apply]; ring
  have hφ1 : ∀ ξ ∈ s, HasDerivAt φ (Δ * deriv w ξ / E ξ ^ 2) ξ := by
    intro ξ hξ
    convert (((hw1 ξ hξ).const_mul A).add_const B).div (hE1 ξ hξ) (hE_ne ξ hξ) using 1
    dsimp [Δ, E]; ring
  have hφ1_ev : ∀ ξ ∈ s, deriv φ =ᶠ[nhds ξ] fun x ↦ Δ * deriv w x / E x ^ 2 := fun ξ hξ ↦ by
    filter_upwards [hs.mem_nhds hξ] with x hx using (hφ1 x hx).deriv
  have hφ2 : ∀ ξ ∈ s, HasDerivAt (deriv φ)
      (Δ * (deriv (deriv w) ξ * E ξ - 2 * C * deriv w ξ ^ 2) / E ξ ^ 3) ξ := by
    intro ξ hξ
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hφ1_ev ξ hξ)
    convert ((hw2 ξ hξ).const_mul Δ).div (hE2 ξ hξ) (pow_ne_zero 2 (hE_ne ξ hξ)) using 1
    have hE0 := hE_ne ξ hξ
    rw [show (E ξ ^ 2) ^ 2 = E ξ ^ 4 by ring]; field_simp [hE0]
  have hφ2_ev : ∀ ξ ∈ s, deriv (deriv φ) =ᶠ[nhds ξ]
      fun x ↦ Δ * (deriv (deriv w) x * E x - 2 * C * deriv w x ^ 2) / E x ^ 3 := fun ξ hξ ↦ by
    filter_upwards [hs.mem_nhds hξ] with x hx using (hφ2 x hx).deriv
  have hφ3 : ∀ ξ ∈ s, HasDerivAt (deriv (deriv φ))
      (Δ * deriv w ξ *
        ((12 * w ξ * E ξ - 6 * C * deriv (deriv w) ξ) * E ξ + 6 * C ^ 2 * deriv w ξ ^ 2) /
        E ξ ^ 4) ξ := by
    intro ξ hξ
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hφ2_ev ξ hξ)
    have hwp_sq : HasDerivAt (fun x ↦ deriv w x ^ 2) (2 * deriv w ξ * deriv (deriv w) ξ) ξ := by
      convert (hw2 ξ hξ).mul (hw2 ξ hξ) using 1
      · ext x; simp only [Pi.mul_apply]; ring
      · ring
    have hnum := (((hw3 ξ hξ).mul (hE1 ξ hξ)).sub (hwp_sq.const_mul (2 * C))).const_mul Δ
    convert hnum.div (hE3 ξ hξ) (pow_ne_zero 3 (hE_ne ξ hξ)) using 1
    have hE0 := hE_ne ξ hξ
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [show (E ξ ^ 3) ^ 2 = E ξ ^ 6 by ring]; field_simp [hE0]; ring
  refine
    { differentiableOn := fun ξ hξ ↦ (hφ1 ξ hξ).differentiableAt.differentiableWithinAt
      differentiableOn_deriv := fun ξ hξ ↦ (hφ2 ξ hξ).differentiableAt.differentiableWithinAt
      differentiableOn_deriv2 := fun ξ hξ ↦ (hφ3 ξ hξ).differentiableAt.differentiableWithinAt
      ode := ?_ }
  intro ξ hξ
  rw [deriv3_def, (hφ1 ξ hξ).deriv, (hφ3 ξ hξ).deriv, hw.ode_second ξ hξ, hw.ode_sq ξ hξ]
  have hE0 := hE_ne ξ hξ
  have hφξ : φ ξ = (A * w ξ + B) / E ξ := rfl
  have hcomb :
      -ω * (Δ * deriv w ξ / E ξ ^ 2) + α * φ ξ ^ 2 * (Δ * deriv w ξ / E ξ ^ 2) +
        β * (Δ * deriv w ξ * ((12 * w ξ * E ξ - 6 * C * (6 * w ξ ^ 2 - g₂ / 2)) * E ξ +
          6 * C ^ 2 * (4 * w ξ ^ 3 - g₂ * w ξ - g₃)) / E ξ ^ 4) =
      (Δ * deriv w ξ / E ξ ^ 4) * (-ω * E ξ ^ 2 + α * (A * w ξ + B) ^ 2 +
        β * ((12 * w ξ * E ξ - 6 * C * (6 * w ξ ^ 2 - g₂ / 2)) * E ξ +
          6 * C ^ 2 * (4 * w ξ ^ 3 - g₂ * w ξ - g₃))) := by
    rw [hφξ]; field_simp [hE0]
  rw [hcomb, hpoly (w ξ), mul_zero]

/-- Case (3) Weierstrass traveling-wave profile solves the reduced mKdV ODE for every real `q`
(including `q = -2`) whenever `α ω > 0`, `β ≠ 0`, `ε² = 1`,
and `w` solves `IsWeierstrassODE` with invariants. -/
theorem mkdvCase3_weierstrass_isMKdVTravelingWaveODE {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hβ : β ≠ 0) (hε : ε ^ 2 = 1)
    {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE
      (q ^ 2 * ω ^ 2 * (q + 4) ^ 2 / (3 * (q ^ 2 + 4 * q + 12) ^ 2 * β ^ 2))
      (q ^ 3 * ω ^ 3 * (q + 4) ^ 3 / (27 * (q ^ 2 + 4 * q + 12) ^ 3 * β ^ 3)) w s)
    (hden : ∀ ξ ∈ s,
      6 * (q ^ 2 + 4 * q + 12) * β * w ξ + ω * (q + 12) * (q + 4) ≠ 0) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase3_weierstrassProfile α β ω q ε w) s := by
  set Q : ℝ := q ^ 2 + 4 * q + 12
  have hQ_pos : 0 < Q := q_quad_pos q
  have hQ : Q ≠ 0 := hQ_pos.ne'
  obtain ⟨hα, hω⟩ := mul_ne_zero_of_mul_pos hαω
  have hαωQ_pos : 0 < α * ω * Q := mul_pos hαω hQ_pos
  set sf : ℝ := -(Real.sqrt 3 * ω * ε) / Real.sqrt (α * ω * Q)
  have hsf_sq : sf ^ 2 = 3 * ω / (α * Q) := by
    dsimp [sf]
    rw [div_pow, neg_sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hε,
      Real.sq_sqrt hαωQ_pos.le]
    field_simp [hα, hω, hQ]
  set A : ℝ := sf * (6 * β * (q + 6) * Q)
  set B : ℝ := sf * (ω * (q + 4) * (q ^ 2 - 6 * q - 24))
  set C : ℝ := 6 * Q * β
  set D : ℝ := ω * (q + 12) * (q + 4)
  have hfun : mkdvCase3_weierstrassProfile α β ω q ε w =
      fun ξ ↦ (A * w ξ + B) / (C * w ξ + D) := by
    ext ξ
    simp only [mkdvCase3_weierstrassProfile_apply]
    change -(Real.sqrt 3 * ω * ε *
        (6 * β * (q + 6) * Q * w ξ + ω * (q + 4) * (q ^ 2 - 6 * q - 24))) /
      (Real.sqrt (α * ω * Q) * (C * w ξ + D)) = (A * w ξ + B) / (C * w ξ + D)
    have hnum : A * w ξ + B =
        -(Real.sqrt 3 * ω * ε *
          (6 * β * (q + 6) * Q * w ξ + ω * (q + 4) * (q ^ 2 - 6 * q - 24))) /
          Real.sqrt (α * ω * Q) := by
      dsimp only [A, B, sf]; ring
    rw [hnum, div_div]
  rw [hfun]
  refine mobius_weierstrass_isMKdVTravelingWaveODE hs hw hden ?_
  intro x
  rw [show α * (A * x + B) ^ 2 =
      α * sf ^ 2 * (6 * β * (q + 6) * Q * x + ω * (q + 4) * (q ^ 2 - 6 * q - 24)) ^ 2 by
      dsimp [A, B]; ring, hsf_sq]
  dsimp only [C, D]
  field_simp [hα, hβ, hQ]
  dsimp only [Q]
  ring

/-- Case (3) Weierstrass traveling-wave solution solves the mKdV PDE for every real `q`. -/
theorem mkdvCase3_weierstrass_isMKdVPDE {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hβ : β ≠ 0) (hε : ε ^ 2 = 1)
    {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE
      (q ^ 2 * ω ^ 2 * (q + 4) ^ 2 / (3 * (q ^ 2 + 4 * q + 12) ^ 2 * β ^ 2))
      (q ^ 3 * ω ^ 3 * (q + 4) ^ 3 / (27 * (q ^ 2 + 4 * q + 12) ^ 3 * β ^ 3)) w s)
    (hden : ∀ ξ ∈ s,
      6 * (q ^ 2 + 4 * q + 12) * β * w ξ + ω * (q + 12) * (q + 4) ≠ 0) :
    IsMKdVPDE α β (mkdvCase3_weierstrass α β ω q ε w) {p : ℝ × ℝ | p.1 - ω * p.2 ∈ s} :=
  isMKdVPDE_of_travelingWaveODE hs
    (mkdvCase3_weierstrass_isMKdVTravelingWaveODE hαω hβ hε hs hw hden)

/-! ### 3. Shared Helpers for Degenerate Solutions -/

private lemma isMKdVTravelingWaveODE_congr_open {α β ω : ℝ} {φ ψ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (heq : Set.EqOn φ ψ s) (hψ : IsMKdVTravelingWaveODE α β ω ψ s) :
    IsMKdVTravelingWaveODE α β ω φ s := by
  have hev : ∀ ξ ∈ s, φ =ᶠ[nhds ξ] ψ := fun ξ hξ ↦
    Filter.eventuallyEq_of_mem (hs.mem_nhds hξ) heq
  have hd1 : ∀ ξ ∈ s, deriv φ =ᶠ[nhds ξ] deriv ψ := fun ξ hξ ↦ by
    filter_upwards [hs.mem_nhds hξ] with x hx using (hev x hx).deriv_eq
  have hd2 : ∀ ξ ∈ s, deriv (deriv φ) =ᶠ[nhds ξ] deriv (deriv ψ) := fun ξ hξ ↦ by
    filter_upwards [hs.mem_nhds hξ] with x hx using (hd1 x hx).deriv_eq
  refine
    { differentiableOn := hψ.differentiableOn.congr heq
      differentiableOn_deriv := fun ξ hξ ↦
        ((hψ.differentiableOn_deriv.differentiableAt (hs.mem_nhds hξ)).congr_of_eventuallyEq
          (hd1 ξ hξ)).differentiableWithinAt
      differentiableOn_deriv2 := fun ξ hξ ↦
        ((hψ.differentiableOn_deriv2.differentiableAt (hs.mem_nhds hξ)).congr_of_eventuallyEq
          (hd2 ξ hξ)).differentiableWithinAt
      ode := fun ξ hξ ↦ by
        rw [heq hξ, (hev ξ hξ).deriv_eq, deriv3_def, (hd2 ξ hξ).deriv_eq, ← deriv3_def]
        exact hψ.ode ξ hξ }

private lemma isMKdVTravelingWaveODE_of_dense_subset {α β ω : ℝ} {φ : ℝ → ℝ} {s t : Set ℝ}
    (hs : IsOpen s) (hφ : ContDiffOn ℝ 3 φ s)
    (ht_dense : ∀ ξ ∈ s, ξ ∈ closure t)
    (hode_t : IsMKdVTravelingWaveODE α β ω φ t) :
    IsMKdVTravelingWaveODE α β ω φ s := by
  have hd0 : DifferentiableOn ℝ φ s := hφ.differentiableOn (by norm_num)
  have hφ1 : ContDiffOn ℝ 2 (deriv φ) s :=
    hφ.deriv_of_isOpen hs (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hd1 : DifferentiableOn ℝ (deriv φ) s := hφ1.differentiableOn (by norm_num)
  have hφ2 : ContDiffOn ℝ 1 (deriv (deriv φ)) s :=
    hφ1.deriv_of_isOpen hs (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd2 : DifferentiableOn ℝ (deriv (deriv φ)) s := hφ2.differentiableOn (by norm_num)
  have hφ3 : ContDiffOn ℝ 0 (deriv (deriv (deriv φ))) s :=
    hφ2.deriv_of_isOpen hs (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
  have hc3 : ContinuousOn (deriv3 φ) s := by
    rw [show deriv3 φ = deriv (deriv (deriv φ)) from funext (deriv3_def φ)]
    exact hφ3.continuousOn
  have hR_cont : ContinuousOn
      (fun ξ ↦ -ω * deriv φ ξ + α * φ ξ ^ 2 * deriv φ ξ + β * deriv3 φ ξ) s :=
    ((continuousOn_const.mul hd1.continuousOn).add
      ((continuousOn_const.mul (hd0.continuousOn.pow 2)).mul hd1.continuousOn)).add
      (continuousOn_const.mul hc3)
  refine ⟨hd0, hd1, hd2, fun ξ hξ ↦ ?_⟩
  have hnebot : Filter.NeBot (nhdsWithin ξ t) :=
    mem_closure_iff_nhdsWithin_neBot.mp (ht_dense ξ hξ)
  have hlim1 := (hR_cont.continuousAt (hs.mem_nhds hξ)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := t))
  have hlim0 : Filter.Tendsto
      (fun x ↦ -ω * deriv φ x + α * φ x ^ 2 * deriv φ x + β * deriv3 φ x)
      (nhdsWithin ξ t) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (hode_t.ode x hx).symm
  exact tendsto_nhds_unique hlim1 hlim0

private lemma sin_mul_small_ne_zero {k ε : ℝ} (hk : k ≠ 0) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ Real.sin (k * δ) ≠ 0 := by
  set δ : ℝ := min (ε / 2) (Real.pi / (4 * |k|))
  have hδ_pos : 0 < δ := lt_min (half_pos hε)
    (div_pos Real.pi_pos (mul_pos (by norm_num) (abs_pos.mpr hk)))
  have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hkδ_lt : |k * δ| < Real.pi := by
    rw [abs_mul, abs_of_pos hδ_pos]
    have hka : 0 < |k| := abs_pos.mpr hk
    have h1 : |k| * δ ≤ Real.pi / 4 := by
      calc |k| * δ ≤ |k| * (Real.pi / (4 * |k|)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hka.le
        _ = Real.pi / 4 := by field_simp [hka.ne']
    linarith [Real.pi_pos]
  refine ⟨δ, hδ_pos, hδ_lt, ?_⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hk hδ_pos.ne') with hneg | hpos
  · have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(k * δ))
      (by linarith [(abs_lt.mp hkδ_lt).1] : -(k * δ) < Real.pi)
    rw [Real.sin_neg] at this; linarith
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp hkδ_lt).2).ne'

private lemma dense_cos_mul_ne_zero {k : ℝ} (hk : k ≠ 0) :
    Dense {ξ : ℝ | Real.cos (k * ξ) ≠ 0} := by
  rw [Metric.dense_iff]
  intro x ε hε
  by_cases hx : Real.cos (k * x) ≠ 0
  · exact ⟨x, Metric.mem_ball_self hε, hx⟩
  · push Not at hx
    obtain ⟨δ, hδ_pos, hδ_lt, hsin_kδ⟩ := sin_mul_small_ne_zero hk hε
    have hsin_kx : Real.sin (k * x) ≠ 0 := by
      intro h0; have h1 := Real.sin_sq_add_cos_sq (k * x); rw [h0, hx] at h1; norm_num at h1
    refine ⟨x + δ, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]; exact hδ_lt
    · change Real.cos (k * (x + δ)) ≠ 0
      rw [mul_add, Real.cos_add, hx, zero_mul, zero_sub, neg_ne_zero]
      exact mul_ne_zero hsin_kx hsin_kδ

private lemma dense_sin_mul_ne_zero {k : ℝ} (hk : k ≠ 0) :
    Dense {ξ : ℝ | Real.sin (k * ξ) ≠ 0} := by
  rw [Metric.dense_iff]
  intro x ε hε
  by_cases hx : Real.sin (k * x) ≠ 0
  · exact ⟨x, Metric.mem_ball_self hε, hx⟩
  · push Not at hx
    obtain ⟨δ, hδ_pos, hδ_lt, hsin_kδ⟩ := sin_mul_small_ne_zero hk hε
    have hcos_kx : Real.cos (k * x) ≠ 0 := by
      intro h0; have h1 := Real.sin_sq_add_cos_sq (k * x); rw [h0, hx] at h1; norm_num at h1
    refine ⟨x + δ, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]; exact hδ_lt
    · change Real.sin (k * (x + δ)) ≠ 0
      rw [mul_add, Real.sin_add, hx, zero_mul, zero_add]
      exact mul_ne_zero hcos_kx hsin_kδ

private lemma closure_inter_open_of_dense {s u : Set ℝ} (hs : IsOpen s) (hu : Dense u) :
    ∀ ξ ∈ s, ξ ∈ closure (u ∩ s) := by
  intro ξ hξ
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hs ξ hξ
  obtain ⟨y, hy_ball, hy_u⟩ := Metric.dense_iff.mp hu ξ (min ε δ) (lt_min hε hδ_pos)
  exact ⟨y, ⟨hy_u, hball (Metric.ball_subset_ball (min_le_right _ _) hy_ball)⟩, by
    rw [dist_comm]; exact lt_of_lt_of_le (Metric.mem_ball.mp hy_ball) (min_le_left _ _)⟩

private lemma sqrt_prefactor_eq {α ω Q : ℝ} (hαω : 0 < α * ω) (hQ : 0 < Q) :
    Real.sqrt 3 * ω / Real.sqrt (α * ω * Q) =
      (if 0 < ω then (1 : ℝ) else -1) * Real.sqrt (3 * ω / (α * Q)) := by
  obtain ⟨hα, hω⟩ := mul_ne_zero_of_mul_pos hαω
  split_ifs with hω_pos
  · have h1 : 3 * ω / (α * Q) = 3 * ω ^ 2 / (α * ω * Q) := by field_simp [hα, hω, hQ.ne']
    have hnum : Real.sqrt (3 * ω ^ 2) = Real.sqrt 3 * ω := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hω_pos.le]
    rw [one_mul, h1, Real.sqrt_div (by positivity), hnum]
  · have hω_neg : ω < 0 := lt_of_le_of_ne (not_lt.mp hω_pos) hω
    have h1 : 3 * ω / (α * Q) = 3 * (-ω) ^ 2 / (α * ω * Q) := by
      field_simp [hα, hω, hQ.ne']
    have hnum : Real.sqrt (3 * (-ω) ^ 2) = Real.sqrt 3 * (-ω) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (neg_pos.mpr hω_neg).le]
    rw [h1, Real.sqrt_div (by positivity), hnum]; ring

private lemma deg_theta_g2_g3 (β ω q : ℝ) :
    let Q : ℝ := q ^ 2 + 4 * q + 12
    let θ : ℝ := -2 * ω * (q + 4) * q / (Q * β)
    θ ^ 2 / 12 = q ^ 2 * ω ^ 2 * (q + 4) ^ 2 / (3 * Q ^ 2 * β ^ 2) ∧
      -θ ^ 3 / 216 = q ^ 3 * ω ^ 3 * (q + 4) ^ 3 / (27 * Q ^ 3 * β ^ 3) := by
  constructor <;> · simp only [mul_pow, div_eq_mul_inv, mul_inv, inv_pow]; ring

private lemma deg_rat_sub_eq {β ω q Q u : ℝ} (hQ : Q ≠ 0) (hβ : β ≠ 0) (hu : u ≠ 0) :
    let θ : ℝ := -2 * ω * (q + 4) * q / (Q * β)
    let w : ℝ := θ / 12 - θ / 4 / u
    6 * Q * β * w + ω * (q + 12) * (q + 4) = 3 * ω * (q + 4) * (4 * u + q) / u ∧
      6 * β * (q + 6) * Q * w + ω * (q + 4) * (q ^ 2 - 6 * q - 24) =
        -3 * ω * (q + 4) * (4 * (q + 2) * u - q * (q + 6)) / u := by
  constructor <;> · field_simp [hQ, hβ, hu]; ring

private lemma deg_rat_add_eq {β ω q Q u : ℝ} (hQ : Q ≠ 0) (hβ : β ≠ 0) (hu : u ≠ 0) :
    let θ : ℝ := -2 * ω * (q + 4) * q / (Q * β)
    let w : ℝ := θ / 12 + θ / 4 / u
    6 * Q * β * w + ω * (q + 12) * (q + 4) = 3 * ω * (q + 4) * (4 * u - q) / u ∧
      6 * β * (q + 6) * Q * w + ω * (q + 4) * (q ^ 2 - 6 * q - 24) =
        -3 * ω * (q + 4) * (4 * (q + 2) * u + q * (q + 6)) / u := by
  constructor <;> · field_simp [hQ, hβ, hu]; ring

private lemma theta_pos_of_neg {β ω q : ℝ} (hsign : β * ω * (q + 4) * q < 0) :
    0 < -2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β) := by
  have hβ : β ≠ 0 := fun h ↦ by simp [h] at hsign
  have hQ : 0 < q ^ 2 + 4 * q + 12 := q_quad_pos q
  rw [show -2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β) =
      (-2 * (β * ω * (q + 4) * q)) / ((q ^ 2 + 4 * q + 12) * β ^ 2) by field_simp [hβ, hQ.ne']]
  exact div_pos (by linarith) (mul_pos hQ (sq_pos_of_ne_zero hβ))

private lemma theta_neg_of_pos {β ω q : ℝ} (hsign : 0 < β * ω * (q + 4) * q) :
    -2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β) < 0 := by
  have hβ : β ≠ 0 := fun h ↦ by simp [h] at hsign
  have hQ : 0 < q ^ 2 + 4 * q + 12 := q_quad_pos q
  rw [show -2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β) =
      -(2 * (β * ω * (q + 4) * q) / ((q ^ 2 + 4 * q + 12) * β ^ 2)) by field_simp [hβ, hQ.ne']]
  exact neg_neg_of_pos (div_pos (by linarith) (mul_pos hQ (sq_pos_of_ne_zero hβ)))

private lemma factors_ne_zero_of_sign {β ω q : ℝ} (hsign : β * ω * (q + 4) * q ≠ 0) :
    β ≠ 0 ∧ ω ≠ 0 ∧ q + 4 ≠ 0 ∧ q ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [h] at hsign

private lemma deg_weierstrass_eq_sub {α β ω q ε u : ℝ} {w : ℝ → ℝ} {ξ : ℝ}
    (hαω : 0 < α * ω) (hsign : β * ω * (q + 4) * q ≠ 0) (hu : u ≠ 0) (hden : 4 * u + q ≠ 0)
    (hw : w ξ = (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) / 12 -
      (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) / 4 / u) :
    ε * Real.sqrt (3 * ω / (α * (q ^ 2 + 4 * q + 12))) *
        ((4 * (q + 2) * u - q * (q + 6)) / (4 * u + q)) =
      mkdvCase3_weierstrassProfile α β ω q (if 0 < ω then ε else -ε) w ξ := by
  obtain ⟨hβ, hω, hq4, _⟩ := factors_ne_zero_of_sign hsign
  set Q : ℝ := q ^ 2 + 4 * q + 12
  have hQ_pos : 0 < Q := q_quad_pos q
  obtain ⟨hD, hN⟩ := deg_rat_sub_eq (β := β) (ω := ω) (q := q) hQ_pos.ne' hβ hu
  simp only [mkdvCase3_weierstrassProfile_apply, hw]
  change ε * Real.sqrt (3 * ω / (α * Q)) * ((4 * (q + 2) * u - q * (q + 6)) / (4 * u + q)) = _
  rw [hN, hD]
  have hsq_ne : Real.sqrt (α * ω * Q) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hαω hQ_pos)).ne'
  have hdiv :
      -(Real.sqrt 3 * ω * (if 0 < ω then ε else -ε) *
          (-3 * ω * (q + 4) * (4 * (q + 2) * u - q * (q + 6)) / u)) /
        (Real.sqrt (α * ω * Q) * (3 * ω * (q + 4) * (4 * u + q) / u)) =
      (Real.sqrt 3 * ω / Real.sqrt (α * ω * Q)) * (if 0 < ω then ε else -ε) *
        ((4 * (q + 2) * u - q * (q + 6)) / (4 * u + q)) := by
    field_simp [hω, hq4, hu, hden, hsq_ne]
  rw [hdiv, sqrt_prefactor_eq hαω hQ_pos]
  split_ifs <;> ring

private lemma deg_weierstrass_eq_add {α β ω q ε u : ℝ} {w : ℝ → ℝ} {ξ : ℝ}
    (hαω : 0 < α * ω) (hsign : β * ω * (q + 4) * q ≠ 0) (hu : u ≠ 0) (hden : 4 * u - q ≠ 0)
    (hw : w ξ = (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) / 12 +
      (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) / 4 / u) :
    -ε * Real.sqrt (3 * ω / (α * (q ^ 2 + 4 * q + 12))) *
        ((4 * (q + 2) * u + q * (q + 6)) / (4 * u - q)) =
      mkdvCase3_weierstrassProfile α β ω q (if 0 < ω then -ε else ε) w ξ := by
  obtain ⟨hβ, hω, hq4, _⟩ := factors_ne_zero_of_sign hsign
  set Q : ℝ := q ^ 2 + 4 * q + 12
  have hQ_pos : 0 < Q := q_quad_pos q
  obtain ⟨hD, hN⟩ := deg_rat_add_eq (β := β) (ω := ω) (q := q) hQ_pos.ne' hβ hu
  simp only [mkdvCase3_weierstrassProfile_apply, hw]
  change -ε * Real.sqrt (3 * ω / (α * Q)) * ((4 * (q + 2) * u + q * (q + 6)) / (4 * u - q)) = _
  rw [hN, hD]
  have hsq_ne : Real.sqrt (α * ω * Q) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hαω hQ_pos)).ne'
  have hdiv :
      -(Real.sqrt 3 * ω * (if 0 < ω then -ε else ε) *
          (-3 * ω * (q + 4) * (4 * (q + 2) * u + q * (q + 6)) / u)) /
        (Real.sqrt (α * ω * Q) * (3 * ω * (q + 4) * (4 * u - q) / u)) =
      (Real.sqrt 3 * ω / Real.sqrt (α * ω * Q)) * (if 0 < ω then -ε else ε) *
        ((4 * (q + 2) * u + q * (q + 6)) / (4 * u - q)) := by
    field_simp [hω, hq4, hu, hden, hsq_ne]
  rw [hdiv, sqrt_prefactor_eq hαω hQ_pos]
  split_ifs <;> ring

/-! ### 4. First Degenerate Solution `u₁⁽³⁾` (`cosh²` solitary wave) -/

/-- Traveling-wave profile of the first Case (3) degenerate solution `u₁⁽³⁾`. -/
noncomputable def mkdvCase3_u1_profile (α β ω q ε ξ : ℝ) : ℝ :=
  ε * Real.sqrt (3 * ω / (α * (q ^ 2 + 4 * q + 12))) *
    ((4 * (q + 2) *
        Real.cosh (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 -
        q * (q + 6)) /
      (4 *
        Real.cosh (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 +
        q))

@[simp]
lemma mkdvCase3_u1_profile_apply (α β ω q ε ξ : ℝ) :
    mkdvCase3_u1_profile α β ω q ε ξ =
      ε * Real.sqrt (3 * ω / (α * (q ^ 2 + 4 * q + 12))) *
        ((4 * (q + 2) *
            Real.cosh
              (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 -
            q * (q + 6)) /
          (4 *
            Real.cosh
              (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 +
            q)) := by
  unfold mkdvCase3_u1_profile; rfl

/-- First Case (3) degenerate solitary-wave solution `u₁⁽³⁾(x, t)`. -/
noncomputable def mkdvCase3_u1 (α β ω q ε x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase3_u1_profile α β ω q ε) x t

@[simp]
lemma mkdvCase3_u1_apply (α β ω q ε x t : ℝ) :
    mkdvCase3_u1 α β ω q ε x t = mkdvCase3_u1_profile α β ω q ε (x - ω * t) := by
  simp [mkdvCase3_u1]

/-- Degeneration identity for `u₁⁽³⁾` via `degWeierstrassSech`. -/
theorem mkdvCase3_u1_eq_weierstrass {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : β * ω * (q + 4) * q < 0) {ξ : ℝ}
    (hden : 4 * Real.cosh
        (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 + q ≠ 0) :
    mkdvCase3_u1_profile α β ω q ε ξ =
      mkdvCase3_weierstrassProfile α β ω q (if 0 < ω then ε else -ε)
        (degWeierstrassSech (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β))) ξ := by
  refine deg_weierstrass_eq_sub hαω hsign.ne (pow_ne_zero 2 (Real.cosh_pos _).ne') hden ?_
  simp only [degWeierstrassSech_apply]
  rw [show Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) / 2 * ξ =
      1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ by ring]

/-- `mkdvCase3_u1_profile` solves the mKdV traveling-wave ODE on its natural open domain. -/
theorem mkdvCase3_u1_isMKdVTravelingWaveODE {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : β * ω * (q + 4) * q < 0) (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase3_u1_profile α β ω q ε)
      {ξ : ℝ | 4 * Real.cosh
        (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 +
        q ≠ 0} := by
  obtain ⟨hβ, hω, hq4, _⟩ := factors_ne_zero_of_sign hsign.ne
  set Q : ℝ := q ^ 2 + 4 * q + 12
  set θ : ℝ := -2 * ω * (q + 4) * q / (Q * β)
  set s : Set ℝ := {ξ : ℝ | 4 * Real.cosh (1 / 2 * Real.sqrt θ * ξ) ^ 2 + q ≠ 0}
  have hs : IsOpen s := isOpen_ne.preimage
    ((continuous_const.mul ((Real.continuous_cosh.comp
      (continuous_const.mul continuous_id)).pow 2)).add continuous_const)
  have hw : IsWeierstrassODE
      (q ^ 2 * ω ^ 2 * (q + 4) ^ 2 / (3 * Q ^ 2 * β ^ 2))
      (q ^ 3 * ω ^ 3 * (q + 4) ^ 3 / (27 * Q ^ 3 * β ^ 3)) (degWeierstrassSech θ) s := by
    have h0 := degWeierstrassSech_isWeierstrassODE (theta_pos_of_neg hsign)
    obtain ⟨hg2, hg3⟩ := deg_theta_g2_g3 β ω q
    rw [hg2, hg3] at h0
    exact ⟨h0.differentiableOn.mono (Set.subset_univ _),
      h0.differentiableOn_deriv.mono (Set.subset_univ _),
      fun ξ _ ↦ h0.ode_sq ξ trivial, fun ξ _ ↦ h0.ode_second ξ trivial⟩
  have hden_w : ∀ ξ ∈ s, 6 * Q * β * degWeierstrassSech θ ξ + ω * (q + 12) * (q + 4) ≠ 0 := by
    intro ξ hξ
    have hu : Real.cosh (1 / 2 * Real.sqrt θ * ξ) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
    have hw_eq : degWeierstrassSech θ ξ =
        θ / 12 - θ / 4 / Real.cosh (1 / 2 * Real.sqrt θ * ξ) ^ 2 := by
      simp only [degWeierstrassSech_apply, show Real.sqrt θ / 2 * ξ =
        1 / 2 * Real.sqrt θ * ξ by ring]
    rw [hw_eq, (deg_rat_sub_eq (β := β) (ω := ω) (q := q) (q_quad_pos q).ne' hβ hu).1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hω) hq4) hξ) hu
  have hε' : (if 0 < ω then ε else -ε) ^ 2 = 1 := by split_ifs <;> simp [hε]
  exact isMKdVTravelingWaveODE_congr_open hs (fun _ hξ ↦ mkdvCase3_u1_eq_weierstrass hαω hsign hξ)
    (mkdvCase3_weierstrass_isMKdVTravelingWaveODE hαω hβ hε' hs hw hden_w)

/-- `mkdvCase3_u1` solves the mKdV PDE on its natural open space-time domain. -/
theorem mkdvCase3_u1_isMKdVPDE {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : β * ω * (q + 4) * q < 0) (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase3_u1 α β ω q ε)
      {p : ℝ × ℝ | 4 * Real.cosh
        (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) *
          (p.1 - ω * p.2)) ^ 2 + q ≠ 0} :=
  isMKdVPDE_of_travelingWaveODE
    (isOpen_ne.preimage ((continuous_const.mul ((Real.continuous_cosh.comp
      (continuous_const.mul continuous_id)).pow 2)).add continuous_const))
    (mkdvCase3_u1_isMKdVTravelingWaveODE hαω hsign hε)

/-- When `-4 < q`, `mkdvCase3_u1` is a globally smooth solution of the mKdV PDE on `Set.univ`. -/
theorem mkdvCase3_u1_isMKdVPDE_univ {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : β * ω * (q + 4) * q < 0) (hε : ε ^ 2 = 1) (hq : -4 < q) :
    IsMKdVPDE α β (mkdvCase3_u1 α β ω q ε) Set.univ := by
  have hdom : {p : ℝ × ℝ | 4 * Real.cosh
      (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) *
        (p.1 - ω * p.2)) ^ 2 + q ≠ 0} = Set.univ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    nlinarith [Real.one_le_cosh
      (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * (p.1 - ω * p.2))]
  rw [← hdom]
  exact mkdvCase3_u1_isMKdVPDE hαω hsign hε

/-! ### 5. Second Degenerate Solution `u₂⁽³⁾` (`sinh²` solitary wave) -/

/-- Traveling-wave profile of the second Case (3) degenerate solution `u₂⁽³⁾`. -/
noncomputable def mkdvCase3_u2_profile (α β ω q ε ξ : ℝ) : ℝ :=
  -ε * Real.sqrt (3 * ω / (α * (q ^ 2 + 4 * q + 12))) *
    ((4 * (q + 2) *
        Real.sinh (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 +
        q * (q + 6)) /
      (4 *
        Real.sinh (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 -
        q))

@[simp]
lemma mkdvCase3_u2_profile_apply (α β ω q ε ξ : ℝ) :
    mkdvCase3_u2_profile α β ω q ε ξ =
      -ε * Real.sqrt (3 * ω / (α * (q ^ 2 + 4 * q + 12))) *
        ((4 * (q + 2) *
            Real.sinh
              (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 +
            q * (q + 6)) /
          (4 *
            Real.sinh
              (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 -
            q)) := by
  unfold mkdvCase3_u2_profile; rfl

/-- Second Case (3) degenerate solitary-wave solution `u₂⁽³⁾(x, t)`. -/
noncomputable def mkdvCase3_u2 (α β ω q ε x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase3_u2_profile α β ω q ε) x t

@[simp]
lemma mkdvCase3_u2_apply (α β ω q ε x t : ℝ) :
    mkdvCase3_u2 α β ω q ε x t = mkdvCase3_u2_profile α β ω q ε (x - ω * t) := by
  simp [mkdvCase3_u2]

/-- Degeneration identity for `u₂⁽³⁾` away from `ξ = 0` via `degWeierstrassCsch`. -/
theorem mkdvCase3_u2_eq_weierstrass {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : β * ω * (q + 4) * q < 0) {ξ : ℝ} (hξ : ξ ≠ 0)
    (hden : 4 * Real.sinh
        (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 - q ≠ 0) :
    mkdvCase3_u2_profile α β ω q ε ξ =
      mkdvCase3_weierstrassProfile α β ω q (if 0 < ω then -ε else ε)
        (degWeierstrassCsch (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β))) ξ := by
  have hk : 0 < 1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (theta_pos_of_neg hsign))
  have hu : Real.sinh
      (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 fun h ↦ (mul_ne_zero hk.ne' hξ) (Real.sinh_eq_zero.mp h)
  refine deg_weierstrass_eq_add hαω hsign.ne hu hden ?_
  simp only [degWeierstrassCsch_apply]
  rw [show Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) / 2 * ξ =
      1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ by ring]

/-- `mkdvCase3_u2_profile` solves the mKdV traveling-wave ODE on its full natural open domain
(extending smoothly across the removable singularity at `ξ = 0`). -/
theorem mkdvCase3_u2_isMKdVTravelingWaveODE {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : β * ω * (q + 4) * q < 0) (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase3_u2_profile α β ω q ε)
      {ξ : ℝ | 4 * Real.sinh
        (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 -
        q ≠ 0} := by
  obtain ⟨hβ, hω, hq4, _⟩ := factors_ne_zero_of_sign hsign.ne
  set Q : ℝ := q ^ 2 + 4 * q + 12
  set θ : ℝ := -2 * ω * (q + 4) * q / (Q * β)
  have hθ : 0 < θ := theta_pos_of_neg hsign
  set k : ℝ := 1 / 2 * Real.sqrt θ
  have hk_pos : 0 < k := mul_pos (by norm_num) (Real.sqrt_pos.mpr hθ)
  set s : Set ℝ := {ξ : ℝ | 4 * Real.sinh (k * ξ) ^ 2 - q ≠ 0}
  set t : Set ℝ := {ξ : ℝ | ξ ≠ 0} ∩ s
  have hs : IsOpen s := isOpen_ne.preimage
    ((continuous_const.mul ((Real.continuous_sinh.comp
      (continuous_const.mul continuous_id)).pow 2)).sub continuous_const)
  have ht : IsOpen t := isOpen_ne.inter hs
  have hw : IsWeierstrassODE
      (q ^ 2 * ω ^ 2 * (q + 4) ^ 2 / (3 * Q ^ 2 * β ^ 2))
      (q ^ 3 * ω ^ 3 * (q + 4) ^ 3 / (27 * Q ^ 3 * β ^ 3)) (degWeierstrassCsch θ) t := by
    have h0 := degWeierstrassCsch_isWeierstrassODE hθ
    obtain ⟨hg2, hg3⟩ := deg_theta_g2_g3 β ω q
    rw [hg2, hg3] at h0
    exact ⟨h0.differentiableOn.mono Set.inter_subset_left,
      h0.differentiableOn_deriv.mono Set.inter_subset_left,
      fun ξ hξ ↦ h0.ode_sq ξ hξ.1, fun ξ hξ ↦ h0.ode_second ξ hξ.1⟩
  have hden_w : ∀ ξ ∈ t, 6 * Q * β * degWeierstrassCsch θ ξ + ω * (q + 12) * (q + 4) ≠ 0 := by
    intro ξ hξ
    have hu : Real.sinh (k * ξ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 fun h ↦ (mul_ne_zero hk_pos.ne' hξ.1) (Real.sinh_eq_zero.mp h)
    have hw_eq : degWeierstrassCsch θ ξ = θ / 12 + θ / 4 / Real.sinh (k * ξ) ^ 2 := by
      simp only [degWeierstrassCsch_apply, show Real.sqrt θ / 2 * ξ = k * ξ by dsimp [k]; ring]
    rw [hw_eq, (deg_rat_add_eq (β := β) (ω := ω) (q := q) (q_quad_pos q).ne' hβ hu).1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hω) hq4) hξ.2) hu
  have hε' : (if 0 < ω then -ε else ε) ^ 2 = 1 := by split_ifs <;> simp [hε]
  have hode_t := isMKdVTravelingWaveODE_congr_open ht
    (fun _ hξ ↦ mkdvCase3_u2_eq_weierstrass hαω hsign hξ.1 hξ.2)
    (mkdvCase3_weierstrass_isMKdVTravelingWaveODE hαω hβ hε' ht hw hden_w)
  have hφ_c3 : ContDiffOn ℝ 3 (mkdvCase3_u2_profile α β ω q ε) s := by
    rw [show mkdvCase3_u2_profile α β ω q ε = fun ξ ↦ -ε * Real.sqrt (3 * ω / (α * Q)) *
        ((4 * (q + 2) * Real.sinh (k * ξ) ^ 2 + q * (q + 6)) /
          (4 * Real.sinh (k * ξ) ^ 2 - q)) from funext fun _ ↦ rfl]
    have hsh : ContDiffOn ℝ 3 (fun ξ ↦ Real.sinh (k * ξ) ^ 2) s :=
      ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).pow 2).contDiffOn
    exact contDiffOn_const.mul (((contDiffOn_const.mul hsh).add contDiffOn_const).div
      ((contDiffOn_const.mul hsh).sub contDiffOn_const) (fun _ hξ ↦ hξ))
  exact isMKdVTravelingWaveODE_of_dense_subset hs hφ_c3
    (closure_inter_open_of_dense hs (dense_compl_singleton (0 : ℝ))) hode_t

/-- `mkdvCase3_u2` solves the mKdV PDE on its natural open space-time domain. -/
theorem mkdvCase3_u2_isMKdVPDE {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : β * ω * (q + 4) * q < 0) (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase3_u2 α β ω q ε)
      {p : ℝ × ℝ | 4 * Real.sinh
        (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) *
          (p.1 - ω * p.2)) ^ 2 - q ≠ 0} :=
  isMKdVPDE_of_travelingWaveODE
    (isOpen_ne.preimage ((continuous_const.mul ((Real.continuous_sinh.comp
      (continuous_const.mul continuous_id)).pow 2)).sub continuous_const))
    (mkdvCase3_u2_isMKdVTravelingWaveODE hαω hsign hε)

/-- When `q < 0`, `mkdvCase3_u2` is a globally smooth solution of the mKdV PDE on `Set.univ`. -/
theorem mkdvCase3_u2_isMKdVPDE_univ {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : β * ω * (q + 4) * q < 0) (hε : ε ^ 2 = 1) (hq : q < 0) :
    IsMKdVPDE α β (mkdvCase3_u2 α β ω q ε) Set.univ := by
  have hdom : {p : ℝ × ℝ | 4 * Real.sinh
      (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) *
        (p.1 - ω * p.2)) ^ 2 - q ≠ 0} = Set.univ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    nlinarith [sq_nonneg (Real.sinh
      (1 / 2 * Real.sqrt (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * (p.1 - ω * p.2)))]
  rw [← hdom]
  exact mkdvCase3_u2_isMKdVPDE hαω hsign hε

/-! ### 6. Third Degenerate Solution `u₃⁽³⁾` (`cos²` periodic wave) -/

/-- Traveling-wave profile of the third Case (3) degenerate solution `u₃⁽³⁾`. -/
noncomputable def mkdvCase3_u3_profile (α β ω q ε ξ : ℝ) : ℝ :=
  ε * Real.sqrt (3 * ω / (α * (q ^ 2 + 4 * q + 12))) *
    ((4 * (q + 2) *
        Real.cos (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 -
        q * (q + 6)) /
      (4 *
        Real.cos (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 +
        q))

@[simp]
lemma mkdvCase3_u3_profile_apply (α β ω q ε ξ : ℝ) :
    mkdvCase3_u3_profile α β ω q ε ξ =
      ε * Real.sqrt (3 * ω / (α * (q ^ 2 + 4 * q + 12))) *
        ((4 * (q + 2) *
            Real.cos
              (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 -
            q * (q + 6)) /
          (4 *
            Real.cos
              (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 +
            q)) := by
  unfold mkdvCase3_u3_profile; rfl

/-- Third Case (3) degenerate periodic-wave solution `u₃⁽³⁾(x, t)`. -/
noncomputable def mkdvCase3_u3 (α β ω q ε x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase3_u3_profile α β ω q ε) x t

@[simp]
lemma mkdvCase3_u3_apply (α β ω q ε x t : ℝ) :
    mkdvCase3_u3 α β ω q ε x t = mkdvCase3_u3_profile α β ω q ε (x - ω * t) := by
  simp [mkdvCase3_u3]

/-- Degeneration identity for `u₃⁽³⁾` away from `cos ζ = 0` via `degWeierstrassSec`. -/
theorem mkdvCase3_u3_eq_weierstrass {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : 0 < β * ω * (q + 4) * q) {ξ : ℝ}
    (hcos : Real.cos
      (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ≠ 0)
    (hden : 4 * Real.cos
      (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 + q ≠ 0) :
    mkdvCase3_u3_profile α β ω q ε ξ =
      mkdvCase3_weierstrassProfile α β ω q (if 0 < ω then ε else -ε)
        (degWeierstrassSec (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β))) ξ := by
  refine deg_weierstrass_eq_sub hαω hsign.ne' (pow_ne_zero 2 hcos) hden ?_
  simp only [degWeierstrassSec_apply]
  have hneg : -(-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) =
      2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β) := by ring
  rw [hneg, show Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) / 2 * ξ =
      1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ by ring]

/-- `mkdvCase3_u3_profile` solves the mKdV traveling-wave ODE on its full natural open domain
(extending smoothly across the removable singularities where `cos ζ = 0`). -/
theorem mkdvCase3_u3_isMKdVTravelingWaveODE {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : 0 < β * ω * (q + 4) * q) (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase3_u3_profile α β ω q ε)
      {ξ : ℝ | 4 * Real.cos
        (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 +
        q ≠ 0} := by
  obtain ⟨hβ, hω, hq4, _⟩ := factors_ne_zero_of_sign hsign.ne'
  set Q : ℝ := q ^ 2 + 4 * q + 12
  set θ : ℝ := -2 * ω * (q + 4) * q / (Q * β)
  have hθ : θ < 0 := theta_neg_of_pos hsign
  have hneg : -θ = 2 * ω * (q + 4) * q / (Q * β) := by dsimp [θ]; ring
  set k : ℝ := 1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / (Q * β))
  have hk_pos : 0 < k := by
    dsimp [k]; rw [← hneg]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (neg_pos.mpr hθ))
  have hk_eq : Real.sqrt (-θ) / 2 = k := by dsimp [k]; rw [hneg]; ring
  set s : Set ℝ := {ξ : ℝ | 4 * Real.cos (k * ξ) ^ 2 + q ≠ 0}
  set t : Set ℝ := {ξ : ℝ | Real.cos (k * ξ) ≠ 0} ∩ s
  have hs : IsOpen s := isOpen_ne.preimage
    ((continuous_const.mul ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).pow 2)).add continuous_const)
  have ht : IsOpen t :=
    (isOpen_ne.preimage (Real.continuous_cos.comp (continuous_const.mul continuous_id))).inter hs
  have hw : IsWeierstrassODE
      (q ^ 2 * ω ^ 2 * (q + 4) ^ 2 / (3 * Q ^ 2 * β ^ 2))
      (q ^ 3 * ω ^ 3 * (q + 4) ^ 3 / (27 * Q ^ 3 * β ^ 3)) (degWeierstrassSec θ) t := by
    have h0 := degWeierstrassSec_isWeierstrassODE hθ
    obtain ⟨hg2, hg3⟩ := deg_theta_g2_g3 β ω q
    rw [hg2, hg3, hk_eq] at h0
    exact ⟨h0.differentiableOn.mono Set.inter_subset_left,
      h0.differentiableOn_deriv.mono Set.inter_subset_left,
      fun ξ hξ ↦ h0.ode_sq ξ hξ.1, fun ξ hξ ↦ h0.ode_second ξ hξ.1⟩
  have hden_w : ∀ ξ ∈ t, 6 * Q * β * degWeierstrassSec θ ξ + ω * (q + 12) * (q + 4) ≠ 0 := by
    intro ξ hξ
    have hu : Real.cos (k * ξ) ^ 2 ≠ 0 := pow_ne_zero 2 hξ.1
    have hw_eq : degWeierstrassSec θ ξ = θ / 12 - θ / 4 / Real.cos (k * ξ) ^ 2 := by
      simp only [degWeierstrassSec_apply, hk_eq]
    rw [hw_eq, (deg_rat_sub_eq (β := β) (ω := ω) (q := q) (q_quad_pos q).ne' hβ hu).1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hω) hq4) hξ.2) hu
  have hε' : (if 0 < ω then ε else -ε) ^ 2 = 1 := by split_ifs <;> simp [hε]
  have hode_t := isMKdVTravelingWaveODE_congr_open ht
    (fun _ hξ ↦ mkdvCase3_u3_eq_weierstrass hαω hsign hξ.1 hξ.2)
    (mkdvCase3_weierstrass_isMKdVTravelingWaveODE hαω hβ hε' ht hw hden_w)
  have hφ_c3 : ContDiffOn ℝ 3 (mkdvCase3_u3_profile α β ω q ε) s := by
    rw [show mkdvCase3_u3_profile α β ω q ε = fun ξ ↦ ε * Real.sqrt (3 * ω / (α * Q)) *
        ((4 * (q + 2) * Real.cos (k * ξ) ^ 2 - q * (q + 6)) /
          (4 * Real.cos (k * ξ) ^ 2 + q)) from funext fun _ ↦ rfl]
    have hcs : ContDiffOn ℝ 3 (fun ξ ↦ Real.cos (k * ξ) ^ 2) s :=
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).pow 2).contDiffOn
    exact contDiffOn_const.mul (((contDiffOn_const.mul hcs).sub contDiffOn_const).div
      ((contDiffOn_const.mul hcs).add contDiffOn_const) (fun _ hξ ↦ hξ))
  exact isMKdVTravelingWaveODE_of_dense_subset hs hφ_c3
    (closure_inter_open_of_dense hs (dense_cos_mul_ne_zero hk_pos.ne')) hode_t

/-- `mkdvCase3_u3` solves the mKdV PDE on its natural open space-time domain. -/
theorem mkdvCase3_u3_isMKdVPDE {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : 0 < β * ω * (q + 4) * q) (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase3_u3 α β ω q ε)
      {p : ℝ × ℝ | 4 * Real.cos
        (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) *
          (p.1 - ω * p.2)) ^ 2 + q ≠ 0} :=
  isMKdVPDE_of_travelingWaveODE
    (isOpen_ne.preimage ((continuous_const.mul ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).pow 2)).add continuous_const))
    (mkdvCase3_u3_isMKdVTravelingWaveODE hαω hsign hε)

/-- When `0 < q`, `mkdvCase3_u3` is a globally smooth periodic solution of the mKdV PDE on
`Set.univ`. -/
theorem mkdvCase3_u3_isMKdVPDE_univ {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : 0 < β * ω * (q + 4) * q) (hε : ε ^ 2 = 1) (hq : 0 < q) :
    IsMKdVPDE α β (mkdvCase3_u3 α β ω q ε) Set.univ := by
  have hdom : {p : ℝ × ℝ | 4 * Real.cos
      (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) *
        (p.1 - ω * p.2)) ^ 2 + q ≠ 0} = Set.univ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    nlinarith [sq_nonneg (Real.cos
      (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * (p.1 - ω * p.2)))]
  rw [← hdom]
  exact mkdvCase3_u3_isMKdVPDE hαω hsign hε

/-- Periodicity of `mkdvCase3_u3_profile` with period `2 π / √(2 ω (q + 4) q / (Q β))`. -/
theorem mkdvCase3_u3_profile_periodic {α β ω q ε : ℝ} (hsign : 0 < β * ω * (q + 4) * q) :
    Function.Periodic (mkdvCase3_u3_profile α β ω q ε)
      (2 * Real.pi / Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β))) := by
  intro ξ
  have hpos : 0 < 2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β) := by
    convert neg_pos.mpr (theta_neg_of_pos hsign) using 1; ring
  set s : ℝ := Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β))
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [mkdvCase3_u3_profile_apply]
  have hshift : 1 / 2 * s * (ξ + 2 * Real.pi / s) = 1 / 2 * s * ξ + Real.pi := by
    field_simp [hs_ne]
  rw [hshift, Real.cos_add_pi, neg_sq]

/-! ### 7. Fourth Degenerate Solution `u₄⁽³⁾` (`sin²` periodic wave) -/

/-- Traveling-wave profile of the fourth Case (3) degenerate solution `u₄⁽³⁾`. -/
noncomputable def mkdvCase3_u4_profile (α β ω q ε ξ : ℝ) : ℝ :=
  ε * Real.sqrt (3 * ω / (α * (q ^ 2 + 4 * q + 12))) *
    ((4 * (q + 2) *
        Real.sin (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 -
        q * (q + 6)) /
      (4 *
        Real.sin (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 +
        q))

@[simp]
lemma mkdvCase3_u4_profile_apply (α β ω q ε ξ : ℝ) :
    mkdvCase3_u4_profile α β ω q ε ξ =
      ε * Real.sqrt (3 * ω / (α * (q ^ 2 + 4 * q + 12))) *
        ((4 * (q + 2) *
            Real.sin
              (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 -
            q * (q + 6)) /
          (4 *
            Real.sin
              (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 +
            q)) := by
  unfold mkdvCase3_u4_profile; rfl

/-- Fourth Case (3) degenerate periodic-wave solution `u₄⁽³⁾(x, t)`. -/
noncomputable def mkdvCase3_u4 (α β ω q ε x t : ℝ) : ℝ :=
  travelingWave ω (mkdvCase3_u4_profile α β ω q ε) x t

@[simp]
lemma mkdvCase3_u4_apply (α β ω q ε x t : ℝ) :
    mkdvCase3_u4 α β ω q ε x t = mkdvCase3_u4_profile α β ω q ε (x - ω * t) := by
  simp [mkdvCase3_u4]

/-- Degeneration identity for `u₄⁽³⁾` away from `sin ζ = 0` via `degWeierstrassCsc`. -/
theorem mkdvCase3_u4_eq_weierstrass {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : 0 < β * ω * (q + 4) * q) {ξ : ℝ}
    (hsin : Real.sin
      (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ≠ 0)
    (hden : 4 * Real.sin
      (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 + q ≠ 0) :
    mkdvCase3_u4_profile α β ω q ε ξ =
      mkdvCase3_weierstrassProfile α β ω q (if 0 < ω then ε else -ε)
        (degWeierstrassCsc (-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β))) ξ := by
  refine deg_weierstrass_eq_sub hαω hsign.ne' (pow_ne_zero 2 hsin) hden ?_
  simp only [degWeierstrassCsc_apply]
  have hneg : -(-2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) =
      2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β) := by ring
  rw [hneg, show Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) / 2 * ξ =
      1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ by ring]

/-- `mkdvCase3_u4_profile` solves the mKdV traveling-wave ODE on its full natural open domain
(extending smoothly across the removable singularities where `sin ζ = 0`). -/
theorem mkdvCase3_u4_isMKdVTravelingWaveODE {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : 0 < β * ω * (q + 4) * q) (hε : ε ^ 2 = 1) :
    IsMKdVTravelingWaveODE α β ω (mkdvCase3_u4_profile α β ω q ε)
      {ξ : ℝ | 4 * Real.sin
        (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * ξ) ^ 2 +
        q ≠ 0} := by
  obtain ⟨hβ, hω, hq4, _⟩ := factors_ne_zero_of_sign hsign.ne'
  set Q : ℝ := q ^ 2 + 4 * q + 12
  set θ : ℝ := -2 * ω * (q + 4) * q / (Q * β)
  have hθ : θ < 0 := theta_neg_of_pos hsign
  have hneg : -θ = 2 * ω * (q + 4) * q / (Q * β) := by dsimp [θ]; ring
  set k : ℝ := 1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / (Q * β))
  have hk_pos : 0 < k := by
    dsimp [k]; rw [← hneg]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (neg_pos.mpr hθ))
  have hk_eq : Real.sqrt (-θ) / 2 = k := by dsimp [k]; rw [hneg]; ring
  set s : Set ℝ := {ξ : ℝ | 4 * Real.sin (k * ξ) ^ 2 + q ≠ 0}
  set t : Set ℝ := {ξ : ℝ | Real.sin (k * ξ) ≠ 0} ∩ s
  have hs : IsOpen s := isOpen_ne.preimage
    ((continuous_const.mul ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).pow 2)).add continuous_const)
  have ht : IsOpen t :=
    (isOpen_ne.preimage (Real.continuous_sin.comp (continuous_const.mul continuous_id))).inter hs
  have hw : IsWeierstrassODE
      (q ^ 2 * ω ^ 2 * (q + 4) ^ 2 / (3 * Q ^ 2 * β ^ 2))
      (q ^ 3 * ω ^ 3 * (q + 4) ^ 3 / (27 * Q ^ 3 * β ^ 3)) (degWeierstrassCsc θ) t := by
    have h0 := degWeierstrassCsc_isWeierstrassODE hθ
    obtain ⟨hg2, hg3⟩ := deg_theta_g2_g3 β ω q
    rw [hg2, hg3, hk_eq] at h0
    exact ⟨h0.differentiableOn.mono Set.inter_subset_left,
      h0.differentiableOn_deriv.mono Set.inter_subset_left,
      fun ξ hξ ↦ h0.ode_sq ξ hξ.1, fun ξ hξ ↦ h0.ode_second ξ hξ.1⟩
  have hden_w : ∀ ξ ∈ t, 6 * Q * β * degWeierstrassCsc θ ξ + ω * (q + 12) * (q + 4) ≠ 0 := by
    intro ξ hξ
    have hu : Real.sin (k * ξ) ^ 2 ≠ 0 := pow_ne_zero 2 hξ.1
    have hw_eq : degWeierstrassCsc θ ξ = θ / 12 - θ / 4 / Real.sin (k * ξ) ^ 2 := by
      simp only [degWeierstrassCsc_apply, hk_eq]
    rw [hw_eq, (deg_rat_sub_eq (β := β) (ω := ω) (q := q) (q_quad_pos q).ne' hβ hu).1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hω) hq4) hξ.2) hu
  have hε' : (if 0 < ω then ε else -ε) ^ 2 = 1 := by split_ifs <;> simp [hε]
  have hode_t := isMKdVTravelingWaveODE_congr_open ht
    (fun _ hξ ↦ mkdvCase3_u4_eq_weierstrass hαω hsign hξ.1 hξ.2)
    (mkdvCase3_weierstrass_isMKdVTravelingWaveODE hαω hβ hε' ht hw hden_w)
  have hφ_c3 : ContDiffOn ℝ 3 (mkdvCase3_u4_profile α β ω q ε) s := by
    rw [show mkdvCase3_u4_profile α β ω q ε = fun ξ ↦ ε * Real.sqrt (3 * ω / (α * Q)) *
        ((4 * (q + 2) * Real.sin (k * ξ) ^ 2 - q * (q + 6)) /
          (4 * Real.sin (k * ξ) ^ 2 + q)) from funext fun _ ↦ rfl]
    have hsn : ContDiffOn ℝ 3 (fun ξ ↦ Real.sin (k * ξ) ^ 2) s :=
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2).contDiffOn
    exact contDiffOn_const.mul (((contDiffOn_const.mul hsn).sub contDiffOn_const).div
      ((contDiffOn_const.mul hsn).add contDiffOn_const) (fun _ hξ ↦ hξ))
  exact isMKdVTravelingWaveODE_of_dense_subset hs hφ_c3
    (closure_inter_open_of_dense hs (dense_sin_mul_ne_zero hk_pos.ne')) hode_t

/-- `mkdvCase3_u4` solves the mKdV PDE on its natural open space-time domain. -/
theorem mkdvCase3_u4_isMKdVPDE {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : 0 < β * ω * (q + 4) * q) (hε : ε ^ 2 = 1) :
    IsMKdVPDE α β (mkdvCase3_u4 α β ω q ε)
      {p : ℝ × ℝ | 4 * Real.sin
        (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) *
          (p.1 - ω * p.2)) ^ 2 + q ≠ 0} :=
  isMKdVPDE_of_travelingWaveODE
    (isOpen_ne.preimage ((continuous_const.mul ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).pow 2)).add continuous_const))
    (mkdvCase3_u4_isMKdVTravelingWaveODE hαω hsign hε)

/-- When `0 < q`, `mkdvCase3_u4` is a globally smooth periodic solution of the mKdV PDE on
`Set.univ`. -/
theorem mkdvCase3_u4_isMKdVPDE_univ {α β ω q ε : ℝ}
    (hαω : 0 < α * ω) (hsign : 0 < β * ω * (q + 4) * q) (hε : ε ^ 2 = 1) (hq : 0 < q) :
    IsMKdVPDE α β (mkdvCase3_u4 α β ω q ε) Set.univ := by
  have hdom : {p : ℝ × ℝ | 4 * Real.sin
      (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) *
        (p.1 - ω * p.2)) ^ 2 + q ≠ 0} = Set.univ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    nlinarith [sq_nonneg (Real.sin
      (1 / 2 * Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β)) * (p.1 - ω * p.2)))]
  rw [← hdom]
  exact mkdvCase3_u4_isMKdVPDE hαω hsign hε

/-- Periodicity of `mkdvCase3_u4_profile` with period `2 π / √(2 ω (q + 4) q / (Q β))`. -/
theorem mkdvCase3_u4_profile_periodic {α β ω q ε : ℝ} (hsign : 0 < β * ω * (q + 4) * q) :
    Function.Periodic (mkdvCase3_u4_profile α β ω q ε)
      (2 * Real.pi / Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β))) := by
  intro ξ
  have hpos : 0 < 2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β) := by
    convert neg_pos.mpr (theta_neg_of_pos hsign) using 1; ring
  set s : ℝ := Real.sqrt (2 * ω * (q + 4) * q / ((q ^ 2 + 4 * q + 12) * β))
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [mkdvCase3_u4_profile_apply]
  have hshift : 1 / 2 * s * (ξ + 2 * Real.pi / s) = 1 / 2 * s * ξ + Real.pi := by
    field_simp [hs_ne]
  rw [hshift, Real.sin_add_pi, neg_sq]

/-! ### 8. Non-Vacuity and Non-Constancy Witnesses -/

private lemma u1_fig2_nonconst (ε : ℝ) (hε : ε ≠ 0) :
    mkdvCase3_u1 1 (5 / 4) (41 / 40) (-2) ε 0 0 ≠
      mkdvCase3_u1 1 (5 / 4) (41 / 40) (-2) ε 1 0 := by
  simp only [mkdvCase3_u1_apply, mkdvCase3_u1_profile_apply, mul_zero, sub_zero, mul_one,
    Real.cosh_zero]
  intro heq
  have hpref : ε * Real.sqrt (3 * (41 / 40 : ℝ) / (1 * ((-2) ^ 2 + 4 * (-2) + 12))) ≠ 0 :=
    mul_ne_zero hε (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrat := mul_left_cancel₀ hpref heq
  set a : ℝ := 1 / 2 * Real.sqrt (-2 * (41 / 40 : ℝ) * (-2 + 4) * (-2) /
      (((-2) ^ 2 + 4 * (-2) + 12) * (5 / 4)))
  have ha_pos : 0 < a := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hch_gt : 1 < Real.cosh a := by
    have hsh_pos : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha_pos
    nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.cosh_pos a]
  have hden_pos : 0 < 4 * Real.cosh a ^ 2 + (-2 : ℝ) := by nlinarith
  have hrat' : (4 : ℝ) = 8 / (4 * Real.cosh a ^ 2 + (-2 : ℝ)) := by
    convert hrat using 1 <;> norm_num
  have hmul : (4 : ℝ) * (4 * Real.cosh a ^ 2 + (-2 : ℝ)) = 8 := (eq_div_iff hden_pos.ne').mp hrat'
  nlinarith

private lemma u2_fig2_nonconst (ε : ℝ) (hε : ε ≠ 0) :
    mkdvCase3_u2 1 (5 / 4) (41 / 40) (-2) ε 0 0 ≠
      mkdvCase3_u2 1 (5 / 4) (41 / 40) (-2) ε 1 0 := by
  simp only [mkdvCase3_u2_apply, mkdvCase3_u2_profile_apply, mul_zero, sub_zero, mul_one,
    Real.sinh_zero]
  intro heq
  have hpref : -ε * Real.sqrt (3 * (41 / 40 : ℝ) / (1 * ((-2) ^ 2 + 4 * (-2) + 12))) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hε) (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrat := mul_left_cancel₀ hpref heq
  set a : ℝ := 1 / 2 * Real.sqrt (-2 * (41 / 40 : ℝ) * (-2 + 4) * (-2) /
      (((-2) ^ 2 + 4 * (-2) + 12) * (5 / 4)))
  have hsh2_pos : 0 < Real.sinh a ^ 2 := sq_pos_of_pos
    (Real.sinh_pos_iff.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))))
  have hden_pos : 0 < 4 * Real.sinh a ^ 2 - (-2 : ℝ) := by linarith
  have hrat' : (-4 : ℝ) = (-8) / (4 * Real.sinh a ^ 2 - (-2 : ℝ)) := by
    convert hrat using 1 <;> norm_num
  have hmul : (-4 : ℝ) * (4 * Real.sinh a ^ 2 - (-2 : ℝ)) = -8 :=
    (eq_div_iff hden_pos.ne').mp hrat'
  linarith

/-- Non-vacuity and non-constancy witness for `u₁⁽³⁾` at `q = -2, α = 1, β = 5/4, ω = 41/40,
ε = -1`. -/
theorem mkdvCase3_fig2c_nonvacuity :
    IsMKdVPDE 1 (5 / 4) (mkdvCase3_u1 1 (5 / 4) (41 / 40) (-2) (-1)) Set.univ ∧
      mkdvCase3_u1 1 (5 / 4) (41 / 40) (-2) (-1) 0 0 ≠
        mkdvCase3_u1 1 (5 / 4) (41 / 40) (-2) (-1) 1 0 :=
  ⟨mkdvCase3_u1_isMKdVPDE_univ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   u1_fig2_nonconst (-1) (by norm_num)⟩

/-- Non-vacuity and non-constancy witness for `u₁⁽³⁾` at `q = -2, α = 1, β = 5/4, ω = 41/40,
ε = 1`. -/
theorem mkdvCase3_fig2d_nonvacuity :
    IsMKdVPDE 1 (5 / 4) (mkdvCase3_u1 1 (5 / 4) (41 / 40) (-2) 1) Set.univ ∧
      mkdvCase3_u1 1 (5 / 4) (41 / 40) (-2) 1 0 0 ≠
        mkdvCase3_u1 1 (5 / 4) (41 / 40) (-2) 1 1 0 :=
  ⟨mkdvCase3_u1_isMKdVPDE_univ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   u1_fig2_nonconst 1 (by norm_num)⟩

/-- Non-vacuity and non-constancy witness for `u₂⁽³⁾` at `q = -2, α = 1, β = 5/4, ω = 41/40,
ε = -1`. -/
theorem mkdvCase3_fig2e_nonvacuity :
    IsMKdVPDE 1 (5 / 4) (mkdvCase3_u2 1 (5 / 4) (41 / 40) (-2) (-1)) Set.univ ∧
      mkdvCase3_u2 1 (5 / 4) (41 / 40) (-2) (-1) 0 0 ≠
        mkdvCase3_u2 1 (5 / 4) (41 / 40) (-2) (-1) 1 0 :=
  ⟨mkdvCase3_u2_isMKdVPDE_univ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   u2_fig2_nonconst (-1) (by norm_num)⟩

/-- Non-vacuity and non-constancy witness for `u₂⁽³⁾` at `q = -2, α = 1, β = 5/4, ω = 41/40,
ε = 1`. -/
theorem mkdvCase3_fig2f_nonvacuity :
    IsMKdVPDE 1 (5 / 4) (mkdvCase3_u2 1 (5 / 4) (41 / 40) (-2) 1) Set.univ ∧
      mkdvCase3_u2 1 (5 / 4) (41 / 40) (-2) 1 0 0 ≠
        mkdvCase3_u2 1 (5 / 4) (41 / 40) (-2) 1 1 0 :=
  ⟨mkdvCase3_u2_isMKdVPDE_univ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   u2_fig2_nonconst 1 (by norm_num)⟩

private lemma fig3_arg_bounds :
    let a : ℝ := 1 / 2 * Real.sqrt (2 * (199 / 200 : ℝ) * (2 + 4) * 2 /
      ((2 ^ 2 + 4 * 2 + 12) * (1 / 2)))
    0 < a ∧ a < Real.pi / 2 := by
  intro a
  have ha_pos : 0 < a := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hsq_lt : Real.sqrt (2 * (199 / 200 : ℝ) * (2 + 4) * 2 /
      ((2 ^ 2 + 4 * 2 + 12) * (1 / 2))) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ha_lt : a < 1 := by dsimp [a]; linarith
  exact ⟨ha_pos, lt_trans ha_lt (by linarith [Real.pi_gt_three])⟩

/-- Non-vacuity and non-constancy witness for `u₃⁽³⁾` at `q = 2, α = 1/4, β = 1/2, ω = 199/200,
ε = -1`. -/
theorem mkdvCase3_fig3c_nonvacuity :
    IsMKdVPDE (1 / 4) (1 / 2) (mkdvCase3_u3 (1 / 4) (1 / 2) (199 / 200) 2 (-1)) Set.univ ∧
      mkdvCase3_u3 (1 / 4) (1 / 2) (199 / 200) 2 (-1) 0 0 ≠
        mkdvCase3_u3 (1 / 4) (1 / 2) (199 / 200) 2 (-1) 1 0 := by
  refine ⟨mkdvCase3_u3_isMKdVPDE_univ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  simp only [mkdvCase3_u3_apply, mkdvCase3_u3_profile_apply, mul_zero, sub_zero, mul_one,
    Real.cos_zero]
  intro heq
  have hpref : (-1 : ℝ) * Real.sqrt (3 * (199 / 200 : ℝ) / ((1 / 4) * (2 ^ 2 + 4 * 2 + 12))) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrat := mul_left_cancel₀ hpref heq
  obtain ⟨ha_pos, ha_lt⟩ := fig3_arg_bounds
  set a : ℝ := 1 / 2 * Real.sqrt (2 * (199 / 200 : ℝ) * (2 + 4) * 2 /
      ((2 ^ 2 + 4 * 2 + 12) * (1 / 2)))
  have hcos_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha_lt⟩
  have hcos_lt : Real.cos a < 1 := by
    have := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
      ⟨ha_pos.le, by linarith [Real.pi_pos]⟩ ha_pos
    simpa [Real.cos_zero] using this
  have hden_pos : 0 < 4 * Real.cos a ^ 2 + 2 := by nlinarith
  have h0 : (0 : ℝ) = (16 * Real.cos a ^ 2 - 16) / (4 * Real.cos a ^ 2 + 2) := by
    convert hrat using 1 <;> norm_num
  have hnum0 := (div_eq_zero_iff.mp h0.symm).resolve_right hden_pos.ne'
  nlinarith

/-- Non-vacuity and non-constancy witness for `u₄⁽³⁾` at `q = 2, α = 1/4, β = 1/2, ω = 199/200,
ε = -1`. -/
theorem mkdvCase3_fig3d_nonvacuity :
    IsMKdVPDE (1 / 4) (1 / 2) (mkdvCase3_u4 (1 / 4) (1 / 2) (199 / 200) 2 (-1)) Set.univ ∧
      mkdvCase3_u4 (1 / 4) (1 / 2) (199 / 200) 2 (-1) 0 0 ≠
        mkdvCase3_u4 (1 / 4) (1 / 2) (199 / 200) 2 (-1) 1 0 := by
  refine ⟨mkdvCase3_u4_isMKdVPDE_univ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  simp only [mkdvCase3_u4_apply, mkdvCase3_u4_profile_apply, mul_zero, sub_zero, mul_one,
    Real.sin_zero]
  intro heq
  have hpref : (-1 : ℝ) * Real.sqrt (3 * (199 / 200 : ℝ) / ((1 / 4) * (2 ^ 2 + 4 * 2 + 12))) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrat := mul_left_cancel₀ hpref heq
  obtain ⟨ha_pos, ha_lt⟩ := fig3_arg_bounds
  set a : ℝ := 1 / 2 * Real.sqrt (2 * (199 / 200 : ℝ) * (2 + 4) * 2 /
      ((2 ^ 2 + 4 * 2 + 12) * (1 / 2)))
  have hsin2_pos : 0 < Real.sin a ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ha_pos (by linarith [Real.pi_pos]))
  have hden_pos : 0 < 4 * Real.sin a ^ 2 + 2 := by linarith
  have hrat' : (-8 : ℝ) = (16 * Real.sin a ^ 2 - 16) / (4 * Real.sin a ^ 2 + 2) := by
    convert hrat using 1 <;> norm_num
  have hmul := (eq_div_iff hden_pos.ne').mp hrat'
  linarith

end Papers.arxiv_2210_03302
