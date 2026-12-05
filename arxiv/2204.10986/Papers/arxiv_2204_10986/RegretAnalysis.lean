module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liwei Zhang, Haoyang Liu, and Xiantao Xiao, "Regrets of Proximal Method of Multipliers for Online
Non-convex Optimization with Long Term Constraints", arXiv:2204.10986 (v2),
https://arxiv.org/abs/2204.10986. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2204_10986.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_10986.Properties

/-!
# Regret Analysis of the Online Proximal Method of Multipliers (Section 3)

This module formalizes Section 3 of Zhang, Liu, and Xiao (*Regrets of Proximal Method of Multipliers
for Online Non-convex Optimization with Long Term Constraints*, `arXiv:2204.10986v2`):

1. **Lagrangian residual bound (Proposition 8, Eq. (16))**:
   `lagrangianResidual`, `lagrangian_residual_bound`, and
   `lagrangian_residual_bound_of_interior_nonempty`.
2. **Main regret theorem (Theorem 9)**:
   - Explicit finite-horizon regret bounds `regret_opmm_finite` for Lagrangian residual,
     constraint violation, and complementarity residual under $\sigma = T^{-1/4}$ and
     $\alpha = T^{1/4}$.
   - Asymptotic regret bounds `regret_opmm` establishing $O(T^{-1/8}) + o(T^{-1/8})$ Lagrangian
     residual regret, $O(T^{-1/8}) + o(T^{-1/8})$ constraint violation regret, and
     $O(T^{-1/4}) + o(T^{-1/4})$ complementarity residual regret as $T \to \infty$.
3. **Joint non-vacuity witness**: `regret_opmm_witness` verifying all assumptions of `regret_opmm`
   simultaneously on a concrete family of OPMM trajectories.

## Source correspondence

Anchored to `arXiv:2204.10986v2` (`PMM_Nonconvex_Online_v2.tex`, Section 3):
- Proposition 8 (Eq. (16)): `lagrangianResidual`, `lagrangian_residual_bound`,
  `lagrangian_residual_bound_of_interior_nonempty`.
- Theorem 9: `varrho0`, `regret_opmm_finite`, `regret_opmm`, `regret_opmm_witness`.
-/

namespace Papers.arxiv_2204_10986

open scoped Asymptotics BigOperators Filter InnerProductSpace Matrix.Norms.L2Operator

public section

/-! ### Lagrangian residual and leading regret constant -/

/-- Lagrangian residual vector at round `t` (0-based):
`H_t = ∇ f_{t+1}(x^{t+1}) + ∑ i, λ^{t+1}_i • ∇ g_i(x^{t+1}) + w^{t+1}`. -/
@[expose] noncomputable def lagrangianResidual {n p : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (lam : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  gradient (f (t + 1)) (x (t + 1)) +
    (∑ i : Fin p, lam (t + 1) i • gradient (g i) (x (t + 1))) + w (t + 1)

/-- Definitional unfolding of `lagrangianResidual`. -/
theorem lagrangianResidual_def {n p : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (lam : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    lagrangianResidual f g x lam w t =
      gradient (f (t + 1)) (x (t + 1)) +
        (∑ i : Fin p, lam (t + 1) i • gradient (g i) (x (t + 1))) + w (t + 1) := rfl

/-- Leading constant `ϱ₀` in the `O(T^(-1/8))` Lagrangian residual regret bound of Theorem 9:
`ϱ₀ = κ_q^2 / 2 + 2 (1 + p) ν_g (κ₀ + κ₁ + κ₃) + ((L_g + κ_q)^2 / 2) (κ₀ + κ₁ + κ₃)^2`. -/
@[expose] noncomputable def varrho0 (p : ℕ) (ε₀ ν_g κ_f κ_g κ_q L_g D₀ : ℝ) : ℝ :=
  κ_q ^ 2 / 2 +
    2 * (1 + (p : ℝ)) * ν_g *
      (kappa0 ε₀ κ_f κ_q D₀ + kappa1 ε₀ D₀ + kappa3 p ε₀ ν_g κ_g κ_q D₀) +
    ((L_g + κ_q) ^ 2 / 2) *
      (kappa0 ε₀ κ_f κ_q D₀ + kappa1 ε₀ D₀ + kappa3 p ε₀ ν_g κ_g κ_q D₀) ^ 2

/-- Definitional unfolding of `varrho0`. -/
theorem varrho0_def (p : ℕ) (ε₀ ν_g κ_f κ_g κ_q L_g D₀ : ℝ) :
    varrho0 p ε₀ ν_g κ_f κ_g κ_q L_g D₀ =
      κ_q ^ 2 / 2 +
        2 * (1 + (p : ℝ)) * ν_g *
          (kappa0 ε₀ κ_f κ_q D₀ + kappa1 ε₀ D₀ + kappa3 p ε₀ ν_g κ_g κ_q D₀) +
        ((L_g + κ_q) ^ 2 / 2) *
          (kappa0 ε₀ κ_f κ_q D₀ + kappa1 ε₀ D₀ + kappa3 p ε₀ ν_g κ_g κ_q D₀) ^ 2 := rfl

/-! ### Private algebraic and normal-cone helpers -/

private lemma normalCone_add_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {x u v : E} (hu : u ∈ Optimization.normalCone C x)
    (hv : v ∈ Optimization.normalCone C x) :
    u + v ∈ Optimization.normalCone C x := by
  rw [Optimization.mem_normalCone_iff] at hu hv ⊢
  refine ⟨hu.1, fun y hy ↦ ?_⟩
  rw [inner_add_left]
  linarith [hu.2 y hy, hv.2 y hy]

private lemma young_ineq_param {β a b : ℝ} (hβ : 0 < β) :
    a * b ≤ a ^ 2 / (2 * β) + (β / 2) * b ^ 2 := by
  have hsq : 0 ≤ (a - β * b) ^ 2 := sq_nonneg _
  have hmul : (2 * β) * (a * b) ≤ (2 * β) * (a ^ 2 / (2 * β) + (β / 2) * b ^ 2) := by
    have hrhs : (2 * β) * (a ^ 2 / (2 * β) + (β / 2) * b ^ 2) = a ^ 2 + β ^ 2 * b ^ 2 := by
      field_simp [hβ.ne']
    rw [hrhs]
    nlinarith
  exact le_of_mul_le_mul_left hmul (by positivity : 0 < 2 * β)

private lemma kappa0_nonneg {ε₀ κ_f κ_q D₀ : ℝ} (hε₀ : 0 < ε₀) (hκ_f : 0 ≤ κ_f)
    (hκ_q : 0 ≤ κ_q) (hD₀ : 0 ≤ D₀) : 0 ≤ kappa0 ε₀ κ_f κ_q D₀ := by
  rw [kappa0_def]; positivity

private lemma kappa1_nonneg {ε₀ D₀ : ℝ} (hε₀ : 0 < ε₀) : 0 ≤ kappa1 ε₀ D₀ := by
  rw [kappa1_def]; positivity

private lemma kappa3_nonneg (p : ℕ) {ε₀ ν_g κ_g κ_q D₀ : ℝ} (hε₀ : 0 < ε₀)
    (hε₀_le : ε₀ ≤ ν_g) (hκ_g : 0 ≤ κ_g) (hκ_q : 0 ≤ κ_q) (hD₀ : 0 ≤ D₀) :
    0 ≤ kappa3 p ε₀ ν_g κ_g κ_q D₀ := by
  rw [kappa3_def]
  have hbeta_ge : ε₀ ≤ beta0 p ν_g κ_g κ_q D₀ := by
    rw [beta0_def]
    have hterm : 0 ≤ Real.sqrt p * (κ_g * D₀ + (1 / 2) * κ_q * D₀ ^ 2) := by positivity
    linarith
  have hbeta_pos : 0 < beta0 p ν_g κ_g κ_q D₀ := lt_of_lt_of_le hε₀ hbeta_ge
  have hratio : 1 ≤ 32 * beta0 p ν_g κ_g κ_q D₀ ^ 2 / ε₀ ^ 2 := by
    rw [one_le_div (by positivity : 0 < ε₀ ^ 2)]
    nlinarith
  have hlog : 0 ≤ Real.log (32 * beta0 p ν_g κ_g κ_q D₀ ^ 2 / ε₀ ^ 2) :=
    Real.log_nonneg hratio
  positivity

private lemma rpow_isLittleO_atTop {a b : ℝ} (hab : a < b) :
    (fun T : ℕ ↦ (T : ℝ) ^ a) =o[Filter.atTop] (fun T : ℕ ↦ (T : ℝ) ^ b) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsub : a - b < 0 := sub_lt_zero.mpr hab
    have hlim : Filter.Tendsto (fun x : ℝ ↦ x ^ (a - b)) Filter.atTop (nhds 0) := by
      simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hsub)
    have hcomp := hlim.comp tendsto_natCast_atTop_atTop
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [Function.comp_apply]
    rw [← Real.rpow_sub hT_pos]
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with T hT hzero
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    exact absurd hzero (Real.rpow_pos_of_pos hT_pos b).ne'

private lemma rpow_neg_quarter_le_one {T : ℕ} (hT : 0 < T) :
    (T : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
  have hT_ge : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  exact Real.rpow_le_one_of_one_le_of_nonpos hT_ge (by norm_num)

private lemma rpow_neg_eighth_le_one {T : ℕ} (hT : 0 < T) :
    (T : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 := by
  have hT_ge : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  exact Real.rpow_le_one_of_one_le_of_nonpos hT_ge (by norm_num)

private lemma norm_lam_le_uniform_rpow {n p T : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} {σ α ε₀ κ_f κ_g κ_q ν_g : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hp : 0 < p) (hT : 0 < T)
    (hσ : σ = (T : ℝ) ^ (-(1 / 4 : ℝ))) (hα : α = (T : ℝ) ^ ((1 / 4 : ℝ)))
    (hC : Convex ℝ C) (hC_compact : IsCompact C) (hε₀ : 0 < ε₀)
    (hκ_f : 0 ≤ κ_f) (hκ_g : 0 ≤ κ_g) (hκ_q : 0 ≤ κ_q)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_f : ∀ l : ℕ, DifferentiableAt ℝ (f l) (x l))
    (hdiff_g : ∀ l : ℕ, ∀ i : Fin p, DifferentiableAt ℝ (g i) (x l))
    (hlip_f : ∀ l : ℕ, ∀ a ∈ C, ∀ b ∈ C, |f l a - f l b| ≤ κ_f * ‖a - b‖)
    (hlip_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hxHat : xHat ∈ C) (hslater : ∀ i : Fin p, g i xHat ≤ -ε₀)
    (hpsd : ∀ l : ℕ, (Θ₀ l).PosSemidef)
    (hq : ∀ l : ℕ, ∀ i : Fin p, quadApprox (g i) (Θ l i) (x l) xHat ≤ g i xHat)
    (hΘ₀_bd : ∀ l : ℕ, ‖Θ₀ l‖ ≤ κ_q)
    (hΘ_bd : ∀ l : ℕ, ∀ i : Fin p, ‖Θ l i‖ ≤ κ_q)
    (hconv : ∀ l : ℕ,
      ConvexOn ℝ C (fun y ↦ augLagrangian (f l) g (Θ₀ l) (Θ l) σ (x l) y (lam l)))
    (t : ℕ) :
    ‖lam t‖ ≤
      (kappa0 ε₀ κ_f κ_q (Metric.diam C) + kappa1 ε₀ (Metric.diam C) +
        kappa3 p ε₀ ν_g κ_g κ_q (Metric.diam C)) +
      (kappa2 p ε₀ ν_g κ_g κ_q (Metric.diam C) +
        kappa3 p ε₀ ν_g κ_g κ_q (Metric.diam C)) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hσ_pos : 0 < σ := hσ ▸ Real.rpow_pos_of_pos hT_pos _
  have hα_pos : 0 < α := hα ▸ Real.rpow_pos_of_pos hT_pos _
  set s : ℕ := Nat.ceil α
  have hα_ge1 : 1 ≤ α := hα ▸ Real.one_le_rpow hT_ge1 (by norm_num)
  have hs_pos : 0 < s := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hα_ge1)
  have hs_ge : α ≤ (s : ℝ) := Nat.le_ceil α
  have hs_lt : (s : ℝ) < α + 1 := Nat.ceil_lt_add_one (le_trans zero_le_one hα_ge1)
  set D₀ : ℝ := Metric.diam C
  have hD₀ : 0 ≤ D₀ :=
    (norm_nonneg (xHat - xHat)).trans (norm_sub_le_diam_of_isCompact hC_compact hxHat hxHat)
  have hε₀_le : ε₀ ≤ ν_g := eps0_le_nu_g hp hxHat hg_bd hε₀.le hslater
  have hκ₁_nn : 0 ≤ kappa1 ε₀ D₀ := kappa1_nonneg hε₀
  have hκ₃_nn : 0 ≤ kappa3 p ε₀ ν_g κ_g κ_q D₀ := kappa3_nonneg p hε₀ hε₀_le hκ_g hκ_q hD₀
  have hpsi := norm_lam_le_psi (s := s) hp hC hC_compact hσ_pos hα_pos hε₀ hκ_f hκ_g hκ_q
    hs_pos htraj hdiff_f hdiff_g hlip_f hlip_g hg_bd hxHat hslater hpsd hq hΘ₀_bd hΘ_bd hconv t
  rw [psi_eq_kappa_linear p hε₀.ne' ν_g κ_f κ_g κ_q D₀ σ α hs_pos.ne'] at hpsi
  have hdiv_le : α / (s : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hs_pos)]
    exact hs_ge
  have hκ₁_term : kappa1 ε₀ D₀ * (α / (s : ℝ)) ≤ kappa1 ε₀ D₀ :=
    mul_le_of_le_one_right hκ₁_nn hdiv_le
  have hσα_eq : σ * α = 1 := by
    rw [hσ, hα, ← Real.rpow_add hT_pos]
    norm_num
  have hσs_le : σ * (s : ℝ) ≤ 1 + (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc σ * (s : ℝ) ≤ σ * (α + 1) := mul_le_mul_of_nonneg_left hs_lt.le hσ_pos.le
      _ = σ * α + σ := by ring
      _ = 1 + (T : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hσα_eq, hσ]
  have hκ₃_term :
      kappa3 p ε₀ ν_g κ_g κ_q D₀ * σ * (s : ℝ) ≤
        kappa3 p ε₀ ν_g κ_g κ_q D₀ +
          kappa3 p ε₀ ν_g κ_g κ_q D₀ * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc kappa3 p ε₀ ν_g κ_g κ_q D₀ * σ * (s : ℝ)
        = kappa3 p ε₀ ν_g κ_g κ_q D₀ * (σ * (s : ℝ)) := by ring
      _ ≤ kappa3 p ε₀ ν_g κ_g κ_q D₀ * (1 + (T : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hσs_le hκ₃_nn
      _ = kappa3 p ε₀ ν_g κ_g κ_q D₀ +
            kappa3 p ε₀ ν_g κ_g κ_q D₀ * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
  rw [hσ] at hpsi hκ₃_term
  have hrhs_eq :
      kappa0 ε₀ κ_f κ_q D₀ + kappa1 ε₀ D₀ +
          kappa2 p ε₀ ν_g κ_g κ_q D₀ * (T : ℝ) ^ (-(1 / 4 : ℝ)) +
          (kappa3 p ε₀ ν_g κ_g κ_q D₀ +
            kappa3 p ε₀ ν_g κ_g κ_q D₀ * (T : ℝ) ^ (-(1 / 4 : ℝ))) =
        (kappa0 ε₀ κ_f κ_q D₀ + kappa1 ε₀ D₀ + kappa3 p ε₀ ν_g κ_g κ_q D₀) +
          (kappa2 p ε₀ ν_g κ_g κ_q D₀ + kappa3 p ε₀ ν_g κ_g κ_q D₀) *
            (T : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
  linarith

/-! ### Proposition 8: Lagrangian residual bound -/

/-- **Proposition 8 (Eq. (16))**: Under Assumptions A1, A2, and B3,
there exist normal-cone vectors `w (t + 1) ∈ Optimization.normalCone C (x (t + 1))` such that for
every `β > 0`, `‖∑ t ∈ Finset.range T, lagrangianResidual f g x lam w t‖` is bounded by
`2 κ_f + (κ_q^2 / (2β)) T + ((1 + p)β / 2) ∑ ‖x(t+1) - x(t)‖^2 +`
`((L_g + κ_q)^2 / (2β)) ∑ ‖lam(t+1)‖^2 + α D₀`. -/
theorem lagrangian_residual_bound {n p T : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α β κ_f L_g κ_q : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hC_compact : IsCompact C)
    (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 < β)
    (hκ_f : 0 ≤ κ_f) (hL_g : 0 ≤ L_g) (hκ_q : 0 ≤ κ_q)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hgrad_f0 : ‖gradient (f 0) (x 0)‖ ≤ κ_f)
    (hdiff_fT : ∀ a ∈ C, DifferentiableAt ℝ (f T) a)
    (hlip_fT : ∀ a ∈ C, ∀ b ∈ C, |f T a - f T b| ≤ κ_f * ‖a - b‖)
    (hgrad_fT_cont : ContinuousOn (fun a ↦ gradient (f T) a) C)
    (hdiff_g : ∀ t ≤ T, ∀ i : Fin p, DifferentiableAt ℝ (g i) (x t))
    (hlip_grad_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C,
      ‖gradient (g i) a - gradient (g i) b‖ ≤ L_g * ‖a - b‖)
    (hΘ₀_symm : ∀ t < T, (Θ₀ t).IsSymm)
    (hΘ_symm : ∀ t < T, ∀ i : Fin p, (Θ t i).IsSymm)
    (hΘ₀_bd : ∀ t < T, ‖Θ₀ t‖ ≤ κ_q)
    (hΘ_bd : ∀ t < T, ∀ i : Fin p, ‖Θ t i‖ ≤ κ_q) :
    ∃ w : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ t < T, w (t + 1) ∈ Optimization.normalCone C (x (t + 1))) ∧
      ‖∑ t ∈ Finset.range T, lagrangianResidual f g x lam w t‖ ≤
        2 * κ_f + κ_q ^ 2 / (2 * β) * (T : ℝ) +
          ((1 + (p : ℝ)) * β / 2) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 +
          ((L_g + κ_q) ^ 2 / (2 * β)) * ∑ t ∈ Finset.range T, ‖lam (t + 1)‖ ^ 2 +
          α * Metric.diam C := by
  let wRaw : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    match k with
    | 0 => 0
    | t + 1 =>
      -(gradient (f t) (x t) + (Θ₀ t).toEuclideanLin (x (t + 1) - x t) +
        (∑ i : Fin p,
          lam (t + 1) i • (gradient (g i) (x t) + (Θ t i).toEuclideanLin (x (t + 1) - x t))) +
        α • (x (t + 1) - x t))
  have hwRaw_mem : ∀ t < T, wRaw (t + 1) ∈ Optimization.normalCone C (x (t + 1)) := by
    intro t ht
    have hstep := (((isOPMMTrajectory_def C f g Θ₀ Θ σ α x lam).mp htraj).2.2 t)
    have hgrad := hasGradientAt_opmmSubproblemObj (f t) g hσ (hΘ₀_symm t ht)
      (hΘ_symm t ht) α (x t) (lam t) (x (t + 1))
    have hmax_eq : ∀ i : Fin p,
        max 0 (lam t i + σ * quadApprox (g i) (Θ t i) (x t) (x (t + 1))) = lam (t + 1) i := by
      intro i
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) hstep.2.2
      simpa only [posPartVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        quadApproxVec_apply] using h.symm
    have hgrad' :
        HasGradientAt (opmmSubproblemObj (f t) g (Θ₀ t) (Θ t) σ α (x t) (lam t))
          (gradient (f t) (x t) + (Θ₀ t).toEuclideanLin (x (t + 1) - x t) +
            (∑ i : Fin p,
              lam (t + 1) i •
                (gradient (g i) (x t) + (Θ t i).toEuclideanLin (x (t + 1) - x t))) +
            α • (x (t + 1) - x t)) (x (t + 1)) := by
      convert hgrad using 3
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmax_eq i]
    exact neg_grad_mem_normalCone_of_isMinOn hC hstep.1 hstep.2.1 hgrad'
  let vOrth : EuclideanSpace ℝ (Fin n) :=
    gradient (f T) (x T) - (vectorSpan ℝ C).starProjection (gradient (f T) (x T))
  have hvOrth_mem : -vOrth ∈ Optimization.normalCone C (x T) := by
    have horth : vOrth ∈ (vectorSpan ℝ C)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal (K := vectorSpan ℝ C) (gradient (f T) (x T))
    exact mem_normalCone_of_mem_orthogonal_vectorSpan (htraj.mem_C T)
      ((vectorSpan ℝ C)ᗮ.neg_mem horth)
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    if k = T then wRaw k - vOrth else wRaw k
  refine ⟨w, ?_, ?_⟩
  · intro t ht
    dsimp only [w]
    split_ifs with hEq
    · rw [sub_eq_add_neg, hEq]
      exact normalCone_add_mem (hEq ▸ hwRaw_mem t ht) hvOrth_mem
    · exact hwRaw_mem t ht
  have hLq_nn : 0 ≤ L_g + κ_q := add_nonneg hL_g hκ_q
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Finset.range_zero, Finset.sum_empty, norm_zero, Nat.cast_zero, mul_zero, add_zero]
    have hD₀ : 0 ≤ Metric.diam C :=
      (norm_nonneg (x 0 - x 0)).trans
        (norm_sub_le_diam_of_isCompact hC_compact (htraj.mem_C 0) (htraj.mem_C 0))
    exact add_nonneg (mul_nonneg (by norm_num) hκ_f) (mul_nonneg hα.le hD₀)
  have hterm_eq : ∀ t ∈ Finset.range T,
      lagrangianResidual f g x lam w t =
        (gradient (f (t + 1)) (x (t + 1)) - gradient (f t) (x t)) +
          (∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))) -
          (Θ₀ t).toEuclideanLin (x (t + 1) - x t) -
          (∑ i : Fin p, lam (t + 1) i • (Θ t i).toEuclideanLin (x (t + 1) - x t)) -
          α • (x (t + 1) - x t) -
          (if t + 1 = T then vOrth else 0) := by
    intro t _
    rw [lagrangianResidual_def]
    dsimp only [w, wRaw]
    have hsum_split :
        (∑ i : Fin p,
            lam (t + 1) i • (gradient (g i) (x t) + (Θ t i).toEuclideanLin (x (t + 1) - x t))) =
          (∑ i : Fin p, lam (t + 1) i • gradient (g i) (x t)) +
            (∑ i : Fin p, lam (t + 1) i • (Θ t i).toEuclideanLin (x (t + 1) - x t)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ smul_add _ _ _
    have hg_split :
        (∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))) =
          (∑ i : Fin p, lam (t + 1) i • gradient (g i) (x (t + 1))) -
            (∑ i : Fin p, lam (t + 1) i • gradient (g i) (x t)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ smul_sub _ _ _
    split_ifs <;> rw [hsum_split, hg_split] <;> abel
  have hsum_eq :
      ∑ t ∈ Finset.range T, lagrangianResidual f g x lam w t =
        ((vectorSpan ℝ C).starProjection (gradient (f T) (x T)) - gradient (f 0) (x 0)) +
          (∑ t ∈ Finset.range T,
            ∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))) -
          (∑ t ∈ Finset.range T, (Θ₀ t).toEuclideanLin (x (t + 1) - x t)) -
          (∑ t ∈ Finset.range T,
            ∑ i : Fin p, lam (t + 1) i • (Θ t i).toEuclideanLin (x (t + 1) - x t)) -
          α • (x T - x 0) := by
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have htele_f :
        ∑ t ∈ Finset.range T, (gradient (f (t + 1)) (x (t + 1)) - gradient (f t) (x t)) =
          gradient (f T) (x T) - gradient (f 0) (x 0) :=
      Finset.sum_range_sub (fun t ↦ gradient (f t) (x t)) T
    have htele_x : ∑ t ∈ Finset.range T, α • (x (t + 1) - x t) = α • (x T - x 0) := by
      rw [← Finset.smul_sum, Finset.sum_range_sub x T]
    have hsum_vOrth :
        ∑ t ∈ Finset.range T, (if t + 1 = T then vOrth else (0 : EuclideanSpace ℝ (Fin n))) =
          vOrth := by
      have hmem : T - 1 ∈ Finset.range T := Finset.mem_range.mpr (by omega)
      have hcongr :
          ∑ t ∈ Finset.range T,
              (if t + 1 = T then vOrth else (0 : EuclideanSpace ℝ (Fin n))) =
            ∑ t ∈ Finset.range T,
              (if t = T - 1 then vOrth else (0 : EuclideanSpace ℝ (Fin n))) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases h1 : t + 1 = T
        · have h2 : t = T - 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        · have h2 : t ≠ T - 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      rw [hcongr, Finset.sum_ite_eq' (Finset.range T) (T - 1),
        ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
    rw [htele_f, htele_x, hsum_vOrth]
    have hv_sub : gradient (f T) (x T) - vOrth =
        (vectorSpan ℝ C).starProjection (gradient (f T) (x T)) := by
      dsimp only [vOrth]; abel
    calc gradient (f T) (x T) - gradient (f 0) (x 0) +
          (∑ t ∈ Finset.range T,
            ∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))) -
          (∑ t ∈ Finset.range T, (Θ₀ t).toEuclideanLin (x (t + 1) - x t)) -
          (∑ t ∈ Finset.range T,
            ∑ i : Fin p, lam (t + 1) i • (Θ t i).toEuclideanLin (x (t + 1) - x t)) -
          α • (x T - x 0) - vOrth
        = (gradient (f T) (x T) - vOrth) - gradient (f 0) (x 0) +
          (∑ t ∈ Finset.range T,
            ∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))) -
          (∑ t ∈ Finset.range T, (Θ₀ t).toEuclideanLin (x (t + 1) - x t)) -
          (∑ t ∈ Finset.range T,
            ∑ i : Fin p, lam (t + 1) i • (Θ t i).toEuclideanLin (x (t + 1) - x t)) -
          α • (x T - x 0) := by abel
      _ = ((vectorSpan ℝ C).starProjection (gradient (f T) (x T)) - gradient (f 0) (x 0)) +
          (∑ t ∈ Finset.range T,
            ∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))) -
          (∑ t ∈ Finset.range T, (Θ₀ t).toEuclideanLin (x (t + 1) - x t)) -
          (∑ t ∈ Finset.range T,
            ∑ i : Fin p, lam (t + 1) i • (Θ t i).toEuclideanLin (x (t + 1) - x t)) -
          α • (x T - x 0) := by rw [hv_sub]
  have hfT_proj :
      ‖(vectorSpan ℝ C).starProjection (gradient (f T) (x T))‖ ≤ κ_f :=
    norm_starProjection_vectorSpan_grad_le_of_lipschitzOn hC (htraj.mem_C T) hκ_f
      (fun a ha ↦ (hdiff_fT a ha).hasGradientAt) hgrad_fT_cont hlip_fT
  have hterm1_bd :
      ‖(vectorSpan ℝ C).starProjection (gradient (f T) (x T)) - gradient (f 0) (x 0)‖ ≤
        2 * κ_f := by
    calc ‖(vectorSpan ℝ C).starProjection (gradient (f T) (x T)) - gradient (f 0) (x 0)‖
        ≤ ‖(vectorSpan ℝ C).starProjection (gradient (f T) (x T))‖ +
            ‖gradient (f 0) (x 0)‖ := norm_sub_le _ _
      _ ≤ κ_f + κ_f := add_le_add hfT_proj hgrad_f0
      _ = 2 * κ_f := by ring
  have hstep_bd : ∀ t ∈ Finset.range T,
      ‖∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))‖ +
        ‖(Θ₀ t).toEuclideanLin (x (t + 1) - x t)‖ +
        ‖∑ i : Fin p, lam (t + 1) i • (Θ t i).toEuclideanLin (x (t + 1) - x t)‖ ≤
        κ_q ^ 2 / (2 * β) + ((1 + (p : ℝ)) * β / 2) * ‖x (t + 1) - x t‖ ^ 2 +
          ((L_g + κ_q) ^ 2 / (2 * β)) * ‖lam (t + 1)‖ ^ 2 := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    have hgrad_g_sum :
        ‖∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))‖ ≤
          ∑ i : Fin p, lam (t + 1) i * (L_g * ‖x (t + 1) - x t‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (htraj.lam_nonneg (t + 1) i)]
      exact mul_le_mul_of_nonneg_left
        (hlip_grad_g i _ (htraj.mem_C (t + 1)) _ (htraj.mem_C t)) (htraj.lam_nonneg (t + 1) i)
    have hΘ₀_term :
        ‖(Θ₀ t).toEuclideanLin (x (t + 1) - x t)‖ ≤ κ_q * ‖x (t + 1) - x t‖ :=
      (norm_toEuclideanLin_le (Θ₀ t) (x (t + 1) - x t)).trans
        (mul_le_mul_of_nonneg_right (hΘ₀_bd t ht) (norm_nonneg _))
    have hΘ_g_sum :
        ‖∑ i : Fin p, lam (t + 1) i • (Θ t i).toEuclideanLin (x (t + 1) - x t)‖ ≤
          ∑ i : Fin p, lam (t + 1) i * (κ_q * ‖x (t + 1) - x t‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (htraj.lam_nonneg (t + 1) i)]
      have h1 := (norm_toEuclideanLin_le (Θ t i) (x (t + 1) - x t)).trans
        (mul_le_mul_of_nonneg_right (hΘ_bd t ht i) (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left h1 (htraj.lam_nonneg (t + 1) i)
    have hΘ₀_young :
        κ_q * ‖x (t + 1) - x t‖ ≤ κ_q ^ 2 / (2 * β) + (β / 2) * ‖x (t + 1) - x t‖ ^ 2 :=
      young_ineq_param hβ
    have hcoord_young : ∀ i : Fin p,
        lam (t + 1) i * (L_g * ‖x (t + 1) - x t‖) +
          lam (t + 1) i * (κ_q * ‖x (t + 1) - x t‖) ≤
          ((L_g + κ_q) ^ 2 / (2 * β)) * lam (t + 1) i ^ 2 + (β / 2) * ‖x (t + 1) - x t‖ ^ 2 := by
      intro i
      have hprod :
          lam (t + 1) i * (L_g * ‖x (t + 1) - x t‖) +
            lam (t + 1) i * (κ_q * ‖x (t + 1) - x t‖) =
            ((L_g + κ_q) * lam (t + 1) i) * ‖x (t + 1) - x t‖ := by ring
      rw [hprod]
      have hy := young_ineq_param (a := (L_g + κ_q) * lam (t + 1) i) (b := ‖x (t + 1) - x t‖) hβ
      have hsq : ((L_g + κ_q) * lam (t + 1) i) ^ 2 / (2 * β) =
          ((L_g + κ_q) ^ 2 / (2 * β)) * lam (t + 1) i ^ 2 := by ring
      linarith
    have hsum_coord :
        (∑ i : Fin p,
            (((L_g + κ_q) ^ 2 / (2 * β)) * lam (t + 1) i ^ 2 + (β / 2) * ‖x (t + 1) - x t‖ ^ 2)) =
          ((L_g + κ_q) ^ 2 / (2 * β)) * ‖lam (t + 1)‖ ^ 2 +
            ((p : ℝ) * β / 2) * ‖x (t + 1) - x t‖ ^ 2 := by
      have hlam_sq : ‖lam (t + 1)‖ ^ 2 = ∑ i : Fin p, lam (t + 1) i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hlam_sq]
      ring
    have hsum_young := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord_young i
    rw [Finset.sum_add_distrib, hsum_coord] at hsum_young
    linarith
  have htri :
      ‖∑ t ∈ Finset.range T, lagrangianResidual f g x lam w t‖ ≤
        ‖(vectorSpan ℝ C).starProjection (gradient (f T) (x T)) - gradient (f 0) (x 0)‖ +
          (∑ t ∈ Finset.range T,
            (‖∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))‖ +
              ‖(Θ₀ t).toEuclideanLin (x (t + 1) - x t)‖ +
              ‖∑ i : Fin p, lam (t + 1) i • (Θ t i).toEuclideanLin (x (t + 1) - x t)‖)) +
          ‖α • (x T - x 0)‖ := by
    rw [hsum_eq]
    have h1 := norm_sub_le
      (((vectorSpan ℝ C).starProjection (gradient (f T) (x T)) - gradient (f 0) (x 0)) +
        (∑ t ∈ Finset.range T,
          ∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))) -
        (∑ t ∈ Finset.range T, (Θ₀ t).toEuclideanLin (x (t + 1) - x t)) -
        (∑ t ∈ Finset.range T,
          ∑ i : Fin p, lam (t + 1) i • (Θ t i).toEuclideanLin (x (t + 1) - x t)))
      (α • (x T - x 0))
    have h2 := norm_sub_le
      (((vectorSpan ℝ C).starProjection (gradient (f T) (x T)) - gradient (f 0) (x 0)) +
        (∑ t ∈ Finset.range T,
          ∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))) -
        (∑ t ∈ Finset.range T, (Θ₀ t).toEuclideanLin (x (t + 1) - x t)))
      (∑ t ∈ Finset.range T,
        ∑ i : Fin p, lam (t + 1) i • (Θ t i).toEuclideanLin (x (t + 1) - x t))
    have h3 := norm_sub_le
      (((vectorSpan ℝ C).starProjection (gradient (f T) (x T)) - gradient (f 0) (x 0)) +
        (∑ t ∈ Finset.range T,
          ∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))))
      (∑ t ∈ Finset.range T, (Θ₀ t).toEuclideanLin (x (t + 1) - x t))
    have h4 := norm_add_le
      ((vectorSpan ℝ C).starProjection (gradient (f T) (x T)) - gradient (f 0) (x 0))
      (∑ t ∈ Finset.range T,
        ∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t)))
    have hs1 := norm_sum_le (Finset.range T) fun t ↦
      ∑ i : Fin p, lam (t + 1) i • (gradient (g i) (x (t + 1)) - gradient (g i) (x t))
    have hs2 := norm_sum_le (Finset.range T) fun t ↦ (Θ₀ t).toEuclideanLin (x (t + 1) - x t)
    have hs3 := norm_sum_le (Finset.range T) fun t ↦
      ∑ i : Fin p, lam (t + 1) i • (Θ t i).toEuclideanLin (x (t + 1) - x t)
    simp only [Finset.sum_add_distrib]
    linarith
  have hsum_steps := Finset.sum_le_sum hstep_bd
  simp only [Finset.sum_add_distrib] at htri
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_steps
  have hprox_bd : ‖α • (x T - x 0)‖ ≤ α * Metric.diam C := by
    rw [norm_smul, Real.norm_of_nonneg hα.le]
    exact mul_le_mul_of_nonneg_left
      (norm_sub_le_diam_of_isCompact hC_compact (htraj.mem_C T) (htraj.mem_C 0)) hα.le
  have hLq_sq_nn : 0 ≤ (L_g + κ_q) ^ 2 / (2 * β) :=
    div_nonneg (by simpa only [sq] using mul_nonneg hLq_nn hLq_nn) (by positivity)
  have hcomm : (T : ℝ) * (κ_q ^ 2 / (2 * β)) = κ_q ^ 2 / (2 * β) * (T : ℝ) := mul_comm _ _
  linarith [hLq_sq_nn]

/-- Corollary of `lagrangian_residual_bound` when `interior C` is nonempty: the initial gradient
bound `‖gradient (f 0) (x 0)‖ ≤ κ_f` follows automatically from Lipschitz continuity of `f 0` on
`C`. -/
theorem lagrangian_residual_bound_of_interior_nonempty {n p T : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α β κ_f L_g κ_q : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hC_compact : IsCompact C) (hC_int : (interior C).Nonempty)
    (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 < β)
    (hκ_f : 0 ≤ κ_f) (hL_g : 0 ≤ L_g) (hκ_q : 0 ≤ κ_q)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_f : ∀ t ≤ T, ∀ a ∈ C, DifferentiableAt ℝ (f t) a)
    (hlip_f : ∀ t ≤ T, ∀ a ∈ C, ∀ b ∈ C, |f t a - f t b| ≤ κ_f * ‖a - b‖)
    (hgrad_f_cont : ∀ t ≤ T, ContinuousOn (fun a ↦ gradient (f t) a) C)
    (hdiff_g : ∀ t ≤ T, ∀ i : Fin p, DifferentiableAt ℝ (g i) (x t))
    (hlip_grad_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C,
      ‖gradient (g i) a - gradient (g i) b‖ ≤ L_g * ‖a - b‖)
    (hΘ₀_symm : ∀ t < T, (Θ₀ t).IsSymm)
    (hΘ_symm : ∀ t < T, ∀ i : Fin p, (Θ t i).IsSymm)
    (hΘ₀_bd : ∀ t < T, ‖Θ₀ t‖ ≤ κ_q)
    (hΘ_bd : ∀ t < T, ∀ i : Fin p, ‖Θ t i‖ ≤ κ_q) :
    ∃ w : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ t < T, w (t + 1) ∈ Optimization.normalCone C (x (t + 1))) ∧
      ‖∑ t ∈ Finset.range T, lagrangianResidual f g x lam w t‖ ≤
        2 * κ_f + κ_q ^ 2 / (2 * β) * (T : ℝ) +
          ((1 + (p : ℝ)) * β / 2) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 +
          ((L_g + κ_q) ^ 2 / (2 * β)) * ∑ t ∈ Finset.range T, ‖lam (t + 1)‖ ^ 2 +
          α * Metric.diam C := by
  have hspan : vectorSpan ℝ C = ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hC_int
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hx₀C : x₀ ∈ C := interior_subset hx₀
    rw [eq_top_iff]
    intro v _
    by_cases hv : v = 0
    · subst hv; exact Submodule.zero_mem _
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set t : ℝ := (ε / 2) / ‖v‖
      have ht_pos : 0 < t := by positivity
      have hmem_ball : x₀ + t • v ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        dsimp only [t]
        rw [div_mul_cancel₀ _ hnorm_pos.ne']
        linarith
      have hmem_C : x₀ + t • v ∈ C := interior_subset (hball hmem_ball)
      have hvsub : (x₀ + t • v) -ᵥ x₀ ∈ vectorSpan ℝ C := vsub_mem_vectorSpan ℝ hmem_C hx₀C
      rw [vsub_eq_sub, add_sub_cancel_left] at hvsub
      have hsmul := (vectorSpan ℝ C).smul_mem t⁻¹ hvsub
      rwa [inv_smul_smul₀ ht_pos.ne'] at hsmul
  have hproj0 := norm_starProjection_vectorSpan_grad_le_of_lipschitzOn hC (htraj.mem_C 0) hκ_f
    (fun a ha ↦ (hdiff_f 0 (Nat.zero_le T) a ha).hasGradientAt)
    (hgrad_f_cont 0 (Nat.zero_le T)) (hlip_f 0 (Nat.zero_le T))
  rw [hspan, Submodule.starProjection_top, ContinuousLinearMap.coe_id', id_eq] at hproj0
  exact lagrangian_residual_bound hC hC_compact hσ hα hβ hκ_f hL_g hκ_q htraj hproj0
    (hdiff_f T le_rfl) (hlip_f T le_rfl) (hgrad_f_cont T le_rfl)
    hdiff_g hlip_grad_g hΘ₀_symm hΘ_symm hΘ₀_bd hΘ_bd

/-! ### Theorem 9: Finite-horizon and asymptotic regret bounds -/

private lemma comp_residual_step_le {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α κ_g L_g κ_q ν_g : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin p)} {t : ℕ}
    (hp : 0 < p) (hC : Convex ℝ C) (hC_compact : IsCompact C)
    (hσ : 0 < σ) (hκ_g : 0 ≤ κ_g) (hκ_q : 0 ≤ κ_q)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_g : ∀ i : Fin p, ∀ a ∈ C, DifferentiableAt ℝ (g i) a)
    (hlip_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖)
    (hlip_grad_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C,
      ‖gradient (g i) a - gradient (g i) b‖ ≤ L_g * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hΘ_bd : ∀ i : Fin p, ‖Θ t i‖ ≤ κ_q) :
    ‖lam (t + 1) - posPartVec (lam (t + 1) + σ • constraintVec g (x (t + 1)))‖ ≤
      beta0 p ν_g κ_g κ_q (Metric.diam C) * σ +
        (Real.sqrt p * (L_g + κ_q) * σ / 2) * ‖x (t + 1) - x t‖ ^ 2 := by
  have hupd := (((isOPMMTrajectory_def C f g Θ₀ Θ σ α x lam).mp htraj).2.2 t).2.2
  have hlam_diff := norm_lam_sub_le hC hC_compact hσ hκ_g hκ_q htraj
    (fun i ↦ hdiff_g i (x t) (htraj.mem_C t)) hlip_g hg_bd hΘ_bd
  have hcoord : ∀ i : Fin p,
      |constraintVec g (x (t + 1)) i - quadApproxVec g (Θ t) (x t) (x (t + 1)) i| ≤
        ((L_g + κ_q) / 2) * ‖x (t + 1) - x t‖ ^ 2 := by
    intro i
    simp only [constraintVec_apply, quadApproxVec_apply, quadApprox_def]
    have hsplit :
        g i (x (t + 1)) -
            (g i (x t) + ⟪gradient (g i) (x t), x (t + 1) - x t⟫_ℝ +
              (1 / 2 : ℝ) * ⟪(Θ t i).toEuclideanLin (x (t + 1) - x t), x (t + 1) - x t⟫_ℝ) =
          (g i (x (t + 1)) - g i (x t) - ⟪gradient (g i) (x t), x (t + 1) - x t⟫_ℝ) -
            (1 / 2 : ℝ) * ⟪(Θ t i).toEuclideanLin (x (t + 1) - x t), x (t + 1) - x t⟫_ℝ := by
      ring
    rw [hsplit]
    have h1 := abs_sub_sub_inner_le_of_lipschitzGradOn hC (htraj.mem_C t) (htraj.mem_C (t + 1))
      (fun z hz ↦ (hdiff_g i z hz).hasGradientAt) (hlip_grad_g i)
    have h2 :
        |(1 / 2 : ℝ) * ⟪(Θ t i).toEuclideanLin (x (t + 1) - x t), x (t + 1) - x t⟫_ℝ| ≤
          (κ_q / 2) * ‖x (t + 1) - x t‖ ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hlin := abs_inner_toEuclideanLin_le (Θ t i) (x (t + 1) - x t) (x (t + 1) - x t)
      have hsq : ‖Θ t i‖ * ‖x (t + 1) - x t‖ * ‖x (t + 1) - x t‖ =
          ‖Θ t i‖ * ‖x (t + 1) - x t‖ ^ 2 := by ring
      rw [hsq] at hlin
      have hbd := mul_le_mul_of_nonneg_right (hΘ_bd i) (sq_nonneg ‖x (t + 1) - x t‖)
      linarith
    have htri := abs_sub
      (g i (x (t + 1)) - g i (x t) - ⟪gradient (g i) (x t), x (t + 1) - x t⟫_ℝ)
      ((1 / 2 : ℝ) * ⟪(Θ t i).toEuclideanLin (x (t + 1) - x t), x (t + 1) - x t⟫_ℝ)
    linarith
  have hM_nn : 0 ≤ ((L_g + κ_q) / 2) * ‖x (t + 1) - x t‖ ^ 2 := by
    by_cases hne : ‖x (t + 1) - x t‖ = 0
    · rw [hne]; norm_num
    · have hpos : 0 < ‖x (t + 1) - x t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have h1 := hlip_grad_g ⟨0, hp⟩ (x (t + 1)) (htraj.mem_C (t + 1)) (x t) (htraj.mem_C t)
      have hL : 0 ≤ L_g :=
        nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) hpos
      positivity
  have hdiff_gq :
      ‖constraintVec g (x (t + 1)) - quadApproxVec g (Θ t) (x t) (x (t + 1))‖ ≤
        (Real.sqrt p * (L_g + κ_q) / 2) * ‖x (t + 1) - x t‖ ^ 2 := by
    set M := ((L_g + κ_q) / 2) * ‖x (t + 1) - x t‖ ^ 2
    have hsq :
        ‖constraintVec g (x (t + 1)) - quadApproxVec g (Θ t) (x t) (x (t + 1))‖ ^ 2 ≤
          (Real.sqrt p * M) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      have hsum : (p : ℝ) * M ^ 2 = ∑ _i : Fin p, M ^ 2 := by simp
      rw [hsum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    have h1 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM_nn)).mp hsq
    calc ‖constraintVec g (x (t + 1)) - quadApproxVec g (Θ t) (x t) (x (t + 1))‖
        ≤ Real.sqrt p * M := h1
      _ = (Real.sqrt p * (L_g + κ_q) / 2) * ‖x (t + 1) - x t‖ ^ 2 := by dsimp only [M]; ring
  calc ‖lam (t + 1) - posPartVec (lam (t + 1) + σ • constraintVec g (x (t + 1)))‖
      = ‖posPartVec (lam t + σ • quadApproxVec g (Θ t) (x t) (x (t + 1))) -
          posPartVec (lam (t + 1) + σ • constraintVec g (x (t + 1)))‖ := by rw [hupd]
    _ ≤ ‖(lam t + σ • quadApproxVec g (Θ t) (x t) (x (t + 1))) -
          (lam (t + 1) + σ • constraintVec g (x (t + 1)))‖ :=
        norm_posPartVec_sub_posPartVec_le _ _
    _ = ‖(lam t - lam (t + 1)) +
          σ • (quadApproxVec g (Θ t) (x t) (x (t + 1)) - constraintVec g (x (t + 1)))‖ := by
        congr 1; rw [smul_sub]; abel
    _ ≤ ‖lam t - lam (t + 1)‖ +
          ‖σ • (quadApproxVec g (Θ t) (x t) (x (t + 1)) - constraintVec g (x (t + 1)))‖ :=
        norm_add_le _ _
    _ = ‖lam (t + 1) - lam t‖ +
          σ * ‖constraintVec g (x (t + 1)) - quadApproxVec g (Θ t) (x t) (x (t + 1))‖ := by
        rw [norm_sub_rev (lam t), norm_smul, Real.norm_of_nonneg hσ.le,
          norm_sub_rev (quadApproxVec _ _ _ _)]
    _ ≤ σ * beta0 p ν_g κ_g κ_q (Metric.diam C) +
          σ * ((Real.sqrt p * (L_g + κ_q) / 2) * ‖x (t + 1) - x t‖ ^ 2) :=
        add_le_add hlam_diff (mul_le_mul_of_nonneg_left hdiff_gq hσ.le)
    _ = beta0 p ν_g κ_g κ_q (Metric.diam C) * σ +
          (Real.sqrt p * (L_g + κ_q) * σ / 2) * ‖x (t + 1) - x t‖ ^ 2 := by ring

/-- **Theorem 9 (explicit finite-horizon form)**: Under Assumptions A1–B4,
for any horizon `T ≥ 1` with step sizes `σ = T^(-1/4)` and `α = T^(1/4)`, the OPMM trajectory
satisfies explicit finite-`T` bounds on:
1. the average Lagrangian residual `‖(1 / T) • ∑_{t=0}^{T-1} H_t‖`,
2. the average constraint violation `(1 / T) ∑_{t=0}^{T-1} g_i(x^t)` for each `i`, and
3. the average complementarity residual
   `(1 / T) ∑_{t=0}^{T-1} ‖λ^{t+1} - [λ^{t+1} + σ g(x^{t+1})]_+‖`. -/
theorem regret_opmm_finite {n p T : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} {σ α ε₀ κ_f κ_g κ_q L_g ν_g : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hp : 0 < p) (hT : 0 < T)
    (hσ : σ = (T : ℝ) ^ (-(1 / 4 : ℝ))) (hα : α = (T : ℝ) ^ ((1 / 4 : ℝ)))
    (hC : Convex ℝ C) (hC_compact : IsCompact C) (hε₀ : 0 < ε₀)
    (hκ_f : 0 ≤ κ_f) (hκ_g : 0 ≤ κ_g) (hκ_q : 0 ≤ κ_q) (hL_g : 0 ≤ L_g)
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam)
    (hdiff_f : ∀ l : ℕ, ∀ a ∈ C, DifferentiableAt ℝ (f l) a)
    (hgrad_f0 : ‖gradient (f 0) (x 0)‖ ≤ κ_f)
    (hlip_f : ∀ l : ℕ, ∀ a ∈ C, ∀ b ∈ C, |f l a - f l b| ≤ κ_f * ‖a - b‖)
    (hgrad_fT_cont : ContinuousOn (fun a ↦ gradient (f T) a) C)
    (hdiff_g : ∀ _l : ℕ, ∀ i : Fin p, ∀ a ∈ C, DifferentiableAt ℝ (g i) a)
    (hlip_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖)
    (hlip_grad_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C,
      ‖gradient (g i) a - gradient (g i) b‖ ≤ L_g * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hxHat : xHat ∈ C) (hslater : ∀ i : Fin p, g i xHat ≤ -ε₀)
    (hΘ₀_symm : ∀ l : ℕ, (Θ₀ l).IsSymm)
    (hΘ_symm : ∀ l : ℕ, ∀ i : Fin p, (Θ l i).IsSymm)
    (hpsd : ∀ l : ℕ, (Θ₀ l).PosSemidef)
    (hq : ∀ l : ℕ, ∀ i : Fin p, quadApprox (g i) (Θ l i) (x l) xHat ≤ g i xHat)
    (hΘ₀_bd : ∀ l : ℕ, ‖Θ₀ l‖ ≤ κ_q)
    (hΘ_bd : ∀ l : ℕ, ∀ i : Fin p, ‖Θ l i‖ ≤ κ_q)
    (hconv : ∀ l : ℕ,
      ConvexOn ℝ C (fun y ↦ augLagrangian (f l) g (Θ₀ l) (Θ l) σ (x l) y (lam l))) :
    let D₀ := Metric.diam C
    let K_psi := kappa0 ε₀ κ_f κ_q D₀ + kappa1 ε₀ D₀ + kappa3 p ε₀ ν_g κ_g κ_q D₀
    let K_lam := K_psi + (kappa2 p ε₀ ν_g κ_g κ_q D₀ + kappa3 p ε₀ ν_g κ_g κ_q D₀) *
      (T : ℝ) ^ (-(1 / 4 : ℝ))
    (∃ w : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ t < T, w (t + 1) ∈ Optimization.normalCone C (x (t + 1))) ∧
      ‖(1 / (T : ℝ)) • ∑ t ∈ Finset.range T, lagrangianResidual f g x lam w t‖ ≤
        (2 * κ_f) / (T : ℝ) + (κ_q ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) +
          2 * (1 + (p : ℝ)) * (T : ℝ) ^ (-(1 / 8 : ℝ)) *
            (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
              (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
          ((L_g + κ_q) ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) * K_lam ^ 2 +
          D₀ * (T : ℝ) ^ (-(3 / 4 : ℝ))) ∧
    (∀ i : Fin p,
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, g i (x t) ≤
        K_lam * (T : ℝ) ^ (-(3 / 4 : ℝ)) + κ_g ^ 2 * (T : ℝ) ^ (-(1 / 8 : ℝ)) +
          ((T : ℝ) ^ (-(1 / 8 : ℝ)) + 2 * κ_q * (T : ℝ) ^ (-(1 / 4 : ℝ))) *
            (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
              (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)))) ∧
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ‖lam (t + 1) - posPartVec (lam (t + 1) + σ • constraintVec g (x (t + 1)))‖ ≤
      beta0 p ν_g κ_g κ_q D₀ * (T : ℝ) ^ (-(1 / 4 : ℝ)) +
        2 * Real.sqrt p * (L_g + κ_q) * (T : ℝ) ^ (-(1 / 2 : ℝ)) *
          (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
            (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)))) := by
  intro D₀ K_psi K_lam
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hσ_pos : 0 < σ := hσ ▸ Real.rpow_pos_of_pos hT_pos _
  have hα_pos : 0 < α := hα ▸ Real.rpow_pos_of_pos hT_pos _
  have hε₀_le : ε₀ ≤ ν_g := eps0_le_nu_g hp hxHat hg_bd hε₀.le hslater
  have hν_g : 0 ≤ ν_g := le_trans hε₀.le hε₀_le
  have hlam_bd : ∀ t : ℕ, ‖lam t‖ ≤ K_lam :=
    norm_lam_le_uniform_rpow hp hT hσ hα hC hC_compact hε₀ hκ_f hκ_g hκ_q htraj
      (fun l ↦ hdiff_f l (x l) (htraj.mem_C l))
      (fun l i ↦ hdiff_g l i (x l) (htraj.mem_C l))
      hlip_f hlip_g hg_bd hxHat hslater hpsd hq hΘ₀_bd hΘ_bd hconv
  have hK_lam_nn : 0 ≤ K_lam := (norm_nonneg (lam 0)).trans (hlam_bd 0)
  have hstep_sum :
      ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 ≤
        4 * (T : ℝ) ^ ((3 / 4 : ℝ)) *
          (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
            (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by
    have h1 := sum_step_norm_sq_le (T := T) hC hσ_pos hα_pos htraj
      (fun l _ ↦ hdiff_f l (x l) (htraj.mem_C l)) (fun l _ ↦ hlip_f l) hg_bd (fun l _ ↦ hpsd l)
    have hsum_lam : ∑ t ∈ Finset.range T, ‖lam t‖ ≤ (T : ℝ) * K_lam := by
      calc ∑ t ∈ Finset.range T, ‖lam t‖
          ≤ ∑ _t ∈ Finset.range T, K_lam := Finset.sum_le_sum fun t _ ↦ hlam_bd t
        _ = (T : ℝ) * K_lam := by simp [Finset.sum_const, nsmul_eq_mul]
    have h4α : 4 / α = 4 * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [hα, div_eq_mul_inv, ← Real.rpow_neg hT_pos.le]
    have hTα : (T : ℝ) / α = (T : ℝ) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [hα, div_eq_mul_inv, ← Real.rpow_neg hT_pos.le]
    have h4αT : (4 * (T : ℝ) ^ (-(1 / 4 : ℝ))) * (T : ℝ) = 4 * (T : ℝ) ^ ((3 / 4 : ℝ)) := by
      calc (4 * (T : ℝ) ^ (-(1 / 4 : ℝ))) * (T : ℝ)
          = 4 * ((T : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 4 * (T : ℝ) ^ ((3 / 4 : ℝ)) := by rw [← Real.rpow_add hT_pos]; congr 2; norm_num
    have hinner :
        (T : ℝ) / α * κ_f ^ 2 + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
            (σ / 2) * ν_g ^ 2 * (T : ℝ) ≤
          (T : ℝ) *
            (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
              (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by
      rw [hTα, hσ]
      have h2 : ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ ≤ ν_g * ((T : ℝ) * K_lam) :=
        mul_le_mul_of_nonneg_left hsum_lam hν_g
      linarith
    calc ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2
        ≤ (4 / α) * ((T : ℝ) / α * κ_f ^ 2 + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
            (σ / 2) * ν_g ^ 2 * (T : ℝ)) := h1
      _ ≤ (4 * (T : ℝ) ^ (-(1 / 4 : ℝ))) * ((T : ℝ) *
            (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
              (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)))) := by
          rw [h4α]
          exact mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = ((4 * (T : ℝ) ^ (-(1 / 4 : ℝ))) * (T : ℝ)) *
            (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
              (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
      _ = 4 * (T : ℝ) ^ ((3 / 4 : ℝ)) *
            (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
              (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [h4αT]
  refine ⟨?_, ?_, ?_⟩
  · -- Part (i): Lagrangian residual regret
    set β : ℝ := (T : ℝ) ^ ((1 / 8 : ℝ))
    have hβ_pos : 0 < β := Real.rpow_pos_of_pos hT_pos _
    obtain ⟨w, hw_cone, hkkt⟩ := lagrangian_residual_bound (T := T) hC hC_compact hσ_pos hα_pos
      hβ_pos hκ_f hL_g hκ_q htraj hgrad_f0 (hdiff_f T) (hlip_f T) hgrad_fT_cont
      (fun l _ i ↦ hdiff_g l i (x l) (htraj.mem_C l)) hlip_grad_g
      (fun l _ ↦ hΘ₀_symm l) (fun l _ ↦ hΘ_symm l) (fun l _ ↦ hΘ₀_bd l) (fun l _ ↦ hΘ_bd l)
    refine ⟨w, hw_cone, ?_⟩
    have hsum_lam_sq : ∑ t ∈ Finset.range T, ‖lam (t + 1)‖ ^ 2 ≤ (T : ℝ) * K_lam ^ 2 := by
      calc ∑ t ∈ Finset.range T, ‖lam (t + 1)‖ ^ 2
          ≤ ∑ _t ∈ Finset.range T, K_lam ^ 2 :=
            Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hlam_bd (t + 1)) 2
        _ = (T : ℝ) * K_lam ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))]
    have hscaled := mul_le_mul_of_nonneg_left hkkt (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
    have h1β : 1 / (2 * β) = (1 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hT_pos.le]; ring
    have h2β : ((L_g + κ_q) ^ 2 / (2 * β)) * ((T : ℝ) * K_lam ^ 2) =
        (T : ℝ) * (((L_g + κ_q) ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) * K_lam ^ 2) := by
      calc ((L_g + κ_q) ^ 2 / (2 * β)) * ((T : ℝ) * K_lam ^ 2)
          = (L_g + κ_q) ^ 2 * (1 / (2 * β)) * ((T : ℝ) * K_lam ^ 2) := by ring
        _ = (T : ℝ) * (((L_g + κ_q) ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) * K_lam ^ 2) := by
            rw [h1β]; ring
    have h3β :
        (((1 + (p : ℝ)) * β / 2) *
            (4 * (T : ℝ) ^ ((3 / 4 : ℝ)) *
              (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))))) =
          (T : ℝ) * (2 * (1 + (p : ℝ)) * (T : ℝ) ^ (-(1 / 8 : ℝ)) *
            (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
              (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)))) := by
      have hrpow : β * (T : ℝ) ^ ((3 / 4 : ℝ)) = (T : ℝ) * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by
        calc β * (T : ℝ) ^ ((3 / 4 : ℝ))
            = (T : ℝ) ^ ((1 / 8 : ℝ) + (3 / 4 : ℝ)) := by
                dsimp only [β]; rw [← Real.rpow_add hT_pos]
          _ = (T : ℝ) ^ ((1 : ℝ) + (-(1 / 8 : ℝ))) := by congr 1; norm_num
          _ = (T : ℝ) * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [Real.rpow_add hT_pos, Real.rpow_one]
      calc ((1 + (p : ℝ)) * β / 2) *
              (4 * (T : ℝ) ^ ((3 / 4 : ℝ)) *
                (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                  (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))))
          = 2 * (1 + (p : ℝ)) * (β * (T : ℝ) ^ ((3 / 4 : ℝ))) *
              (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
        _ = 2 * (1 + (p : ℝ)) * ((T : ℝ) * (T : ℝ) ^ (-(1 / 8 : ℝ))) *
              (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [hrpow]
        _ = (T : ℝ) * (2 * (1 + (p : ℝ)) * (T : ℝ) ^ (-(1 / 8 : ℝ)) *
              (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)))) := by ring
    have h4α : α * D₀ = (T : ℝ) * (D₀ * (T : ℝ) ^ (-(3 / 4 : ℝ))) := by
      have hrpow : (T : ℝ) ^ ((1 / 4 : ℝ)) = (T : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc (T : ℝ) ^ ((1 / 4 : ℝ))
            = (T : ℝ) ^ ((1 : ℝ) + (-(3 / 4 : ℝ))) := by congr 1; norm_num
          _ = (T : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_add hT_pos, Real.rpow_one]
      rw [hα, hrpow]; ring
    have hstep_scaled := mul_le_mul_of_nonneg_left hstep_sum
      (by positivity : (0 : ℝ) ≤ (1 + (p : ℝ)) * β / 2)
    have hlam_scaled := mul_le_mul_of_nonneg_left hsum_lam_sq
      (by positivity : (0 : ℝ) ≤ (L_g + κ_q) ^ 2 / (2 * β))
    have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have hrhs_combined :
        2 * κ_f + κ_q ^ 2 / (2 * β) * (T : ℝ) +
            ((1 + (p : ℝ)) * β / 2) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 +
            ((L_g + κ_q) ^ 2 / (2 * β)) * ∑ t ∈ Finset.range T, ‖lam (t + 1)‖ ^ 2 +
            α * D₀ ≤
          2 * κ_f + (T : ℝ) *
            ((κ_q ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) +
              2 * (1 + (p : ℝ)) * (T : ℝ) ^ (-(1 / 8 : ℝ)) *
                (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                  (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
              ((L_g + κ_q) ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) * K_lam ^ 2 +
              D₀ * (T : ℝ) ^ (-(3 / 4 : ℝ))) := by
      have hk_term : κ_q ^ 2 / (2 * β) * (T : ℝ) =
          (T : ℝ) * ((κ_q ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ))) := by
        calc κ_q ^ 2 / (2 * β) * (T : ℝ) = κ_q ^ 2 * (1 / (2 * β)) * (T : ℝ) := by ring
          _ = (T : ℝ) * ((κ_q ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ))) := by rw [h1β]; ring
      linarith
    have hmul_rhs := mul_le_mul_of_nonneg_left hrhs_combined (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
    have hsimp :
        (1 / (T : ℝ)) *
            (2 * κ_f + (T : ℝ) *
              ((κ_q ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) +
                2 * (1 + (p : ℝ)) * (T : ℝ) ^ (-(1 / 8 : ℝ)) *
                  (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                    (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
                ((L_g + κ_q) ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) * K_lam ^ 2 +
                D₀ * (T : ℝ) ^ (-(3 / 4 : ℝ)))) =
          (2 * κ_f) / (T : ℝ) + (κ_q ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) +
            2 * (1 + (p : ℝ)) * (T : ℝ) ^ (-(1 / 8 : ℝ)) *
              (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
            ((L_g + κ_q) ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) * K_lam ^ 2 +
            D₀ * (T : ℝ) ^ (-(3 / 4 : ℝ)) := by
      field_simp [hTne]; ring
    linarith
  · -- Part (ii): Constraint violation regret
    intro i
    set γ : ℝ := (T : ℝ) ^ (-(1 / 8 : ℝ))
    have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hT_pos _
    have hcomb := sum_constraint_le_combined (T := T) hC hσ_pos hα_pos hγ_pos htraj i
      (fun l _ ↦ hdiff_f l (x l) (htraj.mem_C l))
      (fun l _ ↦ hdiff_g l i (x l) (htraj.mem_C l))
      (fun l _ ↦ hlip_f l) (hlip_g i) hg_bd (fun l _ ↦ hpsd l) (fun l _ ↦ hΘ_bd l i)
    have hlamT_i : lam T i ≤ K_lam := by
      have hi_le : lam T i ≤ ‖lam T‖ := by
        simpa only [Real.norm_eq_abs] using
          (le_abs_self (lam T i)).trans (PiLp.norm_apply_le (lam T) i)
      exact hi_le.trans (hlam_bd T)
    have hsum_lam : ∑ t ∈ Finset.range T, ‖lam t‖ ≤ (T : ℝ) * K_lam := by
      calc ∑ t ∈ Finset.range T, ‖lam t‖
          ≤ ∑ _t ∈ Finset.range T, K_lam := Finset.sum_le_sum fun t _ ↦ hlam_bd t
        _ = (T : ℝ) * K_lam := by simp [Finset.sum_const, nsmul_eq_mul]
    have hscaled := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
    have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have h1_term : (1 / (T : ℝ)) * ((1 / σ) * lam T i) ≤ K_lam * (T : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hcoef : (1 / (T : ℝ)) * (1 / σ) = (T : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc (1 / (T : ℝ)) * (1 / σ)
            = (T : ℝ) ^ (-(1 : ℝ)) * (T : ℝ) ^ ((1 / 4 : ℝ)) := by
                rw [hσ, one_div, Real.rpow_neg_one, one_div, ← Real.rpow_neg hT_pos.le, neg_neg]
          _ = (T : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      calc (1 / (T : ℝ)) * ((1 / σ) * lam T i)
          = ((1 / (T : ℝ)) * (1 / σ)) * lam T i := by ring
        _ ≤ ((1 / (T : ℝ)) * (1 / σ)) * K_lam :=
            mul_le_mul_of_nonneg_left hlamT_i (by positivity)
        _ = K_lam * (T : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [hcoef]; ring
    have h2_term :
        (1 / (T : ℝ)) * (γ * κ_g ^ 2 * (T : ℝ)) = κ_g ^ 2 * (T : ℝ) ^ (-(1 / 8 : ℝ)) := by
      dsimp only [γ]; field_simp [hTne]
    have h3_coef :
        (1 / (T : ℝ)) * ((1 / α) * (1 / γ + 2 * κ_q) * (T : ℝ)) =
          (T : ℝ) ^ (-(1 / 8 : ℝ)) + 2 * κ_q * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hcancel : (1 / (T : ℝ)) * ((1 / α) * (1 / γ + 2 * κ_q) * (T : ℝ)) =
          (1 / α) * (1 / γ) + 2 * κ_q * (1 / α) := by
        field_simp [hTne]
      have h1α : 1 / α = (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [hα, one_div, ← Real.rpow_neg hT_pos.le]
      have h1γ : 1 / γ = (T : ℝ) ^ ((1 / 8 : ℝ)) := by
        dsimp only [γ]; rw [one_div, ← Real.rpow_neg hT_pos.le]; congr 1; norm_num
      rw [hcancel, h1α, h1γ, ← Real.rpow_add hT_pos]
      congr 2; norm_num
    have h3_inner :
        κ_f ^ 2 / α * (T : ℝ) + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
            (σ / 2) * ν_g ^ 2 * (T : ℝ) ≤
          (T : ℝ) *
            (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
              (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by
      have h1α : κ_f ^ 2 / α = κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [hα, div_eq_mul_inv, ← Real.rpow_neg hT_pos.le]
      rw [h1α, hσ]
      have h2 := mul_le_mul_of_nonneg_left hsum_lam hν_g
      linarith
    have h3_term :
        (1 / (T : ℝ)) *
            ((1 / α) * (1 / γ + 2 * κ_q) *
              (κ_f ^ 2 / α * (T : ℝ) + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
                (σ / 2) * ν_g ^ 2 * (T : ℝ))) ≤
          ((T : ℝ) ^ (-(1 / 8 : ℝ)) + 2 * κ_q * (T : ℝ) ^ (-(1 / 4 : ℝ))) *
            (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
              (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by
      have hnonneg : 0 ≤ (1 / (T : ℝ)) * ((1 / α) * (1 / γ + 2 * κ_q)) := by positivity
      calc (1 / (T : ℝ)) *
              ((1 / α) * (1 / γ + 2 * κ_q) *
                (κ_f ^ 2 / α * (T : ℝ) + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
                  (σ / 2) * ν_g ^ 2 * (T : ℝ)))
          = ((1 / (T : ℝ)) * ((1 / α) * (1 / γ + 2 * κ_q))) *
              (κ_f ^ 2 / α * (T : ℝ) + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
                (σ / 2) * ν_g ^ 2 * (T : ℝ)) := by ring
        _ ≤ ((1 / (T : ℝ)) * ((1 / α) * (1 / γ + 2 * κ_q))) *
              ((T : ℝ) *
                (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                  (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left h3_inner hnonneg
        _ = ((1 / (T : ℝ)) * ((1 / α) * (1 / γ + 2 * κ_q) * (T : ℝ))) *
              (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
        _ = ((T : ℝ) ^ (-(1 / 8 : ℝ)) + 2 * κ_q * (T : ℝ) ^ (-(1 / 4 : ℝ))) *
              (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [h3_coef]
    have hdist :
        (1 / (T : ℝ)) *
            ((1 / σ) * lam T i + γ * κ_g ^ 2 * (T : ℝ) +
              (1 / α) * (1 / γ + 2 * κ_q) *
                (κ_f ^ 2 / α * (T : ℝ) + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
                  (σ / 2) * ν_g ^ 2 * (T : ℝ))) =
          (1 / (T : ℝ)) * ((1 / σ) * lam T i) +
            (1 / (T : ℝ)) * (γ * κ_g ^ 2 * (T : ℝ)) +
            (1 / (T : ℝ)) *
              ((1 / α) * (1 / γ + 2 * κ_q) *
                (κ_f ^ 2 / α * (T : ℝ) + ν_g * ∑ t ∈ Finset.range T, ‖lam t‖ +
                  (σ / 2) * ν_g ^ 2 * (T : ℝ))) := by ring
    linarith
  · -- Part (iii): Complementarity residual regret
    have hsum_comp :
        ∑ t ∈ Finset.range T,
            ‖lam (t + 1) - posPartVec (lam (t + 1) + σ • constraintVec g (x (t + 1)))‖ ≤
          (T : ℝ) * (beta0 p ν_g κ_g κ_q D₀ * σ) +
            (Real.sqrt p * (L_g + κ_q) * σ / 2) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 := by
      have h1 := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦ comp_residual_step_le hp hC
        hC_compact hσ_pos hκ_g hκ_q htraj (hdiff_g t) hlip_g hlip_grad_g hg_bd (hΘ_bd t)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at h1
      exact h1.trans_eq (by dsimp only [D₀]; ring)
    have hscaled := mul_le_mul_of_nonneg_left hsum_comp (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
    have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have h1_term : (1 / (T : ℝ)) * ((T : ℝ) * (beta0 p ν_g κ_g κ_q D₀ * σ)) =
        beta0 p ν_g κ_g κ_q D₀ * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [hσ]; field_simp [hTne]
    have h2_term :
        (1 / (T : ℝ)) *
            ((Real.sqrt p * (L_g + κ_q) * σ / 2) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2) ≤
          2 * Real.sqrt p * (L_g + κ_q) * (T : ℝ) ^ (-(1 / 2 : ℝ)) *
            (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
              (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by
      have hcoef_nn : 0 ≤ (1 / (T : ℝ)) * (Real.sqrt p * (L_g + κ_q) * σ / 2) := by positivity
      have hrpow : (1 / (T : ℝ)) * σ * (T : ℝ) ^ ((3 / 4 : ℝ)) = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hσ, one_div]
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (T : ℝ)]
        rw [← Real.rpow_neg hT_pos.le, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
        congr 1; norm_num
      calc (1 / (T : ℝ)) *
              ((Real.sqrt p * (L_g + κ_q) * σ / 2) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2)
          = ((1 / (T : ℝ)) * (Real.sqrt p * (L_g + κ_q) * σ / 2)) *
              ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 := by ring
        _ ≤ ((1 / (T : ℝ)) * (Real.sqrt p * (L_g + κ_q) * σ / 2)) *
              (4 * (T : ℝ) ^ ((3 / 4 : ℝ)) *
                (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                  (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hstep_sum hcoef_nn
        _ = 2 * Real.sqrt p * (L_g + κ_q) * ((1 / (T : ℝ)) * σ * (T : ℝ) ^ ((3 / 4 : ℝ))) *
              (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
        _ = 2 * Real.sqrt p * (L_g + κ_q) * (T : ℝ) ^ (-(1 / 2 : ℝ)) *
              (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam +
                (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [hrpow]
    linarith

/-- **Theorem 9 (asymptotic form)**: Under Assumptions A1–B4, for any family
of OPMM trajectories `(x T, lam T)` parameterized by horizon `T : ℕ` with step sizes
`σ T = T^(-1/4)` and `α T = T^(1/4)`, there exist remainder sequences `rem_lag`, `rem_con`,
`rem_comp : ℕ → ℝ` with `rem_lag = o(T^(-1/8))`, `rem_con = o(T^(-1/8))`, and
`rem_comp = o(T^(-1/4))` as `T → ∞` such that for all `T ≥ 1`:
1. `‖(1 / T) • ∑_{t=0}^{T-1} H_t‖ ≤ ϱ₀ T^(-1/8) + rem_lag T`,
2. `(1 / T) ∑_{t=0}^{T-1} g_i(x^t) ≤ (ν_g(κ₀ + κ₁ + κ₃) + κ_g^2) T^(-1/8) + rem_con T`, and
3. `(1 / T) ∑_{t=0}^{T-1} ‖λ^{t+1} - [λ^{t+1} + σ_T g(x^{t+1})]_+‖ ≤ β₀ T^(-1/4) + rem_comp T`. -/
theorem regret_opmm {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} {ε₀ κ_f κ_g κ_q L_g ν_g : ℝ}
    {x : ℕ → ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → ℕ → EuclideanSpace ℝ (Fin p)}
    (hp : 0 < p)
    (hC : Convex ℝ C) (hC_compact : IsCompact C) (hε₀ : 0 < ε₀)
    (hκ_f : 0 ≤ κ_f) (hκ_g : 0 ≤ κ_g) (hκ_q : 0 ≤ κ_q) (hL_g : 0 ≤ L_g)
    (htraj : ∀ T : ℕ, 1 ≤ T →
      IsOPMMTrajectory C f g Θ₀ Θ ((T : ℝ) ^ (-(1 / 4 : ℝ))) ((T : ℝ) ^ ((1 / 4 : ℝ)))
        (x T) (lam T))
    (hdiff_f : ∀ l : ℕ, ∀ a ∈ C, DifferentiableAt ℝ (f l) a)
    (hgrad_f0 : ∀ T : ℕ, 1 ≤ T → ‖gradient (f 0) (x T 0)‖ ≤ κ_f)
    (hlip_f : ∀ l : ℕ, ∀ a ∈ C, ∀ b ∈ C, |f l a - f l b| ≤ κ_f * ‖a - b‖)
    (hgrad_f_cont : ∀ l : ℕ, ContinuousOn (fun a ↦ gradient (f l) a) C)
    (hdiff_g : ∀ _l : ℕ, ∀ i : Fin p, ∀ a ∈ C, DifferentiableAt ℝ (g i) a)
    (hlip_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖)
    (hlip_grad_g : ∀ i : Fin p, ∀ a ∈ C, ∀ b ∈ C,
      ‖gradient (g i) a - gradient (g i) b‖ ≤ L_g * ‖a - b‖)
    (hg_bd : ∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g)
    (hxHat : xHat ∈ C) (hslater : ∀ i : Fin p, g i xHat ≤ -ε₀)
    (hΘ₀_symm : ∀ l : ℕ, (Θ₀ l).IsSymm)
    (hΘ_symm : ∀ l : ℕ, ∀ i : Fin p, (Θ l i).IsSymm)
    (hpsd : ∀ l : ℕ, (Θ₀ l).PosSemidef)
    (hq : ∀ T : ℕ, 1 ≤ T → ∀ l : ℕ, ∀ i : Fin p, quadApprox (g i) (Θ l i) (x T l) xHat ≤ g i xHat)
    (hΘ₀_bd : ∀ l : ℕ, ‖Θ₀ l‖ ≤ κ_q)
    (hΘ_bd : ∀ l : ℕ, ∀ i : Fin p, ‖Θ l i‖ ≤ κ_q)
    (hconv : ∀ T : ℕ, 1 ≤ T → ∀ l : ℕ,
      ConvexOn ℝ C (fun y ↦
        augLagrangian (f l) g (Θ₀ l) (Θ l) ((T : ℝ) ^ (-(1 / 4 : ℝ))) (x T l) y (lam T l))) :
    let D₀ := Metric.diam C
    let K_psi := kappa0 ε₀ κ_f κ_q D₀ + kappa1 ε₀ D₀ + kappa3 p ε₀ ν_g κ_g κ_q D₀
    ∃ rem_lag rem_con rem_comp : ℕ → ℝ,
      (rem_lag =o[Filter.atTop] fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 8 : ℝ))) ∧
      (rem_con =o[Filter.atTop] fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 8 : ℝ))) ∧
      (rem_comp =o[Filter.atTop] fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 4 : ℝ))) ∧
      ∀ T : ℕ, 1 ≤ T →
        (∃ w : ℕ → EuclideanSpace ℝ (Fin n),
          (∀ t < T, w (t + 1) ∈ Optimization.normalCone C (x T (t + 1))) ∧
          ‖(1 / (T : ℝ)) • ∑ t ∈ Finset.range T, lagrangianResidual f g (x T) (lam T) w t‖ ≤
            varrho0 p ε₀ ν_g κ_f κ_g κ_q L_g D₀ * (T : ℝ) ^ (-(1 / 8 : ℝ)) + rem_lag T) ∧
        (∀ i : Fin p,
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, g i (x T t) ≤
            (ν_g * K_psi + κ_g ^ 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) + rem_con T) ∧
        ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ‖lam T (t + 1) -
              posPartVec (lam T (t + 1) +
                ((T : ℝ) ^ (-(1 / 4 : ℝ))) • constraintVec g (x T (t + 1)))‖ ≤
          beta0 p ν_g κ_g κ_q D₀ * (T : ℝ) ^ (-(1 / 4 : ℝ)) + rem_comp T) := by
  intro D₀ K_psi
  let K23 : ℝ := kappa2 p ε₀ ν_g κ_g κ_q D₀ + kappa3 p ε₀ ν_g κ_g κ_q D₀
  let K_lam : ℕ → ℝ := fun T ↦ K_psi + K23 * (T : ℝ) ^ (-(1 / 4 : ℝ))
  let rem_lag : ℕ → ℝ := fun T ↦
    (2 * κ_f) / (T : ℝ) +
      2 * (1 + (p : ℝ)) * (T : ℝ) ^ (-(1 / 8 : ℝ)) *
        ((κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
      ((L_g + κ_q) ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) *
        (2 * K_psi * K23 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + K23 ^ 2 * (T : ℝ) ^ (-(1 / 2 : ℝ))) +
      D₀ * (T : ℝ) ^ (-(3 / 4 : ℝ))
  let rem_con : ℕ → ℝ := fun T ↦
    K_lam T * (T : ℝ) ^ (-(3 / 4 : ℝ)) +
      (T : ℝ) ^ (-(1 / 8 : ℝ)) *
        ((κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
      2 * κ_q * (T : ℝ) ^ (-(1 / 4 : ℝ)) *
        (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam T +
          (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)))
  let rem_comp : ℕ → ℝ := fun T ↦
    2 * Real.sqrt p * (L_g + κ_q) * (T : ℝ) ^ (-(1 / 2 : ℝ)) *
      (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam T +
        (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)))
  have ho_38 : (fun T : ℕ ↦ (T : ℝ) ^ (-(3 / 8 : ℝ))) =o[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 8 : ℝ))) := rpow_isLittleO_atTop (by norm_num)
  have ho_58 : (fun T : ℕ ↦ (T : ℝ) ^ (-(5 / 8 : ℝ))) =o[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 8 : ℝ))) := rpow_isLittleO_atTop (by norm_num)
  have ho_34_18 : (fun T : ℕ ↦ (T : ℝ) ^ (-(3 / 4 : ℝ))) =o[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 8 : ℝ))) := rpow_isLittleO_atTop (by norm_num)
  have ho_14_18 : (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 4 : ℝ))) =o[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 8 : ℝ))) := rpow_isLittleO_atTop (by norm_num)
  have ho_12_18 : (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) =o[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 8 : ℝ))) := rpow_isLittleO_atTop (by norm_num)
  have ho_1_18 : (fun T : ℕ ↦ (T : ℝ) ^ (-(1 : ℝ))) =o[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 8 : ℝ))) := rpow_isLittleO_atTop (by norm_num)
  have ho_12_14 : (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) =o[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 4 : ℝ))) := rpow_isLittleO_atTop (by norm_num)
  have ho_34_14 : (fun T : ℕ ↦ (T : ℝ) ^ (-(3 / 4 : ℝ))) =o[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 4 : ℝ))) := rpow_isLittleO_atTop (by norm_num)
  refine ⟨rem_lag, rem_con, rem_comp, ?_, ?_, ?_, ?_⟩
  · -- rem_lag = o(T^(-1/8))
    have hev : ∀ᶠ T : ℕ in Filter.atTop,
        rem_lag T =
          (2 * κ_f) * (T : ℝ) ^ (-(1 : ℝ)) +
            (2 * (1 + (p : ℝ)) * (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2) +
              ((L_g + κ_q) ^ 2 / 2) * (2 * K_psi * K23)) * (T : ℝ) ^ (-(3 / 8 : ℝ)) +
            (((L_g + κ_q) ^ 2 / 2) * K23 ^ 2) * (T : ℝ) ^ (-(5 / 8 : ℝ)) +
            D₀ * (T : ℝ) ^ (-(3 / 4 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with T hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (2 * κ_f) / (T : ℝ) = (2 * κ_f) * (T : ℝ) ^ (-(1 : ℝ)) := by
        rw [div_eq_mul_inv, Real.rpow_neg_one]
      have h2 : (T : ℝ) ^ (-(1 / 8 : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ)) =
          (T : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      have h3 : (T : ℝ) ^ (-(1 / 8 : ℝ)) * (T : ℝ) ^ (-(1 / 2 : ℝ)) =
          (T : ℝ) ^ (-(5 / 8 : ℝ)) := by
        rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      dsimp only [rem_lag]
      calc (2 * κ_f) / (T : ℝ) +
              2 * (1 + (p : ℝ)) * (T : ℝ) ^ (-(1 / 8 : ℝ)) *
                ((κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
              ((L_g + κ_q) ^ 2 / 2) * (T : ℝ) ^ (-(1 / 8 : ℝ)) *
                (2 * K_psi * K23 * (T : ℝ) ^ (-(1 / 4 : ℝ)) +
                  K23 ^ 2 * (T : ℝ) ^ (-(1 / 2 : ℝ))) +
              D₀ * (T : ℝ) ^ (-(3 / 4 : ℝ))
          = (2 * κ_f) / (T : ℝ) +
              (2 * (1 + (p : ℝ)) * (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2) +
                ((L_g + κ_q) ^ 2 / 2) * (2 * K_psi * K23)) *
                ((T : ℝ) ^ (-(1 / 8 : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
              (((L_g + κ_q) ^ 2 / 2) * K23 ^ 2) *
                ((T : ℝ) ^ (-(1 / 8 : ℝ)) * (T : ℝ) ^ (-(1 / 2 : ℝ))) +
              D₀ * (T : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
        _ = (2 * κ_f) * (T : ℝ) ^ (-(1 : ℝ)) +
              (2 * (1 + (p : ℝ)) * (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2) +
                ((L_g + κ_q) ^ 2 / 2) * (2 * K_psi * K23)) * (T : ℝ) ^ (-(3 / 8 : ℝ)) +
              (((L_g + κ_q) ^ 2 / 2) * K23 ^ 2) * (T : ℝ) ^ (-(5 / 8 : ℝ)) +
              D₀ * (T : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [h1, h2, h3]
    refine Asymptotics.IsLittleO.congr' ?_
      (Filter.EventuallyEq.symm hev) Filter.EventuallyEq.rfl
    exact (((ho_1_18.const_mul_left _).add (ho_38.const_mul_left _)).add
      (ho_58.const_mul_left _)).add (ho_34_18.const_mul_left _)
  · -- rem_con = o(T^(-1/8))
    have hev : ∀ᶠ T : ℕ in Filter.atTop,
        rem_con T =
          (2 * κ_q * ν_g * K_psi) * (T : ℝ) ^ (-(1 / 4 : ℝ)) +
            (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2) * (T : ℝ) ^ (-(3 / 8 : ℝ)) +
            (2 * κ_q * (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2)) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
            K_psi * (T : ℝ) ^ (-(3 / 4 : ℝ)) +
            K23 * (T : ℝ) ^ (-(1 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with T hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (T : ℝ) ^ (-(1 / 8 : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ)) =
          (T : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      have h2 : (T : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ)) =
          (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      have h3 : (T : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ) ^ (-(3 / 4 : ℝ)) =
          (T : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      dsimp only [rem_con, K_lam]
      calc (K_psi + K23 * (T : ℝ) ^ (-(1 / 4 : ℝ))) * (T : ℝ) ^ (-(3 / 4 : ℝ)) +
              (T : ℝ) ^ (-(1 / 8 : ℝ)) *
                ((κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
              2 * κ_q * (T : ℝ) ^ (-(1 / 4 : ℝ)) *
                (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) +
                  ν_g * (K_psi + K23 * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
                  (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)))
          = (2 * κ_q * ν_g * K_psi) * (T : ℝ) ^ (-(1 / 4 : ℝ)) +
              (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2) *
                ((T : ℝ) ^ (-(1 / 8 : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
              (2 * κ_q * (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2)) *
                ((T : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
              K_psi * (T : ℝ) ^ (-(3 / 4 : ℝ)) +
              K23 * ((T : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
        _ = (2 * κ_q * ν_g * K_psi) * (T : ℝ) ^ (-(1 / 4 : ℝ)) +
              (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2) * (T : ℝ) ^ (-(3 / 8 : ℝ)) +
              (2 * κ_q * (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2)) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
              K_psi * (T : ℝ) ^ (-(3 / 4 : ℝ)) +
              K23 * (T : ℝ) ^ (-(1 : ℝ)) := by rw [h1, h2, h3]
    refine Asymptotics.IsLittleO.congr' ?_
      (Filter.EventuallyEq.symm hev) Filter.EventuallyEq.rfl
    exact ((((ho_14_18.const_mul_left _).add (ho_38.const_mul_left _)).add
      (ho_12_18.const_mul_left _)).add (ho_34_18.const_mul_left _)).add
      (ho_1_18.const_mul_left _)
  · -- rem_comp = o(T^(-1/4))
    have hev : ∀ᶠ T : ℕ in Filter.atTop,
        rem_comp T =
          (2 * Real.sqrt p * (L_g + κ_q) * ν_g * K_psi) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
            (2 * Real.sqrt p * (L_g + κ_q) * (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2)) *
              (T : ℝ) ^ (-(3 / 4 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with T hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (T : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ)) =
          (T : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      dsimp only [rem_comp, K_lam]
      calc 2 * Real.sqrt p * (L_g + κ_q) * (T : ℝ) ^ (-(1 / 2 : ℝ)) *
              (κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) +
                ν_g * (K_psi + K23 * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
                (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)))
          = (2 * Real.sqrt p * (L_g + κ_q) * ν_g * K_psi) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
              (2 * Real.sqrt p * (L_g + κ_q) * (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2)) *
                ((T : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
        _ = (2 * Real.sqrt p * (L_g + κ_q) * ν_g * K_psi) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
              (2 * Real.sqrt p * (L_g + κ_q) * (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2)) *
                (T : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [h1]
    refine Asymptotics.IsLittleO.congr' ?_
      (Filter.EventuallyEq.symm hev) Filter.EventuallyEq.rfl
    exact (ho_12_14.const_mul_left _).add (ho_34_14.const_mul_left _)
  · -- Pointwise bounds for all T ≥ 1
    intro T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨h1, h2, h3⟩ := regret_opmm_finite (T := T) (x := x T) (lam := lam T)
      hp hT rfl rfl hC hC_compact hε₀ hκ_f hκ_g hκ_q hL_g (htraj T hT) hdiff_f (hgrad_f0 T hT)
      hlip_f (hgrad_f_cont T) hdiff_g hlip_g hlip_grad_g hg_bd hxHat hslater hΘ₀_symm hΘ_symm
      hpsd (hq T hT) hΘ₀_bd hΘ_bd (hconv T hT)
    have hinner_expand :
        κ_f ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) + ν_g * K_lam T +
            (ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)) =
          ν_g * K_psi +
            (κ_f ^ 2 + ν_g * K23 + ν_g ^ 2 / 2) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
      dsimp only [K_lam]; ring
    refine ⟨?_, ?_, h3⟩
    · obtain ⟨w, hw_cone, hlag⟩ := h1
      refine ⟨w, hw_cone, ?_⟩
      have hsq_rpow : ((T : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [sq, ← Real.rpow_add hT_pos]; congr 1; norm_num
      have hsq_expand :
          K_lam T ^ 2 = K_psi ^ 2 +
            (2 * K_psi * K23 * (T : ℝ) ^ (-(1 / 4 : ℝ)) +
              K23 ^ 2 * (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
        dsimp only [K_lam]
        linear_combination K23 ^ 2 * hsq_rpow
      rw [hinner_expand, hsq_expand] at hlag
      refine hlag.trans_eq ?_
      rw [varrho0_def]
      dsimp only [rem_lag, K_psi, D₀]
      ring
    · intro i
      have h2i := h2 i
      rw [hinner_expand] at h2i
      refine h2i.trans_eq ?_
      dsimp only [rem_con, K_psi, D₀]
      ring

/-! ### Joint non-vacuity witness for Theorem 9 -/

private abbrev unitVec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma unitVec1_apply (t : ℝ) (i : Fin 1) : unitVec1 t i = t := rfl

private lemma norm_unitVec1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  refine (sq_eq_sq₀ (norm_nonneg u) (abs_nonneg (u 0))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]

private lemma inner_unitVec1 (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Joint non-vacuity witness for `regret_opmm`: on `C = [-1, 1] ⊂ ℝ¹` with linear losses
`f_t(x) = x`, linear constraint `g_0(x) = x - 1/2`, zero quadratic Hessian approximations, and
Slater point `x̂ = 0` (`ε₀ = 1/2`), all hypotheses of `regret_opmm` hold simultaneously and yield
the `o(T^(-1/8))` and `o(T^(-1/4))` regret bounds. -/
theorem regret_opmm_witness :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 1)))
      (f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Θ₀ : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (Θ : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (xHat : EuclideanSpace ℝ (Fin 1))
      (ε₀ κ_f κ_g κ_q L_g ν_g : ℝ)
      (x : ℕ → ℕ → EuclideanSpace ℝ (Fin 1))
      (lam : ℕ → ℕ → EuclideanSpace ℝ (Fin 1)),
      Convex ℝ C ∧ IsCompact C ∧ 0 < ε₀ ∧
      0 ≤ κ_f ∧ 0 ≤ κ_g ∧ 0 ≤ κ_q ∧ 0 ≤ L_g ∧
      (∀ T : ℕ, 1 ≤ T →
        IsOPMMTrajectory C f g Θ₀ Θ ((T : ℝ) ^ (-(1 / 4 : ℝ))) ((T : ℝ) ^ ((1 / 4 : ℝ)))
          (x T) (lam T)) ∧
      (∀ l : ℕ, ∀ a ∈ C, DifferentiableAt ℝ (f l) a) ∧
      (∀ T : ℕ, 1 ≤ T → ‖gradient (f 0) (x T 0)‖ ≤ κ_f) ∧
      (∀ l : ℕ, ∀ a ∈ C, ∀ b ∈ C, |f l a - f l b| ≤ κ_f * ‖a - b‖) ∧
      (∀ l : ℕ, ContinuousOn (fun a ↦ gradient (f l) a) C) ∧
      (∀ _l : ℕ, ∀ i : Fin 1, ∀ a ∈ C, DifferentiableAt ℝ (g i) a) ∧
      (∀ i : Fin 1, ∀ a ∈ C, ∀ b ∈ C, |g i a - g i b| ≤ κ_g * ‖a - b‖) ∧
      (∀ i : Fin 1, ∀ a ∈ C, ∀ b ∈ C, ‖gradient (g i) a - gradient (g i) b‖ ≤ L_g * ‖a - b‖) ∧
      (∀ a ∈ C, ‖constraintVec g a‖ ≤ ν_g) ∧
      xHat ∈ C ∧ (∀ i : Fin 1, g i xHat ≤ -ε₀) ∧
      (∀ l : ℕ, (Θ₀ l).IsSymm) ∧
      (∀ l : ℕ, ∀ i : Fin 1, (Θ l i).IsSymm) ∧
      (∀ l : ℕ, (Θ₀ l).PosSemidef) ∧
      (∀ T : ℕ, 1 ≤ T → ∀ l : ℕ, ∀ i : Fin 1, quadApprox (g i) (Θ l i) (x T l) xHat ≤ g i xHat) ∧
      (∀ l : ℕ, ‖Θ₀ l‖ ≤ κ_q) ∧
      (∀ l : ℕ, ∀ i : Fin 1, ‖Θ l i‖ ≤ κ_q) ∧
      (∀ T : ℕ, 1 ≤ T → ∀ l : ℕ,
        ConvexOn ℝ C (fun y ↦
          augLagrangian (f l) g (Θ₀ l) (Θ l) ((T : ℝ) ^ (-(1 / 4 : ℝ))) (x T l) y (lam T l))) := by
  let C : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc (-1 : ℝ) 1}
  let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ y 0
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ y 0 - (1 / 2 : ℝ)
  let Θ₀ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let Θ : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  have hC_ne : C.Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  have hC_conv : Convex ℝ C := by
    intro a ha b hb s t hs ht hst
    change (s • a + t • b) 0 ∈ Set.Icc (-1 : ℝ) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩
  have hvec1_cont : Continuous unitVec1 :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have hC_comp : IsCompact C := by
    have hC_img : C = unitVec1 '' Set.Icc (-1 : ℝ) 1 := by
      ext y
      constructor
      · intro hy
        refine ⟨y 0, hy, ?_⟩
        ext i; fin_cases i; rfl
      · rintro ⟨r, hr, rfl⟩
        exact hr
    rw [hC_img]
    exact isCompact_Icc.image hvec1_cont
  have hcoord_fderiv : ∀ a : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (unitVec1 1)) a := fun a ↦ by
    have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
        fun y ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (unitVec1 1) y := by
      ext y; simp only [InnerProductSpace.toDual_apply_apply, inner_unitVec1, one_mul]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (unitVec1 1)).hasFDerivAt
  have hf_grad : ∀ l a, HasGradientAt (f l) (unitVec1 1) a := fun l a ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]; exact hcoord_fderiv a
  have hg_grad : ∀ i a, HasGradientAt (g i) (unitVec1 1) a := fun i a ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]; exact (hcoord_fderiv a).sub_const (1 / 2 : ℝ)
  have hf_grad_eq : ∀ l a, gradient (f l) a = unitVec1 1 := fun l a ↦ (hf_grad l a).gradient
  have hg_grad_eq : ∀ i a, gradient (g i) a = unitVec1 1 := fun i a ↦ (hg_grad i a).gradient
  have hqi_eq : ∀ l i a z, quadApprox (g i) (Θ l i) a z = g i z := fun l i a z ↦ by
    rw [quadApprox_def, hg_grad_eq i, inner_unitVec1, unitVec1_apply]
    simp only [Θ, map_zero, LinearMap.zero_apply, inner_zero_left, mul_zero, add_zero,
      PiLp.sub_apply, g]
    ring
  have hex_min : ∀ (T : ℕ) (a : EuclideanSpace ℝ (Fin 1)) (l : EuclideanSpace ℝ (Fin 1)),
      ∃ y ∈ C,
        IsMinOn
          (opmmSubproblemObj (f 0) g (Θ₀ 0) (Θ 0)
            ((T : ℝ) ^ (-(1 / 4 : ℝ))) ((T : ℝ) ^ ((1 / 4 : ℝ))) a l) C y := by
    intro T a l
    have hcont :
        Continuous
          (opmmSubproblemObj (f 0) g (Θ₀ 0) (Θ 0)
            ((T : ℝ) ^ (-(1 / 4 : ℝ))) ((T : ℝ) ^ ((1 / 4 : ℝ))) a l) := by
      have heq :
          opmmSubproblemObj (f 0) g (Θ₀ 0) (Θ 0)
            ((T : ℝ) ^ (-(1 / 4 : ℝ))) ((T : ℝ) ^ ((1 / 4 : ℝ))) a l =
          fun y ↦ y 0 + (1 / (2 * (T : ℝ) ^ (-(1 / 4 : ℝ)))) *
            (max 0 (l 0 + (T : ℝ) ^ (-(1 / 4 : ℝ)) * (y 0 - 1 / 2)) ^ 2 - ‖l‖ ^ 2) +
            (((T : ℝ) ^ ((1 / 4 : ℝ))) / 2) * ‖y - a‖ ^ 2 := by
        ext y
        rw [opmmSubproblemObj_def, augLagrangian_eq_sum, Fin.sum_univ_one, hqi_eq 0 0,
          quadApprox_def, hf_grad_eq 0, inner_unitVec1, unitVec1_apply]
        simp only [Θ₀, map_zero, LinearMap.zero_apply, inner_zero_left, mul_zero, add_zero,
          PiLp.sub_apply, f, g]
        ring
      rw [heq]
      have hy0 : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
        PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
      exact (hy0.add (continuous_const.mul
        (((continuous_const.max (continuous_const.add
          (continuous_const.mul (hy0.sub continuous_const)))).pow 2).sub continuous_const))).add
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    exact hC_comp.exists_isMinOn hC_ne hcont.continuousOn
  let step : ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun T p ↦
    let xNext := (hex_min T p.1 p.2).choose
    (xNext, posPartVec (p.2 + ((T : ℝ) ^ (-(1 / 4 : ℝ))) • quadApproxVec g (Θ 0) p.1 xNext))
  let seq : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun T t ↦
    Nat.rec (0, 0) (fun _ p ↦ step T p) t
  let x : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) := fun T t ↦ (seq T t).1
  let lam : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) := fun T t ↦ (seq T t).2
  refine ⟨C, f, g, Θ₀, Θ, 0, 1 / 2, 1, 1, 0, 0, 3 / 2, x, lam,
    hC_conv, hC_comp, by norm_num, zero_le_one, zero_le_one, le_rfl, le_rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T _
    rw [isOPMMTrajectory_def]
    have hx0 : x T 0 = 0 := rfl
    have hx0C : x T 0 ∈ C := by
      change (x T 0) 0 ∈ Set.Icc (-1 : ℝ) 1
      rw [hx0, Set.mem_Icc]
      norm_num
    refine ⟨rfl, hx0C, fun t ↦ ?_⟩
    have hspec := (hex_min T (x T t) (lam T t)).choose_spec
    exact ⟨hspec.1, hspec.2, rfl⟩
  · intro l a _; exact (hf_grad l a).differentiableAt
  · intro T _
    rw [hf_grad_eq 0, norm_unitVec1, unitVec1_apply, abs_one]
  · intro l a _ b _
    rw [norm_unitVec1 (a - b), PiLp.sub_apply]
    dsimp [f]; rw [one_mul]
  · intro l
    have heq : (fun a ↦ gradient (f l) a) = fun _ ↦ unitVec1 1 := funext (hf_grad_eq l)
    rw [heq]; exact continuousOn_const
  · intro l i a _; exact (hg_grad i a).differentiableAt
  · intro i a _ b _
    rw [norm_unitVec1 (a - b), PiLp.sub_apply]
    dsimp [g]
    have hsub : (a 0 - 1 / 2) - (b 0 - 1 / 2) = a 0 - b 0 := by ring
    rw [hsub, one_mul]
  · intro i a _ b _
    rw [hg_grad_eq i, hg_grad_eq i, sub_self, norm_zero, zero_mul]
  · intro a ha
    rw [norm_unitVec1, constraintVec_apply]
    dsimp [g]
    rw [abs_le]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · exact ⟨by norm_num, by norm_num⟩
  · intro i; dsimp [g]; norm_num
  · intro l; exact Matrix.isSymm_zero
  · intro l i; exact Matrix.isSymm_zero
  · intro l; exact Matrix.PosSemidef.zero
  · intro T _ l i; rw [hqi_eq l i]
  · intro l; simp [Θ₀]
  · intro l i; simp [Θ]
  · intro T hT l
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (convexOn_augLagrangian_of_posSemidef (f l) g (Real.rpow_pos_of_pos hT_pos _)
      Matrix.PosSemidef.zero (fun _ ↦ Matrix.PosSemidef.zero) (x T l) (lam T l)).subset
      (Set.subset_univ C) hC_conv

end

end Papers.arxiv_2204_10986
