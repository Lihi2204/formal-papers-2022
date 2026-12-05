module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Sui, Weiqiang Wang, Huimin Yu, "Vacuum
   and singularity formation for compressible Euler equations with time-dependent damping",
   arXiv:2201.07957 (v1), https://arxiv.org/abs/2201.07957, DOI:
   https://doi.org/10.3934/dcds.2022184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_07957.RiccatiBlowUpCriteria
public import Papers.arxiv_2201_07957.UniformBoundsAndRiccati

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Finite-Time Singularity Formation for `γ > 3`

Proves finite-time breakdown of classical `C¹` solutions to the 1D isentropic compressible Euler
equations with time-dependent damping for polytropic exponent `γ > 3`, establishing an explicit
uniform lifespan upper bound `T ≤ T_max` (and hence nonexistence of global `C¹` solutions) for
all damping exponents `λ ≠ 1`, together with the `λ = 1` critical-damping blow-up regimes, the
gradient blow-up bridges from Riccati divergence (for both `λ ≠ 1` and `λ = 1`), and explicit `C¹`
initial-data witnesses showing joint satisfiability of the blow-up hypotheses. All proofs use
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2201_07957.thm1_3`, `thm1_3_no_global_solution`: Finite-time singularity
  formation and uniform lifespan bound for `γ > 3` and `λ ≠ 1`.
- `Papers.arxiv_2201_07957.thm1_1`: Finite-time singularity formation in the non-intermediate
  damping regimes `λ < min(1, α(γ-1)/(γ-3))` or `λ > max(1, α(γ-1)/(γ-3))`.
- `Papers.arxiv_2201_07957.rem4_1_blowup_lam_one`, `rem4_1_no_global_solution`: Critical
  damping (`λ = 1`) blow-up regimes `0 ≤ α ≤ 2(γ-3)/(3γ-1)` and `α ≥ (γ-3)/(γ-1)`.
- `Papers.arxiv_2201_07957.thm1_3_grad_blowup_of_riccati_atBot`,
  `Papers.arxiv_2201_07957.rem4_1_grad_blowup_lam_one_of_riccati_atBot`: Gradient blow-up
  `|u_x| + |τ_x| → +∞` from divergence of the Riccati variables (`λ ≠ 1` and `λ = 1`) to `-∞`.
- `Papers.arxiv_2201_07957.init17_blowup_data_inhabited`, `thm1_3_hypotheses_inhabited`:
  Explicit `C¹` initial-data witnesses inhabiting the blow-up hypotheses.

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 2 Theorems 2.2
  (`\ref{thm1.1}`) and 2.4 (`\ref{thm1.3}`); Section 3.2 Proof of Theorem 2.4 (Cases 1 and 2)
  and Remark 3.1 (`\ref{rem4.1}`).

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2201_07957

open Set Filter
open scoped Topology

/-! ### Shared Riccati coefficient bounds and initial-data bridge -/

/-- Converts an initial Riemann-invariant gradient condition (1.8)/(1.9) with strictly positive
constants `K₅, K₆` into a strict upper bound `< -N` on the initial Riccati variable. -/
private lemma riccati_init_threshold {K γ α M₀ E₀ N : ℝ}
    (hK : 0 < K) (hγ : 3 < γ) (hα : 0 ≤ α) (hM₀ : 0 < M₀) (hE₀ : 0 < E₀) (hN : 0 < N) :
    ∃ K₅ > 0, ∃ K₆ > 0, ∀ {φ₀ D : ℝ}, 0 < φ₀ → φ₀ ≤ M₀ →
      D < K₅ * φ₀ ^ (-(2 / (γ - 1))) - K₆ * φ₀ ^ (-((γ + 1) / (2 * (γ - 1)))) →
      (φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * D -
          (α * (γ - 1)) / (kC K γ * (γ - 3)) * φ₀ ^ ((γ - 3) / (2 * (γ - 1)))) * E₀ < -N := by
  have hγ1 : 1 < γ := by linarith
  have hγ1_ne : γ - 1 ≠ 0 := by linarith
  have hexp : (γ + 1) / (2 * (γ - 1)) + -(2 / (γ - 1)) = (γ - 3) / (2 * (γ - 1)) := by
    field_simp [hγ1_ne]; ring
  have hscale : ∀ {K₅ K₆ φ₀ D : ℝ}, 0 < φ₀ →
      D < K₅ * φ₀ ^ (-(2 / (γ - 1))) - K₆ * φ₀ ^ (-((γ + 1) / (2 * (γ - 1)))) →
      φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * D < K₅ * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) - K₆ := by
    intro K₅ K₆ φ₀ D hφ₀ hD
    have hmul := mul_lt_mul_of_pos_left hD (Real.rpow_pos_of_pos hφ₀ ((γ + 1) / (2 * (γ - 1))))
    have h1 : φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * (K₅ * φ₀ ^ (-(2 / (γ - 1)))) =
        K₅ * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) := by
      rw [mul_left_comm, ← Real.rpow_add hφ₀, hexp]
    have h2 : φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * (K₆ * φ₀ ^ (-((γ + 1) / (2 * (γ - 1))))) = K₆ := by
      rw [mul_left_comm, ← Real.rpow_add hφ₀, add_neg_cancel, Real.rpow_zero, mul_one]
    rwa [mul_sub (φ₀ ^ ((γ + 1) / (2 * (γ - 1)))), h1, h2] at hmul
  have hne : -(N / E₀) * E₀ = -N := by field_simp [hE₀.ne']
  rcases hα.eq_or_lt with rfl | hα_pos
  · refine ⟨1, one_pos, N / E₀ + M₀ ^ ((γ - 3) / (2 * (γ - 1))),
      add_pos (div_pos hN hE₀) (Real.rpow_pos_of_pos hM₀ _), fun {φ₀ D} hφ₀ hφ₀_le hD ↦ ?_⟩
    have hsc := hscale hφ₀ hD
    have hq_le : φ₀ ^ ((γ - 3) / (2 * (γ - 1))) ≤ M₀ ^ ((γ - 3) / (2 * (γ - 1))) :=
      Real.rpow_le_rpow hφ₀.le hφ₀_le (div_nonneg (by linarith) (by linarith))
    have hlt : φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * D < -(N / E₀) := by linarith
    simpa only [zero_mul, zero_div, sub_zero, hne] using mul_lt_mul_of_pos_right hlt hE₀
  · set K₅ : ℝ := (α * (γ - 1)) / (kC K γ * (γ - 3))
    refine ⟨K₅, div_pos (mul_pos hα_pos (by linarith)) (mul_pos (kC_pos hK hγ1) (by linarith)),
      N / E₀, div_pos hN hE₀, fun {φ₀ D} hφ₀ _ hD ↦ ?_⟩
    have hlt : φ₀ ^ ((γ + 1) / (2 * (γ - 1))) * D - K₅ * φ₀ ^ ((γ - 3) / (2 * (γ - 1))) <
        -(N / E₀) := by linarith [hscale hφ₀ hD]
    simpa only [K₅, hne] using mul_lt_mul_of_pos_right hlt hE₀

/-- Uniform lower bound on the quadratic Riccati coefficient `riccatiA2` when `0 < φ ≤ M₀`. -/
private lemma riccatiA2_ge {K γ α lam M₀ φ t : ℝ} (hK : 0 < K) (hγ : 3 < γ)
    (hφ_pos : 0 < φ) (hφ_le : φ ≤ M₀) :
    (kC K γ * (γ + 1)) / (2 * (γ - 1)) * M₀ ^ (-((γ - 3) / (2 * (γ - 1)))) *
        (riccatiExp γ α lam t)⁻¹ ≤
      riccatiA2 K γ α lam φ t := by
  rw [riccatiA2_apply]
  have hcoeff : 0 ≤ (kC K γ * (γ + 1)) / (2 * (γ - 1)) :=
    div_nonneg (mul_nonneg (kC_pos hK (by linarith)).le (by linarith)) (by linarith)
  have hpow : M₀ ^ (-((γ - 3) / (2 * (γ - 1)))) ≤ φ ^ (-((γ - 3) / (2 * (γ - 1)))) :=
    Real.rpow_le_rpow_of_nonpos hφ_pos hφ_le
      (neg_nonpos.mpr (div_nonneg (by linarith) (by linarith)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hcoeff)
    (inv_pos.mpr (riccatiExp_pos γ α lam t)).le

/-- Uniform lower bound on `riccatiA2One` for `λ = 1` when `0 < φ ≤ M₀` and `0 ≤ t`. -/
private lemma riccatiA2One_ge {K γ α M₀ φ t : ℝ} (hK : 0 < K) (hγ : 3 < γ) (ht : 0 ≤ t)
    (hφ_pos : 0 < φ) (hφ_le : φ ≤ M₀) :
    (kC K γ * (γ + 1)) / (2 * (γ - 1)) * M₀ ^ (-((γ - 3) / (2 * (γ - 1)))) *
        (riccatiExpOne γ α t)⁻¹ ≤
      riccatiA2One K γ α φ t := by
  rw [riccatiA2One_apply]
  have hcoeff : 0 ≤ (kC K γ * (γ + 1)) / (2 * (γ - 1)) :=
    div_nonneg (mul_nonneg (kC_pos hK (by linarith)).le (by linarith)) (by linarith)
  have hpow : M₀ ^ (-((γ - 3) / (2 * (γ - 1)))) ≤ φ ^ (-((γ - 3) / (2 * (γ - 1)))) :=
    Real.rpow_le_rpow_of_nonpos hφ_pos hφ_le
      (neg_nonpos.mpr (div_nonneg (by linarith) (by linarith)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hcoeff)
    (inv_pos.mpr (riccatiExpOne_pos ht)).le

/-- Monotonicity of `riccatiExp γ α lam` on `[0, ∞)` when `γ > 3`, `α ≥ 0`, and `λ < 1`. -/
private lemma riccatiExp_le_of_le {γ α lam s t : ℝ} (hγ : 3 < γ) (hα : 0 ≤ α) (hlam : lam < 1)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    riccatiExp γ α lam s ≤ riccatiExp γ α lam t := by
  rw [riccatiExp_apply, riccatiExp_apply]
  have hcoeff : 0 ≤ (α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) :=
    div_nonneg (mul_nonneg hα (by linarith)) (mul_nonneg (by linarith) (by linarith))
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) hcoeff)

/-- Upper bound `riccatiExp γ α lam t ≤ 1` when `γ > 3`, `α ≥ 0`, `1 < λ`, and `0 ≤ t`. -/
private lemma riccatiExp_le_one_of_one_lt {γ α lam t : ℝ} (hγ : 3 < γ) (hα : 0 ≤ α)
    (hlam : 1 < lam) (ht : 0 ≤ t) :
    riccatiExp γ α lam t ≤ 1 := by
  rw [riccatiExp_apply]
  have hden : 2 * (γ - 3) * (1 - lam) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hcoeff : (α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (mul_nonneg hα (by linarith)) hden.le
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg hcoeff (Real.rpow_nonneg (by linarith) _))

/-- Uniform upper bound on `riccatiA0` when `γ > 3`, `α ≥ 0`, `λ ≥ 0`, `0 < φ ≤ M₀`, and
`riccatiExp γ α lam t ≤ Emax`. -/
private lemma riccatiA0_le_of_nonneg_lam {K γ α lam M₀ Emax φ t : ℝ}
    (hK : 0 < K) (hγ : 3 < γ) (hα : 0 ≤ α) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (hφ_pos : 0 < φ) (hφ_le : φ ≤ M₀) (hE_le : riccatiExp γ α lam t ≤ Emax) :
    riccatiA0 K γ α lam φ t ≤
      (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) *
        M₀ ^ ((γ - 3) / (2 * (γ - 1))) * Emax := by
  rw [riccatiA0_apply]
  have hB : 0 < kC K γ * (γ - 3) ^ 2 :=
    mul_pos (kC_pos hK (by linarith)) (sq_pos_of_pos (by linarith))
  have hL : 0 < (1 + t) ^ (2 * lam) := Real.rpow_pos_of_pos (by linarith) _
  have hA : 0 ≤ lam * α * (γ - 1) * (γ - 3) :=
    mul_nonneg (mul_nonneg (mul_nonneg hlam hα) (by linarith)) (by linarith)
  have hAB : 0 ≤ (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) := div_nonneg hA hB.le
  have hdiv_le : (1 + t) ^ (lam - 1) / (1 + t) ^ (2 * lam) ≤ 1 :=
    (div_le_one hL).mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hfrac :
      (lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2) /
          (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam)) ≤
        (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) := by
    have hnum : lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2 ≤
        lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) := by
      linarith [mul_nonneg (sq_nonneg α) (sq_nonneg (γ - 1))]
    calc _ ≤ (lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1)) /
            (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam)) :=
          div_le_div_of_nonneg_right hnum (mul_pos hB hL).le
      _ = ((lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2)) *
            ((1 + t) ^ (lam - 1) / (1 + t) ^ (2 * lam)) := by field_simp [hB.ne', hL.ne']
      _ ≤ ((lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hdiv_le hAB
      _ = _ := mul_one _
  have hφq_pos : 0 < φ ^ ((γ - 3) / (2 * (γ - 1))) := Real.rpow_pos_of_pos hφ_pos _
  have hφq_le : φ ^ ((γ - 3) / (2 * (γ - 1))) ≤ M₀ ^ ((γ - 3) / (2 * (γ - 1))) :=
    Real.rpow_le_rpow hφ_pos.le hφ_le (div_nonneg (by linarith) (by linarith))
  calc _ ≤ ((lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2)) *
          φ ^ ((γ - 3) / (2 * (γ - 1))) * riccatiExp γ α lam t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac hφq_pos.le)
          (riccatiExp_pos γ α lam t).le
    _ ≤ ((lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2)) *
          M₀ ^ ((γ - 3) / (2 * (γ - 1))) * riccatiExp γ α lam t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφq_le hAB)
          (riccatiExp_pos γ α lam t).le
    _ ≤ _ := mul_le_mul_of_nonneg_left hE_le (mul_nonneg hAB (hφq_pos.le.trans hφq_le))

/-- Nonpositivity of `riccatiA0` whenever its numerator is nonpositive. -/
private lemma riccatiA0_nonpos_of_num_le {K γ α lam φ t : ℝ} (hK : 0 < K) (hγ : 3 < γ)
    (ht : 0 ≤ t) (hφ_pos : 0 < φ)
    (hnum : lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) ≤ α ^ 2 * (γ - 1) ^ 2) :
    riccatiA0 K γ α lam φ t ≤ 0 := by
  rw [riccatiA0_apply]
  have hden : 0 < kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam) :=
    mul_pos (mul_pos (kC_pos hK (by linarith)) (sq_pos_of_pos (by linarith)))
      (Real.rpow_pos_of_pos (by linarith) _)
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnum) hden.le)
      (Real.rpow_pos_of_pos hφ_pos _).le)
    (riccatiExp_pos γ α lam t).le

/-- Reduces either initial condition (1.8) or (1.9) for `γ > 3, λ ≠ 1` to a 1D Riccati trajectory
`(Y, φ)` along a characteristic curve on `[0, t₁]` with `Y 0 < -N`. -/
private lemma exists_riccati_char_of_init_lt {K γ α lam C₀ N : ℝ}
    (hK : 0 < K) (hγ : 3 < γ) (hα : 0 ≤ α) (hlam : lam ≠ 1) (hC₀ : 0 < C₀) (hN : 0 < N) :
    ∃ K₅ > 0, ∃ K₆ > 0, ∀ {T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K γ α lam T τ₀ u₀ τ u →
      InitBound17 C₀ τ₀ u₀ →
      t₁ ∈ Ico 0 T →
      (∃ x₀,
        px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
          K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
            K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
        px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
          K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
            K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) →
      ∃ Y φ : ℝ → ℝ,
        Y 0 < -N ∧
        ContinuousOn Y (Icc 0 t₁) ∧
        (∀ t ∈ Icc 0 t₁, 0 < φ t ∧ φ t ≤ repairedM0 K γ C₀) ∧
        ∀ t ∈ Icc 0 t₁, HasDerivWithinAt Y
          (riccatiA0 K γ α lam (φ t) t - riccatiA2 K γ α lam (φ t) t * (Y t) ^ 2)
          (Icc 0 t₁) t := by
  have hγ1 : 1 < γ := by linarith
  have hγ3 : γ ≠ 3 := by linarith
  obtain ⟨K₅, hK₅, K₆, hK₆, hbridge⟩ :=
    riccati_init_threshold hK hγ hα (repairedM0_pos hK hγ1 hC₀) (riccatiExp_pos γ α lam 0) hN
  refine ⟨K₅, hK₅, K₆, hK₆, fun {T t₁ τ₀ u₀ τ u} h hinit ht₁ ⟨x₀, hx₀⟩ ↦ ?_⟩
  have hbdd := (lem1_1_uniform_bound hK hγ1 hα h hinit le_rfl).2
  have h0_ico : (0 : ℝ) ∈ Ico 0 T := left_mem_Ico.mpr h.pos_T
  have hφ₀_pos : 0 < phiFun K γ (τ (x₀, 0)) := phiFun_pos hK hγ1 (h.pos_τ x₀ 0 h0_ico)
  have hφ₀_le : phiFun K γ (τ (x₀, 0)) ≤ repairedM0 K γ C₀ := (hbdd x₀ 0 h0_ico).2.2
  have h0_icc : (0 : ℝ) ∈ Icc 0 t₁ := left_mem_Icc.mpr ht₁.1
  have h10 : (1 + (0 : ℝ)) ^ lam = 1 := by simp
  rcases hx₀ with hw | hz
  · obtain ⟨γ_f, hγ0, hγ_cont, hγ_deriv⟩ := h.exists_fwd_char hK hγ1 ht₁ h0_icc (x₀ := x₀)
    have hY_deriv := lem1_2_fwd hK hγ1 hγ3 hlam h ht₁ hγ_cont hγ_deriv
    refine ⟨fun s ↦ riccatiY K γ α lam τ u (γ_f s) s, fun s ↦ phiFun K γ (τ (γ_f s, s)),
      ?_, fun t ht ↦ (hY_deriv t ht).continuousWithinAt, fun t ht ↦ ?_, hY_deriv⟩
    · dsimp only; rw [hγ0, riccatiY_apply, h.px_riemannW h0_ico]
      simpa only [h10, mul_one] using hbridge hφ₀_pos hφ₀_le hw
    · have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
      exact ⟨phiFun_pos hK hγ1 (h.pos_τ (γ_f t) t ht_ico), (hbdd (γ_f t) t ht_ico).2.2⟩
  · obtain ⟨γ_b, hγ0, hγ_cont, hγ_deriv⟩ := h.exists_bwd_char hK hγ1 ht₁ h0_icc (x₀ := x₀)
    have hQ_deriv := lem1_2_bwd hK hγ1 hγ3 hlam h ht₁ hγ_cont hγ_deriv
    refine ⟨fun s ↦ riccatiQ K γ α lam τ u (γ_b s) s, fun s ↦ phiFun K γ (τ (γ_b s, s)),
      ?_, fun t ht ↦ (hQ_deriv t ht).continuousWithinAt, fun t ht ↦ ?_, hQ_deriv⟩
    · dsimp only; rw [hγ0, riccatiQ_apply, h.px_riemannZ h0_ico]
      simpa only [h10, mul_one] using hbridge hφ₀_pos hφ₀_le hz
    · have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
      exact ⟨phiFun_pos hK hγ1 (h.pos_τ (γ_b t) t ht_ico), (hbdd (γ_b t) t ht_ico).2.2⟩

/-- Critical-damping (`λ = 1`) analogue of `exists_riccati_char_of_init_lt`. -/
private lemma exists_riccatiOne_char_of_init_lt {K γ α C₀ N : ℝ}
    (hK : 0 < K) (hγ : 3 < γ) (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hN : 0 < N) :
    ∃ K₅ > 0, ∃ K₆ > 0, ∀ {T t₁ : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K γ α 1 T τ₀ u₀ τ u →
      InitBound17 C₀ τ₀ u₀ →
      t₁ ∈ Ico 0 T →
      (∃ x₀,
        px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
          K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
            K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
        px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
          K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
            K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) →
      ∃ Y φ : ℝ → ℝ,
        Y 0 < -N ∧
        ContinuousOn Y (Icc 0 t₁) ∧
        (∀ t ∈ Icc 0 t₁, 0 < φ t ∧ φ t ≤ repairedM0 K γ C₀) ∧
        ∀ t ∈ Icc 0 t₁, HasDerivWithinAt Y
          (riccatiA0One K γ α (φ t) t - riccatiA2One K γ α (φ t) t * (Y t) ^ 2)
          (Icc 0 t₁) t := by
  have hγ1 : 1 < γ := by linarith
  have hγ3 : γ ≠ 3 := by linarith
  obtain ⟨K₅, hK₅, K₆, hK₆, hbridge⟩ := riccati_init_threshold hK hγ hα
    (repairedM0_pos hK hγ1 hC₀) (riccatiExpOne_pos (γ := γ) (α := α) le_rfl) hN
  refine ⟨K₅, hK₅, K₆, hK₆, fun {T t₁ τ₀ u₀ τ u} h hinit ht₁ ⟨x₀, hx₀⟩ ↦ ?_⟩
  have hbdd := (lem1_1_uniform_bound hK hγ1 hα h hinit le_rfl).2
  have h0_ico : (0 : ℝ) ∈ Ico 0 T := left_mem_Ico.mpr h.pos_T
  have hφ₀_pos : 0 < phiFun K γ (τ (x₀, 0)) := phiFun_pos hK hγ1 (h.pos_τ x₀ 0 h0_ico)
  have hφ₀_le : phiFun K γ (τ (x₀, 0)) ≤ repairedM0 K γ C₀ := (hbdd x₀ 0 h0_ico).2.2
  have h0_icc : (0 : ℝ) ∈ Icc 0 t₁ := left_mem_Icc.mpr ht₁.1
  rcases hx₀ with hw | hz
  · obtain ⟨γ_f, hγ0, hγ_cont, hγ_deriv⟩ := h.exists_fwd_char hK hγ1 ht₁ h0_icc (x₀ := x₀)
    have hY_deriv := lem1_2_lam_one_fwd hK hγ1 hγ3 h ht₁ hγ_cont hγ_deriv
    refine ⟨fun s ↦ riccatiYOne K γ α τ u (γ_f s) s, fun s ↦ phiFun K γ (τ (γ_f s, s)),
      ?_, fun t ht ↦ (hY_deriv t ht).continuousWithinAt, fun t ht ↦ ?_, hY_deriv⟩
    · dsimp only; rw [hγ0, riccatiYOne_apply, h.px_riemannW h0_ico]
      simpa only [add_zero, mul_one] using hbridge hφ₀_pos hφ₀_le hw
    · have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
      exact ⟨phiFun_pos hK hγ1 (h.pos_τ (γ_f t) t ht_ico), (hbdd (γ_f t) t ht_ico).2.2⟩
  · obtain ⟨γ_b, hγ0, hγ_cont, hγ_deriv⟩ := h.exists_bwd_char hK hγ1 ht₁ h0_icc (x₀ := x₀)
    have hQ_deriv := lem1_2_lam_one_bwd hK hγ1 hγ3 h ht₁ hγ_cont hγ_deriv
    refine ⟨fun s ↦ riccatiQOne K γ α τ u (γ_b s) s, fun s ↦ phiFun K γ (τ (γ_b s, s)),
      ?_, fun t ht ↦ (hQ_deriv t ht).continuousWithinAt, fun t ht ↦ ?_, hQ_deriv⟩
    · dsimp only; rw [hγ0, riccatiQOne_apply, h.px_riemannZ h0_ico]
      simpa only [add_zero, mul_one] using hbridge hφ₀_pos hφ₀_le hz
    · have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
      exact ⟨phiFun_pos hK hγ1 (h.pos_τ (γ_b t) t ht_ico), (hbdd (γ_b t) t ht_ico).2.2⟩

/-! ### Theorem 2.4 (`\ref{thm1.3}`, `γ > 3, λ ≠ 1`) and Theorem 2.2 (`\ref{thm1.1}`) -/

/-- Theorem 2.4 (`\ref{thm1.3}`, singularity formation for `γ > 3` and `λ ≠ 1`): there exist
positive constants `K₅, K₆, T_max` depending only on `K, γ, α, λ, C₀` such that any classical `C¹`
Euler solution on `ℝ × [0, T)` with initial data satisfying (1.7) and either (1.8) or (1.9) has
lifespan `T ≤ T_max`. -/
theorem thm1_3 {K γ α lam C₀ : ℝ}
    (hK : 0 < K) (hγ : 3 < γ) (hα : 0 ≤ α) (hlam : lam ≠ 1) (hC₀ : 0 < C₀) :
    ∃ K₅ > 0, ∃ K₆ > 0, ∃ T_max > 0,
      ∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        IsEulerSolution K γ α lam T τ₀ u₀ τ u →
        InitBound17 C₀ τ₀ u₀ →
        (∃ x₀,
          px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
            K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
              K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
          px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
            K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
              K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) →
        T ≤ T_max := by
  have hγ1 : 1 < γ := by linarith
  set M₀ : ℝ := repairedM0 K γ C₀
  have hM₀ : 0 < M₀ := repairedM0_pos hK hγ1 hC₀
  set c₀ : ℝ := (kC K γ * (γ + 1)) / (2 * (γ - 1)) * M₀ ^ (-((γ - 3) / (2 * (γ - 1))))
  have hc₀ : 0 < c₀ := mul_pos
    (div_pos (mul_pos (kC_pos hK hγ1) (by linarith)) (by linarith))
    (Real.rpow_pos_of_pos hM₀ _)
  rcases lt_or_gt_of_ne hlam with hlam_lt | hlam_gt
  · by_cases hcase : α = 0 ∨ lam ≤ α * (γ - 1) / (γ - 3)
    · -- Case 2a: `λ < 1` and (`α = 0` or `λ ≤ α(γ-1)/(γ-3)`), where `a₀ ≤ 0` for all `t ≥ 0`.
      set c₁ : ℝ := c₀ * (riccatiExp γ α lam 1)⁻¹
      have hc₁ : 0 < c₁ := mul_pos hc₀ (inv_pos.mpr (riccatiExp_pos γ α lam 1))
      obtain ⟨K₅, hK₅, K₆, hK₆, hchar⟩ :=
        exists_riccati_char_of_init_lt hK hγ hα hlam hC₀ (div_pos two_pos hc₁)
      refine ⟨K₅, hK₅, K₆, hK₆, 1, one_pos, fun h hinit hdata ↦ ?_⟩
      by_contra hT; push Not at hT
      obtain ⟨Y, φ, hY0, hY_cont, hφ, hY_deriv⟩ := hchar h hinit ⟨zero_le_one, hT⟩ hdata
      have hineq : ∀ t ∈ Ioo 0 1,
          riccatiA0 K γ α lam (φ t) t - riccatiA2 K γ α lam (φ t) t * (Y t) ^ 2 ≤
            -c₁ * (Y t) ^ 2 := by
        intro t ht
        have ht_icc : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
        have ha0 : riccatiA0 K γ α lam (φ t) t ≤ 0 := by
          refine riccatiA0_nonpos_of_num_le hK hγ ht.1.le (hφ t ht_icc).1 ?_
          rcases hcase with rfl | hle
          · simp
          · rcases le_or_gt lam 0 with hlam0 | hlam_pos
            · exact (mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hlam0 hα)
                    (by linarith)) (by linarith))
                (Real.rpow_pos_of_pos (by linarith [ht.1]) _).le).trans (by positivity)
            · have hrpow : (1 + t) ^ (lam - 1) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith)
              have h1 := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith)).mp hle)
                (mul_nonneg hα (by linarith : 0 ≤ γ - 1))
              have hnonneg : 0 ≤ lam * α * (γ - 1) * (γ - 3) := by positivity
              calc lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1)
                  ≤ lam * α * (γ - 1) * (γ - 3) * 1 := mul_le_mul_of_nonneg_left hrpow hnonneg
                _ ≤ α ^ 2 * (γ - 1) ^ 2 := by linarith
        have ha2 : c₁ ≤ riccatiA2 K γ α lam (φ t) t :=
          (mul_le_mul_of_nonneg_left (inv_anti₀ (riccatiExp_pos γ α lam t)
            (riccatiExp_le_of_le hγ hα hlam_lt ht.1.le ht.2.le)) hc₀.le).trans
            (riccatiA2_ge hK hγ (hφ t ht_icc).1 (hφ t ht_icc).2)
        nlinarith [sq_nonneg (Y t)]
      have hY0' : Y 0 < -1 / (c₁ * 1) := by
        have hpos : 0 < 1 / c₁ := div_pos one_pos hc₁
        rw [mul_one, neg_div]
        linarith [show (2 : ℝ) / c₁ = 2 * (1 / c₁) by ring]
      exact pure_riccati_blowup_contradiction one_pos hc₁ hY_cont hY_deriv hineq hY0'
    · -- Case 2b: `0 < α` and `α(γ-1)/(γ-3) < λ < 1` (two-phase blow-up across `t₀`).
      push Not at hcase
      have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hcase.1)
      have hlam_lo : α * (γ - 1) / (γ - 3) < lam := hcase.2
      have hlam_pos : 0 < lam :=
        (div_pos (mul_pos hα_pos (by linarith)) (by linarith)).trans hlam_lo
      set r : ℝ := α * (γ - 1) / (lam * (γ - 3))
      have hr_pos : 0 < r := div_pos (mul_pos hα_pos (by linarith)) (mul_pos hlam_pos (by linarith))
      have hr_lt_one : r < 1 := by
        rw [div_lt_one (mul_pos hlam_pos (by linarith))]
        linarith [(div_lt_iff₀ (by linarith : 0 < γ - 3)).mp hlam_lo]
      set t₀ : ℝ := r ^ (1 / (lam - 1)) - 1
      have ht₀_pos : 0 < t₀ := by
        have hinv : r ^ (1 / (lam - 1)) = (r ^ (1 / (1 - lam)))⁻¹ := by
          rw [← Real.rpow_neg hr_pos.le]
          congr 1
          have hne : 1 - lam ≠ 0 := by linarith
          have hne' : lam - 1 ≠ 0 := by linarith
          field_simp [hne, hne']; ring
        have hgt : 1 < r ^ (1 / (lam - 1)) := by
          rw [hinv, one_lt_inv_iff₀]
          exact ⟨Real.rpow_pos_of_pos hr_pos _,
            Real.rpow_lt_one hr_pos.le hr_lt_one (div_pos one_pos (by linarith))⟩
        linarith
      have ht₀_eq : (1 + t₀) ^ (lam - 1) = r := by
        rw [show 1 + t₀ = r ^ (1 / (lam - 1)) by dsimp only [t₀]; ring,
          ← Real.rpow_mul hr_pos.le, one_div_mul_cancel (by linarith : lam - 1 ≠ 0), Real.rpow_one]
      set t₁ : ℝ := t₀ + 1
      set K5hat : ℝ := (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) *
        M₀ ^ ((γ - 3) / (2 * (γ - 1))) * riccatiExp γ α lam t₀
      have hK5hat : 0 ≤ K5hat := mul_nonneg (mul_nonneg
        (div_nonneg (by positivity) (mul_pos (kC_pos hK hγ1) (sq_pos_of_pos (by linarith))).le)
        (Real.rpow_pos_of_pos hM₀ _).le) (riccatiExp_pos γ α lam t₀).le
      set K6hat : ℝ := c₀ * (riccatiExp γ α lam t₀)⁻¹
      have hK6hat : 0 < K6hat := mul_pos hc₀ (inv_pos.mpr (riccatiExp_pos γ α lam t₀))
      set c_after : ℝ := c₀ * (riccatiExp γ α lam t₁)⁻¹
      have hc_after : 0 < c_after := mul_pos hc₀ (inv_pos.mpr (riccatiExp_pos γ α lam t₁))
      set N : ℝ := max (2 / c_after) (Real.sqrt (K5hat / K6hat) + 1)
      have hN : 0 < N := lt_of_lt_of_le (div_pos two_pos hc_after) (le_max_left _ _)
      obtain ⟨K₅, hK₅, K₆, hK₆, hchar⟩ := exists_riccati_char_of_init_lt hK hγ hα hlam hC₀ hN
      refine ⟨K₅, hK₅, K₆, hK₆, t₁, by linarith, fun h hinit hdata ↦ ?_⟩
      by_contra hT; push Not at hT
      obtain ⟨Y, φ, hY0, hY_cont, hφ, hY_deriv⟩ := hchar h hinit ⟨by linarith, hT⟩ hdata
      have hphase1 : ∀ t ∈ Ioo 0 t₀,
          riccatiA0 K γ α lam (φ t) t - riccatiA2 K γ α lam (φ t) t * (Y t) ^ 2 ≤
            -K6hat * (Y t) ^ 2 + K5hat := by
        intro t ht
        have ht_icc : t ∈ Icc 0 t₁ := ⟨ht.1.le, by linarith [ht.2]⟩
        have hE_le := riccatiExp_le_of_le hγ hα hlam_lt ht.1.le ht.2.le
        have ha0 := riccatiA0_le_of_nonneg_lam hK hγ hα hlam_pos.le ht.1.le
          (hφ t ht_icc).1 (hφ t ht_icc).2 hE_le
        have ha2 : K6hat ≤ riccatiA2 K γ α lam (φ t) t :=
          (mul_le_mul_of_nonneg_left (inv_anti₀ (riccatiExp_pos γ α lam t) hE_le) hc₀.le).trans
            (riccatiA2_ge hK hγ (hφ t ht_icc).1 (hφ t ht_icc).2)
        nlinarith [sq_nonneg (Y t)]
      have hphase2 : ∀ t ∈ Ioo t₀ t₁,
          riccatiA0 K γ α lam (φ t) t - riccatiA2 K γ α lam (φ t) t * (Y t) ^ 2 ≤
            -c_after * (Y t) ^ 2 := by
        intro t ht
        have ht0 : 0 ≤ t := ht₀_pos.le.trans ht.1.le
        have ht_icc : t ∈ Icc 0 t₁ := ⟨ht0, ht.2.le⟩
        have ha0 : riccatiA0 K γ α lam (φ t) t ≤ 0 := by
          refine riccatiA0_nonpos_of_num_le hK hγ ht0 (hφ t ht_icc).1 ?_
          have hrpow : (1 + t) ^ (lam - 1) ≤ r := by
            rw [← ht₀_eq]
            exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.1]) (by linarith)
          have hmul := mul_le_mul_of_nonneg_left hrpow
            (by positivity : 0 ≤ lam * α * (γ - 1) * (γ - 3))
          have heq : lam * α * (γ - 1) * (γ - 3) * r = α ^ 2 * (γ - 1) ^ 2 := by
            dsimp only [r]; field_simp [hlam_pos.ne', (by linarith : γ - 3 ≠ 0)]
          linarith
        have ha2 : c_after ≤ riccatiA2 K γ α lam (φ t) t :=
          (mul_le_mul_of_nonneg_left (inv_anti₀ (riccatiExp_pos γ α lam t)
            (riccatiExp_le_of_le hγ hα hlam_lt ht0 ht.2.le)) hc₀.le).trans
            (riccatiA2_ge hK hγ (hφ t ht_icc).1 (hφ t ht_icc).2)
        nlinarith [sq_nonneg (Y t)]
      have hint : 1 / N < ∫ _ in t₀..t₁, c_after := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show t₁ - t₀ = 1 by dsimp only [t₁]; ring, one_mul, div_lt_iff₀ hN]
        have hle : 2 / c_after ≤ N := le_max_left _ _
        have h2 := (div_le_iff₀ hc_after).mp hle
        linarith
      exact riccati_two_phase_blowup ht₀_pos.le (by linarith : t₀ < t₁) hK6hat hK5hat
        hY_cont hY_deriv hphase1 continuousOn_const (fun _ _ ↦ hc_after.le) hphase2
        hN ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) hint hY0
  · -- Case 1: `λ > 1`, where `a₀ ≤ K5tilde` and `a₂ ≥ c₀ > 0` uniformly for all `t ≥ 0`.
    set K5tilde : ℝ := (lam * α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) *
      M₀ ^ ((γ - 3) / (2 * (γ - 1)))
    have hK5tilde : 0 ≤ K5tilde := mul_nonneg
      (div_nonneg (by positivity) (mul_pos (kC_pos hK hγ1) (sq_pos_of_pos (by linarith))).le)
      (Real.rpow_pos_of_pos hM₀ _).le
    set N : ℝ := max (2 / (c₀ * 1)) (2 * Real.sqrt (K5tilde / c₀)) + 1
    have hN : 0 < N := by
      have h1 : 0 < 2 / (c₀ * 1) := div_pos two_pos (by linarith)
      linarith [le_max_left (2 / (c₀ * 1)) (2 * Real.sqrt (K5tilde / c₀))]
    obtain ⟨K₅, hK₅, K₆, hK₆, hchar⟩ := exists_riccati_char_of_init_lt hK hγ hα hlam hC₀ hN
    refine ⟨K₅, hK₅, K₆, hK₆, 1, one_pos, fun h hinit hdata ↦ ?_⟩
    by_contra hT; push Not at hT
    obtain ⟨Y, φ, hY0, hY_cont, hφ, hY_deriv⟩ := hchar h hinit ⟨zero_le_one, hT⟩ hdata
    have hineq : ∀ t ∈ Ioo 0 1,
        riccatiA0 K γ α lam (φ t) t - riccatiA2 K γ α lam (φ t) t * (Y t) ^ 2 ≤
          -c₀ * (Y t) ^ 2 + K5tilde := by
      intro t ht
      have ht_icc : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
      have hE_le := riccatiExp_le_one_of_one_lt hγ hα hlam_gt ht.1.le
      have ha0 : riccatiA0 K γ α lam (φ t) t ≤ K5tilde := by
        simpa only [K5tilde, mul_one] using riccatiA0_le_of_nonneg_lam hK hγ hα (by linarith)
          ht.1.le (hφ t ht_icc).1 (hφ t ht_icc).2 hE_le
      have ha2 : c₀ ≤ riccatiA2 K γ α lam (φ t) t := by
        calc c₀ = c₀ * 1 := (mul_one c₀).symm
          _ ≤ c₀ * (riccatiExp γ α lam t)⁻¹ :=
            mul_le_mul_of_nonneg_left ((one_le_inv₀ (riccatiExp_pos γ α lam t)).mpr hE_le) hc₀.le
          _ ≤ riccatiA2 K γ α lam (φ t) t := riccatiA2_ge hK hγ (hφ t ht_icc).1 (hφ t ht_icc).2
      nlinarith [sq_nonneg (Y t)]
    exact perturbed_riccati_blowup_contradiction one_pos hc₀ hK5tilde hY_cont hY_deriv hineq
      (by linarith)

/-- Corollary of Theorem 2.4 (`\ref{thm1.3}`): no global `C¹` Euler solution exists when `γ > 3`,
`λ ≠ 1`, and the initial data satisfy (1.7) together with (1.8) or (1.9). -/
theorem thm1_3_no_global_solution {K γ α lam C₀ : ℝ}
    (hK : 0 < K) (hγ : 3 < γ) (hα : 0 ≤ α) (hlam : lam ≠ 1) (hC₀ : 0 < C₀) :
    ∃ K₅ > 0, ∃ K₆ > 0,
      ∀ {τ₀ u₀ : ℝ → ℝ}, InitBound17 C₀ τ₀ u₀ →
        ¬ ∃ τ u : ℝ × ℝ → ℝ,
          (∀ T > 0, IsEulerSolution K γ α lam T τ₀ u₀ τ u) ∧
          (∃ x₀,
            px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
              K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
                K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
            px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
              K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
                K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) := by
  obtain ⟨K₅, hK₅, K₆, hK₆, T_max, hT_max, hbound⟩ := thm1_3 hK hγ hα hlam hC₀
  refine ⟨K₅, hK₅, K₆, hK₆, fun hinit ⟨τ, u, hglob, hdata⟩ ↦ ?_⟩
  linarith [hbound (hglob (T_max + 1) (by linarith)) hinit hdata]

/-- Theorem 2.2 (`\ref{thm1.1}`, Sui–Yu finite-time blow-up for `γ > 3` in the non-intermediate
damping regimes `λ < min(1, α(γ-1)/(γ-3))` or `λ > max(1, α(γ-1)/(γ-3))`): immediate consequence
of Theorem 2.4 (`\ref{thm1.3}`, corresponding directly to Case 1 and Case 2a). -/
theorem thm1_1 {K γ α lam C₀ : ℝ}
    (hK : 0 < K) (hγ : 3 < γ) (hα : 0 ≤ α)
    (hlam : lam < min 1 (α * (γ - 1) / (γ - 3)) ∨ max 1 (α * (γ - 1) / (γ - 3)) < lam)
    (hC₀ : 0 < C₀) :
    ∃ K₁ > 0, ∃ K₂ > 0, ∃ T_max > 0,
      ∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        IsEulerSolution K γ α lam T τ₀ u₀ τ u →
        InitBound17 C₀ τ₀ u₀ →
        (∃ x₀,
          px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
            K₁ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
              K₂ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
          px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
            K₁ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
              K₂ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) →
        T ≤ T_max := by
  have hlam_ne : lam ≠ 1 :=
    hlam.elim (fun h1 ↦ ((lt_min_iff.mp h1).1).ne) (fun h2 ↦ ((max_lt_iff.mp h2).1).ne')
  exact thm1_3 hK hγ hα hlam_ne hC₀

/-! ### Remark 3.1 (`\ref{rem4.1}`, `γ > 3, λ = 1`) -/

/-- Remark 3.1 (`\ref{rem4.1}`, singularity formation for `γ > 3` and critical damping `λ = 1`):
finite-time breakdown with uniform lifespan bound `T ≤ 1` whenever `0 ≤ α ≤ 2(γ-3)/(3γ-1)` or
`α ≥ (γ-3)/(γ-1)`. -/
theorem rem4_1_blowup_lam_one {K γ α C₀ : ℝ}
    (hK : 0 < K) (hγ : 3 < γ) (hα : 0 ≤ α)
    (hα_range : α ≤ 2 * (γ - 3) / (3 * γ - 1) ∨ (γ - 3) / (γ - 1) ≤ α)
    (hC₀ : 0 < C₀) :
    ∃ K₅ > 0, ∃ K₆ > 0, ∃ T_max > 0,
      ∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        IsEulerSolution K γ α 1 T τ₀ u₀ τ u →
        InitBound17 C₀ τ₀ u₀ →
        (∃ x₀,
          px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
            K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
              K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
          px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
            K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
              K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) →
        T ≤ T_max := by
  have hγ1 : 1 < γ := by linarith
  set M₀ : ℝ := repairedM0 K γ C₀
  have hM₀ : 0 < M₀ := repairedM0_pos hK hγ1 hC₀
  set c₀ : ℝ := (kC K γ * (γ + 1)) / (2 * (γ - 1)) * M₀ ^ (-((γ - 3) / (2 * (γ - 1))))
  have hc₀ : 0 < c₀ := mul_pos
    (div_pos (mul_pos (kC_pos hK hγ1) (by linarith)) (by linarith))
    (Real.rpow_pos_of_pos hM₀ _)
  set c₁ : ℝ := c₀ * (riccatiExpOne γ α 1)⁻¹
  have hc₁ : 0 < c₁ := mul_pos hc₀ (inv_pos.mpr (riccatiExpOne_pos zero_le_one))
  have ha2_ge : ∀ {φ t : ℝ}, 0 ≤ t → t ≤ 1 → 0 < φ → φ ≤ M₀ → c₁ ≤ riccatiA2One K γ α φ t := by
    intro φ t ht0 ht1 hφ0 hφle
    have hmono : riccatiExpOne γ α t ≤ riccatiExpOne γ α 1 := by
      rw [riccatiExpOne_apply, riccatiExpOne_apply]
      exact Real.rpow_le_rpow (by linarith) (by linarith)
        (div_nonneg (mul_nonneg hα (by linarith)) (by linarith))
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (riccatiExpOne_pos ht0) hmono) hc₀.le).trans
      (riccatiA2One_ge hK hγ ht0 hφ0 hφle)
  rcases hα_range with hα_lo | hα_hi
  · set Ktilde : ℝ := (α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2) *
      M₀ ^ ((γ - 3) / (2 * (γ - 1)))
    have hKtilde : 0 ≤ Ktilde := mul_nonneg
      (div_nonneg (by positivity) (mul_pos (kC_pos hK hγ1) (sq_pos_of_pos (by linarith))).le)
      (Real.rpow_pos_of_pos hM₀ _).le
    set N : ℝ := max (2 / (c₁ * 1)) (2 * Real.sqrt (Ktilde / c₁)) + 1
    have hN : 0 < N := by
      have h1 : 0 < 2 / (c₁ * 1) := div_pos two_pos (by linarith)
      linarith [le_max_left (2 / (c₁ * 1)) (2 * Real.sqrt (Ktilde / c₁))]
    obtain ⟨K₅, hK₅, K₆, hK₆, hchar⟩ := exists_riccatiOne_char_of_init_lt hK hγ hα hC₀ hN
    refine ⟨K₅, hK₅, K₆, hK₆, 1, one_pos, fun h hinit hdata ↦ ?_⟩
    by_contra hT; push Not at hT
    obtain ⟨Y, φ, hY0, hY_cont, hφ, hY_deriv⟩ := hchar h hinit ⟨zero_le_one, hT⟩ hdata
    have hineq : ∀ t ∈ Ioo 0 1,
        riccatiA0One K γ α (φ t) t - riccatiA2One K γ α (φ t) t * (Y t) ^ 2 ≤
          -c₁ * (Y t) ^ 2 + Ktilde := by
      intro t ht
      have ht_icc : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
      have hE_le_sq : riccatiExpOne γ α t ≤ (1 + t) ^ 2 := by
        rw [riccatiExpOne_apply]
        have hexp : α * (3 * γ - 1) / (2 * (γ - 3)) ≤ (2 : ℝ) := by
          have h1 : α * (3 * γ - 1) / (2 * (γ - 3)) ≤ 1 :=
            (div_le_one (by linarith : 0 < 2 * (γ - 3))).mpr ((le_div_iff₀ (by linarith)).mp hα_lo)
          linarith
        calc _ ≤ (1 + t) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) hexp
          _ = (1 + t) ^ 2 := Real.rpow_two (1 + t)
      have ha0 : riccatiA0One K γ α (φ t) t ≤ Ktilde := by
        rw [riccatiA0One_apply]
        have hB : 0 < kC K γ * (γ - 3) ^ 2 :=
          mul_pos (kC_pos hK hγ1) (sq_pos_of_pos (by linarith))
        have hsq : 0 < (1 + t) ^ 2 := sq_pos_of_pos (by linarith [ht.1])
        have hnum : α * (γ - 1) * (γ - 3) - α ^ 2 * (γ - 1) ^ 2 ≤ α * (γ - 1) * (γ - 3) := by
          linarith [mul_nonneg (sq_nonneg α) (sq_nonneg (γ - 1))]
        have hφq_pos : 0 < (φ t) ^ ((γ - 3) / (2 * (γ - 1))) :=
          Real.rpow_pos_of_pos (hφ t ht_icc).1 _
        have hφq_le : (φ t) ^ ((γ - 3) / (2 * (γ - 1))) ≤ M₀ ^ ((γ - 3) / (2 * (γ - 1))) :=
          Real.rpow_le_rpow (hφ t ht_icc).1.le (hφ t ht_icc).2
            (div_nonneg (by linarith) (by linarith))
        have hE_pos : 0 < riccatiExpOne γ α t := riccatiExpOne_pos ht.1.le
        have h1 := div_le_div_of_nonneg_right hnum (mul_pos hB hsq).le
        calc _ ≤ ((α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ 2)) *
                (φ t) ^ ((γ - 3) / (2 * (γ - 1))) * riccatiExpOne γ α t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hφq_pos.le) hE_pos.le
          _ = ((α * (γ - 1) * (γ - 3)) / (kC K γ * (γ - 3) ^ 2)) *
                (φ t) ^ ((γ - 3) / (2 * (γ - 1))) * (riccatiExpOne γ α t / (1 + t) ^ 2) := by
              field_simp [hB.ne', hsq.ne']
          _ ≤ Ktilde * 1 := mul_le_mul
              (mul_le_mul_of_nonneg_left hφq_le (div_nonneg (by positivity) hB.le))
              ((div_le_one hsq).mpr hE_le_sq) (div_nonneg hE_pos.le hsq.le) hKtilde
          _ = Ktilde := mul_one _
      have ha2 := ha2_ge ht.1.le ht.2.le (hφ t ht_icc).1 (hφ t ht_icc).2
      nlinarith [sq_nonneg (Y t)]
    exact perturbed_riccati_blowup_contradiction one_pos hc₁ hKtilde hY_cont hY_deriv hineq
      (by linarith)
  · obtain ⟨K₅, hK₅, K₆, hK₆, hchar⟩ :=
      exists_riccatiOne_char_of_init_lt hK hγ hα hC₀ (div_pos two_pos hc₁)
    refine ⟨K₅, hK₅, K₆, hK₆, 1, one_pos, fun h hinit hdata ↦ ?_⟩
    by_contra hT; push Not at hT
    obtain ⟨Y, φ, hY0, hY_cont, hφ, hY_deriv⟩ := hchar h hinit ⟨zero_le_one, hT⟩ hdata
    have hineq : ∀ t ∈ Ioo 0 1,
        riccatiA0One K γ α (φ t) t - riccatiA2One K γ α (φ t) t * (Y t) ^ 2 ≤
          -c₁ * (Y t) ^ 2 := by
      intro t ht
      have ht_icc : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
      have ha0 : riccatiA0One K γ α (φ t) t ≤ 0 := by
        rw [riccatiA0One_apply]
        have hnum : α * (γ - 1) * (γ - 3) - α ^ 2 * (γ - 1) ^ 2 ≤ 0 := by
          have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).mp hα_hi)
            (mul_nonneg hα (by linarith : 0 ≤ γ - 1))
          linarith
        have hden : 0 < kC K γ * (γ - 3) ^ 2 * (1 + t) ^ 2 :=
          mul_pos (mul_pos (kC_pos hK hγ1) (sq_pos_of_pos (by linarith)))
            (sq_pos_of_pos (by linarith [ht.1]))
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hden.le)
            (Real.rpow_pos_of_pos (hφ t ht_icc).1 _).le)
          (riccatiExpOne_pos ht.1.le).le
      have ha2 := ha2_ge ht.1.le ht.2.le (hφ t ht_icc).1 (hφ t ht_icc).2
      nlinarith [sq_nonneg (Y t)]
    have hY0' : Y 0 < -1 / (c₁ * 1) := by
      have hpos : 0 < 1 / c₁ := div_pos one_pos hc₁
      rw [mul_one, neg_div]
      linarith [show (2 : ℝ) / c₁ = 2 * (1 / c₁) by ring]
    exact pure_riccati_blowup_contradiction one_pos hc₁ hY_cont hY_deriv hineq hY0'

/-- Corollary of Remark 3.1 (`\ref{rem4.1}`): no global `C¹` Euler solution exists in the
critical-damping blow-up regimes for `γ > 3` and `λ = 1`. -/
theorem rem4_1_no_global_solution {K γ α C₀ : ℝ}
    (hK : 0 < K) (hγ : 3 < γ) (hα : 0 ≤ α)
    (hα_range : α ≤ 2 * (γ - 3) / (3 * γ - 1) ∨ (γ - 3) / (γ - 1) ≤ α)
    (hC₀ : 0 < C₀) :
    ∃ K₅ > 0, ∃ K₆ > 0,
      ∀ {τ₀ u₀ : ℝ → ℝ}, InitBound17 C₀ τ₀ u₀ →
        ¬ ∃ τ u : ℝ × ℝ → ℝ,
          (∀ T > 0, IsEulerSolution K γ α 1 T τ₀ u₀ τ u) ∧
          (∃ x₀,
            px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
              K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
                K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
            px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
              K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
                K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) := by
  obtain ⟨K₅, hK₅, K₆, hK₆, T_max, hT_max, hbound⟩ :=
    rem4_1_blowup_lam_one hK hγ hα hα_range hC₀
  refine ⟨K₅, hK₅, K₆, hK₆, fun hinit ⟨τ, u, hglob, hdata⟩ ↦ ?_⟩
  linarith [hbound (hglob (T_max + 1) (by linarith)) hinit hdata]

/-! ### Gradient blow-up link and joint initial-data non-vacuity -/

/-- Extracts `|D(t)| → +∞` as `t → T⁻` from negative divergence of the Riccati combination with
positive continuous integrating factor `E` when `0 < φ(t) ≤ M₀` and `γ > 3`. -/
private lemma tendsto_abs_atTop_of_riccati_atBot {K γ α lam T M₀ : ℝ} {φ D E : ℝ → ℝ}
    (hK : 0 < K) (hγ : 3 < γ) (hT : 0 < T) (hM₀ : 0 < M₀)
    (hE_cont : ContinuousOn E (Icc 0 T)) (hE_pos : ∀ t ∈ Icc 0 T, 0 < E t)
    (hφ : ∀ t ∈ Ico 0 T, 0 < φ t ∧ φ t ≤ M₀)
    (hY : Tendsto
      (fun t ↦ (φ t ^ ((γ + 1) / (2 * (γ - 1))) * D t -
          (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
            φ t ^ ((γ - 3) / (2 * (γ - 1)))) * E t)
      (nhdsWithin T (Iio T)) atBot) :
    Tendsto (fun t ↦ |D t|) (nhdsWithin T (Iio T)) atTop := by
  have h1t_pos : ∀ t ∈ Icc 0 T, 0 < 1 + t := fun t ht ↦ by linarith [ht.1]
  obtain ⟨E_bd, hE_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
  set E_max : ℝ := max E_bd 1
  have hE_max_pos : 0 < E_max := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hE_le : ∀ t ∈ Icc 0 T, E t ≤ E_max := fun t ht ↦ by
    have hnorm := hE_bd t ht
    rw [Real.norm_eq_abs, abs_of_pos (hE_pos t ht)] at hnorm
    exact hnorm.trans (le_max_left _ _)
  have hkc : 0 < kC K γ := kC_pos hK (by linarith)
  have hS_cont : ContinuousOn (fun t : ℝ ↦ (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam))
      (Icc 0 T) :=
    continuousOn_const.div
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (h1t_pos t ht).ne'))
      (fun t ht ↦ mul_ne_zero (mul_ne_zero hkc.ne' (by linarith))
        (Real.rpow_pos_of_pos (h1t_pos t ht) lam).ne')
  obtain ⟨S_bd, hS_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hS_cont
  set S_max : ℝ := max S_bd 0
  have hS_max_nonneg : 0 ≤ S_max := le_max_right _ _
  have hS_le : ∀ t ∈ Icc 0 T,
      (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) ≤ S_max := fun t ht ↦ by
    have hnorm := hS_bd t ht
    rw [Real.norm_eq_abs] at hnorm
    exact ((le_abs_self _).trans hnorm).trans (le_max_left _ _)
  set A : ℝ := M₀ ^ ((γ + 1) / (2 * (γ - 1))) * E_max
  have hA_pos : 0 < A := mul_pos (Real.rpow_pos_of_pos hM₀ _) hE_max_pos
  set B : ℝ := S_max * M₀ ^ ((γ - 3) / (2 * (γ - 1))) * E_max
  let Y : ℝ → ℝ := fun t ↦ (φ t ^ ((γ + 1) / (2 * (γ - 1))) * D t -
    (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
      φ t ^ ((γ - 3) / (2 * (γ - 1)))) * E t
  have htend : Tendsto (fun t ↦ A⁻¹ * (-Y t + (-B))) (nhdsWithin T (Iio T)) atTop :=
    Tendsto.const_mul_atTop (inv_pos.mpr hA_pos)
      (tendsto_atTop_add_const_right _ (-B) (tendsto_neg_atBot_atTop.comp hY))
  refine tendsto_atTop_mono' (nhdsWithin T (Iio T)) ?_ htend
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hφp_pos : 0 < φ t ^ ((γ + 1) / (2 * (γ - 1))) := Real.rpow_pos_of_pos (hφ t ht_ico).1 _
  have hφp_le : φ t ^ ((γ + 1) / (2 * (γ - 1))) ≤ M₀ ^ ((γ + 1) / (2 * (γ - 1))) :=
    Real.rpow_le_rpow (hφ t ht_ico).1.le (hφ t ht_ico).2 (div_nonneg (by linarith) (by linarith))
  have hφq_pos : 0 < φ t ^ ((γ - 3) / (2 * (γ - 1))) := Real.rpow_pos_of_pos (hφ t ht_ico).1 _
  have hφq_le : φ t ^ ((γ - 3) / (2 * (γ - 1))) ≤ M₀ ^ ((γ - 3) / (2 * (γ - 1))) :=
    Real.rpow_le_rpow (hφ t ht_ico).1.le (hφ t ht_ico).2 (div_nonneg (by linarith) (by linarith))
  have hterm1 : -(M₀ ^ ((γ + 1) / (2 * (γ - 1))) * |D t|) ≤
      φ t ^ ((γ + 1) / (2 * (γ - 1))) * D t := by
    have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (D t)) hφp_pos.le
    have h3 := mul_le_mul_of_nonneg_right hφp_le (abs_nonneg (D t))
    linarith
  have hterm2 : (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
      φ t ^ ((γ - 3) / (2 * (γ - 1))) ≤ S_max * M₀ ^ ((γ - 3) / (2 * (γ - 1))) :=
    mul_le_mul (hS_le t ht_icc) hφq_le hφq_pos.le hS_max_nonneg
  have hinner : -(M₀ ^ ((γ + 1) / (2 * (γ - 1))) * |D t| +
      S_max * M₀ ^ ((γ - 3) / (2 * (γ - 1)))) ≤
      φ t ^ ((γ + 1) / (2 * (γ - 1))) * D t -
        (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
          φ t ^ ((γ - 3) / (2 * (γ - 1))) := by linarith
  have hnonneg_sum : 0 ≤ M₀ ^ ((γ + 1) / (2 * (γ - 1))) * |D t| +
      S_max * M₀ ^ ((γ - 3) / (2 * (γ - 1))) :=
    add_nonneg (mul_nonneg (Real.rpow_pos_of_pos hM₀ _).le (abs_nonneg _))
      (mul_nonneg hS_max_nonneg (Real.rpow_pos_of_pos hM₀ _).le)
  have hY_ge : -(A * |D t| + B) ≤ Y t := by
    have h1 := mul_le_mul_of_nonneg_right hinner (hE_pos t ht_icc).le
    have h2 := mul_le_mul_of_nonneg_left (hE_le t ht_icc) hnonneg_sum
    have h3 : (M₀ ^ ((γ + 1) / (2 * (γ - 1))) * |D t| +
          S_max * M₀ ^ ((γ - 3) / (2 * (γ - 1)))) * E_max = A * |D t| + B := by
      dsimp only [A, B]; ring
    dsimp only [Y]; linarith
  have hmul : A⁻¹ * (-Y t + (-B)) ≤ A⁻¹ * (A * |D t|) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hA_pos).le
  rwa [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul] at hmul

/-- Gradient blow-up link for `γ > 3` and `λ ≠ 1`: if either `riccatiY` or `riccatiQ` diverges to
`-∞` along a curve `γ_c` as `t → T⁻`, then `|u_x(γ_c(t), t)| + |τ_x(γ_c(t), t)| → +∞`. -/
theorem thm1_3_grad_blowup_of_riccati_atBot {K γ α lam T C₀ : ℝ} {τ₀ u₀ γ_c : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (hγ : 3 < γ) (hα : 0 ≤ α)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (hinit : InitBound17 C₀ τ₀ u₀)
    (hYQ : Tendsto (fun t ↦ riccatiY K γ α lam τ u (γ_c t) t) (nhdsWithin T (Iio T)) atBot ∨
      Tendsto (fun t ↦ riccatiQ K γ α lam τ u (γ_c t) t) (nhdsWithin T (Iio T)) atBot) :
    Tendsto (fun t ↦ |px u (γ_c t) t| + |px τ (γ_c t) t|) (nhdsWithin T (Iio T)) atTop := by
  have hγ1 : 1 < γ := by linarith
  set M₀ : ℝ := repairedM0 K γ C₀
  have hM₀ : 0 < M₀ := repairedM0_pos hK hγ1 hinit.pos_C₀
  have hbdd := (lem1_1_uniform_bound hK hγ1 hα h hinit le_rfl).2
  have hφ : ∀ t ∈ Ico 0 T, 0 < phiFun K γ (τ (γ_c t, t)) ∧ phiFun K γ (τ (γ_c t, t)) ≤ M₀ :=
    fun t ht ↦ ⟨phiFun_pos hK hγ1 (h.pos_τ (γ_c t) t ht), (hbdd (γ_c t) t ht).2.2⟩
  have hE_cont : ContinuousOn (riccatiExp γ α lam) (Icc 0 T) := by
    rw [riccatiExp_def]
    exact Real.continuous_exp.comp_continuousOn <| continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
        Or.inl (show (1 : ℝ) + t ≠ 0 by linarith [ht.1]))
  have hc_bdd : ∀ t ∈ Ico 0 T,
      soundSpeed K γ (τ (γ_c t, t)) ≤ kC K γ * M₀ ^ ((γ + 1) / (γ - 1)) := by
    intro t ht
    rw [soundSpeed_eq_kC_mul_phi_rpow hK hγ1 (h.pos_τ (γ_c t) t ht)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hφ t ht).1.le (hφ t ht).2 (div_nonneg (by linarith) (by linarith)))
      (kC_pos hK hγ1).le
  rcases hYQ with hY | hQ
  · exact tendsto_grad_atTop_of_abs_riemannW_atTop hγ1 h hc_bdd <|
      tendsto_abs_atTop_of_riccati_atBot hK hγ h.pos_T hM₀ hE_cont
        (fun t _ ↦ riccatiExp_pos γ α lam t) hφ (by simpa only [riccatiY_apply] using hY)
  · exact tendsto_grad_atTop_of_abs_riemannZ_atTop hγ1 h hc_bdd <|
      tendsto_abs_atTop_of_riccati_atBot hK hγ h.pos_T hM₀ hE_cont
        (fun t _ ↦ riccatiExp_pos γ α lam t) hφ (by simpa only [riccatiQ_apply] using hQ)

/-- Gradient blow-up link for `γ > 3` and critical damping `λ = 1`: if either `riccatiYOne` or
`riccatiQOne` diverges to `-∞` along a curve `γ_c` as `t → T⁻`, then
`|u_x(γ_c(t), t)| + |τ_x(γ_c(t), t)| → +∞`. -/
theorem rem4_1_grad_blowup_lam_one_of_riccati_atBot {K γ α T C₀ : ℝ} {τ₀ u₀ γ_c : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (hγ : 3 < γ) (hα : 0 ≤ α)
    (h : IsEulerSolution K γ α 1 T τ₀ u₀ τ u) (hinit : InitBound17 C₀ τ₀ u₀)
    (hYQ : Tendsto (fun t ↦ riccatiYOne K γ α τ u (γ_c t) t) (nhdsWithin T (Iio T)) atBot ∨
      Tendsto (fun t ↦ riccatiQOne K γ α τ u (γ_c t) t) (nhdsWithin T (Iio T)) atBot) :
    Tendsto (fun t ↦ |px u (γ_c t) t| + |px τ (γ_c t) t|) (nhdsWithin T (Iio T)) atTop := by
  have hγ1 : 1 < γ := by linarith
  set M₀ : ℝ := repairedM0 K γ C₀
  have hM₀ : 0 < M₀ := repairedM0_pos hK hγ1 hinit.pos_C₀
  have hbdd := (lem1_1_uniform_bound hK hγ1 hα h hinit le_rfl).2
  have hφ : ∀ t ∈ Ico 0 T, 0 < phiFun K γ (τ (γ_c t, t)) ∧ phiFun K γ (τ (γ_c t, t)) ≤ M₀ :=
    fun t ht ↦ ⟨phiFun_pos hK hγ1 (h.pos_τ (γ_c t) t ht), (hbdd (γ_c t) t ht).2.2⟩
  have hE_cont : ContinuousOn (riccatiExpOne γ α) (Icc 0 T) := by
    rw [riccatiExpOne_def]
    exact (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (show (1 : ℝ) + t ≠ 0 by linarith [ht.1])
  have hc_bdd : ∀ t ∈ Ico 0 T,
      soundSpeed K γ (τ (γ_c t, t)) ≤ kC K γ * M₀ ^ ((γ + 1) / (γ - 1)) := by
    intro t ht
    rw [soundSpeed_eq_kC_mul_phi_rpow hK hγ1 (h.pos_τ (γ_c t) t ht)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hφ t ht).1.le (hφ t ht).2 (div_nonneg (by linarith) (by linarith)))
      (kC_pos hK hγ1).le
  rcases hYQ with hY | hQ
  · exact tendsto_grad_atTop_of_abs_riemannW_atTop hγ1 h hc_bdd <|
      tendsto_abs_atTop_of_riccati_atBot (lam := 1) hK hγ h.pos_T hM₀ hE_cont
        (fun t ht ↦ riccatiExpOne_pos ht.1) hφ
        (by simpa only [riccatiYOne_apply, Real.rpow_one] using hY)
  · exact tendsto_grad_atTop_of_abs_riemannZ_atTop hγ1 h hc_bdd <|
      tendsto_abs_atTop_of_riccati_atBot (lam := 1) hK hγ h.pos_T hM₀ hE_cont
        (fun t ht ↦ riccatiExpOne_pos ht.1) hφ
        (by simpa only [riccatiQOne_apply, Real.rpow_one] using hQ)

/-- Explicit `C¹` initial-data witness `(τ₀, u₀)` satisfying `InitBound17 C₀ τ₀ u₀` and both
blow-up gradient inequalities at `x₀ = 0` for any `K₅, K₆ : ℝ`. -/
theorem init17_blowup_data_inhabited {K γ C₀ : ℝ} (hC₀ : 0 < C₀) (K₅ K₆ : ℝ) :
    ∃ τ₀ u₀ : ℝ → ℝ,
      ContDiff ℝ 1 τ₀ ∧
      ContDiff ℝ 1 u₀ ∧
      InitBound17 C₀ τ₀ u₀ ∧
      deriv u₀ 0 + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) 0 <
        K₅ * (phiFun K γ (τ₀ 0)) ^ (-(2 / (γ - 1))) -
          K₆ * (phiFun K γ (τ₀ 0)) ^ (-((γ + 1) / (2 * (γ - 1)))) ∧
      deriv u₀ 0 - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) 0 <
        K₅ * (phiFun K γ (τ₀ 0)) ^ (-(2 / (γ - 1))) -
          K₆ * (phiFun K γ (τ₀ 0)) ^ (-((γ + 1) / (2 * (γ - 1)))) := by
  set R : ℝ := K₅ * (phiFun K γ (C₀⁻¹ + 1)) ^ (-(2 / (γ - 1))) -
    K₆ * (phiFun K γ (C₀⁻¹ + 1)) ^ (-((γ + 1) / (2 * (γ - 1))))
  set A : ℝ := (|R| + 1) / C₀
  have hdu : deriv (fun x ↦ -C₀ * Real.sin (A * x)) 0 = -(|R| + 1) := by
    have hlin : HasDerivAt (fun x : ℝ ↦ A * x) A 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul A
    have hmul : HasDerivAt (fun x : ℝ ↦ -C₀ * Real.sin (A * x))
        (-C₀ * (Real.cos (A * 0) * A)) 0 :=
      ((Real.hasDerivAt_sin (A * 0)).comp 0 hlin).const_mul (-C₀)
    rw [hmul.deriv, mul_zero, Real.cos_zero, one_mul]
    dsimp only [A]; field_simp [hC₀.ne']
  have hdφ : deriv (fun _ : ℝ ↦ phiFun K γ (C₀⁻¹ + 1)) 0 = 0 := deriv_const 0 _
  refine ⟨fun _ ↦ C₀⁻¹ + 1, fun x ↦ -C₀ * Real.sin (A * x), contDiff_const,
    contDiff_const.mul ((Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul contDiff_id)),
    { pos_C₀ := hC₀
      abs_u₀_le := fun x ↦ by
        rw [abs_mul, abs_neg, abs_of_pos hC₀]
        calc C₀ * |Real.sin (A * x)| ≤ C₀ * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hC₀.le
          _ = C₀ := mul_one _
      inv_lt_τ₀ := fun _ ↦ by linarith },
    ?_, ?_⟩
  · rw [hdu, hdφ, add_zero]; linarith [neg_abs_le R]
  · rw [hdu, hdφ, sub_zero]; linarith [neg_abs_le R]

/-- Joint non-vacuity for `γ > 3` and `λ ≠ 1`: for every valid parameter tuple `(K, γ, α, λ, C₀)`
with `γ > 3` and `λ ≠ 1`, the lifespan bound constants `K₅, K₆, T_max` of `thm1_3` admit explicit
`C¹` initial data `(τ₀, u₀)` satisfying `InitBound17 C₀ τ₀ u₀` and both compression inequalities at
`x₀ = 0`. -/
theorem thm1_3_hypotheses_inhabited {K γ α lam C₀ : ℝ}
    (hK : 0 < K) (hγ : 3 < γ) (hα : 0 ≤ α) (hlam : lam ≠ 1) (hC₀ : 0 < C₀) :
    ∃ K₅ > 0, ∃ K₆ > 0, ∃ T_max > 0,
      (∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
        IsEulerSolution K γ α lam T τ₀ u₀ τ u →
        InitBound17 C₀ τ₀ u₀ →
        (∃ x₀,
          px u x₀ 0 + px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
            K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
              K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1)))) ∨
          px u x₀ 0 - px (fun q ↦ phiFun K γ (τ q)) x₀ 0 <
            K₅ * (phiFun K γ (τ (x₀, 0))) ^ (-(2 / (γ - 1))) -
              K₆ * (phiFun K γ (τ (x₀, 0))) ^ (-((γ + 1) / (2 * (γ - 1))))) →
        T ≤ T_max) ∧
      ∃ τ₀ u₀ : ℝ → ℝ,
        ContDiff ℝ 1 τ₀ ∧
        ContDiff ℝ 1 u₀ ∧
        InitBound17 C₀ τ₀ u₀ ∧
        deriv u₀ 0 + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) 0 <
          K₅ * (phiFun K γ (τ₀ 0)) ^ (-(2 / (γ - 1))) -
            K₆ * (phiFun K γ (τ₀ 0)) ^ (-((γ + 1) / (2 * (γ - 1)))) ∧
        deriv u₀ 0 - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) 0 <
          K₅ * (phiFun K γ (τ₀ 0)) ^ (-(2 / (γ - 1))) -
            K₆ * (phiFun K γ (τ₀ 0)) ^ (-((γ + 1) / (2 * (γ - 1)))) := by
  obtain ⟨K₅, hK₅, K₆, hK₆, T_max, hT_max, hbound⟩ := thm1_3 hK hγ hα hlam hC₀
  exact ⟨K₅, hK₅, K₆, hK₆, T_max, hT_max, hbound,
    init17_blowup_data_inhabited (K := K) (γ := γ) hC₀ K₅ K₆⟩

end Papers.arxiv_2201_07957

end
