/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Behr, Georg Dolzmann, Klaus Hackl,
   Ghina Jezdan, "Analytical and numerical relaxation results for models in soil mechanics",
   arXiv:2212.11783 (arXiv:2212.11783v1), https://arxiv.org/abs/2212.11783, DOI:
   https://doi.org/10.1007/s00161-023-01225-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11783.IncrementalCondensation
public import Papers.arxiv_2212_11783.RelaxationTheorem

/-!
# Three-Dimensional Heuristic Relaxation and 1D Finite-Element Optimality (`arXiv:2212.11783`)

Formalization of Sections 6 and 7.1 (discrete variational optimality) of Behr, Dolzmann, Hackl,
and Jezdan, *Analytical and numerical relaxation results for models in soil mechanics*
(`arXiv:2212.11783v1`, lines 685--806):

1. **Three-dimensional substitution and recovery of the condensed energy** (`\eqref{eqa1}`,
   lines 688--695): the affine triangular yield profile `rhoZero3D`, the formal three-dimensional
   relaxed energy `relaxedEnergy3D` obtained by substituting
   `(√(K / (2μ)) tr ε, ‖dev ε‖)` into `relaxedEnergy1D`, and verification that the same
   substitution applied to the one-dimensional condensed energy recovers `exactCondensedEnergy`
   (`\eqref{eq17}`).
2. **Closed-form domain energies and analytical stress tensors** (`\eqref{eqa3}`--`\eqref{eqa7.5}`,
   lines 697--755): piecewise equivalence of `relaxedEnergy3D` on `Y₁`, `Y₂`, `Y₃`, and `Y₄` with
   `relaxedEnergy3D_Y1`--`relaxedEnergy3D_Y4`, exact Fréchet gradients `HasGradientAt` matching
   `relaxedStress3D_Y1`--`relaxedStress3D_Y4` (including the left-branch specialization in
   `\eqref{eqa5.5}` and full cancellation in `\eqref{eqa6.5}`), and the guaranteed global lower
   bound `relaxedEnergy3D ≤ exactCondensedEnergy` (Section 8, line 864).
3. **One-dimensional finite-element discretization and affine minimizer optimality**
   (`\eqref{eq50}`, lines 783--795): nodal displacement energy `feEnergy1D`, telescoping strain
   average, and Jensen's-inequality proof that the affine displacement globally minimizes
   `feEnergy1D` for any convex energy density (in particular `relaxedEnergy1D`).

## Main declarations

* `VariationalPlasticity.rhoZero3D`, `VariationalPlasticity.relaxedEnergy3D`,
  `VariationalPlasticity.condensedEnergy1D_sub_eq_exactCondensedEnergy`.
* `VariationalPlasticity.relaxedEnergy3D_Y1`--`VariationalPlasticity.relaxedEnergy3D_Y4`,
  `VariationalPlasticity.relaxedEnergy3D_eq_Y1`--`VariationalPlasticity.relaxedEnergy3D_eq_Y4`.
* `VariationalPlasticity.relaxedStress3D_Y1`--`VariationalPlasticity.relaxedStress3D_Y4`,
  `VariationalPlasticity.hasGradientAt_relaxedEnergy3D_Y1`--
  `VariationalPlasticity.hasGradientAt_relaxedEnergy3D_Y4`.
* `VariationalPlasticity.relaxedEnergy3D_le_exactCondensedEnergy`: guaranteed lower bound
  `ψ_rel ≤ ψ_cond` on all strain tensors.
* `VariationalPlasticity.IsAdmissibleNodalDisp1D`, `VariationalPlasticity.feEnergy1D`,
  `VariationalPlasticity.affineNodalDisp1D`,
  `VariationalPlasticity.affineNodalDisp1D_isMinOn_feEnergy1D`,
  `VariationalPlasticity.affineNodalDisp1D_isMinOn_feEnergy1D_relaxed`.

## Source correspondence

Read against `Behr_ea_2022.tex` (`arXiv:2212.11783v1`, Sections 6,
7.1, and 8):
* `\eqref{eqa1}` and line 694: `rhoZero3D`, `relaxedEnergy3D`,
  `condensedEnergy1D_sub_eq_exactCondensedEnergy`.
* `\eqref{eqa3}`--`\eqref{eqa7.5}` (lines 700--755): `relaxedEnergy3D_Y1`--`relaxedEnergy3D_Y4`,
  `relaxedEnergy3D_eq_Y1`--`relaxedEnergy3D_eq_Y4`, `relaxedStress3D_Y1`--`relaxedStress3D_Y4`,
  `hasGradientAt_relaxedEnergy3D_Y1`--`hasGradientAt_relaxedEnergy3D_Y4`.
* Line 864: `relaxedEnergy3D_le_exactCondensedEnergy`.
* `\eqref{eq50}` and line 794: `IsAdmissibleNodalDisp1D`, `feEnergy1D`, `affineNodalDisp1D`,
  `affineNodalDisp1D_isMinOn_feEnergy1D`, `affineNodalDisp1D_isMinOn_feEnergy1D_relaxed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_11783.VariationalPlasticity

open Matrix Filter Set Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Section 6: Three-Dimensional Relaxed Energy and Domain Formulas -/

section ThreeDimEnergy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sqrt_div_mul_sqrt_div_cancel {K μ : ℝ} (hK : 0 < K) (hμ : 0 < μ) (u' : ℝ) :
    √(2 * μ / K) * (√(K / (2 * μ)) * u') = u' := by
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
  have h1 : (2 * μ / K) * (K / (2 * μ)) = 1 := by field_simp [hK.ne', hμ.ne']
  rw [h1, Real.sqrt_one, one_mul]

/-- Piecewise affine pressure-dependent yield profile `ρ₀(ξ)` in three dimensions (`\eqref{eqa7.5}`
ff., line 754): `√(β K) ((ξ_max - ξ_min)/2 - |ξ - (ξ_min + ξ_max)/2|)` on `[ξ_min, ξ_max]` and
`0` outside. -/
noncomputable def rhoZero3D (K β ξ_min ξ_max ξ : ℝ) : ℝ :=
  if ξ ∈ Icc ξ_min ξ_max then
    √(β * K) * ((ξ_max - ξ_min) / 2 - |ξ - (ξ_min + ξ_max) / 2|)
  else 0

theorem rhoZero3D_def (K β ξ_min ξ_max ξ : ℝ) :
    rhoZero3D K β ξ_min ξ_max ξ =
      if ξ ∈ Icc ξ_min ξ_max then
        √(β * K) * ((ξ_max - ξ_min) / 2 - |ξ - (ξ_min + ξ_max) / 2|)
      else 0 := rfl

theorem rhoZero3D_of_mem_Icc {K β ξ_min ξ_max ξ : ℝ} (hξ : ξ ∈ Icc ξ_min ξ_max) :
    rhoZero3D K β ξ_min ξ_max ξ =
      √(β * K) * ((ξ_max - ξ_min) / 2 - |ξ - (ξ_min + ξ_max) / 2|) := by
  simp [rhoZero3D_def, hξ]

theorem rhoZero3D_of_notMem_Icc {K β ξ_min ξ_max ξ : ℝ} (hξ : ξ ∉ Icc ξ_min ξ_max) :
    rhoZero3D K β ξ_min ξ_max ξ = 0 := by
  simp [rhoZero3D_def, hξ]

/-- Relation between `rZero` in dimensionless variables and `rhoZero3D`:
`2 μ · rZero (√(K/(2μ)) ξ_min) (√(K/(2μ)) ξ_max) (β/(2μ)) (√(K/(2μ)) ξ) =
rhoZero3D K β ξ_min ξ_max ξ`. -/
theorem two_mul_mu_mul_rZero_eq_rhoZero3D {K μ β : ℝ} (hK : 0 < K) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (ξ_min ξ_max ξ : ℝ) :
    2 * μ * rZero (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ))
        (√(K / (2 * μ)) * ξ) =
      rhoZero3D K β ξ_min ξ_max ξ := by
  have hc : 0 < √(K / (2 * μ)) := Real.sqrt_pos.mpr (by positivity)
  have hiff : √(K / (2 * μ)) * ξ ∈
      Icc (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) ↔ ξ ∈ Icc ξ_min ξ_max :=
    ⟨fun h ↦ ⟨le_of_mul_le_mul_left h.1 hc, le_of_mul_le_mul_left h.2 hc⟩,
      fun h ↦ ⟨mul_le_mul_of_nonneg_left h.1 hc.le, mul_le_mul_of_nonneg_left h.2 hc.le⟩⟩
  by_cases hξ : ξ ∈ Icc ξ_min ξ_max
  · rw [rhoZero3D_of_mem_Icc hξ, rZero_of_mem_Icc (hiff.mpr hξ), yMid_def, halfWidth_def]
    have hsub1 : (√(K / (2 * μ)) * ξ_max - √(K / (2 * μ)) * ξ_min) / 2 =
        √(K / (2 * μ)) * ((ξ_max - ξ_min) / 2) := by ring
    have hsub2 : |√(K / (2 * μ)) * ξ -
        (√(K / (2 * μ)) * ξ_min + √(K / (2 * μ)) * ξ_max) / 2| =
        √(K / (2 * μ)) * |ξ - (ξ_min + ξ_max) / 2| := by
      have heq : √(K / (2 * μ)) * ξ -
          (√(K / (2 * μ)) * ξ_min + √(K / (2 * μ)) * ξ_max) / 2 =
          √(K / (2 * μ)) * (ξ - (ξ_min + ξ_max) / 2) := by ring
      rw [heq, abs_mul, abs_of_pos hc]
    have hsqrt_prod : 2 * μ * (√(β / (2 * μ)) * √(K / (2 * μ))) = √(β * K) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrad : β / (2 * μ) * (K / (2 * μ)) = (β * K) / (2 * μ) ^ 2 := by ring
      rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
      field_simp [hμ.ne']
    rw [hsub1, hsub2, ← mul_sub]
    calc 2 * μ * (√(β / (2 * μ)) * (√(K / (2 * μ)) * ((ξ_max - ξ_min) / 2 -
            |ξ - (ξ_min + ξ_max) / 2|)))
        = (2 * μ * (√(β / (2 * μ)) * √(K / (2 * μ)))) *
            ((ξ_max - ξ_min) / 2 - |ξ - (ξ_min + ξ_max) / 2|) := by ring
      _ = √(β * K) * ((ξ_max - ξ_min) / 2 - |ξ - (ξ_min + ξ_max) / 2|) := by rw [hsqrt_prod]
  · rw [rhoZero3D_of_notMem_Icc hξ, rZero_of_notMem_Icc (mt hiff.mp hξ), mul_zero]

/-- Three-dimensional formally relaxed energy `\eqref{eqa1}` (with `ε_{p,n} = 0, p_n = 0`):
`ψ_rel(ε) = 2 μ · relaxedEnergy1D y_min y_max b (√(K / (2μ)) tr ε, ‖dev ε‖)`. -/
noncomputable def relaxedEnergy3D (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) : ℝ :=
  2 * μ * relaxedEnergy1D (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ))
    (pair (√(K / (2 * μ)) * ε.trace) ‖Elasticity.deviatoric ε‖)

theorem relaxedEnergy3D_def (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) :
    relaxedEnergy3D K μ β ξ_min ξ_max ε =
      2 * μ * relaxedEnergy1D (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ))
        (pair (√(K / (2 * μ)) * ε.trace) ‖Elasticity.deviatoric ε‖) := rfl

/-- Observation on line 694: applying the dimensionless substitution `\eqref{eq26}` to the
one-dimensional condensed energy `\eqref{eq27}` recovers the exact three-dimensional condensed
energy `\eqref{eq17}` at `ε_{p,n} = 0, p_n = 0`. -/
theorem condensedEnergy1D_sub_eq_exactCondensedEnergy {K μ β : ℝ} (hK : 0 < K) (hμ : 0 < μ)
    (hβ : 2 * μ + β ≠ 0) (ρ : ℝ → ℝ) (ε : Matrix ι ι ℝ) :
    2 * μ * condensedEnergy (β / (2 * μ))
        (fun y₁ ↦ ρ (√(2 * μ / K) * y₁) / (2 * μ)) 0
        (pair (√(K / (2 * μ)) * ε.trace) ‖Elasticity.deviatoric ε‖) =
      exactCondensedEnergy K μ β ρ ε 0 0 := by
  have hb1 : β / (2 * μ) + 1 = (2 * μ + β) / (2 * μ) := by field_simp [hμ.ne']; ring
  have hsq1 : (√(K / (2 * μ)) * ε.trace) ^ 2 = (K / (2 * μ)) * ε.trace ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hinv := sqrt_div_mul_sqrt_div_cancel hK hμ ε.trace
  have hmax : 2 * μ * max 0 (‖Elasticity.deviatoric ε‖ - ρ ε.trace / (2 * μ)) =
      max 0 (‖(2 * μ) • Elasticity.deviatoric ε‖ - ρ ε.trace) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_sub, mul_div_cancel₀ _ (by positivity)]
  rw [condensedEnergy_pair, sub_zero, abs_of_nonneg (norm_nonneg _), hinv, hsq1,
    exactCondensedEnergy_def]
  simp only [sub_zero, smul_zero, mul_zero, add_zero, norm_zero, zero_pow two_ne_zero]
  have hterm : 2 * μ * ((max 0 (‖Elasticity.deviatoric ε‖ - ρ ε.trace / (2 * μ))) ^ 2 /
      (2 * (β / (2 * μ) + 1))) =
      1 / (2 * (2 * μ + β)) * (max 0 (‖(2 * μ) • Elasticity.deviatoric ε‖ - ρ ε.trace)) ^ 2 := by
    rw [← hmax, mul_pow, hb1]; field_simp [hμ.ne', hβ]
  rw [mul_sub, hterm]; field_simp [hμ.ne']

/-- Domain `Y₁` relaxed energy formula `\eqref{eqa3}`: `(K / 2) (tr ε)^2 + μ ‖dev ε‖^2`. -/
noncomputable def relaxedEnergy3D_Y1 (K μ : ℝ) (ε : Matrix ι ι ℝ) : ℝ :=
  (K / 2) * ε.trace ^ 2 + μ * ‖Elasticity.deviatoric ε‖ ^ 2

theorem relaxedEnergy3D_Y1_def (K μ : ℝ) (ε : Matrix ι ι ℝ) :
    relaxedEnergy3D_Y1 K μ ε = (K / 2) * ε.trace ^ 2 + μ * ‖Elasticity.deviatoric ε‖ ^ 2 := rfl

/-- Domain `Y₂` relaxed energy formula `\eqref{eqa5}`. -/
noncomputable def relaxedEnergy3D_Y2 (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) : ℝ :=
  (K / 2) * ε.trace ^ 2 + μ * ‖Elasticity.deviatoric ε‖ ^ 2 -
    (4 * μ ^ 2) / (2 * (2 * μ + β)) *
      (‖Elasticity.deviatoric ε‖ - (1 / (2 * μ)) * rhoZero3D K β ξ_min ξ_max ε.trace) ^ 2

theorem relaxedEnergy3D_Y2_def (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) :
    relaxedEnergy3D_Y2 K μ β ξ_min ξ_max ε =
      (K / 2) * ε.trace ^ 2 + μ * ‖Elasticity.deviatoric ε‖ ^ 2 -
        (4 * μ ^ 2) / (2 * (2 * μ + β)) *
          (‖Elasticity.deviatoric ε‖ - (1 / (2 * μ)) * rhoZero3D K β ξ_min ξ_max ε.trace) ^ 2 :=
  rfl

/-- Domain `Y₃` relaxed energy formula `\eqref{eqa6}`. -/
noncomputable def relaxedEnergy3D_Y3 (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) : ℝ :=
  (K / 2) * ε.trace ^ 2 + μ * ‖Elasticity.deviatoric ε‖ ^ 2 -
    (4 * μ ^ 2) / (2 * (2 * μ + β)) *
      (‖Elasticity.deviatoric ε‖ - (1 / (2 * μ)) * rhoZero3D K β ξ_min ξ_max ε.trace) ^ 2 -
    (2 * μ * β) / (2 * (2 * μ + β)) *
      (‖Elasticity.deviatoric ε‖ + (1 / β) * rhoZero3D K β ξ_min ξ_max ε.trace -
        ((2 * μ + β) / (2 * μ)) * √(K / β) * ((ξ_max - ξ_min) / 2)) ^ 2

theorem relaxedEnergy3D_Y3_def (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) :
    relaxedEnergy3D_Y3 K μ β ξ_min ξ_max ε =
      (K / 2) * ε.trace ^ 2 + μ * ‖Elasticity.deviatoric ε‖ ^ 2 -
        (4 * μ ^ 2) / (2 * (2 * μ + β)) *
          (‖Elasticity.deviatoric ε‖ - (1 / (2 * μ)) * rhoZero3D K β ξ_min ξ_max ε.trace) ^ 2 -
        (2 * μ * β) / (2 * (2 * μ + β)) *
          (‖Elasticity.deviatoric ε‖ + (1 / β) * rhoZero3D K β ξ_min ξ_max ε.trace -
            ((2 * μ + β) / (2 * μ)) * √(K / β) * ((ξ_max - ξ_min) / 2)) ^ 2 := rfl

/-- Domain `Y₄` relaxed energy formula `\eqref{eqa7}`. -/
noncomputable def relaxedEnergy3D_Y4 (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) : ℝ :=
  (K / 2) * ε.trace ^ 2 + (2 * μ * β) / (2 * (2 * μ + β)) * ‖Elasticity.deviatoric ε‖ ^ 2 +
    (K / 2) * (ε.trace - ξ_min) * (ξ_max - ε.trace)

theorem relaxedEnergy3D_Y4_def (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) :
    relaxedEnergy3D_Y4 K μ β ξ_min ξ_max ε =
      (K / 2) * ε.trace ^ 2 + (2 * μ * β) / (2 * (2 * μ + β)) * ‖Elasticity.deviatoric ε‖ ^ 2 +
        (K / 2) * (ε.trace - ξ_min) * (ξ_max - ε.trace) := rfl

/-- Exact agreement `relaxedEnergy3D = relaxedEnergy3D_Y1` on the 3D domain `Y₁`. -/
theorem relaxedEnergy3D_eq_Y1 {K μ β ξ_min ξ_max : ℝ} (hK : 0 < K) (hμ : 0 < μ)
    (hξ : ξ_min ≤ ξ_max) {ε : Matrix ι ι ℝ}
    (hmem : pair (√(K / (2 * μ)) * ε.trace) ‖Elasticity.deviatoric ε‖ ∈
      relaxY1 (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ))) :
    relaxedEnergy3D K μ β ξ_min ξ_max ε = relaxedEnergy3D_Y1 K μ ε := by
  have hc : 0 ≤ √(K / (2 * μ)) := Real.sqrt_nonneg _
  rw [relaxedEnergy3D_def, relaxedEnergy1D_eq_of_mem_relaxY1 (mul_le_mul_of_nonneg_left hξ hc) hmem,
    relaxedEnergy3D_Y1_def]
  simp only [pair_apply_zero, pair_apply_one, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ K / (2 * μ))]
  field_simp [hμ.ne']

/-- Exact agreement `relaxedEnergy3D = relaxedEnergy3D_Y2` on the 3D domain `Y₂`
(`\eqref{eqa5}`). -/
theorem relaxedEnergy3D_eq_Y2 {K μ β ξ_min ξ_max : ℝ} (hK : 0 < K) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (h2mb : 2 * μ + β ≠ 0) {ε : Matrix ι ι ℝ}
    (hmem : pair (√(K / (2 * μ)) * ε.trace) ‖Elasticity.deviatoric ε‖ ∈
      relaxY2 (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ))) :
    relaxedEnergy3D K μ β ξ_min ξ_max ε = relaxedEnergy3D_Y2 K μ β ξ_min ξ_max ε := by
  have hb1 : β / (2 * μ) + 1 = (2 * μ + β) / (2 * μ) := by field_simp [hμ.ne']; ring
  have hr := two_mul_mu_mul_rZero_eq_rhoZero3D hK hμ hβ ξ_min ξ_max ε.trace
  rw [relaxedEnergy3D_def, relaxedEnergy1D_eq_of_mem_relaxY2 hmem, relaxedEnergy3D_Y2_def]
  simp only [pair_apply_zero, pair_apply_one, abs_of_nonneg (norm_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ K / (2 * μ))]
  have hterm : 2 * μ * ((‖Elasticity.deviatoric ε‖ -
      rZero (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ))
        (√(K / (2 * μ)) * ε.trace)) ^ 2 / (2 * (β / (2 * μ) + 1))) =
      4 * μ ^ 2 / (2 * (2 * μ + β)) *
        (‖Elasticity.deviatoric ε‖ - 1 / (2 * μ) * rhoZero3D K β ξ_min ξ_max ε.trace) ^ 2 := by
    rw [← hr, hb1]; field_simp [hμ.ne', h2mb]; ring
  rw [mul_sub, hterm]; field_simp [hμ.ne']

/-- Exact agreement `relaxedEnergy3D = relaxedEnergy3D_Y3` on the 3D domain `Y₃`
(`\eqref{eqa6}`). -/
theorem relaxedEnergy3D_eq_Y3 {K μ β ξ_min ξ_max : ℝ} (hK : 0 < K) (hμ : 0 < μ) (hβ : 0 < β)
    (hξ : ξ_min < ξ_max) {ε : Matrix ι ι ℝ}
    (hmem : pair (√(K / (2 * μ)) * ε.trace) ‖Elasticity.deviatoric ε‖ ∈
      relaxY3 (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ))) :
    relaxedEnergy3D K μ β ξ_min ξ_max ε = relaxedEnergy3D_Y3 K μ β ξ_min ξ_max ε := by
  have hc : 0 < √(K / (2 * μ)) := Real.sqrt_pos.mpr (by positivity)
  have h2mb : 2 * μ + β ≠ 0 := by positivity
  have hb1 : β / (2 * μ) + 1 = (2 * μ + β) / (2 * μ) := by field_simp [hμ.ne']; ring
  have hr := two_mul_mu_mul_rZero_eq_rhoZero3D hK hμ hβ.le ξ_min ξ_max ε.trace
  rw [relaxedEnergy3D_def,
    relaxedEnergy1D_eq_of_mem_relaxY3 (mul_lt_mul_of_pos_left hξ hc) (by positivity) hmem,
    relaxedEnergy3D_Y3_def]
  simp only [pair_apply_zero, pair_apply_one, abs_of_nonneg (norm_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ K / (2 * μ)), halfWidth_def]
  have hterm1 : 2 * μ * ((‖Elasticity.deviatoric ε‖ -
      rZero (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ))
        (√(K / (2 * μ)) * ε.trace)) ^ 2 / (2 * (β / (2 * μ) + 1))) =
      4 * μ ^ 2 / (2 * (2 * μ + β)) *
        (‖Elasticity.deviatoric ε‖ - 1 / (2 * μ) * rhoZero3D K β ξ_min ξ_max ε.trace) ^ 2 := by
    rw [← hr, hb1]; field_simp [hμ.ne', h2mb]; ring
  have hshift1 : rZero (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ))
      (√(K / (2 * μ)) * ε.trace) / (β / (2 * μ)) =
      1 / β * rhoZero3D K β ξ_min ξ_max ε.trace := by
    rw [← hr]; field_simp [hμ.ne', hβ.ne']
  have hshift2 : (β / (2 * μ) + 1) / √(β / (2 * μ)) *
      ((√(K / (2 * μ)) * ξ_max - √(K / (2 * μ)) * ξ_min) / 2) =
      (2 * μ + β) / (2 * μ) * √(K / β) * ((ξ_max - ξ_min) / 2) := by
    rw [hb1]
    have hsqrt_eq : √(K / (2 * μ)) / √(β / (2 * μ)) = √(K / β) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1; field_simp [hμ.ne', hβ.ne']
    calc (2 * μ + β) / (2 * μ) / √(β / (2 * μ)) *
          ((√(K / (2 * μ)) * ξ_max - √(K / (2 * μ)) * ξ_min) / 2)
        = (2 * μ + β) / (2 * μ) * (√(K / (2 * μ)) / √(β / (2 * μ))) * ((ξ_max - ξ_min) / 2) := by
            ring
      _ = (2 * μ + β) / (2 * μ) * √(K / β) * ((ξ_max - ξ_min) / 2) := by rw [hsqrt_eq]
  have hterm2 : 2 * μ * ((1 / 2 : ℝ) * (β / (2 * μ) / (β / (2 * μ) + 1)) *
      (‖Elasticity.deviatoric ε‖ -
        (β / (2 * μ) + 1) / √(β / (2 * μ)) *
          ((√(K / (2 * μ)) * ξ_max - √(K / (2 * μ)) * ξ_min) / 2) +
        rZero (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ))
          (√(K / (2 * μ)) * ε.trace) / (β / (2 * μ))) ^ 2) =
      2 * μ * β / (2 * (2 * μ + β)) *
        (‖Elasticity.deviatoric ε‖ + 1 / β * rhoZero3D K β ξ_min ξ_max ε.trace -
          (2 * μ + β) / (2 * μ) * √(K / β) * ((ξ_max - ξ_min) / 2)) ^ 2 := by
    rw [hshift1, hshift2, hb1]; field_simp [hμ.ne', h2mb]; ring
  rw [mul_sub, mul_sub, hterm1, hterm2]; field_simp [hμ.ne']

/-- Exact agreement `relaxedEnergy3D = relaxedEnergy3D_Y4` on the 3D domain `Y₄`
(`\eqref{eqa7}`). -/
theorem relaxedEnergy3D_eq_Y4 {K μ β ξ_min ξ_max : ℝ} (hK : 0 < K) (hμ : 0 < μ) (hβ : 0 < β)
    (hξ : ξ_min < ξ_max) {ε : Matrix ι ι ℝ}
    (hmem : pair (√(K / (2 * μ)) * ε.trace) ‖Elasticity.deviatoric ε‖ ∈
      relaxY4 (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ))) :
    relaxedEnergy3D K μ β ξ_min ξ_max ε = relaxedEnergy3D_Y4 K μ β ξ_min ξ_max ε := by
  have hc : 0 < √(K / (2 * μ)) := Real.sqrt_pos.mpr (by positivity)
  have h2mb : 2 * μ + β ≠ 0 := by positivity
  have hb1 : β / (2 * μ) + 1 = (2 * μ + β) / (2 * μ) := by field_simp [hμ.ne']; ring
  have hsq_k : √(K / (2 * μ)) ^ 2 = K / (2 * μ) := Real.sq_sqrt (by positivity)
  have hprod : 1 / 2 * (√(K / (2 * μ)) * ε.trace - √(K / (2 * μ)) * ξ_min) *
      (√(K / (2 * μ)) * ξ_max - √(K / (2 * μ)) * ε.trace) =
      1 / 2 * √(K / (2 * μ)) ^ 2 * ((ε.trace - ξ_min) * (ξ_max - ε.trace)) := by ring
  rw [relaxedEnergy3D_def,
    relaxedEnergy1D_eq_of_mem_relaxY4 (mul_lt_mul_of_pos_left hξ hc) (by positivity) hmem,
    relaxedEnergy3D_Y4_def]
  simp only [pair_apply_zero, pair_apply_one, mul_pow, hb1]
  rw [hprod, hsq_k]
  field_simp [hμ.ne', h2mb]

/-- **Guaranteed global lower bound (Section 8, line 864)**: whenever `0 < K`, `0 < μ`, `0 < β`,
`ξ_min < ξ_max`, and the yield profile `ρ` satisfies the small-hardening condition
`√(β K) (ξ_max - ξ_min) / 2 ≤ ρ ((ξ_min + ξ_max) / 2)` with `r(y₁) = ρ(√(2μ/K) y₁) / (2μ)`
admissible, `relaxedEnergy3D` is a global lower bound for `exactCondensedEnergy K μ β ρ ε 0 0`. -/
theorem relaxedEnergy3D_le_exactCondensedEnergy {K μ β ξ_min ξ_max : ℝ} (hK : 0 < K) (hμ : 0 < μ)
    (hβ : 0 < β) (hξ : ξ_min < ξ_max) {ρ : ℝ → ℝ}
    (hr : IsAdmissibleDissipation (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max)
      (fun y₁ ↦ ρ (√(2 * μ / K) * y₁) / (2 * μ)))
    (hsmall : ConditionSmallb (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ))
      (fun y₁ ↦ ρ (√(2 * μ / K) * y₁) / (2 * μ)))
    (ε : Matrix ι ι ℝ) :
    relaxedEnergy3D K μ β ξ_min ξ_max ε ≤ exactCondensedEnergy K μ β ρ ε 0 0 := by
  have hc : 0 < √(K / (2 * μ)) := Real.sqrt_pos.mpr (by positivity)
  let r1d : ℝ → ℝ := fun y₁ ↦ ρ (√(2 * μ / K) * y₁) / (2 * μ)
  let y : EuclideanSpace ℝ (Fin 2) := pair (√(K / (2 * μ)) * ε.trace) ‖Elasticity.deviatoric ε‖
  have hbdd := Convex.bddBelow_range_of_lowerSemicontinuous_superlinear
    (continuous_condensedEnergy (b := β / (2 * μ)) hr.continuous 0).lowerSemicontinuous
    (tendsto_condensedEnergy_div_norm_atTop (b := β / (2 * μ)) (by positivity) hr.nonneg)
  have h1d : relaxedEnergy1D (√(K / (2 * μ)) * ξ_min) (√(K / (2 * μ)) * ξ_max) (β / (2 * μ)) y ≤
      condensedEnergy (β / (2 * μ)) r1d 0 y := by
    rw [← convexEnvelopeOf_condensedEnergy_eq_relaxedEnergy1D
      (mul_lt_mul_of_pos_left hξ hc) (by positivity) hr hsmall]
    exact (Convex.isConvexEnvelopeOn_univ_convexEnvelopeOf hbdd).1.2 y (Set.mem_univ y)
  rw [relaxedEnergy3D_def,
    ← condensedEnergy1D_sub_eq_exactCondensedEnergy hK hμ (by positivity) ρ ε]
  exact mul_le_mul_of_nonneg_left h1d (by positivity)

end ThreeDimEnergy

/-! ### 2. Section 6: Analytical Relaxed Stress Tensors and Exact Fréchet Gradients -/

section ThreeDimStresses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Domain `Y₁` relaxed stress tensor `\eqref{eqa3}`: `K (tr ε) I + 2 μ dev ε`. -/
noncomputable def relaxedStress3D_Y1 (K μ : ℝ) (ε : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (K * ε.trace) • (1 : Matrix ι ι ℝ) + (2 * μ) • Elasticity.deviatoric ε

theorem relaxedStress3D_Y1_def (K μ : ℝ) (ε : Matrix ι ι ℝ) :
    relaxedStress3D_Y1 K μ ε =
      (K * ε.trace) • (1 : Matrix ι ι ℝ) + (2 * μ) • Elasticity.deviatoric ε := rfl

/-- Domain `Y₂` relaxed stress tensor (`∇_ε ψ_{2,rel}`, cf. `\eqref{eqa5.5}`):
note that differentiating `-(4 μ² / (2(2μ+β)))(‖dev ε‖ - ρ₀(tr ε)/(2μ))²` yields
`+(2 μ √(β K) / (2μ+β)) sign((ξ_min + ξ_max)/2 - tr ε) c₂ I` (printed with a minus sign
and without `sign` in `\eqref{eqa5.5}`). -/
noncomputable def relaxedStress3D_Y2 (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  let coeff := ‖Elasticity.deviatoric ε‖ - (1 / (2 * μ)) * rhoZero3D K β ξ_min ξ_max ε.trace
  (K * ε.trace) • (1 : Matrix ι ι ℝ) + (2 * μ) • Elasticity.deviatoric ε -
    ((4 * μ ^ 2) / (2 * μ + β) * coeff / ‖Elasticity.deviatoric ε‖) • Elasticity.deviatoric ε +
    ((2 * μ * √(β * K)) / (2 * μ + β) * Real.sign ((ξ_min + ξ_max) / 2 - ε.trace) * coeff) •
      (1 : Matrix ι ι ℝ)

theorem relaxedStress3D_Y2_def (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) :
    relaxedStress3D_Y2 K μ β ξ_min ξ_max ε =
      let coeff := ‖Elasticity.deviatoric ε‖ - (1 / (2 * μ)) * rhoZero3D K β ξ_min ξ_max ε.trace
      (K * ε.trace) • (1 : Matrix ι ι ℝ) + (2 * μ) • Elasticity.deviatoric ε -
        ((4 * μ ^ 2) / (2 * μ + β) * coeff / ‖Elasticity.deviatoric ε‖) •
          Elasticity.deviatoric ε +
        ((2 * μ * √(β * K)) / (2 * μ + β) * Real.sign ((ξ_min + ξ_max) / 2 - ε.trace) * coeff) •
          (1 : Matrix ι ι ℝ) := rfl

/-- Printed formula `\eqref{eqa5.5}` (lines 712--713) for `σ_{2,rel}` in Section 6. -/
noncomputable def paperStress3D_Y2 (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  let coeff := ‖Elasticity.deviatoric ε‖ - (1 / (2 * μ)) * rhoZero3D K β ξ_min ξ_max ε.trace
  (K * ε.trace) • (1 : Matrix ι ι ℝ) + (2 * μ) • Elasticity.deviatoric ε -
    ((4 * μ ^ 2) / (2 * μ + β) * coeff / ‖Elasticity.deviatoric ε‖) • Elasticity.deviatoric ε -
    ((2 * μ * √(β * K)) / (2 * μ + β) * coeff) • (1 : Matrix ι ι ℝ)

/-- **Erratum 3 (`\eqref{eqa5.5}` / `\eqref{eqa6.5}`)**: on the left half
`tr ε < (ξ_min + ξ_max) / 2`, the true gradient `relaxedStress3D_Y2` has `+` in front of the
`c₂ I` term whereas `\eqref{eqa5.5}` prints `-`; their difference is
`(4 μ √(β K) / (2 μ + β)) c₂ I`, which is nonzero whenever `μ, β, K > 0` and `c₂ ≠ 0`. -/
theorem relaxedStress3D_Y2_sub_paperStress3D_Y2_of_lt_mid {K μ β ξ_min ξ_max : ℝ}
    {ε : Matrix ι ι ℝ} (hlt : ε.trace < (ξ_min + ξ_max) / 2) :
    relaxedStress3D_Y2 K μ β ξ_min ξ_max ε - paperStress3D_Y2 K μ β ξ_min ξ_max ε =
      let coeff := ‖Elasticity.deviatoric ε‖ - (1 / (2 * μ)) * rhoZero3D K β ξ_min ξ_max ε.trace
      ((4 * μ * √(β * K)) / (2 * μ + β) * coeff) • (1 : Matrix ι ι ℝ) := by
  simp only [relaxedStress3D_Y2, paperStress3D_Y2, Real.sign_of_pos (sub_pos.mpr hlt), mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Domain `Y₃` relaxed stress tensor (`∇_ε ψ_{3,rel}`, cf. `\eqref{eqa6.5}`). -/
noncomputable def relaxedStress3D_Y3 (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  let c₂ := ‖Elasticity.deviatoric ε‖ - (1 / (2 * μ)) * rhoZero3D K β ξ_min ξ_max ε.trace
  let c₃ := ‖Elasticity.deviatoric ε‖ + (1 / β) * rhoZero3D K β ξ_min ξ_max ε.trace -
    ((2 * μ + β) / (2 * μ)) * √(K / β) * ((ξ_max - ξ_min) / 2)
  let sgn := Real.sign ((ξ_min + ξ_max) / 2 - ε.trace)
  (K * ε.trace) • (1 : Matrix ι ι ℝ) + (2 * μ) • Elasticity.deviatoric ε -
    ((4 * μ ^ 2) / (2 * μ + β) * c₂ / ‖Elasticity.deviatoric ε‖) • Elasticity.deviatoric ε +
    ((2 * μ * √(β * K)) / (2 * μ + β) * sgn * c₂) • (1 : Matrix ι ι ℝ) -
    ((2 * μ * √(β * K)) / (2 * μ + β) * sgn * c₃) • (1 : Matrix ι ι ℝ) -
    ((2 * μ * β) / (2 * μ + β) * c₃ / ‖Elasticity.deviatoric ε‖) • Elasticity.deviatoric ε

theorem relaxedStress3D_Y3_def (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) :
    relaxedStress3D_Y3 K μ β ξ_min ξ_max ε =
      let c₂ := ‖Elasticity.deviatoric ε‖ - (1 / (2 * μ)) * rhoZero3D K β ξ_min ξ_max ε.trace
      let c₃ := ‖Elasticity.deviatoric ε‖ + (1 / β) * rhoZero3D K β ξ_min ξ_max ε.trace -
        ((2 * μ + β) / (2 * μ)) * √(K / β) * ((ξ_max - ξ_min) / 2)
      let sgn := Real.sign ((ξ_min + ξ_max) / 2 - ε.trace)
      (K * ε.trace) • (1 : Matrix ι ι ℝ) + (2 * μ) • Elasticity.deviatoric ε -
        ((4 * μ ^ 2) / (2 * μ + β) * c₂ / ‖Elasticity.deviatoric ε‖) • Elasticity.deviatoric ε +
        ((2 * μ * √(β * K)) / (2 * μ + β) * sgn * c₂) • (1 : Matrix ι ι ℝ) -
        ((2 * μ * √(β * K)) / (2 * μ + β) * sgn * c₃) • (1 : Matrix ι ι ℝ) -
        ((2 * μ * β) / (2 * μ + β) * c₃ / ‖Elasticity.deviatoric ε‖) •
          Elasticity.deviatoric ε := rfl

/-- On the left half `tr ε < (ξ_min + ξ_max) / 2`, `relaxedStress3D_Y3` has `+` on the `c₂ I`
term and `-` on the `c₃ I` term. -/
theorem relaxedStress3D_Y3_of_lt_mid {K μ β ξ_min ξ_max : ℝ} {ε : Matrix ι ι ℝ}
    (hlt : ε.trace < (ξ_min + ξ_max) / 2) :
    relaxedStress3D_Y3 K μ β ξ_min ξ_max ε =
      let c₂ := ‖Elasticity.deviatoric ε‖ - (1 / (2 * μ)) * rhoZero3D K β ξ_min ξ_max ε.trace
      let c₃ := ‖Elasticity.deviatoric ε‖ + (1 / β) * rhoZero3D K β ξ_min ξ_max ε.trace -
        ((2 * μ + β) / (2 * μ)) * √(K / β) * ((ξ_max - ξ_min) / 2)
      (K * ε.trace) • (1 : Matrix ι ι ℝ) + (2 * μ) • Elasticity.deviatoric ε -
        ((4 * μ ^ 2) / (2 * μ + β) * c₂ / ‖Elasticity.deviatoric ε‖) • Elasticity.deviatoric ε +
        ((2 * μ * √(β * K)) / (2 * μ + β) * c₂) • (1 : Matrix ι ι ℝ) -
        ((2 * μ * √(β * K)) / (2 * μ + β) * c₃) • (1 : Matrix ι ι ℝ) -
        ((2 * μ * β) / (2 * μ + β) * c₃ / ‖Elasticity.deviatoric ε‖) •
          Elasticity.deviatoric ε := by
  simp [relaxedStress3D_Y3_def, Real.sign_of_pos (sub_pos.mpr hlt)]

/-- Domain `Y₄` relaxed stress tensor `\eqref{eqa7.5}`:
`K (tr ε) I + (2 μ β / (2 μ + β)) dev ε + K ((ξ_max + ξ_min) / 2 - tr ε) I`. -/
noncomputable def relaxedStress3D_Y4 (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (K * ε.trace) • (1 : Matrix ι ι ℝ) +
    ((2 * μ * β) / (2 * μ + β)) • Elasticity.deviatoric ε +
    (K * ((ξ_max + ξ_min) / 2 - ε.trace)) • (1 : Matrix ι ι ℝ)

theorem relaxedStress3D_Y4_def (K μ β ξ_min ξ_max : ℝ) (ε : Matrix ι ι ℝ) :
    relaxedStress3D_Y4 K μ β ξ_min ξ_max ε =
      (K * ε.trace) • (1 : Matrix ι ι ℝ) +
        ((2 * μ * β) / (2 * μ + β)) • Elasticity.deviatoric ε +
        (K * ((ξ_max + ξ_min) / 2 - ε.trace)) • (1 : Matrix ι ι ℝ) := rfl

omit [DecidableEq ι] in
private lemma frobenius_inner_smul_left_real (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_smul_left, RCLike.conj_to_real]

private lemma frobenius_inner_one_left (A : Matrix ι ι ℝ) :
    ⟪(1 : Matrix ι ι ℝ), A⟫_ℝ = A.trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_one, Matrix.one_mul]

private lemma hasGradientAt_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f₁' f₂' x : E}
    (hf : HasGradientAt f f₁' x) (h : f₁' = f₂') :
    HasGradientAt f f₂' x := h ▸ hf

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  change HasFDerivAt (fun y ↦ f y + g y) (InnerProductSpace.toDual ℝ E (f' + g')) x
  rw [map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  change HasFDerivAt (fun y ↦ f y - g y) (InnerProductSpace.toDual ℝ E (f' - g')) x
  rw [map_sub]
  exact hf.hasFDerivAt.sub hg.hasFDerivAt

private lemma hasGradientAt_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  change HasFDerivAt (fun y ↦ c * f y) (InnerProductSpace.toDual ℝ E (c • f')) x
  rw [map_smul]
  exact hf.hasFDerivAt.const_mul c

private lemma hasGradientAt_sub_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) (c : ℝ) :
    HasGradientAt (fun y ↦ f y - c) f' x :=
  hf.hasFDerivAt.sub_const c

private lemma hasGradientAt_const_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c - f y) (-f') x := by
  change HasFDerivAt (fun y ↦ c - f y) (InnerProductSpace.toDual ℝ E (-f')) x
  rw [map_neg]
  exact hf.hasFDerivAt.const_sub c

private lemma hasGradientAt_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (g x • f' + f x • g') x := by
  change HasFDerivAt (fun y ↦ f y * g y) (InnerProductSpace.toDual ℝ E (g x • f' + f x • g')) x
  rw [map_add, map_smul, map_smul, add_comm]
  exact hf.hasFDerivAt.mul hg.hasFDerivAt

private lemma hasGradientAt_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ f y ^ 2) ((2 * f x) • f') x := by
  have h := hasGradientAt_congr (hasGradientAt_mul hf hf)
    (by rw [← add_smul, show f x + f x = 2 * f x by ring])
  simpa only [sq] using h

private lemma hasGradientAt_sqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) (hx : f x ≠ 0) :
    HasGradientAt (fun y ↦ √(f y)) ((1 / (2 * √(f x))) • f') x := by
  change HasFDerivAt (fun y ↦ √(f y))
    (InnerProductSpace.toDual ℝ E ((1 / (2 * √(f x))) • f')) x
  rw [map_smul]
  exact (Real.hasDerivAt_sqrt hx).comp_hasFDerivAt x hf.hasFDerivAt

private lemma hasGradientAt_trace (ε : Matrix ι ι ℝ) :
    HasGradientAt (fun e : Matrix ι ι ℝ ↦ e.trace) (1 : Matrix ι ι ℝ) ε := by
  rw [hasGradientAt_iff_isLittleO]
  have heq : (fun e : Matrix ι ι ℝ ↦ e.trace - ε.trace - ⟪(1 : Matrix ι ι ℝ), e - ε⟫_ℝ) = 0 := by
    ext e
    change e.trace - ε.trace - ⟪(1 : Matrix ι ι ℝ), e - ε⟫_ℝ = 0
    rw [frobenius_inner_one_left, trace_sub, sub_self]
  rw [heq]; exact Asymptotics.isLittleO_zero _ _

private lemma hasGradientAt_norm_sq_deviatoric [Nonempty ι] (ε : Matrix ι ι ℝ) :
    HasGradientAt (fun e : Matrix ι ι ℝ ↦ ‖Elasticity.deviatoric e‖ ^ 2)
      ((2 : ℝ) • Elasticity.deviatoric ε) ε := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := max c 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  filter_upwards [Metric.ball_mem_nhds ε (div_pos hc hM)] with e he
  have hdiff : Elasticity.deviatoric e - Elasticity.deviatoric ε = Elasticity.deviatoric (e - ε) :=
    (Elasticity.deviatoric_sub e ε).symm
  have h_orth : ⟪(2 : ℝ) • Elasticity.deviatoric ε, e - ε⟫_ℝ =
      2 * ⟪Elasticity.deviatoric ε, Elasticity.deviatoric (e - ε)⟫_ℝ := by
    rw [frobenius_inner_smul_left_real, Elasticity.frobenius_inner_deviatoric_left]
  have hnsq : ‖Elasticity.deviatoric e‖ ^ 2 =
      ‖Elasticity.deviatoric ε‖ ^ 2 +
        2 * ⟪Elasticity.deviatoric ε, Elasticity.deviatoric (e - ε)⟫_ℝ +
        ‖Elasticity.deviatoric (e - ε)‖ ^ 2 := by
    have : Elasticity.deviatoric e = Elasticity.deviatoric ε + Elasticity.deviatoric (e - ε) := by
      rw [← hdiff]; abel
    rw [this, norm_add_sq_real]
  have hdev_le : ‖Elasticity.deviatoric (e - ε)‖ ≤ ‖e - ε‖ := by
    have hsq : ‖Elasticity.deviatoric (e - ε)‖ ^ 2 ≤
        ‖Elasticity.deviatoric (e - ε)‖ * ‖e - ε‖ := by
      calc ‖Elasticity.deviatoric (e - ε)‖ ^ 2
          = ⟪Elasticity.deviatoric (e - ε), Elasticity.deviatoric (e - ε)⟫_ℝ :=
              (real_inner_self_eq_norm_sq _).symm
        _ = ⟪Elasticity.deviatoric (e - ε), e - ε⟫_ℝ :=
              (Elasticity.frobenius_inner_deviatoric_left _ _).symm
        _ ≤ ‖Elasticity.deviatoric (e - ε)‖ * ‖e - ε‖ := real_inner_le_norm _ _
    by_cases h0 : ‖Elasticity.deviatoric (e - ε)‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖Elasticity.deviatoric (e - ε)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have he_lt : ‖e - ε‖ ≤ c / M := by
    simpa only [Metric.mem_ball, dist_eq_norm] using (he : dist e ε < c / M).le
  rw [hnsq, h_orth]
  have hrem : ‖Elasticity.deviatoric ε‖ ^ 2 +
      2 * ⟪Elasticity.deviatoric ε, Elasticity.deviatoric (e - ε)⟫_ℝ +
      ‖Elasticity.deviatoric (e - ε)‖ ^ 2 - ‖Elasticity.deviatoric ε‖ ^ 2 -
      2 * ⟪Elasticity.deviatoric ε, Elasticity.deviatoric (e - ε)⟫_ℝ =
      ‖Elasticity.deviatoric (e - ε)‖ ^ 2 := by ring
  rw [hrem, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc ‖Elasticity.deviatoric (e - ε)‖ ^ 2 ≤ ‖e - ε‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdev_le 2
    _ ≤ M * ‖e - ε‖ * ‖e - ε‖ := by
        have hM1 : 1 ≤ M := by dsimp [M]; linarith [le_max_right c 0]
        nlinarith [sq_nonneg ‖e - ε‖]
    _ ≤ c * ‖e - ε‖ := mul_le_mul_of_nonneg_right ((le_div_iff₀' hM).mp he_lt) (norm_nonneg _)

private lemma frob_smul_eq (_h1 : (1 : Matrix ι ι ℝ) = 1) (r : ℝ)
    (A : Matrix ι ι ℝ) :
    @HSMul.hSMul ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ)
      (@instHSMul ℝ (Matrix ι ι ℝ)
        (@SMulZeroClass.toSMul ℝ (Matrix ι ι ℝ)
          frobeniusNormedAddCommGroup.toAddZeroClass.toAddZero.toZero
          (@DistribSMul.toSMulZeroClass ℝ (Matrix ι ι ℝ)
            frobeniusNormedAddCommGroup.toAddZeroClass
            (@DistribMulAction.toDistribSMul ℝ (Matrix ι ι ℝ) Real.instMonoid
              frobeniusNormedAddCommGroup.toAddMonoid
              frobeniusInnerProductSpace.toDistribMulAction)))) r A = r • A := by
  rw [← sub_eq_zero]
  set D := @HSMul.hSMul ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ)
    (@instHSMul ℝ (Matrix ι ι ℝ)
      (@SMulZeroClass.toSMul ℝ (Matrix ι ι ℝ)
        frobeniusNormedAddCommGroup.toAddZeroClass.toAddZero.toZero
        (@DistribSMul.toSMulZeroClass ℝ (Matrix ι ι ℝ)
          frobeniusNormedAddCommGroup.toAddZeroClass
          (@DistribMulAction.toDistribSMul ℝ (Matrix ι ι ℝ) Real.instMonoid
            frobeniusNormedAddCommGroup.toAddMonoid
            frobeniusInnerProductSpace.toDistribMulAction)))) r A - r • A
  have hB : ∀ B : Matrix ι ι ℝ, ⟪D, B⟫_ℝ = 0 := by
    intro B; dsimp only [D]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; ring_nf
  exact inner_self_eq_zero.mp (hB D)

private lemma hasGradientAt_norm_deviatoric [Nonempty ι] {ε : Matrix ι ι ℝ}
    (hdev : Elasticity.deviatoric ε ≠ 0) :
    HasGradientAt (fun e : Matrix ι ι ℝ ↦ ‖Elasticity.deviatoric e‖)
      ((‖Elasticity.deviatoric ε‖)⁻¹ • Elasticity.deviatoric ε) ε := by
  have hpos : 0 < ‖Elasticity.deviatoric ε‖ := norm_pos_iff.mpr hdev
  have hsq : HasGradientAt (fun e : Matrix ι ι ℝ ↦ ‖Elasticity.deviatoric e‖ ^ 2)
      ((2 : ℝ) • Elasticity.deviatoric ε) ε := hasGradientAt_norm_sq_deviatoric ε
  have hsqrt := hasGradientAt_sqrt hsq (by positivity)
  have hfn : (fun e : Matrix ι ι ℝ ↦ √(‖Elasticity.deviatoric e‖ ^ 2)) =
      fun e ↦ ‖Elasticity.deviatoric e‖ := funext fun e ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hfn] at hsqrt
  rw [Real.sqrt_sq hpos.le] at hsqrt
  refine hasGradientAt_congr hsqrt ?_
  conv_lhs => rw [frob_smul_eq (rfl : (1 : Matrix ι ι ℝ) = 1)]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp [hpos.ne']

/-- **Gradient identity on `Y₁` (`\eqref{eqa3}`)**: `∇_ε ψ_{1,rel}(ε) = σ_{1,rel}(ε)`. -/
theorem hasGradientAt_relaxedEnergy3D_Y1 [Nonempty ι] (K μ : ℝ) (ε : Matrix ι ι ℝ) :
    HasGradientAt (relaxedEnergy3D_Y1 K μ) (relaxedStress3D_Y1 K μ ε) ε := by
  have h1 := hasGradientAt_const_mul (K / 2) (hasGradientAt_sq (hasGradientAt_trace ε))
  have h2 := hasGradientAt_const_mul μ (hasGradientAt_norm_sq_deviatoric ε)
  refine hasGradientAt_congr (hasGradientAt_add h1 h2) ?_
  rw [relaxedStress3D_Y1_def]
  have hfs := frob_smul_eq (rfl : (1 : Matrix ι ι ℝ) = 1)
  conv_lhs =>
    arg 1; rw [hfs]; arg 2; rw [hfs]
  conv_lhs =>
    arg 2; rw [hfs]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Gradient identity on `Y₄` (`\eqref{eqa7.5}`)**: `∇_ε ψ_{4,rel}(ε) = σ_{4,rel}(ε)`. -/
theorem hasGradientAt_relaxedEnergy3D_Y4 [Nonempty ι] (K μ β ξ_min ξ_max : ℝ)
    (ε : Matrix ι ι ℝ) :
    HasGradientAt (relaxedEnergy3D_Y4 K μ β ξ_min ξ_max)
      (relaxedStress3D_Y4 K μ β ξ_min ξ_max ε) ε := by
  have h1 := hasGradientAt_const_mul (K / 2) (hasGradientAt_sq (hasGradientAt_trace ε))
  have h2 := hasGradientAt_const_mul ((2 * μ * β) / (2 * (2 * μ + β)))
    (hasGradientAt_norm_sq_deviatoric ε)
  have h3a := hasGradientAt_sub_const (hasGradientAt_trace ε) ξ_min
  have h3b := hasGradientAt_const_sub ξ_max (hasGradientAt_trace ε)
  have h3 := hasGradientAt_const_mul (K / 2) (hasGradientAt_mul h3a h3b)
  have h123 := hasGradientAt_add (hasGradientAt_add h1 h2) h3
  have hfn : (fun y : Matrix ι ι ℝ ↦
      K / 2 * y.trace ^ 2 + 2 * μ * β / (2 * (2 * μ + β)) * ‖Elasticity.deviatoric y‖ ^ 2 +
        K / 2 * ((y.trace - ξ_min) * (ξ_max - y.trace))) =
      relaxedEnergy3D_Y4 K μ β ξ_min ξ_max := by
    ext y; rw [relaxedEnergy3D_Y4_def]; ring
  rw [hfn] at h123
  refine hasGradientAt_congr h123 ?_
  rw [relaxedStress3D_Y4_def]
  have hfs := frob_smul_eq (rfl : (1 : Matrix ι ι ℝ) = 1)
  conv_lhs =>
    arg 1; arg 1; rw [hfs]; arg 2; rw [hfs]
  conv_lhs =>
    arg 1; arg 2; rw [hfs]
  conv_lhs =>
    arg 2; rw [hfs]; arg 2; arg 1; rw [hfs]
  conv_lhs =>
    arg 2; arg 2; arg 2; rw [hfs]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  rw [div_eq_mul_inv, div_eq_mul_inv (2 * μ * β), _root_.mul_inv_rev]
  ring

private lemma hasDerivAt_comp_trace {f : ℝ → ℝ} {f' : ℝ} {ε : Matrix ι ι ℝ}
    (hf : HasDerivAt f f' ε.trace) :
    HasGradientAt (fun e : Matrix ι ι ℝ ↦ f e.trace) (f' • (1 : Matrix ι ι ℝ)) ε := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := ‖(1 : Matrix ι ι ℝ)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hf) (div_pos hc hM))
  filter_upwards [Metric.ball_mem_nhds ε (div_pos hδ_pos hM)] with e he
  have htr_le : |e.trace - ε.trace| ≤ M * ‖e - ε‖ := by
    rw [← trace_sub, ← frobenius_inner_one_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
  have he_lt : ‖e - ε‖ < δ / M := by simpa only [Metric.mem_ball, dist_eq_norm] using he
  have htr_dist : dist e.trace ε.trace < δ := by
    rw [Real.dist_eq]
    calc |e.trace - ε.trace| ≤ M * ‖e - ε‖ := htr_le
      _ < M * (δ / M) := mul_lt_mul_of_pos_left he_lt hM
      _ = δ := mul_div_cancel₀ _ hM.ne'
  have h1 := hδ htr_dist
  simp only [Real.norm_eq_abs, smul_eq_mul] at h1
  rw [Real.norm_eq_abs, frobenius_inner_smul_left_real, frobenius_inner_one_left, trace_sub]
  calc |f e.trace - f ε.trace - f' * (e.trace - ε.trace)|
      ≤ (c / M) * |e.trace - ε.trace| := by simpa only [mul_comm f'] using h1
    _ ≤ (c / M) * (M * ‖e - ε‖) := mul_le_mul_of_nonneg_left htr_le (by positivity)
    _ = c * ‖e - ε‖ := by field_simp [hM.ne']

private lemma hasDerivAt_rhoZero3D_of_lt_mid {K β ξ_min ξ_max ξ : ℝ}
    (hξ : ξ ∈ Ioo ξ_min ((ξ_min + ξ_max) / 2)) :
    HasDerivAt (rhoZero3D K β ξ_min ξ_max) (√(β * K)) ξ := by
  have hev : rhoZero3D K β ξ_min ξ_max =ᶠ[𝓝 ξ]
      fun x ↦ √(β * K) * (x - ξ_min) := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with x hx
    rw [rhoZero3D_of_mem_Icc ⟨hx.1.le, by linarith [hx.2, hξ.1, hξ.2]⟩,
      abs_of_nonpos (sub_nonpos.mpr hx.2.le)]
    ring_nf
  have hd : HasDerivAt (fun x : ℝ ↦ √(β * K) * (x - ξ_min)) (√(β * K)) ξ := by
    rw [hasDerivAt_iff_isLittleO]
    have heq : (fun y : ℝ ↦ √(β * K) * (y - ξ_min) - √(β * K) * (ξ - ξ_min) -
        (y - ξ) • √(β * K)) = 0 := by
      ext y; simp only [Pi.zero_apply, smul_eq_mul]; ring
    rw [heq]; exact Asymptotics.isLittleO_zero _ _
  exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_rhoZero3D_of_gt_mid {K β ξ_min ξ_max ξ : ℝ}
    (hξ : ξ ∈ Ioo ((ξ_min + ξ_max) / 2) ξ_max) :
    HasDerivAt (rhoZero3D K β ξ_min ξ_max) (-√(β * K)) ξ := by
  have hev : rhoZero3D K β ξ_min ξ_max =ᶠ[𝓝 ξ]
      fun x ↦ √(β * K) * (ξ_max - x) := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with x hx
    rw [rhoZero3D_of_mem_Icc ⟨by linarith [hx.1, hξ.1, hξ.2], hx.2.le⟩,
      abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
    ring_nf
  have hd : HasDerivAt (fun x : ℝ ↦ √(β * K) * (ξ_max - x)) (-√(β * K)) ξ := by
    rw [hasDerivAt_iff_isLittleO]
    have heq : (fun y : ℝ ↦ √(β * K) * (ξ_max - y) - √(β * K) * (ξ_max - ξ) -
        (y - ξ) • (-√(β * K))) = 0 := by
      ext y; simp only [Pi.zero_apply, smul_eq_mul]; ring
    rw [heq]; exact Asymptotics.isLittleO_zero _ _
  exact hd.congr_of_eventuallyEq hev

/-- **Gradient identity on `Y₂` (cf. `\eqref{eqa5.5}`)**: for
`ε.trace ∈ (ξ_min, ξ_max) \ {ξ_mid}` and `Elasticity.deviatoric ε ≠ 0`,
`∇_ε ψ_{2,rel}(ε) = σ_{2,rel}(ε)`. -/
theorem hasGradientAt_relaxedEnergy3D_Y2 [Nonempty ι] {K μ β ξ_min ξ_max : ℝ}
    (hμ : μ ≠ 0) {ε : Matrix ι ι ℝ}
    (hξ : ε.trace ∈ Ioo ξ_min ξ_max) (hmid : ε.trace ≠ (ξ_min + ξ_max) / 2)
    (hdev : Elasticity.deviatoric ε ≠ 0) :
    HasGradientAt (relaxedEnergy3D_Y2 K μ β ξ_min ξ_max)
      (relaxedStress3D_Y2 K μ β ξ_min ξ_max ε) ε := by
  have hρ_deriv : HasDerivAt (rhoZero3D K β ξ_min ξ_max)
      (Real.sign ((ξ_min + ξ_max) / 2 - ε.trace) * √(β * K)) ε.trace := by
    rcases lt_or_gt_of_ne hmid with hlt | hgt
    · rw [Real.sign_of_pos (sub_pos.mpr hlt), one_mul]
      exact hasDerivAt_rhoZero3D_of_lt_mid ⟨hξ.1, hlt⟩
    · rw [Real.sign_of_neg (sub_neg.mpr hgt), neg_one_mul]
      exact hasDerivAt_rhoZero3D_of_gt_mid ⟨hgt, hξ.2⟩
  have hρ_grad : HasGradientAt (fun e : Matrix ι ι ℝ ↦ rhoZero3D K β ξ_min ξ_max e.trace)
      ((Real.sign ((ξ_min + ξ_max) / 2 - ε.trace) * √(β * K)) • (1 : Matrix ι ι ℝ)) ε :=
    hasDerivAt_comp_trace hρ_deriv
  have hcoeff := hasGradientAt_sub (hasGradientAt_norm_deviatoric hdev)
    (hasGradientAt_const_mul (1 / (2 * μ)) hρ_grad)
  have hsq := hasGradientAt_const_mul ((4 * μ ^ 2) / (2 * (2 * μ + β))) (hasGradientAt_sq hcoeff)
  refine hasGradientAt_congr (hasGradientAt_sub (hasGradientAt_relaxedEnergy3D_Y1 K μ ε) hsq) ?_
  rw [relaxedStress3D_Y1_def, relaxedStress3D_Y2_def]
  have hfs := frob_smul_eq (rfl : (1 : Matrix ι ι ℝ) = 1)
  conv_lhs =>
    arg 2; rw [hfs]; arg 2; rw [hfs]
    arg 2; arg 2; rw [hfs]
  have h2mu : 2 * μ ≠ 0 := mul_ne_zero two_ne_zero hμ
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    div_eq_mul_inv, _root_.mul_inv_rev]
  field_simp [h2mu]
  ring

/-- **Gradient identity on `Y₃` (cf. `\eqref{eqa6.5}`)**: for `μ ≠ 0`, `0 < β`,
`ε.trace ∈ (ξ_min, ξ_max) \ {ξ_mid}`, and `Elasticity.deviatoric ε ≠ 0`,
`∇_ε ψ_{3,rel}(ε) = σ_{3,rel}(ε)`. -/
theorem hasGradientAt_relaxedEnergy3D_Y3 [Nonempty ι] {K μ β ξ_min ξ_max : ℝ}
    (hμ : μ ≠ 0) (hβ : 0 < β) {ε : Matrix ι ι ℝ}
    (hξ : ε.trace ∈ Ioo ξ_min ξ_max) (hmid : ε.trace ≠ (ξ_min + ξ_max) / 2)
    (hdev : Elasticity.deviatoric ε ≠ 0) :
    HasGradientAt (relaxedEnergy3D_Y3 K μ β ξ_min ξ_max)
      (relaxedStress3D_Y3 K μ β ξ_min ξ_max ε) ε := by
  have hρ_deriv : HasDerivAt (rhoZero3D K β ξ_min ξ_max)
      (Real.sign ((ξ_min + ξ_max) / 2 - ε.trace) * √(β * K)) ε.trace := by
    rcases lt_or_gt_of_ne hmid with hlt | hgt
    · rw [Real.sign_of_pos (sub_pos.mpr hlt), one_mul]
      exact hasDerivAt_rhoZero3D_of_lt_mid ⟨hξ.1, hlt⟩
    · rw [Real.sign_of_neg (sub_neg.mpr hgt), neg_one_mul]
      exact hasDerivAt_rhoZero3D_of_gt_mid ⟨hgt, hξ.2⟩
  have hρ_grad : HasGradientAt (fun e : Matrix ι ι ℝ ↦ rhoZero3D K β ξ_min ξ_max e.trace)
      ((Real.sign ((ξ_min + ξ_max) / 2 - ε.trace) * √(β * K)) • (1 : Matrix ι ι ℝ)) ε :=
    hasDerivAt_comp_trace hρ_deriv
  have hterm3_base := hasGradientAt_sub_const
    (hasGradientAt_add (hasGradientAt_norm_deviatoric hdev)
      (hasGradientAt_const_mul (1 / β) hρ_grad))
    (((2 * μ + β) / (2 * μ)) * √(K / β) * ((ξ_max - ξ_min) / 2))
  have hterm3 := hasGradientAt_const_mul ((2 * μ * β) / (2 * (2 * μ + β)))
    (hasGradientAt_sq hterm3_base)
  have h12 := hasGradientAt_relaxedEnergy3D_Y2 (K := K) (β := β) hμ hξ hmid hdev
  refine hasGradientAt_congr (hasGradientAt_sub h12 hterm3) ?_
  rw [relaxedStress3D_Y3_def, relaxedStress3D_Y2_def]
  have hfs := frob_smul_eq (rfl : (1 : Matrix ι ι ℝ) = 1)
  conv_lhs =>
    arg 2; rw [hfs]; arg 2; rw [hfs]
    arg 2; arg 2; rw [hfs]
  have hbne : β ≠ 0 := hβ.ne'
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    div_eq_mul_inv, _root_.mul_inv_rev]
  field_simp [hbne]
  ring

end ThreeDimStresses

/-! ### 3. Section 7.1: Finite-Element Discrete Energy and Affine Minimizer Optimality -/

section FiniteElement1D

/-- Dirichlet boundary-condition admissibility for `n`-element nodal displacements
`u, v : Fin (n + 1) → ℝ` on `[0, L]` (`u₀ = v₀ = 0`, `uₙ = u_ext`, `vₙ = v_ext`). -/
def IsAdmissibleNodalDisp1D (u_ext v_ext : ℝ) (n : ℕ) (u v : Fin (n + 1) → ℝ) : Prop :=
  u 0 = 0 ∧ v 0 = 0 ∧ u (Fin.last n) = u_ext ∧ v (Fin.last n) = v_ext

theorem isAdmissibleNodalDisp1D_def (u_ext v_ext : ℝ) (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    IsAdmissibleNodalDisp1D u_ext v_ext n u v =
      (u 0 = 0 ∧ v 0 = 0 ∧ u (Fin.last n) = u_ext ∧ v (Fin.last n) = v_ext) := rfl

/-- Piecewise-linear finite-element total energy `\eqref{eq50}` (line 790) on `n` uniform elements
of length `h = L / n`:
`W(u, v) = ∑_{j=0}^{n-1} ψ((u_{j+1} - u_j) / (L / n), (v_{j+1} - v_j) / (L / n)) * (L / n)`. -/
noncomputable def feEnergy1D (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ) (n : ℕ)
    (u v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin n,
    ψ (pair ((u j.succ - u j.castSucc) / (L / (n : ℝ)))
      ((v j.succ - v j.castSucc) / (L / (n : ℝ)))) * (L / (n : ℝ))

theorem feEnergy1D_def (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ) (n : ℕ)
    (u v : Fin (n + 1) → ℝ) :
    feEnergy1D ψ L n u v =
      ∑ j : Fin n,
        ψ (pair ((u j.succ - u j.castSucc) / (L / (n : ℝ)))
          ((v j.succ - v j.castSucc) / (L / (n : ℝ)))) * (L / (n : ℝ)) := rfl

/-- Exact affine nodal displacement `u_i = (i / n) u_ext`, `v_i = (i / n) v_ext` (line 794). -/
noncomputable def affineNodalDisp1D (u_ext v_ext : ℝ) (n : ℕ) :
    (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  (fun i ↦ ((i : ℝ) / (n : ℝ)) * u_ext, fun i ↦ ((i : ℝ) / (n : ℝ)) * v_ext)

theorem affineNodalDisp1D_def (u_ext v_ext : ℝ) (n : ℕ) :
    affineNodalDisp1D u_ext v_ext n =
      (fun i : Fin (n + 1) ↦ ((i : ℝ) / (n : ℝ)) * u_ext,
        fun i : Fin (n + 1) ↦ ((i : ℝ) / (n : ℝ)) * v_ext) := rfl

/-- When `n ≠ 0`, `affineNodalDisp1D` satisfies the Dirichlet boundary conditions. -/
theorem isAdmissibleNodalDisp1D_affineNodalDisp1D (u_ext v_ext : ℝ) {n : ℕ} (hn : n ≠ 0) :
    IsAdmissibleNodalDisp1D u_ext v_ext n
      (affineNodalDisp1D u_ext v_ext n).1 (affineNodalDisp1D u_ext v_ext n).2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [affineNodalDisp1D_def, Fin.val_last, hn']

/-- Evaluation of `feEnergy1D` at `affineNodalDisp1D` equals `L * ψ (u_ext / L, v_ext / L)`. -/
theorem feEnergy1D_affineNodalDisp1D (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) {L : ℝ} (hL : L ≠ 0)
    (u_ext v_ext : ℝ) {n : ℕ} (hn : n ≠ 0) :
    feEnergy1D ψ L n (affineNodalDisp1D u_ext v_ext n).1 (affineNodalDisp1D u_ext v_ext n).2 =
      L * ψ (pair (u_ext / L) (v_ext / L)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [feEnergy1D_def]
  have hterm : ∀ j : Fin n,
      ψ (pair (((affineNodalDisp1D u_ext v_ext n).1 j.succ -
        (affineNodalDisp1D u_ext v_ext n).1 j.castSucc) / (L / (n : ℝ)))
        (((affineNodalDisp1D u_ext v_ext n).2 j.succ -
          (affineNodalDisp1D u_ext v_ext n).2 j.castSucc) / (L / (n : ℝ)))) * (L / (n : ℝ)) =
        ψ (pair (u_ext / L) (v_ext / L)) * (L / (n : ℝ)) := fun j ↦ by
    have hdiff : (((j.succ : Fin (n + 1)) : ℝ) / (n : ℝ) -
        ((j.castSucc : Fin (n + 1)) : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      field_simp [hn']; ring
    have hu : (((affineNodalDisp1D u_ext v_ext n).1 j.succ -
        (affineNodalDisp1D u_ext v_ext n).1 j.castSucc) / (L / (n : ℝ))) = u_ext / L := by
      dsimp only [affineNodalDisp1D_def]
      rw [← sub_mul, hdiff]; field_simp [hL, hn']
    have hv : (((affineNodalDisp1D u_ext v_ext n).2 j.succ -
        (affineNodalDisp1D u_ext v_ext n).2 j.castSucc) / (L / (n : ℝ))) = v_ext / L := by
      dsimp only [affineNodalDisp1D_def]
      rw [← sub_mul, hdiff]; field_simp [hL, hn']
    rw [hu, hv]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn']

private lemma sum_fin_succ_sub (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
      have ih' : ∑ j : Fin m, (f j.castSucc.succ - f j.castSucc.castSucc) =
          f (Fin.last m).castSucc - f (Fin.castSucc 0) :=
        ih (fun i : Fin (m + 1) ↦ f i.castSucc)
      rw [Fin.sum_univ_castSucc, ih']
      simp only [Fin.succ_last, Fin.castSucc_zero]
      ring

private lemma finset_sum_fin2_apply {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Section 7.1 discrete optimality (line 794)**: for any globally convex potential `ψ`, any
domain length `L > 0`, and any `n ≥ 1` elements, the affine nodal displacement
`affineNodalDisp1D` globally minimizes `feEnergy1D ψ L n` over all admissible nodal
displacements. -/
theorem affineNodalDisp1D_isMinOn_feEnergy1D {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) {L : ℝ} (hL : 0 < L) (u_ext v_ext : ℝ) {n : ℕ} (hn : n ≠ 0)
    {u v : Fin (n + 1) → ℝ} (hadm : IsAdmissibleNodalDisp1D u_ext v_ext n u v) :
    feEnergy1D ψ L n (affineNodalDisp1D u_ext v_ext n).1 (affineNodalDisp1D u_ext v_ext n).2 ≤
      feEnergy1D ψ L n u v := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [feEnergy1D_affineNodalDisp1D ψ hL.ne' u_ext v_ext hn, feEnergy1D_def, ← Finset.sum_mul]
  let w : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
  let p : Fin n → EuclideanSpace ℝ (Fin 2) := fun j ↦
    pair ((u j.succ - u j.castSucc) / (L / (n : ℝ)))
      ((v j.succ - v j.castSucc) / (L / (n : ℝ)))
  have hw_nn : ∀ j ∈ Finset.univ, 0 ≤ w j := fun _ _ ↦ by positivity
  have hw_sum : ∑ j ∈ Finset.univ, w j = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn']
  have hcomb : ∑ j ∈ Finset.univ, w j • p j = pair (u_ext / L) (v_ext / L) := by
    ext i; fin_cases i
    · rw [finset_sum_fin2_apply]
      simp only [p, w, pair_smul]
      change ∑ j : Fin n, (1 / (n : ℝ)) * ((u j.succ - u j.castSucc) / (L / (n : ℝ))) = u_ext / L
      have hfactor : ∑ j : Fin n, (1 / (n : ℝ)) * ((u j.succ - u j.castSucc) / (L / (n : ℝ))) =
          (1 / L) * ∑ j : Fin n, (u j.succ - u j.castSucc) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hL.ne', hn']
      rw [hfactor, sum_fin_succ_sub, hadm.2.2.1, hadm.1, sub_zero]
      field_simp [hL.ne']
    · rw [finset_sum_fin2_apply]
      simp only [p, w, pair_smul]
      change ∑ j : Fin n, (1 / (n : ℝ)) * ((v j.succ - v j.castSucc) / (L / (n : ℝ))) = v_ext / L
      have hfactor : ∑ j : Fin n, (1 / (n : ℝ)) * ((v j.succ - v j.castSucc) / (L / (n : ℝ))) =
          (1 / L) * ∑ j : Fin n, (v j.succ - v j.castSucc) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hL.ne', hn']
      rw [hfactor, sum_fin_succ_sub, hadm.2.2.2, hadm.2.1, sub_zero]
      field_simp [hL.ne']
  have hj := hψ.map_sum_le hw_nn hw_sum (fun j _ ↦ Set.mem_univ (p j))
  rw [hcomb] at hj
  have hsum_eq : (∑ j ∈ Finset.univ, w j * ψ (p j)) * (n : ℝ) = ∑ j : Fin n, ψ (p j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [w]; field_simp [hn']
  have hmul := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ L)
  calc L * ψ (pair (u_ext / L) (v_ext / L))
      ≤ L * ∑ j ∈ Finset.univ, w j * ψ (p j) := hmul
    _ = ((∑ j ∈ Finset.univ, w j * ψ (p j)) * (n : ℝ)) * (L / (n : ℝ)) := by
        field_simp [hn']
    _ = (∑ j : Fin n, ψ (p j)) * (L / (n : ℝ)) := by rw [hsum_eq]

/-- **Section 7.1 specialization to `relaxedEnergy1D` (line 794)**: for `y_min < y_max`, `0 < b`,
`L > 0`, and `n ≥ 1`, the affine nodal displacement globally minimizes the finite-element relaxed
energy over all boundary-conforming nodal displacements. -/
theorem affineNodalDisp1D_isMinOn_feEnergy1D_relaxed {y_min y_max b L : ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) (hL : 0 < L) (u_ext v_ext : ℝ) {n : ℕ} (hn : n ≠ 0)
    {u v : Fin (n + 1) → ℝ} (hadm : IsAdmissibleNodalDisp1D u_ext v_ext n u v) :
    feEnergy1D (relaxedEnergy1D y_min y_max b) L n
        (affineNodalDisp1D u_ext v_ext n).1 (affineNodalDisp1D u_ext v_ext n).2 ≤
      feEnergy1D (relaxedEnergy1D y_min y_max b) L n u v :=
  affineNodalDisp1D_isMinOn_feEnergy1D (convexOn_univ_relaxedEnergy1D hymm hb) hL u_ext v_ext hn
    hadm

end FiniteElement1D

end Papers.arxiv_2212_11783.VariationalPlasticity
