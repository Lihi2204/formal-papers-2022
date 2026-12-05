module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Mishra, David Salac, Matthew G.
   Knepley, "On the order of accuracy for finite difference approximations of partial
   differential equations using stencil composition", arXiv:2205.03354,
   https://arxiv.org/abs/2205.03354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2205_03354.WorkedStencils

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Von Neumann Stability Analysis and Analytic PDE Verification Examples

This module formalizes the Von Neumann stability criteria for composed vs. compact finite
difference discretizations of the heat equation and fourth-order diffusion PDE (Section 2.2.3,
Table 1, and Appendix B), together with the analytic 1D/2D convergence benchmarks and the 2D
biharmonic boundary value problem (Sections 3.1–3.3) from Mishra, Salac, and Knepley
(`arXiv:2205.03354`).

## Main declarations

* **Von Neumann stability (`sec:appendixB`, Table 1)**:
  `Papers.«arxiv-2205.03354».heatComposedGrowthFactor`,
  `Papers.«arxiv-2205.03354».heatCompactGrowthFactor`,
  `Papers.«arxiv-2205.03354».heatComposed_vonNeumann_stable`,
  `Papers.«arxiv-2205.03354».heatCompact_vonNeumann_stable`,
  `Papers.«arxiv-2205.03354».appendixB_fourthOrder_weights`,
  `Papers.«arxiv-2205.03354».fourthOrderComposedGrowthFactor`,
  `Papers.«arxiv-2205.03354».fourthOrderCompactGrowthFactor`,
  `Papers.«arxiv-2205.03354».fourthOrderComposed_trig_factor`,
  `Papers.«arxiv-2205.03354».fourthOrderComposed_trig_bounds`,
  `Papers.«arxiv-2205.03354».fourthOrderComposed_trig_attained`,
  `Papers.«arxiv-2205.03354».fourthOrderComposed_vonNeumann_stable`,
  `Papers.«arxiv-2205.03354».fourthOrderCompact_vonNeumann_stable`,
  `Papers.«arxiv-2205.03354».fourthOrder_cfl_ratio`.
* **Analytic & PDE benchmarks (`sec:1dex`, `sec:2dex`, `sec:biharmonic`)**:
  `Papers.«arxiv-2205.03354».example1DFun`,
  `Papers.«arxiv-2205.03354».iteratedDeriv_three_example1DFun`,
  `Papers.«arxiv-2205.03354».example1D_leadingError_at_pi`,
  `Papers.«arxiv-2205.03354».example1D_truncation_isBigO`,
  `Papers.«arxiv-2205.03354».example2DFun`,
  `Papers.«arxiv-2205.03354».example2D_mixed_partials_at_eval_point`,
  `Papers.«arxiv-2205.03354».biharmonicExactSol`,
  `Papers.«arxiv-2205.03354».biharmonicExactSol_bc`,
  `Papers.«arxiv-2205.03354».biharmonicExactSol_pde`,
  `Papers.«arxiv-2205.03354».compND_laplacian2DStencil`.

## Source correspondence

`main.tex` (`arXiv:2205.03354`):
* Section 2.2.3 & Appendix B (`\label{sec:appendixB}`, Table 1, lines 479–526, 1041–1079):
  `heatComposedGrowthFactor`, `heatCompactGrowthFactor`, `heatComposed_vonNeumann_stable`,
  `heatCompact_vonNeumann_stable`, `appendixB_fourthOrder_weights`,
  `fourthOrderComposedGrowthFactor`, `fourthOrderCompactGrowthFactor`,
  `fourthOrderComposed_trig_factor`, `fourthOrderComposed_trig_bounds`,
  `fourthOrderComposed_trig_attained`, `fourthOrderComposed_vonNeumann_stable`,
  `fourthOrderCompact_vonNeumann_stable`, `fourthOrder_cfl_ratio`.
* Section 3.1 (`\label{sec:1dex}`, lines 616–646): `example1DFun`,
  `iteratedDeriv_three_example1DFun`, `example1D_leadingError_at_pi`,
  `example1D_truncation_isBigO`.
* Section 3.2 (`\label{sec:2dex}`, lines 653–690): `example2DFun`,
  `example2D_mixed_partials_at_eval_point`.
* Section 3.3 (`\label{sec:biharmonic}`, eqs. `\eqref{biharm}`–`\eqref{bc}`, lines 698–729):
  `biharmonicExactSol`, `biharmonicExactSol_bc`, `biharmonicExactSol_pde`,
  `compND_laplacian2DStencil`.
-/

public section

open scoped Asymptotics BigOperators Topology

namespace Papers.arxiv_2205_03354

/-! ### Private Convolution and Differentiation Helpers -/

private theorem coeff_ofCoeff_single_mul_single {G : Type*} [Add G] (a b : G) (r s : ℝ) :
    (AddMonoidAlgebra.ofCoeff (Finsupp.single a r) *
      AddMonoidAlgebra.ofCoeff (Finsupp.single b s)).coeff =
      Finsupp.single (a + b) (r * s) := by
  simp [AddMonoidAlgebra.ofCoeff_single, AddMonoidAlgebra.single_mul_single]

private theorem coeff_ofCoeff_add_left {G : Type*} [Add G] (f₁ f₂ g : G →₀ ℝ) :
    (AddMonoidAlgebra.ofCoeff (f₁ + f₂) * AddMonoidAlgebra.ofCoeff g).coeff =
      (AddMonoidAlgebra.ofCoeff f₁ * AddMonoidAlgebra.ofCoeff g).coeff +
        (AddMonoidAlgebra.ofCoeff f₂ * AddMonoidAlgebra.ofCoeff g).coeff := by
  simp [add_mul]

private theorem coeff_ofCoeff_add_right {G : Type*} [Add G] (f g₁ g₂ : G →₀ ℝ) :
    (AddMonoidAlgebra.ofCoeff f * AddMonoidAlgebra.ofCoeff (g₁ + g₂)).coeff =
      (AddMonoidAlgebra.ofCoeff f * AddMonoidAlgebra.ofCoeff g₁).coeff +
        (AddMonoidAlgebra.ofCoeff f * AddMonoidAlgebra.ofCoeff g₂).coeff := by
  simp [mul_add]

private theorem iteratedDeriv_one_eq {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) :
    iteratedDeriv 1 f = f' := by
  ext x
  rw [iteratedDeriv_one]
  exact (h x).deriv

private theorem iteratedDeriv_succ_eq {n : ℕ} {f g g' : ℝ → ℝ}
    (hn : iteratedDeriv n f = g) (h : ∀ x, HasDerivAt g (g' x) x) :
    iteratedDeriv (n + 1) f = g' := by
  ext x
  rw [iteratedDeriv_succ, hn]
  exact (h x).deriv

/-! ### 1. Von Neumann Stability Analysis (Section 2.2.3 & Appendix B, Table 1) -/

/-- Von Neumann amplification factor `ξ_k = 1 + (Δt / (2h²)) (cos(2hk) - 1)` for the 1D heat
equation `∂_t f = ∂_{xx} f` discretized via the composed stencil `comp1D centeredDiff1_2
centeredDiff1_2` (Section 2.2.3). -/
noncomputable def heatComposedGrowthFactor (dt h k : ℝ) : ℝ :=
  1 + (dt / (2 * h ^ 2)) * (Real.cos (2 * h * k) - 1)

/-- Von Neumann amplification factor `ξ_k = 1 + (2Δt / h²) (cos(hk) - 1)` for the 1D heat
equation `∂_t f = ∂_{xx} f` discretized via the compact 3-point stencil `centeredDiff2_2`
(Section 2.2.3). -/
noncomputable def heatCompactGrowthFactor (dt h k : ℝ) : ℝ :=
  1 + (2 * dt / h ^ 2) * (Real.cos (h * k) - 1)

/-- Von Neumann stability criterion `|ξ_k| ≤ 1` for all wave modes `k : ℝ` holds for the composed
heat discretization if and only if `0 ≤ Δt ≤ 2 h²` (Section 2.2.3). -/
theorem heatComposed_vonNeumann_stable {dt h : ℝ} (hh : 0 < h) :
    (∀ k : ℝ, |heatComposedGrowthFactor dt h k| ≤ 1) ↔ 0 ≤ dt ∧ dt ≤ 2 * h ^ 2 := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  constructor
  · intro hstab
    have hpi2 := hstab (Real.pi / (4 * h))
    have harg1 : 2 * h * (Real.pi / (4 * h)) = Real.pi / 2 := by
      field_simp [hh.ne']
      ring
    rw [heatComposedGrowthFactor, harg1, Real.cos_pi_div_two, abs_le] at hpi2
    have hdt0 : 0 ≤ dt := by
      have hdiv : 0 ≤ dt / (2 * h ^ 2) := by linarith [hpi2.2]
      exact (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    have hpi := hstab (Real.pi / (2 * h))
    have harg2 : 2 * h * (Real.pi / (2 * h)) = Real.pi := by
      field_simp [hh.ne']
    rw [heatComposedGrowthFactor, harg2, Real.cos_pi, abs_le] at hpi
    have hratio : dt / (2 * h ^ 2) ≤ 1 := by linarith [hpi.1]
    have hdt_ub : dt ≤ 2 * h ^ 2 := (div_le_one (by linarith)).mp hratio
    exact ⟨hdt0, hdt_ub⟩
  · rintro ⟨hdt0, hdt_ub⟩ k
    rw [heatComposedGrowthFactor, abs_le]
    have hratio_nonneg : 0 ≤ dt / (2 * h ^ 2) := div_nonneg hdt0 (by linarith)
    have hratio_le : dt / (2 * h ^ 2) ≤ 1 := (div_le_one (by linarith)).mpr hdt_ub
    have hcos_lo : -2 ≤ Real.cos (2 * h * k) - 1 := by linarith [Real.neg_one_le_cos (2 * h * k)]
    have hcos_hi : Real.cos (2 * h * k) - 1 ≤ 0 := by linarith [Real.cos_le_one (2 * h * k)]
    constructor
    · nlinarith
    · nlinarith

/-- Von Neumann stability criterion `|ξ_k| ≤ 1` for all wave modes `k : ℝ` holds for the compact
3-point heat discretization if and only if `0 ≤ Δt ≤ h² / 2` (Section 2.2.3). -/
theorem heatCompact_vonNeumann_stable {dt h : ℝ} (hh : 0 < h) :
    (∀ k : ℝ, |heatCompactGrowthFactor dt h k| ≤ 1) ↔ 0 ≤ dt ∧ dt ≤ h ^ 2 / 2 := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  constructor
  · intro hstab
    have hpi2 := hstab (Real.pi / (2 * h))
    have harg1 : h * (Real.pi / (2 * h)) = Real.pi / 2 := by
      field_simp [hh.ne']
    rw [heatCompactGrowthFactor, harg1, Real.cos_pi_div_two, abs_le] at hpi2
    have hdt0 : 0 ≤ dt := by
      have hdiv : 0 ≤ 2 * dt / h ^ 2 := by linarith [hpi2.2]
      have h2dt : 0 ≤ 2 * dt :=
        (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      linarith
    have hpi := hstab (Real.pi / h)
    have harg2 : h * (Real.pi / h) = Real.pi := by
      field_simp [hh.ne']
    rw [heatCompactGrowthFactor, harg2, Real.cos_pi, abs_le] at hpi
    have hratio : 2 * dt / h ^ 2 ≤ 1 := by linarith [hpi.1]
    have h2dt_ub : 2 * dt ≤ h ^ 2 := (div_le_one hh2).mp hratio
    exact ⟨hdt0, by linarith⟩
  · rintro ⟨hdt0, hdt_ub⟩ k
    rw [heatCompactGrowthFactor, abs_le]
    have hratio_nonneg : 0 ≤ 2 * dt / h ^ 2 := div_nonneg (by linarith) hh2.le
    have hratio_le : 2 * dt / h ^ 2 ≤ 1 := (div_le_one hh2).mpr (by linarith)
    have hcos_lo : -2 ≤ Real.cos (h * k) - 1 := by linarith [Real.neg_one_le_cos (h * k)]
    have hcos_hi : Real.cos (h * k) - 1 ≤ 0 := by linarith [Real.cos_le_one (h * k)]
    constructor
    · nlinarith
    · nlinarith

/-- Explicit 7-point and 5-point weights for `∂_x(∂_x(∂_{xx}))` vs `∂_{xx}(∂_{xx})` in
Appendix B (`\label{sec:appendixB}`). -/
theorem appendixB_fourthOrder_weights :
    (comp1D centeredDiff1_2 (comp1D centeredDiff1_2 centeredDiff2_2)).weights =
      Finsupp.single (-3) (1 / 4) + Finsupp.single (-2) (-1 / 2) +
        Finsupp.single (-1) (-1 / 4) + Finsupp.single 0 1 +
        Finsupp.single 1 (-1 / 4) + Finsupp.single 2 (-1 / 2) +
        Finsupp.single 3 (1 / 4) ∧
      (comp1D centeredDiff2_2 centeredDiff2_2).weights =
        Finsupp.single (-2) 1 + Finsupp.single (-1) (-4) + Finsupp.single 0 6 +
          Finsupp.single 1 (-4) + Finsupp.single 2 1 := by
  have h12 : (comp1D centeredDiff1_2 centeredDiff2_2).weights =
      Finsupp.single 2 (1 / 2) + Finsupp.single 1 (-1) + Finsupp.single (-1) 1 +
        Finsupp.single (-2) (-1 / 2) := by
    rw [comp1D_weights_def, centeredDiff1_2_weights_def, centeredDiff2_2_weights_def]
    simp only [coeff_ofCoeff_add_left, coeff_ofCoeff_add_right, coeff_ofCoeff_single_mul_single]
    ext u
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases h2 : u = 2
    · subst h2; norm_num
    · by_cases h1 : u = 1
      · subst h1; norm_num
      · by_cases hm1 : u = -1
        · subst hm1; norm_num
        · by_cases hm2 : u = -2
          · subst hm2; norm_num
          · by_cases h0 : u = 0
            · subst h0; norm_num
            · simp [Ne.symm h2, Ne.symm h1, Ne.symm hm1, Ne.symm hm2, Ne.symm h0]
  refine ⟨?_, ?_⟩
  · rw [comp1D_weights_def, centeredDiff1_2_weights_def, h12]
    simp only [coeff_ofCoeff_add_left, coeff_ofCoeff_add_right, coeff_ofCoeff_single_mul_single]
    ext u
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hm3 : u = -3
    · subst hm3; norm_num
    · by_cases hm2 : u = -2
      · subst hm2; norm_num
      · by_cases hm1 : u = -1
        · subst hm1; norm_num
        · by_cases h0 : u = 0
          · subst h0; norm_num
          · by_cases h1 : u = 1
            · subst h1; norm_num
            · by_cases h2 : u = 2
              · subst h2; norm_num
              · by_cases h3 : u = 3
                · subst h3; norm_num
                · simp [Ne.symm hm3, Ne.symm hm2, Ne.symm hm1, Ne.symm h0, Ne.symm h1,
                    Ne.symm h2, Ne.symm h3]
  · rw [comp1D_weights_def, centeredDiff2_2_weights_def]
    simp only [coeff_ofCoeff_add_left, coeff_ofCoeff_add_right, coeff_ofCoeff_single_mul_single]
    ext u
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hm2 : u = -2
    · subst hm2; norm_num
    · by_cases hm1 : u = -1
      · subst hm1; norm_num
      · by_cases h0 : u = 0
        · subst h0; norm_num
        · by_cases h1 : u = 1
          · subst h1; norm_num
          · by_cases h2 : u = 2
            · subst h2; norm_num
            · simp [Ne.symm hm2, Ne.symm hm1, Ne.symm h0, Ne.symm h1, Ne.symm h2]

/-- Von Neumann amplification factor `ξ_k = 1 + (Δt / (2h⁴)) (cos(hk) + 2 cos(2hk) - cos(3hk) - 2)`
for `∂_t f = -∂_x(∂_x(∂_{xx} f))` using the composed `[-3, 3]` stencil (Appendix B). -/
noncomputable def fourthOrderComposedGrowthFactor (dt h k : ℝ) : ℝ :=
  1 + (dt / (2 * h ^ 4)) *
    (Real.cos (h * k) + 2 * Real.cos (2 * h * k) - Real.cos (3 * h * k) - 2)

/-- Von Neumann amplification factor `ξ_k = 1 + (Δt / h⁴) (8 cos(hk) - 2 cos(2hk) - 6)` for
`∂_t f = -∂_x(∂_x(∂_{xx} f))` using the compact `[-2, 2]` stencil (Appendix B). -/
noncomputable def fourthOrderCompactGrowthFactor (dt h k : ℝ) : ℝ :=
  1 + (dt / h ^ 4) * (8 * Real.cos (h * k) - 2 * Real.cos (2 * h * k) - 6)

/-- Exact trigonometric factorization
`cos θ + 2 cos(2θ) - cos(3θ) - 2 = -4 (1 - cos θ)² (1 + cos θ)` (Appendix B). -/
theorem fourthOrderComposed_trig_factor (θ : ℝ) :
    Real.cos θ + 2 * Real.cos (2 * θ) - Real.cos (3 * θ) - 2 =
      -4 * (1 - Real.cos θ) ^ 2 * (1 + Real.cos θ) := by
  rw [Real.cos_two_mul, Real.cos_three_mul]
  ring

/-- Sharp bounds `-128 / 27 ≤ cos θ + 2 cos(2θ) - cos(3θ) - 2 ≤ 0` for all `θ : ℝ`
(Appendix B). -/
theorem fourthOrderComposed_trig_bounds (θ : ℝ) :
    -128 / 27 ≤ Real.cos θ + 2 * Real.cos (2 * θ) - Real.cos (3 * θ) - 2 ∧
      Real.cos θ + 2 * Real.cos (2 * θ) - Real.cos (3 * θ) - 2 ≤ 0 := by
  rw [fourthOrderComposed_trig_factor]
  set c := Real.cos θ
  have hc_lo : -1 ≤ c := Real.neg_one_le_cos θ
  have hc_hi : c ≤ 1 := Real.cos_le_one θ
  refine ⟨?_, ?_⟩
  · have h_id : -4 * (1 - c) ^ 2 * (1 + c) - (-128 / 27) =
        (4 / 27) * (3 * c + 1) ^ 2 * (5 - 3 * c) := by ring
    have h_nonneg : 0 ≤ (4 / 27) * (3 * c + 1) ^ 2 * (5 - 3 * c) := by
      nlinarith [sq_nonneg (3 * c + 1)]
    linarith
  · have h1 : 0 ≤ (1 - c) ^ 2 := sq_nonneg (1 - c)
    have h2 : 0 ≤ 1 + c := by linarith
    nlinarith

/-- Attainment of the minimum `-128 / 27` when `cos θ = -1 / 3` (Appendix B). -/
theorem fourthOrderComposed_trig_attained {θ : ℝ} (hθ : Real.cos θ = -1 / 3) :
    Real.cos θ + 2 * Real.cos (2 * θ) - Real.cos (3 * θ) - 2 = -128 / 27 := by
  rw [fourthOrderComposed_trig_factor, hθ]
  norm_num

/-- Von Neumann stability criterion `|ξ_k| ≤ 1` for all wave modes `k : ℝ` holds for the composed
`[-3, 3]` fourth-order discretization if and only if `0 ≤ Δt ≤ (27 / 32) h⁴`
(Table 1 and Appendix B). -/
theorem fourthOrderComposed_vonNeumann_stable {dt h : ℝ} (hh : 0 < h) :
    (∀ k : ℝ, |fourthOrderComposedGrowthFactor dt h k| ≤ 1) ↔
      0 ≤ dt ∧ dt ≤ (27 / 32) * h ^ 4 := by
  have hh4 : 0 < h ^ 4 := pow_pos hh 4
  constructor
  · intro hstab
    have hpi2 := hstab (Real.pi / (2 * h))
    have harg1 : h * (Real.pi / (2 * h)) = Real.pi / 2 := by
      field_simp [hh.ne']
    have harg2' : 2 * h * (Real.pi / (2 * h)) = 2 * (Real.pi / 2) := by
      rw [mul_assoc, harg1]
    have harg3' : 3 * h * (Real.pi / (2 * h)) = 3 * (Real.pi / 2) := by
      rw [mul_assoc, harg1]
    rw [fourthOrderComposedGrowthFactor, harg1, harg2', harg3',
      fourthOrderComposed_trig_factor, Real.cos_pi_div_two, abs_le] at hpi2
    have hdt0 : 0 ≤ dt := by
      have hdiv : 0 ≤ dt / (2 * h ^ 4) := by linarith [hpi2.2]
      exact (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    have hcos_iv : (-1 / 3 : ℝ) ∈ Set.Icc (Real.cos Real.pi) (Real.cos 0) := by
      rw [Real.cos_pi, Real.cos_zero]
      norm_num
    obtain ⟨θ, _, htheta⟩ :=
      intermediate_value_Icc' Real.pi_pos.le Real.continuous_cos.continuousOn hcos_iv
    have hmin := hstab (θ / h)
    have harg2 : h * (θ / h) = θ := by
      field_simp [hh.ne']
    have harg2_2 : 2 * h * (θ / h) = 2 * θ := by rw [mul_assoc, harg2]
    have harg2_3 : 3 * h * (θ / h) = 3 * θ := by rw [mul_assoc, harg2]
    rw [fourthOrderComposedGrowthFactor, harg2, harg2_2, harg2_3,
      fourthOrderComposed_trig_attained htheta, abs_le] at hmin
    have hratio : dt / (2 * h ^ 4) ≤ 27 / 64 := by linarith [hmin.1]
    have hdt_ub : dt ≤ (27 / 32) * h ^ 4 := by
      rw [div_le_iff₀ (by linarith)] at hratio
      linarith
    exact ⟨hdt0, hdt_ub⟩
  · rintro ⟨hdt0, hdt_ub⟩ k
    rw [fourthOrderComposedGrowthFactor, abs_le]
    have hratio_nonneg : 0 ≤ dt / (2 * h ^ 4) := div_nonneg hdt0 (by linarith)
    have hratio_le : dt / (2 * h ^ 4) ≤ 27 / 64 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hmul2 : 2 * h * k = 2 * (h * k) := by ring
    have hmul3 : 3 * h * k = 3 * (h * k) := by ring
    rw [hmul2, hmul3]
    obtain ⟨hP_lo, hP_hi⟩ := fourthOrderComposed_trig_bounds (h * k)
    constructor
    · nlinarith
    · nlinarith

/-- Von Neumann stability criterion `|ξ_k| ≤ 1` for all wave modes `k : ℝ` holds for the compact
`[-2, 2]` fourth-order discretization if and only if `0 ≤ Δt ≤ (1 / 8) h⁴`
(Table 1 and Appendix B). -/
theorem fourthOrderCompact_vonNeumann_stable {dt h : ℝ} (hh : 0 < h) :
    (∀ k : ℝ, |fourthOrderCompactGrowthFactor dt h k| ≤ 1) ↔
      0 ≤ dt ∧ dt ≤ (1 / 8) * h ^ 4 := by
  have hh4 : 0 < h ^ 4 := pow_pos hh 4
  have hfac : ∀ θ : ℝ, 8 * Real.cos θ - 2 * Real.cos (2 * θ) - 6 =
      -4 * (1 - Real.cos θ) ^ 2 := fun θ ↦ by
    rw [Real.cos_two_mul]
    ring
  constructor
  · intro hstab
    have hpi2 := hstab (Real.pi / (2 * h))
    have harg1 : h * (Real.pi / (2 * h)) = Real.pi / 2 := by
      field_simp [hh.ne']
    have harg1' : 2 * h * (Real.pi / (2 * h)) = 2 * (Real.pi / 2) := by
      rw [mul_assoc, harg1]
    rw [fourthOrderCompactGrowthFactor, harg1, harg1', hfac, Real.cos_pi_div_two, abs_le] at hpi2
    have hdt0 : 0 ≤ dt := by
      have hdiv : 0 ≤ dt / h ^ 4 := by linarith [hpi2.2]
      exact (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    have hpi := hstab (Real.pi / h)
    have harg2 : h * (Real.pi / h) = Real.pi := by
      field_simp [hh.ne']
    have harg2' : 2 * h * (Real.pi / h) = 2 * Real.pi := by rw [mul_assoc, harg2]
    rw [fourthOrderCompactGrowthFactor, harg2, harg2', hfac, Real.cos_pi, abs_le] at hpi
    have hratio : dt / h ^ 4 ≤ 1 / 8 := by linarith [hpi.1]
    have hdt_ub : dt ≤ (1 / 8) * h ^ 4 := by
      rw [div_le_iff₀ hh4] at hratio
      linarith
    exact ⟨hdt0, hdt_ub⟩
  · rintro ⟨hdt0, hdt_ub⟩ k
    rw [fourthOrderCompactGrowthFactor, show 2 * h * k = 2 * (h * k) from by ring, hfac, abs_le]
    have hratio_nonneg : 0 ≤ dt / h ^ 4 := div_nonneg hdt0 hh4.le
    have hratio_le : dt / h ^ 4 ≤ 1 / 8 := by
      rw [div_le_iff₀ hh4]
      linarith
    have hc_lo : -1 ≤ Real.cos (h * k) := Real.neg_one_le_cos (h * k)
    have hc_hi : Real.cos (h * k) ≤ 1 := Real.cos_le_one (h * k)
    have hsq_nonneg : 0 ≤ (1 - Real.cos (h * k)) ^ 2 := sq_nonneg _
    have hsq_le : (1 - Real.cos (h * k)) ^ 2 ≤ 4 := by nlinarith
    constructor
    · nlinarith
    · nlinarith

/-- Ratio of maximum stable time steps between the composed `[-3, 3]` fourth-order discretization
and the compact `[-2, 2]` scheme is `(27 / 32) / (1 / 8) = 27 / 4 = 6.75`
(Section 2.2.3). -/
theorem fourthOrder_cfl_ratio : ((27 / 32 : ℝ) / (1 / 8 : ℝ)) = 27 / 4 := by
  norm_num

/-! ### 2. Analytic & PDE Numerical Examples (Sections 3.1, 3.2, 3.3) -/

/-- One-dimensional test function `f(x) = sin(x) cos(x)` from Section 3.1 (`\label{sec:1dex}`). -/
noncomputable def example1DFun (x : ℝ) : ℝ :=
  Real.sin x * Real.cos x

private theorem hasDerivAt_example1DFun (x : ℝ) :
    HasDerivAt example1DFun (Real.cos x ^ 2 - Real.sin x ^ 2) x := by
  have h := (Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_example1DFun_d1 (x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos t ^ 2 - Real.sin t ^ 2) (-4 * Real.sin x * Real.cos x) x := by
  have hc : HasDerivAt (fun t ↦ Real.cos t ^ 2) (2 * Real.cos x * (-Real.sin x)) x := by
    have h := (Real.hasDerivAt_cos x).mul (Real.hasDerivAt_cos x)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp [sq])).congr_deriv ?_
    ring
  have hs : HasDerivAt (fun t ↦ Real.sin t ^ 2) (2 * Real.sin x * Real.cos x) x := by
    have h := (Real.hasDerivAt_sin x).mul (Real.hasDerivAt_sin x)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp [sq])).congr_deriv ?_
    ring
  exact (hc.sub hs).congr_deriv (by ring)

private theorem hasDerivAt_example1DFun_d2 (x : ℝ) :
    HasDerivAt (fun t ↦ -4 * Real.sin t * Real.cos t)
      (4 * Real.sin x ^ 2 - 4 * Real.cos x ^ 2) x := by
  have h := (hasDerivAt_example1DFun x).const_mul (-4)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    unfold example1DFun; ring) |>.congr_deriv (by ring)

private theorem hasDerivAt_example1DFun_d3 (x : ℝ) :
    HasDerivAt (fun t ↦ 4 * Real.sin t ^ 2 - 4 * Real.cos t ^ 2)
      (16 * Real.sin x * Real.cos x) x := by
  have h := (hasDerivAt_example1DFun_d1 x).const_mul (-4)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring) |>.congr_deriv ?_
  ring

private theorem hasDerivAt_example1DFun_d4 (x : ℝ) :
    HasDerivAt (fun t ↦ 16 * Real.sin t * Real.cos t)
      (16 * Real.cos x ^ 2 - 16 * Real.sin x ^ 2) x := by
  have h := (hasDerivAt_example1DFun x).const_mul 16
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    unfold example1DFun; ring) |>.congr_deriv (by ring)

/-- Exact third derivative `f^{(3)}(x) = 4 sin²(x) - 4 cos²(x)` of `example1DFun`
(Section 3.1). -/
theorem iteratedDeriv_three_example1DFun (x : ℝ) :
    iteratedDeriv 3 example1DFun x = 4 * Real.sin x ^ 2 - 4 * Real.cos x ^ 2 := by
  have hd1 := iteratedDeriv_one_eq hasDerivAt_example1DFun
  have hd2 := iteratedDeriv_succ_eq hd1 hasDerivAt_example1DFun_d1
  have hd3 := iteratedDeriv_succ_eq hd2 hasDerivAt_example1DFun_d2
  exact congrFun hd3 x

/-- Exact leading-order truncation error prefactor `(1 / 4) f^{(5)}(π) = 4` for the composed
second-order third-derivative approximation of `example1DFun` at `x = π` (Section 3.1). -/
theorem example1D_leadingError_at_pi :
    (1 / 4 : ℝ) * iteratedDeriv 5 example1DFun Real.pi = 4 := by
  have hd1 := iteratedDeriv_one_eq hasDerivAt_example1DFun
  have hd2 := iteratedDeriv_succ_eq hd1 hasDerivAt_example1DFun_d1
  have hd3 := iteratedDeriv_succ_eq hd2 hasDerivAt_example1DFun_d2
  have hd4 := iteratedDeriv_succ_eq hd3 hasDerivAt_example1DFun_d3
  have hd5 := iteratedDeriv_succ_eq hd4 hasDerivAt_example1DFun_d4
  rw [congrFun hd5 Real.pi, Real.sin_pi, Real.cos_pi]
  norm_num

/-- Second-order `O(h²)` asymptotic truncation error for `comp1D centeredDiff1_2 centeredDiff2_2`
applied to `example1DFun` at `x = π` (Section 3.1). -/
theorem example1D_truncation_isBigO :
    (fun h ↦ apply1D (comp1D centeredDiff1_2 centeredDiff2_2) h example1DFun Real.pi -
      iteratedDeriv 3 example1DFun Real.pi) =O[𝓝[≠] 0] (fun h ↦ h ^ 2) := by
  have hsmooth : ContDiff ℝ 5 example1DFun := by
    unfold example1DFun
    exact Real.contDiff_sin.mul Real.contDiff_cos
  have hbound := apply1D_comp_sub_iteratedDeriv_isBigO (q_a := 2) (q_b := 2)
    (by
      rw [centeredDiff1_2_derivOrder, centeredDiff2_2_derivOrder]
      exact hsmooth)
    centeredDiff2_2_consistent centeredDiff1_2_consistent
    centeredDiff2_2_accuracy.1 centeredDiff1_2_accuracy.1 Real.pi
  simpa [centeredDiff1_2_derivOrder, centeredDiff2_2_derivOrder] using hbound

/-- Two-dimensional test function `f(x, y) = sin(x) cos(y) + cos(x) sin(y)` from Section 3.2
(`\label{sec:2dex}`). -/
noncomputable def example2DFun (x y : ℝ) : ℝ :=
  Real.sin x * Real.cos y + Real.cos x * Real.sin y

private theorem hasDerivAt_sin_cos_comb (a b x : ℝ) :
    HasDerivAt (fun t ↦ a * Real.sin t + b * Real.cos t) (a * Real.cos x - b * Real.sin x) x := by
  have h1 := (Real.hasDerivAt_sin x).const_mul a
  have h2 := (Real.hasDerivAt_cos x).const_mul b
  exact (h1.add h2).congr_deriv (by ring)

private theorem iteratedDeriv_two_sin_cos_comb (a b x : ℝ) :
    iteratedDeriv 2 (fun t ↦ a * Real.sin t + b * Real.cos t) x =
      -(a * Real.sin x + b * Real.cos x) := by
  have hd1 : iteratedDeriv 1 (fun t ↦ a * Real.sin t + b * Real.cos t) =
      fun t ↦ a * Real.cos t - b * Real.sin t :=
    iteratedDeriv_one_eq (hasDerivAt_sin_cos_comb a b)
  have hd2 : iteratedDeriv 2 (fun t ↦ a * Real.sin t + b * Real.cos t) =
      fun t ↦ -(a * Real.sin t + b * Real.cos t) := by
    refine iteratedDeriv_succ_eq hd1 fun t ↦ ?_
    have h := hasDerivAt_sin_cos_comb (-b) a t
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by ring)).congr_deriv
      (by ring)
  exact congrFun hd2 x

private theorem iteratedDeriv_three_sin_cos_comb (a b x : ℝ) :
    iteratedDeriv 3 (fun t ↦ a * Real.sin t + b * Real.cos t) x =
      -a * Real.cos x + b * Real.sin x := by
  have hd2 : iteratedDeriv 2 (fun t ↦ a * Real.sin t + b * Real.cos t) =
      fun t ↦ (-a) * Real.sin t + (-b) * Real.cos t := by
    ext t
    rw [iteratedDeriv_two_sin_cos_comb]
    ring
  have hd3 := iteratedDeriv_succ_eq hd2 (hasDerivAt_sin_cos_comb (-a) (-b))
  rw [congrFun hd3 x]
  ring

private theorem iteratedDeriv_four_sin_cos_comb (a b x : ℝ) :
    iteratedDeriv 4 (fun t ↦ a * Real.sin t + b * Real.cos t) x =
      a * Real.sin x + b * Real.cos x := by
  have hd3 : iteratedDeriv 3 (fun t ↦ a * Real.sin t + b * Real.cos t) =
      fun t ↦ b * Real.sin t + (-a) * Real.cos t := by
    ext t
    rw [iteratedDeriv_three_sin_cos_comb]
    ring
  have hd4 := iteratedDeriv_succ_eq hd3 (hasDerivAt_sin_cos_comb b (-a))
  rw [congrFun hd4 x]
  ring

private theorem iteratedDeriv_seven_sin_cos_comb (a b x : ℝ) :
    iteratedDeriv 7 (fun t ↦ a * Real.sin t + b * Real.cos t) x =
      -a * Real.cos x + b * Real.sin x := by
  have hd4 : iteratedDeriv 4 (fun t ↦ a * Real.sin t + b * Real.cos t) =
      fun t ↦ a * Real.sin t + b * Real.cos t :=
    funext (iteratedDeriv_four_sin_cos_comb a b)
  have hd5 := iteratedDeriv_succ_eq hd4 (hasDerivAt_sin_cos_comb a b)
  have hd6 : iteratedDeriv 6 (fun t ↦ a * Real.sin t + b * Real.cos t) =
      fun t ↦ (-a) * Real.sin t + (-b) * Real.cos t := by
    refine iteratedDeriv_succ_eq hd5 fun t ↦ ?_
    exact ((hasDerivAt_sin_cos_comb (-b) a t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by ring)).congr_deriv (by ring)
  have hd7 := iteratedDeriv_succ_eq hd6 (hasDerivAt_sin_cos_comb (-a) (-b))
  rw [congrFun hd7 x]
  ring

private theorem iteratedDeriv_eight_sin_cos_comb (a b x : ℝ) :
    iteratedDeriv 8 (fun t ↦ a * Real.sin t + b * Real.cos t) x =
      a * Real.sin x + b * Real.cos x := by
  have hd7 : iteratedDeriv 7 (fun t ↦ a * Real.sin t + b * Real.cos t) =
      fun t ↦ b * Real.sin t + (-a) * Real.cos t := by
    ext t
    rw [iteratedDeriv_seven_sin_cos_comb]
    ring
  have hd8 := iteratedDeriv_succ_eq hd7 (hasDerivAt_sin_cos_comb b (-a))
  rw [congrFun hd8 x]
  ring

/-- Exact mixed partial derivatives `f^{(4,3)}`, `f^{(8,3)}`, `f^{(4,7)}` of `example2DFun` at
`(2π, π/3)` and leading fourth-order truncation error coefficient
`-(f^{(8,3)} + 2 f^{(4,7)}) / 45 = 1 / 30` (Section 3.2). -/
theorem example2D_mixed_partials_at_eval_point :
    let x₀ := 2 * Real.pi
    let y₀ := Real.pi / 3
    let f43 := iteratedDeriv 4 (fun u ↦ iteratedDeriv 3 (fun v ↦ example2DFun u v) y₀) x₀
    let f83 := iteratedDeriv 8 (fun u ↦ iteratedDeriv 3 (fun v ↦ example2DFun u v) y₀) x₀
    let f47 := iteratedDeriv 4 (fun u ↦ iteratedDeriv 7 (fun v ↦ example2DFun u v) y₀) x₀
    f43 = -(1 / 2) ∧ f83 = -(1 / 2) ∧ f47 = -(1 / 2) ∧ -(f83 + 2 * f47) / 45 = 1 / 30 := by
  dsimp only
  have hy3 : ∀ u : ℝ, iteratedDeriv 3 (fun v ↦ example2DFun u v) (Real.pi / 3) =
      Real.sin (Real.pi / 3) * Real.sin u + (-Real.cos (Real.pi / 3)) * Real.cos u := by
    intro u
    have hfun : (fun v ↦ example2DFun u v) =
        fun v ↦ Real.cos u * Real.sin v + Real.sin u * Real.cos v := by
      ext v; unfold example2DFun; ring
    rw [hfun, iteratedDeriv_three_sin_cos_comb]
    ring
  have hy7 : ∀ u : ℝ, iteratedDeriv 7 (fun v ↦ example2DFun u v) (Real.pi / 3) =
      Real.sin (Real.pi / 3) * Real.sin u + (-Real.cos (Real.pi / 3)) * Real.cos u := by
    intro u
    have hfun : (fun v ↦ example2DFun u v) =
        fun v ↦ Real.cos u * Real.sin v + Real.sin u * Real.cos v := by
      ext v; unfold example2DFun; ring
    rw [hfun, iteratedDeriv_seven_sin_cos_comb]
    ring
  have hf43 : iteratedDeriv 4 (fun u ↦ iteratedDeriv 3 (fun v ↦ example2DFun u v) (Real.pi / 3))
      (2 * Real.pi) = -(1 / 2) := by
    rw [funext hy3, iteratedDeriv_four_sin_cos_comb, Real.sin_two_pi, Real.cos_two_pi,
      Real.cos_pi_div_three]
    ring
  have hf83 : iteratedDeriv 8 (fun u ↦ iteratedDeriv 3 (fun v ↦ example2DFun u v) (Real.pi / 3))
      (2 * Real.pi) = -(1 / 2) := by
    rw [funext hy3, iteratedDeriv_eight_sin_cos_comb, Real.sin_two_pi, Real.cos_two_pi,
      Real.cos_pi_div_three]
    ring
  have hf47 : iteratedDeriv 4 (fun u ↦ iteratedDeriv 7 (fun v ↦ example2DFun u v) (Real.pi / 3))
      (2 * Real.pi) = -(1 / 2) := by
    rw [funext hy7, iteratedDeriv_four_sin_cos_comb, Real.sin_two_pi, Real.cos_two_pi,
      Real.cos_pi_div_three]
    ring
  refine ⟨hf43, hf83, hf47, ?_⟩
  rw [hf83, hf47]
  norm_num

/-- Manufactured exact solution `f(x, y) = sin(π x) sin(π y)` for the simply supported 2D
biharmonic plate problem on `[0, 1]²` (Section 3.3). -/
noncomputable def biharmonicExactSol (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.sin (Real.pi * y)

private theorem iteratedDeriv_two_sin_pi_mul (c x : ℝ) :
    iteratedDeriv 2 (fun t ↦ c * Real.sin (Real.pi * t)) x =
      -(c * Real.pi ^ 2) * Real.sin (Real.pi * x) := by
  have hd1 : iteratedDeriv 1 (fun t ↦ c * Real.sin (Real.pi * t)) =
      fun t ↦ c * Real.pi * Real.cos (Real.pi * t) := by
    refine iteratedDeriv_one_eq fun t ↦ ?_
    have h := ((Real.hasDerivAt_sin (Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul Real.pi)).const_mul c
    exact h.congr_deriv (by ring)
  have hd2 : iteratedDeriv 2 (fun t ↦ c * Real.sin (Real.pi * t)) =
      fun t ↦ -(c * Real.pi ^ 2) * Real.sin (Real.pi * t) := by
    refine iteratedDeriv_succ_eq hd1 fun t ↦ ?_
    have h := ((Real.hasDerivAt_cos (Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul Real.pi)).const_mul (c * Real.pi)
    exact h.congr_deriv (by ring)
  exact congrFun hd2 x

private theorem iteratedDeriv_four_sin_pi_mul (c x : ℝ) :
    iteratedDeriv 4 (fun t ↦ c * Real.sin (Real.pi * t)) x =
      c * Real.pi ^ 4 * Real.sin (Real.pi * x) := by
  have hd2 : iteratedDeriv 2 (fun t ↦ c * Real.sin (Real.pi * t)) =
      fun t ↦ -(c * Real.pi ^ 2) * Real.sin (Real.pi * t) :=
    funext (iteratedDeriv_two_sin_pi_mul c)
  have hd3 : iteratedDeriv 3 (fun t ↦ c * Real.sin (Real.pi * t)) =
      fun t ↦ -(c * Real.pi ^ 3) * Real.cos (Real.pi * t) := by
    refine iteratedDeriv_succ_eq hd2 fun t ↦ ?_
    have h := ((Real.hasDerivAt_sin (Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul Real.pi)).const_mul (-(c * Real.pi ^ 2))
    exact h.congr_deriv (by ring)
  have hd4 : iteratedDeriv 4 (fun t ↦ c * Real.sin (Real.pi * t)) =
      fun t ↦ c * Real.pi ^ 4 * Real.sin (Real.pi * t) := by
    refine iteratedDeriv_succ_eq hd3 fun t ↦ ?_
    have h := ((Real.hasDerivAt_cos (Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul Real.pi)).const_mul (-(c * Real.pi ^ 3))
    exact h.congr_deriv (by ring)
  exact congrFun hd4 x

/-- Verification of all eight simply supported boundary conditions `f = 0` and `∂_n^2 f = 0` on
`x ∈ {0, 1}` and `y ∈ {0, 1}` for `biharmonicExactSol` (Section 3.3). -/
theorem biharmonicExactSol_bc (x y : ℝ) :
    biharmonicExactSol 0 y = 0 ∧
      biharmonicExactSol 1 y = 0 ∧
      iteratedDeriv 2 (fun u ↦ biharmonicExactSol u y) 0 = 0 ∧
      iteratedDeriv 2 (fun u ↦ biharmonicExactSol u y) 1 = 0 ∧
      biharmonicExactSol x 0 = 0 ∧
      biharmonicExactSol x 1 = 0 ∧
      iteratedDeriv 2 (fun v ↦ biharmonicExactSol x v) 0 = 0 ∧
      iteratedDeriv 2 (fun v ↦ biharmonicExactSol x v) 1 = 0 := by
  have hfx : ∀ u : ℝ, biharmonicExactSol u y = Real.sin (Real.pi * y) * Real.sin (Real.pi * u) := by
    intro u; unfold biharmonicExactSol; ring
  have hfy : ∀ v : ℝ, biharmonicExactSol x v = Real.sin (Real.pi * x) * Real.sin (Real.pi * v) := by
    intro v; unfold biharmonicExactSol; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [biharmonicExactSol]
  · simp [biharmonicExactSol]
  · rw [funext hfx, iteratedDeriv_two_sin_pi_mul]
    simp
  · rw [funext hfx, iteratedDeriv_two_sin_pi_mul]
    simp
  · simp [biharmonicExactSol]
  · simp [biharmonicExactSol]
  · rw [funext hfy, iteratedDeriv_two_sin_pi_mul]
    simp
  · rw [funext hfy, iteratedDeriv_two_sin_pi_mul]
    simp

/-- Verification of the exact 2D biharmonic PDE
`Δ(Δ f) = ∂_x^4 f + 2 ∂_x^2 ∂_y^2 f + ∂_y^4 f = 4 π⁴ sin(π x) sin(π y)` for `biharmonicExactSol`
(Section 3.3). -/
theorem biharmonicExactSol_pde (x y : ℝ) :
    iteratedDeriv 4 (fun u ↦ biharmonicExactSol u y) x +
      2 * iteratedDeriv 2 (fun u ↦ iteratedDeriv 2 (fun v ↦ biharmonicExactSol u v) y) x +
      iteratedDeriv 4 (fun v ↦ biharmonicExactSol x v) y =
      4 * Real.pi ^ 4 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by
  have hfx : ∀ u : ℝ, biharmonicExactSol u y = Real.sin (Real.pi * y) * Real.sin (Real.pi * u) := by
    intro u; unfold biharmonicExactSol; ring
  have hfy : ∀ v : ℝ, biharmonicExactSol x v = Real.sin (Real.pi * x) * Real.sin (Real.pi * v) := by
    intro v; unfold biharmonicExactSol; ring
  have hy2 : ∀ u : ℝ, iteratedDeriv 2 (fun v ↦ biharmonicExactSol u v) y =
      (-(Real.pi ^ 2 * Real.sin (Real.pi * y))) * Real.sin (Real.pi * u) := by
    intro u
    have h : (fun v ↦ biharmonicExactSol u v) =
        fun v ↦ Real.sin (Real.pi * u) * Real.sin (Real.pi * v) := by
      ext v; unfold biharmonicExactSol; ring
    rw [h, iteratedDeriv_two_sin_pi_mul]
    ring
  rw [funext hfx, iteratedDeriv_four_sin_pi_mul, funext hy2, iteratedDeriv_two_sin_pi_mul,
    funext hfy, iteratedDeriv_four_sin_pi_mul]
  ring

/-- Composing the 5-point 2D Laplacian stencil `laplacian2DStencil` with itself yields the exact
13-point 2D bi-Laplacian stencil `biharmonic2DStencil` (Section 3.3 and Section 4.6). -/
theorem compND_laplacian2DStencil :
    compND laplacian2DStencil laplacian2DStencil = biharmonic2DStencil := by
  ext1
  · ext u
    rw [compND_weights_def, laplacian2DStencil_weights_def, biharmonic2DStencil_weights_def]
    simp only [coeff_ofCoeff_add_left, coeff_ofCoeff_add_right, coeff_ofCoeff_single_mul_single]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    have h_eq : ∀ a b : Fin 2 → ℤ, (a = b) ↔ (a 0 = b 0 ∧ a 1 = b 1) := by
      intro a b
      exact ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
        fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩
    simp only [h_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hm2 : ∀ x : ℤ, (-2 : ℤ) ≤ x → x ≤ 2 →
        x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
    by_cases hx : -2 ≤ u 0 ∧ u 0 ≤ 2
    · by_cases hy : -2 ≤ u 1 ∧ u 1 ≤ 2
      · rcases hm2 (u 0) hx.1 hx.2 with hx0 | hx0 | hx0 | hx0 | hx0 <;>
          rcases hm2 (u 1) hy.1 hy.2 with hy0 | hy0 | hy0 | hy0 | hy0 <;>
          simp [hx0, hy0] <;> norm_num
      · have hny : ∀ k : ℤ, -2 ≤ k → k ≤ 2 → (k = u 1) = False := by
          intro k hk1 hk2; exact eq_false fun heq ↦ hy ⟨by omega, by omega⟩
        simp only [add_zero, zero_add, add_neg_cancel, neg_add_cancel,
          show (1 + 1 : ℤ) = 2 from rfl, show (-1 + -1 : ℤ) = -2 from rfl,
          hny (-2) (by omega) (by omega), hny (-1) (by omega) (by omega),
          hny 0 (by omega) (by omega), hny 1 (by omega) (by omega),
          hny 2 (by omega) (by omega), and_false, ↓reduceIte]
    · have hnx : ∀ k : ℤ, -2 ≤ k → k ≤ 2 → (k = u 0) = False := by
        intro k hk1 hk2; exact eq_false fun heq ↦ hx ⟨by omega, by omega⟩
      simp only [add_zero, zero_add, add_neg_cancel, neg_add_cancel,
        show (1 + 1 : ℤ) = 2 from rfl, show (-1 + -1 : ℤ) = -2 from rfl,
        hnx (-2) (by omega) (by omega), hnx (-1) (by omega) (by omega),
        hnx 0 (by omega) (by omega), hnx 1 (by omega) (by omega),
        hnx 2 (by omega) (by omega), false_and, ↓reduceIte]
  · ext i
    fin_cases i <;> simp [compND_derivOrder]

end Papers.arxiv_2205_03354
