module

/- Source paper attribution (adapted work):
   Title: Mathematical analysis and numerical simulation of the Guyer–Krumhansl heat equation
   Creators: A. J. A. Ramos, R. Kovács, M. M. Freitas, and D. S. Almeida Júnior
   Source: arXiv:2207.05716 (2022-07-12), https://arxiv.org/abs/2207.05716
   Copyright: Copyright © 2022 A. J. A. Ramos, R. Kovács, M. M. Freitas, D. S. Almeida Júnior
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import Papers.arxiv_2207_05716.Defs
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fourier Heat Equation Limit `(τ_q, μ²) = (0, 0)`

Formalization of the Section 4 Remark (`lines 474–483`) of A. J. A. Ramos, R. Kovács, M. M.
Freitas, and D. S. Almeida Júnior, *Mathematical analysis and numerical simulation of the
Guyer–Krumhansl heat equation* (`arXiv:2207.05716v2`, `2022-07-12`):

* **Fourier heat operator `𝒜₀`** (`ρ c T_t + q_x = 0`, `q + k T_x = 0`, `q(0, t) = q(l, t) = 0`):
  m-dissipative generation of the strongly continuous contraction semigroup `fourierHeatSemigroup`
  via Lax–Milgram and Lumer–Phillips.
* **Well-posedness and thermal-mass conservation**:
  existence and uniqueness of mild and classical solutions (`fourier_wellPosed_mild`,
  `fourier_wellPosed_classical`), and conservation of `∫_0^l T(x, t) dx` along every orbit.
* **Exponential energy decay**:
  convergence `(ρ c / 2) ‖T(t) - T̄‖² ≤ (ρ c / 2) ‖T₀ - T̄‖² e^{-2 (k / (ρ c)) (π / l)² t}` to
  the conserved equilibrium `T̄ = (1 / l) ∫_0^l T₀(x) dx`, proved via the sharp Neumann Wirtinger
  inequality on `(0, l)`.

## Main declarations

* `Papers.arxiv_2207_05716.IsInFourierDomain`,
  `Papers.arxiv_2207_05716.fourierDomainSubmodule`,
  `Papers.arxiv_2207_05716.fourierDomainTemp`, `Papers.arxiv_2207_05716.fourierDomainFlux`,
  `Papers.arxiv_2207_05716.fourierHeatOperator`.
* `Papers.arxiv_2207_05716.inner_fourierHeatOperator_self`,
  `Papers.arxiv_2207_05716.isDissipative_fourierHeatOperator`,
  `Papers.arxiv_2207_05716.dense_fourierDomain`,
  `Papers.arxiv_2207_05716.fourierHeatOperator_smul_sub_surjective`,
  `Papers.arxiv_2207_05716.isMDissipative_fourierHeatOperator`.
* `Papers.arxiv_2207_05716.fourierHeatSemigroup`, `Papers.arxiv_2207_05716.fourierOrbit`,
  `Papers.arxiv_2207_05716.fourier_wellPosed_mild`,
  `Papers.arxiv_2207_05716.fourier_wellPosed_classical`,
  `Papers.arxiv_2207_05716.norm_fourierOrbit_le`,
  `Papers.arxiv_2207_05716.norm_fourierOrbit_sub_le`,
  `Papers.arxiv_2207_05716.meanIntegral_fourierOrbit_eq`,
  `Papers.arxiv_2207_05716.fourier_energy_decay`,
  `Papers.arxiv_2207_05716.fourier_energy_decay_zeroMean`,
  `Papers.arxiv_2207_05716.exists_nondegenerate_fourier_witnesses`.

## Source correspondence

Anchored to `GK_model_V10.tex`:
* Section 4 Remark (`lines 474–483`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2207_05716

local instance instIsFiniteMeasure_gkInterval_fourier (l : ℝ) :
    IsFiniteMeasure (volume.restrict (gkInterval l : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 l

/-- Domain `D(𝒜₀) = { u ∈ H¹(0, l) | u_x ∈ H₀¹(0, l) }` of the Fourier heat operator
`𝒜₀ u = (k / (ρ c)) u_{xx}` (Section 4 Remark, lines 474–483: `ρ c T_t + q_x = 0`,
`q + k T_x = 0` with `q(0, t) = q(l, t) = 0`). -/
def IsInFourierDomain (b : BaseThermalParams) (u : L2On b.l) : Prop :=
  ∃ (uH1 : H1On b.l) (qH10 : H10On b.l),
    TauCeti.W1p.value uH1 = u ∧
    TauCeti.W1p0.valueL qH10 = (-b.k) • TauCeti.W1p.gradient uH1

/-- `D(𝒜₀)` as a submodule of `L²(0, l)`. -/
def fourierDomainSubmodule (b : BaseThermalParams) : Submodule ℝ (L2On b.l) where
  carrier := { u | IsInFourierDomain b u }
  zero_mem' := ⟨0, 0, by
    rw [← TauCeti.W1p.valueL_apply, map_zero], by
    have hg : TauCeti.W1p.gradient (0 : H1On b.l) = 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]
    rw [map_zero, hg, smul_zero]⟩
  add_mem' := by
    rintro u₁ u₂ ⟨w₁, q₁, hw₁, hq₁⟩ ⟨w₂, q₂, hw₂, hq₂⟩
    refine ⟨w₁ + w₂, q₁ + q₂, ?_, ?_⟩
    · have hwa : TauCeti.W1p.value (w₁ + w₂) = TauCeti.W1p.value w₁ + TauCeti.W1p.value w₂ := by
        rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply]
      rw [hwa, hw₁, hw₂]
    · rw [map_add, hq₁, hq₂, TauCeti.W1p.gradient_add, smul_add]
  smul_mem' := by
    rintro r u ⟨w, q, hw, hq⟩
    refine ⟨r • w, r • q, ?_, ?_⟩
    · have hws : TauCeti.W1p.value (r • w) = r • TauCeti.W1p.value w := by
        rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
      rw [hws, hw]
    · have hgs : TauCeti.W1p.gradient (r • w) = r • TauCeti.W1p.gradient w := by
        rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
      rw [map_smul, hq, hgs, smul_comm]

/-- Canonical `H¹(0, l)` temperature representative of `u ∈ D(𝒜₀)`. -/
def fourierDomainTemp {b : BaseThermalParams} (u : fourierDomainSubmodule b) : H1On b.l :=
  u.2.choose

/-- Canonical `H₀¹(0, l)` heat flux `q = -k T_x` of `u ∈ D(𝒜₀)`. -/
def fourierDomainFlux {b : BaseThermalParams} (u : fourierDomainSubmodule b) : H10On b.l :=
  u.2.choose_spec.choose

@[simp]
theorem value_fourierDomainTemp {b : BaseThermalParams} (u : fourierDomainSubmodule b) :
    TauCeti.W1p.value (fourierDomainTemp u) = (u : L2On b.l) :=
  u.2.choose_spec.choose_spec.1

theorem valueL_fourierDomainFlux {b : BaseThermalParams} (u : fourierDomainSubmodule b) :
    TauCeti.W1p0.valueL (fourierDomainFlux u) =
      (-b.k) • TauCeti.W1p.gradient (fourierDomainTemp u) :=
  u.2.choose_spec.choose_spec.2

theorem fourierDomainTemp_eq_of_value {b : BaseThermalParams} (u : fourierDomainSubmodule b)
    {w : H1On b.l} (hw : TauCeti.W1p.value w = (u : L2On b.l)) :
    fourierDomainTemp u = w :=
  H1On.ext_value ((value_fourierDomainTemp u).trans hw.symm)

theorem fourierDomainFlux_eq_of_valueL {b : BaseThermalParams} (u : fourierDomainSubmodule b)
    {q : H10On b.l} (hq : TauCeti.W1p0.valueL q =
      (-b.k) • TauCeti.W1p.gradient (fourierDomainTemp u)) :
    fourierDomainFlux u = q :=
  H10On.ext_value ((valueL_fourierDomainFlux u).trans hq.symm)

private lemma fourierDomainTemp_add {b : BaseThermalParams} (u v : fourierDomainSubmodule b) :
    fourierDomainTemp (u + v) = fourierDomainTemp u + fourierDomainTemp v := by
  apply H1On.ext_value
  have hwa : TauCeti.W1p.value (fourierDomainTemp u + fourierDomainTemp v) =
      TauCeti.W1p.value (fourierDomainTemp u) + TauCeti.W1p.value (fourierDomainTemp v) := by
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  rw [value_fourierDomainTemp, hwa, value_fourierDomainTemp, value_fourierDomainTemp]
  rfl

private lemma fourierDomainTemp_smul {b : BaseThermalParams} (r : ℝ)
    (u : fourierDomainSubmodule b) :
    fourierDomainTemp (r • u) = r • fourierDomainTemp u := by
  apply H1On.ext_value
  have hws : TauCeti.W1p.value (r • fourierDomainTemp u) =
      r • TauCeti.W1p.value (fourierDomainTemp u) := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  rw [value_fourierDomainTemp, hws, value_fourierDomainTemp]
  rfl

private lemma fourierDomainFlux_add {b : BaseThermalParams} (u v : fourierDomainSubmodule b) :
    fourierDomainFlux (u + v) = fourierDomainFlux u + fourierDomainFlux v := by
  apply H10On.ext_value
  rw [valueL_fourierDomainFlux, map_add, valueL_fourierDomainFlux, valueL_fourierDomainFlux,
    fourierDomainTemp_add, TauCeti.W1p.gradient_add, smul_add]

private lemma fourierDomainFlux_smul {b : BaseThermalParams} (r : ℝ)
    (u : fourierDomainSubmodule b) :
    fourierDomainFlux (r • u) = r • fourierDomainFlux u := by
  apply H10On.ext_value
  have hgs : TauCeti.W1p.gradient (r • fourierDomainTemp u) =
      r • TauCeti.W1p.gradient (fourierDomainTemp u) := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  rw [valueL_fourierDomainFlux, map_smul, valueL_fourierDomainFlux, fourierDomainTemp_smul, hgs,
    smul_comm]

/-- The Fourier heat operator `𝒜₀ u = -(ρ c)⁻¹ q_x = (k / (ρ c)) u_{xx}` with homogeneous
Neumann boundary conditions `q = -k u_x ∈ H₀¹(0, l)` (Section 4 Remark, lines 474–483). -/
def fourierHeatOperator (b : BaseThermalParams) : L2On b.l →ₗ.[ℝ] L2On b.l where
  domain := fourierDomainSubmodule b
  toFun :=
    { toFun := fun u ↦ (-(b.ρ * b.c)⁻¹) • TauCeti.W1p0.gradientL (fourierDomainFlux u)
      map_add' := fun u v ↦ by
        rw [fourierDomainFlux_add, map_add, smul_add]
      map_smul' := fun r u ↦ by
        change (-(b.ρ * b.c)⁻¹) • TauCeti.W1p0.gradientL (fourierDomainFlux (r • u)) =
          r • (-(b.ρ * b.c)⁻¹) • TauCeti.W1p0.gradientL (fourierDomainFlux u)
        rw [fourierDomainFlux_smul, map_smul, smul_comm] }

@[simp]
theorem fourierHeatOperator_domain (b : BaseThermalParams) :
    (fourierHeatOperator b).domain = fourierDomainSubmodule b := rfl

@[simp]
theorem fourierHeatOperator_apply {b : BaseThermalParams} (u : (fourierHeatOperator b).domain) :
    fourierHeatOperator b u = (-(b.ρ * b.c)⁻¹) • TauCeti.W1p0.gradientL (fourierDomainFlux u) :=
  rfl

/-- Exact Dirichlet-form dissipativity identity for `𝒜₀`:
`⟪𝒜₀ u, u⟫ = -(k / (ρ c)) ‖u_x‖² ≤ 0`. -/
theorem inner_fourierHeatOperator_self {b : BaseThermalParams}
    (u : (fourierHeatOperator b).domain) :
    ⟪fourierHeatOperator b u, (u : L2On b.l)⟫_ℝ =
      -(b.k / (b.ρ * b.c)) * ‖TauCeti.W1p.gradient (fourierDomainTemp u)‖ ^ 2 := by
  let ud : fourierDomainSubmodule b := u
  have hibp := integral_gradient_mul_value_eq_neg b.l_pos (fourierDomainTemp ud)
    (fourierDomainFlux ud)
  rw [value_fourierDomainTemp ud, valueL_fourierDomainFlux ud] at hibp
  have hibp_scaled :
      -b.k * ⟪TauCeti.W1p.gradient (fourierDomainTemp ud),
          TauCeti.W1p.gradient (fourierDomainTemp ud)⟫_ℝ =
        -⟪(ud : L2On b.l), TauCeti.W1p0.gradientL (fourierDomainFlux ud)⟫_ℝ := by
    simpa only [inner_smul_right] using hibp
  rw [real_inner_self_eq_norm_sq, real_inner_comm] at hibp_scaled
  have hibp' : ⟪TauCeti.W1p0.gradientL (fourierDomainFlux ud), (ud : L2On b.l)⟫_ℝ =
      b.k * ‖TauCeti.W1p.gradient (fourierDomainTemp ud)‖ ^ 2 := by
    linarith
  rw [fourierHeatOperator_apply, inner_smul_left, RCLike.conj_to_real]
  change (-(b.ρ * b.c)⁻¹) *
      ⟪TauCeti.W1p0.gradientL (fourierDomainFlux ud), (ud : L2On b.l)⟫_ℝ = _
  rw [hibp']
  ring

theorem isDissipative_fourierHeatOperator (b : BaseThermalParams) :
    TauCeti.Semigroups.IsDissipative (fourierHeatOperator b) :=
  (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos (fourierHeatOperator b)).mpr fun u ↦ by
    rw [inner_fourierHeatOperator_self]
    have hnn : 0 ≤ (b.k / (b.ρ * b.c)) * ‖TauCeti.W1p.gradient (fourierDomainTemp u)‖ ^ 2 := by
      have : 0 ≤ b.k / (b.ρ * b.c) := div_nonneg b.k_pos.le (mul_pos b.rho_pos b.c_pos).le
      positivity
    linarith

/-- Density of `D(𝒜₀)` in `L²(0, l)`: every `φ ∈ C_c^∞(0, l)` lies in `D(𝒜₀)`. -/
theorem testFunctionLp_mem_fourierDomain (b : BaseThermalParams) (φ : 𝓓(gkInterval b.l, ℝ)) :
    TauCeti.testFunctionLp (mu := volume) (Omega := gkInterval b.l) 2 φ ∈
      fourierDomainSubmodule b := by
  let uH1 : H1On b.l := TauCeti.W1p.ofTestFunctionₗ volume (gkInterval b.l) 2 φ
  let dφ : 𝓓(gkInterval b.l, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
  let qH10 : H10On b.l :=
    (-b.k) • ⟨TauCeti.W1p.ofTestFunctionₗ volume (gkInterval b.l) 2 dφ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule dφ⟩
  refine ⟨uH1, qH10, TauCeti.W1p.value_ofTestFunctionₗ φ, ?_⟩
  rw [map_smul, TauCeti.W1p0.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ,
    TauCeti.W1p.gradient_ofTestFunctionₗ]
  congr 1
  apply Lp.ext
  filter_upwards [TauCeti.testFunctionLp_apply_ae 2 dφ,
    TauCeti.gradientTestFunctionLp_apply_ae 2 φ] with x hx1 hx2
  rw [hx1, hx2]
  have hld : (dφ : ℝ → ℝ) x = lineDeriv ℝ (φ : ℝ → ℝ) x 1 :=
    TestFunction.lineDerivCLM_apply_of_le le_top
  rw [hld, TauCeti.lineDeriv_one]
  have hgrad : _root_.gradient (φ : ℝ → ℝ) x = deriv (φ : ℝ → ℝ) x := by
    have hd := ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasDerivAt
    have hg := (hasGradientAt_iff_hasFDerivAt.mpr hd.hasFDerivAt).gradient
    simpa [InnerProductSpace.toDual_symm_apply] using hg
  exact hgrad.symm

theorem dense_fourierDomain (b : BaseThermalParams) :
    Dense ((fourierHeatOperator b).domain : Set (L2On b.l)) := by
  have hd : DenseRange (TauCeti.testFunctionLp (mu := volume) (Omega := gkInterval b.l) 2) := by
    have hbase := TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := gkInterval b.l)
    rw [DenseRange] at hbase ⊢
    rw [dense_iff_closure_eq] at hbase ⊢
    rw [← Set.univ_subset_iff, ← hbase]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨v, rfl⟩
    have hv_mem : (v : H1On b.l) ∈ closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume
        (gkInterval b.l) 2)) := by
      rw [← TauCeti.coe_w1p0Submodule]
      exact v.2
    have hmem : TauCeti.W1p.valueL (v : H1On b.l) ∈
        closure (TauCeti.W1p.valueL ''
          Set.range (TauCeti.W1p.ofTestFunctionₗ volume (gkInterval b.l) 2)) :=
      image_closure_subset_closure_image TauCeti.W1p.valueL.continuous
        ⟨(v : H1On b.l), hv_mem, rfl⟩
    rw [TauCeti.W1p0.valueL_apply, ← TauCeti.W1p.valueL_apply]
    refine closure_mono ?_ hmem
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact ⟨φ, by rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ]⟩
  exact hd.mono (by rintro _ ⟨φ, rfl⟩; exact testFunctionLp_mem_fourierDomain b φ)

/-- Lax–Milgram surjectivity of `λ I - 𝒜₀ : D(𝒜₀) → L²(0, l)` for every `λ > 0`. -/
theorem fourierHeatOperator_smul_sub_surjective (b : BaseThermalParams) {lam : ℝ}
    (hlam : 0 < lam) :
    Function.Surjective fun u : (fourierHeatOperator b).domain ↦
      lam • (u : L2On b.l) - fourierHeatOperator b u := by
  intro f
  let B : H1On b.l →L[ℝ] H1On b.l →L[ℝ] ℝ :=
    let pair (L₁ L₂ : H1On b.l →L[ℝ] L2On b.l) : H1On b.l →L[ℝ] H1On b.l →L[ℝ] ℝ :=
      (((innerSL ℝ (E := L2On b.l)).comp L₁).flip.comp L₂).flip
    (lam * b.ρ * b.c) • pair TauCeti.W1p.valueL TauCeti.W1p.valueL +
      b.k • pair TauCeti.W1p.gradientL TauCeti.W1p.gradientL
  have hB_apply : ∀ u v : H1On b.l,
      B u v = lam * b.ρ * b.c * ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ +
        b.k * ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ := fun u v ↦ by
    simp only [B, add_apply, smul_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.gradientL_apply, smul_eq_mul]
  let C : ℝ := min (lam * b.ρ * b.c) b.k
  have hC : 0 < C := lt_min (mul_pos (mul_pos hlam b.rho_pos) b.c_pos) b.k_pos
  have hcoerc : IsCoercive B := by
    refine ⟨C, hC, fun u ↦ ?_⟩
    rw [hB_apply, mul_assoc, ← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    nlinarith [min_le_left (lam * b.ρ * b.c) b.k, min_le_right (lam * b.ρ * b.c) b.k,
      sq_nonneg ‖TauCeti.W1p.value u‖, sq_nonneg ‖TauCeti.W1p.gradient u‖]
  let G : H1On b.l →L[ℝ] ℝ := (b.ρ * b.c) • ((innerSL ℝ f).comp TauCeti.W1p.valueL)
  obtain ⟨uH1, hvar⟩ : ∃ uH1 : H1On b.l, ∀ v : H1On b.l, B uH1 v = G v := by
    let gRiesz := (InnerProductSpace.toDual ℝ (H1On b.l)).symm G
    refine ⟨hcoerc.continuousLinearEquivOfBilin.symm gRiesz, fun v ↦ ?_⟩
    rw [← hcoerc.continuousLinearEquivOfBilin_apply]
    simp only [ContinuousLinearEquiv.apply_symm_apply, gRiesz, InnerProductSpace.toDual_symm_apply]
  let σ : L2On b.l := (-b.k) • TauCeti.W1p.gradient uH1
  let g : L2On b.l := (b.ρ * b.c) • f - (lam * b.ρ * b.c) • TauCeti.W1p.value uH1
  have hweak_all : ∀ v : H1On b.l,
      ⟪σ, TauCeti.W1p.gradient v⟫_ℝ = -⟪g, TauCeti.W1p.value v⟫_ℝ := by
    intro v
    have hv := hvar v
    rw [hB_apply] at hv
    have hG : G v = b.ρ * b.c * ⟪f, TauCeti.W1p.value v⟫_ℝ := by
      simp [G, smul_eq_mul]
    rw [hG] at hv
    dsimp only [σ, g]
    rw [inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real]
    linarith
  have hpair : ∀ φ : 𝓓(gkInterval b.l, ℝ),
      ∫ x in (gkInterval b.l : Set ℝ), deriv (φ : ℝ → ℝ) x * σ x =
        -∫ x in (gkInterval b.l : Set ℝ), (φ : ℝ → ℝ) x * g x := by
    intro φ
    let v : H1On b.l := TauCeti.W1p.ofTestFunctionₗ volume (gkInterval b.l) 2 φ
    have hL : ⟪σ, TauCeti.W1p.gradient v⟫_ℝ =
        ∫ x in (gkInterval b.l : Set ℝ), deriv (φ : ℝ → ℝ) x * σ x := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ, L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
          (Omega := gkInterval b.l) 2 φ] with x hx
      rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      have hgrad : _root_.gradient (φ : ℝ → ℝ) x = deriv (φ : ℝ → ℝ) x := by
        have hd := ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasDerivAt
        have hg := (hasGradientAt_iff_hasFDerivAt.mpr hd.hasFDerivAt).gradient
        simpa [InnerProductSpace.toDual_symm_apply] using hg
      rw [hgrad]
    have hR : ⟪g, TauCeti.W1p.value v⟫_ℝ =
        ∫ x in (gkInterval b.l : Set ℝ), (φ : ℝ → ℝ) x * g x := by
      rw [TauCeti.W1p.value_ofTestFunctionₗ, L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume)
          (Omega := gkInterval b.l) 2 φ] with x hx
      rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    exact hL.symm.trans ((hweak_all v).trans (congrArg Neg.neg hR))
  obtain ⟨qW1, hq_val, hq_grad⟩ := exists_h1On_of_testFunction σ g hpair
  have htrace0 : TauCeti.W1p.intervalTraceL b.l_pos qW1 = 0 := by
    have hconst_test := hweak_all (TauCeti.W1p.const (1 : ℝ))
    have hgrad_1 : TauCeti.W1p.gradient (TauCeti.W1p.const (1 : ℝ) : H1On b.l) = 0 :=
      TauCeti.W1p.gradient_const 1
    rw [hgrad_1, inner_zero_right, zero_eq_neg] at hconst_test
    have hibp_c := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub b.l_pos
      (TauCeti.W1p.const (1 : ℝ) : H1On b.l) qW1
    have hrep_1 : ∀ t : Icc 0 b.l,
        TauCeti.W1p.intervalRepresentativeL b.l_pos (TauCeti.W1p.const (1 : ℝ) : H1On b.l) t =
          1 := fun t ↦ by
      rw [TauCeti.W1p.intervalRepresentativeL_const, ContinuousMap.const_apply]
    rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply, hrep_1, hrep_1,
      hgrad_1] at hibp_c
    have htr_eq : TauCeti.W1p.intervalRepresentativeL b.l_pos qW1
          ⟨b.l, right_mem_Icc.mpr b.l_pos.le⟩ -
        TauCeti.W1p.intervalRepresentativeL b.l_pos qW1 ⟨0, left_mem_Icc.mpr b.l_pos.le⟩ = 0 := by
      have hg_int : ∫ x in (0 : ℝ)..b.l,
          TauCeti.W1p.intervalRepresentativeL b.l_pos (TauCeti.W1p.const (1 : ℝ) : H1On b.l)
            (projIcc 0 b.l b.l_pos.le x) * TauCeti.W1p.gradient qW1 x =
          ⟪TauCeti.W1p.gradient qW1, TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ))⟫_ℝ := by
        rw [L2.inner_def, intervalIntegral.integral_of_le b.l_pos.le, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        have hc := Lp.coeFn_const 2 (volume.restrict (gkInterval b.l : Set ℝ)) (1 : ℝ)
        rw [TauCeti.W1p.value_const]
        filter_upwards [hc] with x hx
        rw [hrep_1 (projIcc 0 b.l b.l_pos.le x), one_mul,
          RCLike.inner_apply, starRingEnd_apply, star_trivial, hx, Function.const_apply, one_mul]
      have h0_int : ∫ x in (0 : ℝ)..b.l,
          (0 : L2On b.l) x *
            TauCeti.W1p.intervalRepresentativeL b.l_pos qW1 (projIcc 0 b.l b.l_pos.le x) = 0 := by
        rw [intervalIntegral.integral_of_le b.l_pos.le, integral_Ioc_eq_integral_Ioo]
        have hzero := Lp.coeFn_zero ℝ 2 (volume.restrict (gkInterval b.l : Set ℝ))
        have hae : (fun x ↦ (0 : L2On b.l) x *
            TauCeti.W1p.intervalRepresentativeL b.l_pos qW1 (projIcc 0 b.l b.l_pos.le x)) =ᵐ[
            volume.restrict (Ioo 0 b.l)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hzero] with x hx
          change (0 : L2On b.l) x = 0 at hx
          rw [hx, zero_mul]
        rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero]
      rw [hg_int, h0_int, hq_grad, hconst_test, one_mul, one_mul, sub_zero] at hibp_c
      exact hibp_c.symm
    have hlin_test := hweak_all (TauCeti.W1p.intervalCoord : H1On b.l)
    have hibp_x := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub b.l_pos
      (TauCeti.W1p.intervalCoord : H1On b.l) qW1
    rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply,
      TauCeti.W1p.intervalRepresentativeL_intervalCoord,
      TauCeti.W1p.intervalRepresentativeL_intervalCoord] at hibp_x
    have hLHS_x : ∫ x in (0 : ℝ)..b.l,
        TauCeti.W1p.gradient (TauCeti.W1p.intervalCoord : H1On b.l) x *
          TauCeti.W1p.intervalRepresentativeL b.l_pos qW1 (projIcc 0 b.l b.l_pos.le x) =
        ⟪σ, TauCeti.W1p.gradient (TauCeti.W1p.intervalCoord : H1On b.l)⟫_ℝ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le b.l_pos.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      have hq_ae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL b.l_pos qW1
      filter_upwards [hq_ae] with x hx
      rw [hq_val] at hx
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hx]
    have hRHS_x : ∫ x in (0 : ℝ)..b.l, TauCeti.W1p.intervalRepresentativeL b.l_pos
        (TauCeti.W1p.intervalCoord : H1On b.l) (projIcc 0 b.l b.l_pos.le x) *
          TauCeti.W1p.gradient qW1 x =
        ⟪g, TauCeti.W1p.value (TauCeti.W1p.intervalCoord : H1On b.l)⟫_ℝ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le b.l_pos.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL b.l_pos
        (TauCeti.W1p.intervalCoord : H1On b.l)] with x hx
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hx, hq_grad, mul_comm]
    rw [hLHS_x, hRHS_x, hlin_test] at hibp_x
    have hqb : TauCeti.W1p.intervalRepresentativeL b.l_pos qW1
        ⟨b.l, right_mem_Icc.mpr b.l_pos.le⟩ = 0 := by
      have hb : b.l * TauCeti.W1p.intervalRepresentativeL b.l_pos qW1
          ⟨b.l, right_mem_Icc.mpr b.l_pos.le⟩ = 0 := by linarith
      exact (mul_eq_zero.mp hb).resolve_left b.l_pos.ne'
    have hqa : TauCeti.W1p.intervalRepresentativeL b.l_pos qW1
        ⟨0, left_mem_Icc.mpr b.l_pos.le⟩ = 0 := by linarith
    rw [TauCeti.W1p.intervalTraceL_apply, hqa, hqb]
    rfl
  have hq_mem : qW1 ∈ TauCeti.w1p0Submodule volume (gkInterval b.l) 2 :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) b.l_pos qW1).mpr htrace0
  let qH10 : H10On b.l := ⟨qW1, hq_mem⟩
  have hqH10_val : TauCeti.W1p0.valueL qH10 = (-b.k) • TauCeti.W1p.gradient uH1 := by
    rw [TauCeti.W1p0.valueL_apply]
    exact hq_val
  let u : L2On b.l := TauCeti.W1p.value uH1
  have hudom : u ∈ (fourierHeatOperator b).domain := ⟨uH1, qH10, rfl, hqH10_val⟩
  refine ⟨⟨u, hudom⟩, ?_⟩
  have hu_eq : fourierDomainTemp ⟨u, hudom⟩ = uH1 := fourierDomainTemp_eq_of_value ⟨u, hudom⟩ rfl
  have hq_eq : fourierDomainFlux ⟨u, hudom⟩ = qH10 :=
    fourierDomainFlux_eq_of_valueL ⟨u, hudom⟩ (by rw [hu_eq]; exact hqH10_val)
  change lam • u - (-(b.ρ * b.c)⁻¹) • TauCeti.W1p0.gradientL (fourierDomainFlux ⟨u, hudom⟩) = f
  rw [hq_eq, TauCeti.W1p0.gradientL_apply]
  change lam • u - (-(b.ρ * b.c)⁻¹) • TauCeti.W1p.gradient qW1 = f
  rw [hq_grad, neg_smul, sub_neg_eq_add]
  have hp : b.ρ ≠ 0 := b.rho_pos.ne'
  have hc : b.c ≠ 0 := b.c_pos.ne'
  have hrc : b.ρ * b.c ≠ 0 := b.rho_mul_c_pos.ne'
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hrc, one_smul]
  have hcoef : (b.ρ * b.c)⁻¹ * (lam * b.ρ * b.c) = lam := by field_simp [hp, hc]
  rw [hcoef]
  abel

theorem isMDissipative_fourierHeatOperator (b : BaseThermalParams) :
    TauCeti.Semigroups.IsMDissipative (fourierHeatOperator b) :=
  (isDissipative_fourierHeatOperator b).isMDissipative one_pos
    (fourierHeatOperator_smul_sub_surjective b one_pos)

/-- The Fourier contraction semigroup `e^{t 𝒜₀}` on `L²(0, l)` (Section 4 Remark). -/
def fourierHeatSemigroup (b : BaseThermalParams) :
    TauCeti.Semigroups.ContractionSemigroup (L2On b.l) :=
  (isMDissipative_fourierHeatOperator b).yosidaLimitSemigroup (dense_fourierDomain b)

@[simp]
theorem fourierHeatSemigroup_generator (b : BaseThermalParams) :
    (fourierHeatSemigroup b).toStronglyContinuousSemigroup.generator = fourierHeatOperator b :=
  (isMDissipative_fourierHeatOperator b).yosidaLimitSemigroup_generator (dense_fourierDomain b)

/-- Time-evolution orbit `t ↦ e^{t 𝒜₀} T₀` of the Fourier heat equation limit. -/
def fourierOrbit (b : BaseThermalParams) (T₀ : L2On b.l) (t : ℝ) : L2On b.l :=
  (fourierHeatSemigroup b).toStronglyContinuousSemigroup.realOperator t T₀

theorem fourierOrbit_def (b : BaseThermalParams) (T₀ : L2On b.l) (t : ℝ) :
    fourierOrbit b T₀ t =
      (fourierHeatSemigroup b).toStronglyContinuousSemigroup.realOperator t T₀ := rfl

@[simp]
theorem fourierOrbit_zero (b : BaseThermalParams) (T₀ : L2On b.l) :
    fourierOrbit b T₀ 0 = T₀ :=
  (fourierHeatSemigroup b).toStronglyContinuousSemigroup.realOperator_zero_apply T₀

theorem fourierOrbit_mem_domain {b : BaseThermalParams} {T₀ : L2On b.l}
    (hT₀ : T₀ ∈ (fourierHeatOperator b).domain) (t : ℝ) :
    fourierOrbit b T₀ t ∈ (fourierHeatOperator b).domain := by
  have hgen := fourierHeatSemigroup_generator b
  have hdom : T₀ ∈ (fourierHeatSemigroup b).toStronglyContinuousSemigroup.domain := by
    rw [← (fourierHeatSemigroup b).toStronglyContinuousSemigroup.generator_domain, hgen]
    exact hT₀
  rw [fourierOrbit_def, ← hgen,
    (fourierHeatSemigroup b).toStronglyContinuousSemigroup.generator_domain]
  exact (fourierHeatSemigroup b).toStronglyContinuousSemigroup.realOperator_mem_domain hdom

/-- Mild well-posedness of the Fourier limit Cauchy problem (Remark, lines 474–483). -/
theorem fourier_wellPosed_mild (b : BaseThermalParams) (T₀ : L2On b.l) :
    TauCeti.Semigroups.IsMildSolution (fourierHeatOperator b) T₀ (fourierOrbit b T₀) ∧
      ∀ V : ℝ → L2On b.l,
        TauCeti.Semigroups.IsMildSolution (fourierHeatOperator b) T₀ V →
          EqOn V (fourierOrbit b T₀) (Ici 0) := by
  have hgen := fourierHeatSemigroup_generator b
  have hmild : TauCeti.Semigroups.IsMildSolution (fourierHeatOperator b) T₀
      (fourierOrbit b T₀) := by
    rw [← hgen]
    exact (fourierHeatSemigroup b).toStronglyContinuousSemigroup.isMildSolution_realOperator T₀
  refine ⟨hmild, fun V hV ↦ ?_⟩
  rw [← hgen] at hV hmild
  exact hV.unique hmild

/-- Classical well-posedness of the Fourier limit Cauchy problem (Remark, lines 474–483). -/
theorem fourier_wellPosed_classical (b : BaseThermalParams)
    (T₀ : (fourierHeatOperator b).domain) :
    TauCeti.Semigroups.IsClassicalSolution (fourierHeatOperator b) (T₀ : L2On b.l)
        (fourierOrbit b (T₀ : L2On b.l)) ∧
      ∀ V : ℝ → L2On b.l,
        TauCeti.Semigroups.IsClassicalSolution (fourierHeatOperator b) (T₀ : L2On b.l) V →
          EqOn V (fourierOrbit b (T₀ : L2On b.l)) (Ici 0) := by
  let x : L2On b.l := T₀
  have hgen := fourierHeatSemigroup_generator b
  have hdom : x ∈ (fourierHeatSemigroup b).toStronglyContinuousSemigroup.domain := by
    rw [← (fourierHeatSemigroup b).toStronglyContinuousSemigroup.generator_domain, hgen]
    exact T₀.2
  have hclass : TauCeti.Semigroups.IsClassicalSolution (fourierHeatOperator b) x
      (fourierOrbit b x) := by
    rw [← hgen]
    exact (fourierHeatSemigroup b).toStronglyContinuousSemigroup.isClassicalSolution_realOperator
      ⟨x, hdom⟩
  refine ⟨hclass, fun V hV ↦ ?_⟩
  change TauCeti.Semigroups.IsClassicalSolution (fourierHeatOperator b) x V at hV
  rw [← hgen] at hV hclass
  exact hV.unique hclass

/-- Conservation of the spatial mean `∫_0^l T(x, t) dx = ∫_0^l T₀(x) dx` under Fourier heat
evolution. -/
theorem meanIntegral_fourierOrbit_eq (b : BaseThermalParams) (T₀ : L2On b.l) (t : ℝ) :
    meanIntegralCLM b.l (fourierOrbit b T₀ t) = meanIntegralCLM b.l T₀ := by
  let F := meanIntegralCLM b.l
  have hdom : ∀ u : (fourierHeatOperator b).domain, F (fourierHeatOperator b u) = 0 := fun u ↦ by
    change meanIntegralCLM b.l (fourierHeatOperator b u) = 0
    rw [fourierHeatOperator_apply, map_smul, meanIntegralCLM_apply]
    have h0 : ∫ x in (0 : ℝ)..b.l, TauCeti.W1p0.gradientL (fourierDomainFlux u) x = 0 := by
      rw [TauCeti.W1p0.gradientL_apply]
      exact TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule b.l_pos.le
        (fourierDomainFlux u).2
    rw [intervalIntegral.integral_of_le b.l_pos.le, integral_Ioc_eq_integral_Ioo] at h0
    rw [h0, smul_zero]
  have hclassical : ∀ W₀ : (fourierHeatOperator b).domain, ∀ s : ℝ, 0 ≤ s →
      F (fourierOrbit b (W₀ : L2On b.l) s) = F (W₀ : L2On b.l) := by
    intro W₀ s hs
    have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt
        (fun τ ↦ F (fourierOrbit b (W₀ : L2On b.l) τ)) 0 (Ici 0) r := fun r hr ↦ by
      have horb := (fourier_wellPosed_classical b W₀).1.hasDerivWithinAt hr
      have hrw := F.hasFDerivAt.comp_hasDerivWithinAt r horb
      refine hrw.congr_deriv ?_
      change F (fourierHeatOperator b ⟨fourierOrbit b (W₀ : L2On b.l) r,
        fourierOrbit_mem_domain W₀.2 r⟩) = 0
      exact hdom _
    have hcont : ContinuousOn (fun τ ↦ F (fourierOrbit b (W₀ : L2On b.l) τ)) (Ici 0) :=
      F.continuous.comp_continuousOn (fourier_wellPosed_classical b W₀).1.continuousOn
    have hmono : MonotoneOn (fun τ ↦ F (fourierOrbit b (W₀ : L2On b.l) τ)) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
        (fun r hr ↦ (hd r (interior_subset hr)).mono interior_subset)
        (fun _ _ ↦ le_rfl)
    have hanti : AntitoneOn (fun τ ↦ F (fourierOrbit b (W₀ : L2On b.l) τ)) (Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
        (fun r hr ↦ (hd r (interior_subset hr)).mono interior_subset)
        (fun _ _ ↦ le_rfl)
    have h1 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
    have h2 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
    simpa [fourierOrbit_zero] using le_antisymm h2 h1
  rcases le_or_gt 0 t with ht | ht
  · let G : L2On b.l → ℝ := fun W ↦ F (fourierOrbit b W t) - F W
    have hG_cont : Continuous G :=
      (F.continuous.comp ((fourierHeatSemigroup b).toStronglyContinuousSemigroup.realOperator
        t).continuous).sub F.continuous
    have hG_zero : ∀ W ∈ ((fourierHeatOperator b).domain : Set (L2On b.l)), G W = 0 :=
      fun W hW ↦ sub_eq_zero.mpr (hclassical ⟨W, hW⟩ t ht)
    have hG_all : G T₀ = 0 :=
      (dense_fourierDomain b).closure_eq ▸
        IsClosed.closure_subset_iff (isClosed_eq hG_cont continuous_const) |>.mpr hG_zero
          (Set.mem_univ T₀)
    exact sub_eq_zero.mp hG_all
  · have ht0 : fourierOrbit b T₀ t = T₀ := by
      rw [fourierOrbit_def]
      exact congrArg (· T₀)
        ((fourierHeatSemigroup b).toStronglyContinuousSemigroup.realOperator_of_nonpos ht.le)
    rw [ht0]

/-- Exponential energy decay to the conserved spatial equilibrium `T̄ = (1 / l) ∫_0^l T₀ dx` for
the Fourier limit (`(τ_q, μ²) = (0, 0)`, Remark lines 474–483), proved via the sharp Neumann
Wirtinger inequality on `(0, l)`:
`E₀(T(t) - T̄) ≤ E₀(T₀ - T̄) e^{-2 (k / (ρ c)) (π / l)² t}` for all `T₀ ∈ D(𝒜₀)` and `t ≥ 0`. -/
theorem fourier_energy_decay (b : BaseThermalParams) (T₀ : (fourierHeatOperator b).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    let m : ℝ := (meanIntegralCLM b.l (T₀ : L2On b.l)) / b.l
    let eqState : L2On b.l := Lp.const 2 (volume.restrict (gkInterval b.l : Set ℝ)) m
    let omega0 : ℝ := 2 * (b.k / (b.ρ * b.c)) * (Real.pi / b.l) ^ 2
    (b.ρ * b.c / 2) * ‖fourierOrbit b (T₀ : L2On b.l) t - eqState‖ ^ 2 ≤
      (b.ρ * b.c / 2) * ‖(T₀ : L2On b.l) - eqState‖ ^ 2 * Real.exp (-omega0 * t) := by
  intro m eqState omega0
  let E₀ : ℝ → ℝ := fun s ↦ ‖fourierOrbit b (T₀ : L2On b.l) s - eqState‖ ^ 2
  have hE₀_cont : ContinuousOn E₀ (Ici 0) :=
    ((fourier_wellPosed_classical b T₀).1.continuousOn.sub continuousOn_const).norm.pow 2
  have hE₀_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt E₀
      (-(2 * (b.k / (b.ρ * b.c))) *
        ‖TauCeti.W1p.gradient (fourierDomainTemp
          ⟨fourierOrbit b (T₀ : L2On b.l) s, fourierOrbit_mem_domain T₀.2 s⟩)‖ ^ 2)
      (Ici 0) s := by
    intro s hs
    have hd_orb := (fourier_wellPosed_classical b T₀).1.hasDerivWithinAt hs
    have hd_sub : HasDerivWithinAt (fun τ ↦ fourierOrbit b (T₀ : L2On b.l) τ - eqState)
        (fourierHeatOperator b ⟨fourierOrbit b (T₀ : L2On b.l) s,
          fourierOrbit_mem_domain T₀.2 s⟩) (Ici 0) s :=
      hd_orb.sub_const eqState
    have hd_inn := hd_sub.inner ℝ hd_sub
    have hfun : E₀ = fun τ ↦ ⟪fourierOrbit b (T₀ : L2On b.l) τ - eqState,
        fourierOrbit b (T₀ : L2On b.l) τ - eqState⟫_ℝ := by
      ext τ
      rw [real_inner_self_eq_norm_sq]
    rw [hfun]
    refine hd_inn.congr_deriv ?_
    let us : (fourierHeatOperator b).domain :=
      ⟨fourierOrbit b (T₀ : L2On b.l) s, fourierOrbit_mem_domain T₀.2 s⟩
    let usd : fourierDomainSubmodule b := us
    have hcomm : ⟪(us : L2On b.l) - eqState, fourierHeatOperator b us⟫_ℝ +
        ⟪fourierHeatOperator b us, (us : L2On b.l) - eqState⟫_ℝ =
        2 * ⟪fourierHeatOperator b us, (us : L2On b.l) - eqState⟫_ℝ := by
      rw [real_inner_comm ((us : L2On b.l) - eqState)]
      ring
    have heq_orth : ⟪fourierHeatOperator b us, eqState⟫_ℝ = 0 := by
      rw [fourierHeatOperator_apply, inner_smul_left, RCLike.conj_to_real, L2.inner_def]
      have h0 : ∫ x in (gkInterval b.l : Set ℝ),
          ⟪TauCeti.W1p0.gradientL (fourierDomainFlux usd) x, eqState x⟫_ℝ = 0 := by
        have hc := Lp.coeFn_const 2 (volume.restrict (gkInterval b.l : Set ℝ)) m
        have hcongr : ∫ x in (gkInterval b.l : Set ℝ),
            ⟪TauCeti.W1p0.gradientL (fourierDomainFlux usd) x, eqState x⟫_ℝ =
            m * ∫ x in (0 : ℝ)..b.l, TauCeti.W1p0.gradientL (fourierDomainFlux usd) x := by
          have hs_eq : (gkInterval b.l : Set ℝ) = Ioo 0 b.l := coe_gkInterval b.l
          rw [intervalIntegral.integral_of_le b.l_pos.le, integral_Ioc_eq_integral_Ioo,
            ← hs_eq, ← MeasureTheory.integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hc] with x hx
          rw [hx, Function.const_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
            mul_comm]
        have hgi : ∫ x in (0 : ℝ)..b.l, TauCeti.W1p0.gradientL (fourierDomainFlux usd) x = 0 := by
          rw [TauCeti.W1p0.gradientL_apply]
          exact TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule b.l_pos.le
            (fourierDomainFlux usd).2
        rw [hcongr, hgi, mul_zero]
      change -(b.ρ * b.c)⁻¹ * ∫ x in (gkInterval b.l : Set ℝ),
        ⟪TauCeti.W1p0.gradientL (fourierDomainFlux usd) x, eqState x⟫_ℝ = 0
      rw [h0, mul_zero]
    rw [hcomm, inner_sub_right, heq_orth, sub_zero, inner_fourierHeatOperator_self us]
    change 2 * (-(b.k / (b.ρ * b.c)) *
        ‖TauCeti.W1p.gradient (fourierDomainTemp us)‖ ^ 2) =
      -(2 * (b.k / (b.ρ * b.c))) * ‖TauCeti.W1p.gradient (fourierDomainTemp us)‖ ^ 2
    ring
  have hE₀_nonpos : ∀ s ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt (fun τ ↦ E₀ τ * Real.exp (omega0 * τ))
        ((-(2 * (b.k / (b.ρ * b.c))) *
          ‖TauCeti.W1p.gradient (fourierDomainTemp
            ⟨fourierOrbit b (T₀ : L2On b.l) s, fourierOrbit_mem_domain T₀.2 s⟩)‖ ^ 2 +
          omega0 * E₀ s) * Real.exp (omega0 * s)) (interior (Ici (0 : ℝ))) s ∧
      (-(2 * (b.k / (b.ρ * b.c))) *
        ‖TauCeti.W1p.gradient (fourierDomainTemp
          ⟨fourierOrbit b (T₀ : L2On b.l) s, fourierOrbit_mem_domain T₀.2 s⟩)‖ ^ 2 +
        omega0 * E₀ s) * Real.exp (omega0 * s) ≤ 0 := by
    intro s hs
    have hs0 : 0 ≤ s := (interior_subset hs : 0 ≤ s)
    let us : fourierDomainSubmodule b :=
      ⟨fourierOrbit b (T₀ : L2On b.l) s, fourierOrbit_mem_domain T₀.2 s⟩
    have hd1 := (hE₀_deriv s hs0).mono interior_subset
    have hd2 : HasDerivWithinAt (fun τ ↦ Real.exp (omega0 * τ)) (omega0 * Real.exp (omega0 * s))
        (interior (Ici (0 : ℝ))) s := by
      simpa [mul_comm (Real.exp (omega0 * s)) omega0] using
        (((hasDerivAt_id s).const_mul omega0).exp).hasDerivWithinAt
    refine ⟨(hd1.mul hd2).congr_deriv (by ring), ?_⟩
    have hint_eq :
        ∫ y in (0 : ℝ)..b.l, (TauCeti.W1p.value (fourierDomainTemp us) : ℝ → ℝ) y =
          (b.l - 0) * m := by
      rw [value_fourierDomainTemp us, intervalIntegral.integral_of_le b.l_pos.le,
        integral_Ioc_eq_integral_Ioo, ← meanIntegralCLM_apply, meanIntegral_fourierOrbit_eq,
        sub_zero]
      dsimp only [m]
      exact (mul_div_cancel₀ _ b.l_pos.ne').symm
    have hwirt := TauCeti.W1p.integral_sub_const_sq_le_wirtinger_of_integral_eq b.l_pos
      (fourierDomainTemp us) hint_eq
    have hE₀_eq : E₀ s =
        ∫ x in (0 : ℝ)..b.l, (TauCeti.W1p.value (fourierDomainTemp us) x - m) ^ 2 := by
      dsimp only [E₀]
      rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le b.l_pos.le,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      have hc := Lp.coeFn_const 2 (volume.restrict (gkInterval b.l : Set ℝ)) m
      have hsub := Lp.coeFn_sub (fourierOrbit b (T₀ : L2On b.l) s) eqState
      filter_upwards [hc, hsub] with x hx1 hx2
      rw [hx2, Pi.sub_apply, hx1, Function.const_apply, value_fourierDomainTemp us,
        Real.norm_eq_abs, sq_abs]
    have hG_eq : ‖TauCeti.W1p.gradient (fourierDomainTemp us)‖ ^ 2 =
        ∫ x in (0 : ℝ)..b.l, TauCeti.W1p.gradient (fourierDomainTemp us) x ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le b.l_pos.le,
        integral_Ioc_eq_integral_Ioo]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← hE₀_eq, ← hG_eq, sub_zero] at hwirt
    have hpi : (b.l / Real.pi) ^ 2 * (Real.pi / b.l) ^ 2 = 1 := by
      have hl : b.l ≠ 0 := b.l_pos.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hl, hpi_ne]
    have hω_nn : 0 ≤ omega0 :=
      mul_nonneg (mul_nonneg (by norm_num) (div_nonneg b.k_pos.le (mul_pos b.rho_pos b.c_pos).le))
        (sq_nonneg _)
    have hω_le : omega0 * E₀ s ≤ 2 * (b.k / (b.ρ * b.c)) *
        ‖TauCeti.W1p.gradient (fourierDomainTemp us)‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hwirt hω_nn
      have h2 : omega0 * ((b.l / Real.pi) ^ 2 * ‖TauCeti.W1p.gradient (fourierDomainTemp us)‖ ^ 2) =
          2 * (b.k / (b.ρ * b.c)) * ‖TauCeti.W1p.gradient (fourierDomainTemp us)‖ ^ 2 := by
        dsimp only [omega0]
        calc 2 * (b.k / (b.ρ * b.c)) * (Real.pi / b.l) ^ 2 *
              ((b.l / Real.pi) ^ 2 * ‖TauCeti.W1p.gradient (fourierDomainTemp us)‖ ^ 2)
            = 2 * (b.k / (b.ρ * b.c)) *
                ((b.l / Real.pi) ^ 2 * (Real.pi / b.l) ^ 2) *
                ‖TauCeti.W1p.gradient (fourierDomainTemp us)‖ ^ 2 := by ring
          _ = _ := by rw [hpi, mul_one]
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hanti : AntitoneOn (fun τ ↦ E₀ τ * Real.exp (omega0 * τ)) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (hE₀_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun s hs ↦ (hE₀_nonpos s hs).1) (fun s hs ↦ (hE₀_nonpos s hs).2)
  have hle := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  simp only [mul_zero, Real.exp_zero, mul_one] at hle
  have hEt : E₀ t ≤ E₀ 0 * Real.exp (-omega0 * t) := by
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-omega0 * t)).le
    have hcancel : Real.exp (omega0 * t) * Real.exp (-omega0 * t) = 1 := by
      rw [← Real.exp_add, show omega0 * t + -omega0 * t = 0 by ring, Real.exp_zero]
    rw [mul_assoc, hcancel, mul_one] at hmul
    exact hmul
  have hE₀_0 : E₀ 0 = ‖(T₀ : L2On b.l) - eqState‖ ^ 2 := by simp [E₀]
  rw [hE₀_0] at hEt
  have hrc_nn : 0 ≤ b.ρ * b.c / 2 := div_nonneg (mul_pos b.rho_pos b.c_pos).le (by norm_num)
  calc (b.ρ * b.c / 2) * ‖fourierOrbit b (T₀ : L2On b.l) t - eqState‖ ^ 2
      = (b.ρ * b.c / 2) * E₀ t := rfl
    _ ≤ (b.ρ * b.c / 2) * (‖(T₀ : L2On b.l) - eqState‖ ^ 2 * Real.exp (-omega0 * t)) :=
        mul_le_mul_of_nonneg_left hEt hrc_nn
    _ = (b.ρ * b.c / 2) * ‖(T₀ : L2On b.l) - eqState‖ ^ 2 * Real.exp (-omega0 * t) := by ring

/-- Contraction bound `‖e^{t 𝒜₀} T₀‖ ≤ ‖T₀‖` for the Fourier heat semigroup. -/
theorem norm_fourierOrbit_le (b : BaseThermalParams) (T₀ : L2On b.l) (t : ℝ) :
    ‖fourierOrbit b T₀ t‖ ≤ ‖T₀‖ := by
  rw [fourierOrbit_def]
  calc ‖(fourierHeatSemigroup b).toStronglyContinuousSemigroup.realOperator t T₀‖
      ≤ ‖(fourierHeatSemigroup b).toStronglyContinuousSemigroup.realOperator t‖ * ‖T₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖T₀‖ :=
        mul_le_mul_of_nonneg_right ((fourierHeatSemigroup b).contracting_real t) (norm_nonneg T₀)
    _ = ‖T₀‖ := one_mul _

/-- Continuous dependence on initial data `‖e^{t 𝒜₀} T₀ - e^{t 𝒜₀} S₀‖ ≤ ‖T₀ - S₀‖`
in the Fourier heat equation limit. -/
theorem norm_fourierOrbit_sub_le (b : BaseThermalParams) (T₀ S₀ : L2On b.l) (t : ℝ) :
    ‖fourierOrbit b T₀ t - fourierOrbit b S₀ t‖ ≤ ‖T₀ - S₀‖ := by
  have hsub : fourierOrbit b T₀ t - fourierOrbit b S₀ t = fourierOrbit b (T₀ - S₀) t := by
    rw [fourierOrbit_def, fourierOrbit_def, fourierOrbit_def, map_sub]
  rw [hsub]
  exact norm_fourierOrbit_le b (T₀ - S₀) t

/-- Exponential energy decay directly to zero for zero-mean initial temperatures
`T₀ ∈ D(𝒜₀) ∩ L_*²(0, l)` in the Fourier heat equation limit. -/
theorem fourier_energy_decay_zeroMean (b : BaseThermalParams) (T₀ : (fourierHeatOperator b).domain)
    (hmean : (T₀ : L2On b.l) ∈ zeroMeanL2Submodule b.l) {t : ℝ} (ht : 0 ≤ t) :
    let omega0 : ℝ := 2 * (b.k / (b.ρ * b.c)) * (Real.pi / b.l) ^ 2
    (b.ρ * b.c / 2) * ‖fourierOrbit b (T₀ : L2On b.l) t‖ ^ 2 ≤
      (b.ρ * b.c / 2) * ‖(T₀ : L2On b.l)‖ ^ 2 * Real.exp (-omega0 * t) := by
  have hm0 : meanIntegralCLM b.l (T₀ : L2On b.l) = 0 := by
    rw [meanIntegralCLM_apply]
    exact (mem_zeroMeanL2Submodule_iff (T₀ : L2On b.l)).mp hmean
  have heq0 : Lp.const 2 (volume.restrict (gkInterval b.l : Set ℝ)) (0 : ℝ) = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (gkInterval b.l : Set ℝ)) (0 : ℝ),
      Lp.coeFn_zero ℝ 2 (volume.restrict (gkInterval b.l : Set ℝ))] with x hx1 hx2
    rw [hx1, hx2, Function.const_apply, Pi.zero_apply]
  simpa only [hm0, zero_div, heq0, sub_zero] using fourier_energy_decay b T₀ ht

/-- Unconditional non-degenerate intended-domain witnesses for the Fourier heat operator
`𝒜₀` on `BaseThermalParams.section6`:
* `T₁(x) = 15 + 15 cos(π x / l) ∈ D(𝒜₀) \ L_*²(0, l)` (the continuous counterpart of the
  Section 6 Case I initial profile ), satisfying
  `fourier_wellPosed_classical` and `fourier_energy_decay`;
* `T₂(x) = cos(π x / l) ∈ D(𝒜₀) ∩ L_*²(0, l)` (`T₂ ≠ 0`), satisfying
  `fourier_wellPosed_classical`, `fourier_energy_decay`, and `fourier_energy_decay_zeroMean`. -/
theorem exists_nondegenerate_fourier_witnesses :
    let b := BaseThermalParams.section6
    (∃ T₁ : (fourierHeatOperator b).domain,
      (T₁ : L2On b.l) ≠ 0 ∧
      (T₁ : L2On b.l) ∉ zeroMeanL2Submodule b.l ∧
      0 < (b.ρ * b.c / 2) * ‖(T₁ : L2On b.l)‖ ^ 2 ∧
      (TauCeti.Semigroups.IsClassicalSolution (fourierHeatOperator b) (T₁ : L2On b.l)
        (fourierOrbit b (T₁ : L2On b.l)) ∧
      ∀ t ≥ 0,
        let m : ℝ := (meanIntegralCLM b.l (T₁ : L2On b.l)) / b.l
        let eqState : L2On b.l := Lp.const 2 (volume.restrict (gkInterval b.l : Set ℝ)) m
        let omega0 : ℝ := 2 * (b.k / (b.ρ * b.c)) * (Real.pi / b.l) ^ 2
        (b.ρ * b.c / 2) * ‖fourierOrbit b (T₁ : L2On b.l) t - eqState‖ ^ 2 ≤
          (b.ρ * b.c / 2) * ‖(T₁ : L2On b.l) - eqState‖ ^ 2 * Real.exp (-omega0 * t))) ∧
    (∃ T₂ : (fourierHeatOperator b).domain,
      (T₂ : L2On b.l) ≠ 0 ∧
      (T₂ : L2On b.l) ∈ zeroMeanL2Submodule b.l ∧
      0 < (b.ρ * b.c / 2) * ‖(T₂ : L2On b.l)‖ ^ 2 ∧
      (TauCeti.Semigroups.IsClassicalSolution (fourierHeatOperator b) (T₂ : L2On b.l)
        (fourierOrbit b (T₂ : L2On b.l)) ∧
      ∀ t ≥ 0,
        let omega0 : ℝ := 2 * (b.k / (b.ρ * b.c)) * (Real.pi / b.l) ^ 2
        (b.ρ * b.c / 2) * ‖fourierOrbit b (T₂ : L2On b.l) t‖ ^ 2 ≤
          (b.ρ * b.c / 2) * ‖(T₂ : L2On b.l)‖ ^ 2 * Real.exp (-omega0 * t))) := by
  intro b
  let f₂ : ℝ → ℝ := fun x ↦ Real.cos (Real.pi * x / b.l)
  have hf₂_cd : ContDiff ℝ 1 f₂ := by
    have hlin : ContDiff ℝ 1 (fun x : ℝ ↦ Real.pi * x / b.l) :=
      (contDiff_const.mul contDiff_id).div_const b.l
    exact hlin.cos
  obtain ⟨u₂, hu₂_val, hu₂_grad⟩ := TauCeti.W1p.exists_of_contDiffOn_Icc b.l_pos hf₂_cd.contDiffOn
  let g₂ : ℝ → ℝ := fun x ↦ b.k * (Real.pi / b.l) * Real.sin (Real.pi * x / b.l)
  have hg₂_cd : ContDiff ℝ 1 g₂ := by
    have hlin : ContDiff ℝ 1 (fun x : ℝ ↦ Real.pi * x / b.l) :=
      (contDiff_const.mul contDiff_id).div_const b.l
    exact contDiff_const.mul hlin.sin
  obtain ⟨q₂H1, hq₂_val, _⟩ := TauCeti.W1p.exists_of_contDiffOn_Icc b.l_pos hg₂_cd.contDiffOn
  have htrace₂ : TauCeti.W1p.intervalTraceL b.l_pos q₂H1 = 0 := by
    rw [TauCeti.W1p.intervalTraceL_apply]
    have h0 := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn b.l_pos q₂H1
      hg₂_cd.continuous.continuousOn hq₂_val (left_mem_Icc.mpr b.l_pos.le)
    have hl := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn b.l_pos q₂H1
      hg₂_cd.continuous.continuousOn hq₂_val (right_mem_Icc.mpr b.l_pos.le)
    have hg0 : g₂ 0 = 0 := by simp [g₂]
    have hgl : g₂ b.l = 0 := by
      dsimp only [g₂]
      rw [mul_div_cancel_right₀ Real.pi b.l_pos.ne', Real.sin_pi, mul_zero]
    rw [h0, hl, hg0, hgl]
    rfl
  let q₂ : H10On b.l := ⟨q₂H1, (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero
    (by norm_num) b.l_pos q₂H1).mpr htrace₂⟩
  have hderiv_f₂ : ∀ x : ℝ, deriv f₂ x = -(Real.pi / b.l) * Real.sin (Real.pi * x / b.l) := by
    intro x
    have hd : HasDerivAt f₂ (-(Real.pi / b.l) * Real.sin (Real.pi * x / b.l)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y / b.l) (Real.pi / b.l) x := by
        simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const b.l
      simpa [f₂, mul_comm, neg_mul] using hlin.cos
    exact hd.deriv
  have hflux₂ : TauCeti.W1p0.valueL q₂ = (-b.k) • TauCeti.W1p.gradient u₂ := by
    apply Lp.ext
    have hsm : ((-b.k • TauCeti.W1p.gradient u₂ : L2On b.l) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 b.l)] fun x ↦ -b.k * TauCeti.W1p.gradient u₂ x :=
      Lp.coeFn_smul (-b.k) (TauCeti.W1p.gradient u₂)
    rw [TauCeti.W1p0.valueL_apply]
    filter_upwards [hq₂_val, hu₂_grad, hsm] with x hqx hgx hsmx
    rw [hqx, hsmx, hgx, hderiv_f₂]
    dsimp only [g₂]
    ring
  have hdom₂ : TauCeti.W1p.value u₂ ∈ (fourierHeatOperator b).domain :=
    ⟨u₂, q₂, rfl, hflux₂⟩
  have hmean₂ : TauCeti.W1p.value u₂ ∈ zeroMeanL2Submodule b.l := by
    rw [mem_zeroMeanL2Submodule_iff, MeasureTheory.integral_congr_ae hu₂_val,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le b.l_pos.le]
    have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ (b.l / Real.pi) * Real.sin (Real.pi * y / b.l))
        (f₂ x) x := fun x ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y / b.l) (Real.pi / b.l) x := by
        simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const b.l
      have hs := hlin.sin.const_mul (b.l / Real.pi)
      refine hs.congr_deriv ?_
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hl : b.l ≠ 0 := b.l_pos.ne'
      dsimp only [f₂]
      field_simp [hpi, hl]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      hf₂_cd.continuous.continuousOn.intervalIntegrable,
      mul_zero, zero_div, Real.sin_zero, mul_zero,
      mul_div_cancel_right₀ Real.pi b.l_pos.ne', Real.sin_pi, mul_zero, sub_self]
  have hne₂ : TauCeti.W1p.value u₂ ≠ 0 := fun h ↦ by
    have hu0 : u₂ = 0 := H1On.ext_value (h.trans (by rw [← TauCeti.W1p.valueL_apply, map_zero]))
    have hrep0 := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn b.l_pos u₂
      hf₂_cd.continuous.continuousOn hu₂_val (left_mem_Icc.mpr b.l_pos.le)
    have hrep_zero :
        TauCeti.W1p.intervalRepresentativeL b.l_pos u₂ ⟨0, left_mem_Icc.mpr b.l_pos.le⟩ = 0 := by
      rw [hu0, map_zero, ContinuousMap.zero_apply]
    have hf0 : f₂ 0 = 1 := by simp [f₂]
    linarith
  have hpos₂ : 0 < (b.ρ * b.c / 2) * ‖TauCeti.W1p.value u₂‖ ^ 2 :=
    mul_pos (div_pos b.rho_mul_c_pos two_pos) (sq_pos_of_pos (norm_pos_iff.mpr hne₂))
  let uc : H1On b.l := TauCeti.W1p.const 15
  have hdom_c : TauCeti.W1p.value uc ∈ (fourierHeatOperator b).domain := by
    refine ⟨uc, 0, rfl, ?_⟩
    rw [map_zero, TauCeti.W1p.gradient_const, smul_zero]
  have hdom₁ : TauCeti.W1p.value uc + (15 : ℝ) • TauCeti.W1p.value u₂ ∈
      (fourierHeatOperator b).domain :=
    (fourierDomainSubmodule b).add_mem hdom_c ((fourierDomainSubmodule b).smul_mem 15 hdom₂)
  have hnot₁ : TauCeti.W1p.value uc + (15 : ℝ) • TauCeti.W1p.value u₂ ∉
      zeroMeanL2Submodule b.l := by
    intro hmem
    have hm := (mem_zeroMeanL2Submodule_iff _).mp hmem
    rw [← meanIntegralCLM_apply, map_add, map_smul, smul_eq_mul, meanIntegralCLM_apply,
      meanIntegralCLM_apply, (mem_zeroMeanL2Submodule_iff _).mp hmean₂, mul_zero, add_zero] at hm
    have hc_ae : (TauCeti.W1p.value uc : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 b.l)]
        fun _ ↦ (15 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (gkInterval b.l : Set ℝ)) (15 : ℝ)] with x h
      rw [TauCeti.W1p.value_const, h, Function.const_apply]
    rw [MeasureTheory.integral_congr_ae hc_ae, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr b.l_pos.le), sub_zero] at hm
    exact (mul_ne_zero b.l_pos.ne' (by norm_num)) hm
  have hne₁ : TauCeti.W1p.value uc + (15 : ℝ) • TauCeti.W1p.value u₂ ≠ 0 := fun h ↦
    hnot₁ (by rw [h]; exact (zeroMeanL2Submodule b.l).zero_mem)
  have hpos₁ : 0 < (b.ρ * b.c / 2) * ‖TauCeti.W1p.value uc + (15 : ℝ) • TauCeti.W1p.value u₂‖ ^ 2 :=
    mul_pos (div_pos b.rho_mul_c_pos two_pos) (sq_pos_of_pos (norm_pos_iff.mpr hne₁))
  exact ⟨⟨⟨_, hdom₁⟩, hne₁, hnot₁, hpos₁, (fourier_wellPosed_classical b _).1,
      fun _ ht ↦ fourier_energy_decay b _ ht⟩,
    ⟨⟨_, hdom₂⟩, hne₂, hmean₂, hpos₂, (fourier_wellPosed_classical b _).1,
      fun _ ht ↦ fourier_energy_decay_zeroMean b _ hmean₂ ht⟩⟩

end Papers.arxiv_2207_05716
