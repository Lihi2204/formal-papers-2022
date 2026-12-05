module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. A. Nauryz, "Nonlinear Stefan Problem for
   one-phase generalized heat equation with heat flux and convective boundary condition",
   arXiv:2207.09104 (2022-07-19), https://arxiv.org/abs/2207.09104. Original paper copyright (c)
   2022 T. A. Nauryz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2207_09104.KernelBounds
public import Papers.arxiv_2207_09104.SimilarityReduction

/-!
# Nonlinear One-Phase Generalized Stefan Problem: Heat-Flux Existence and Uniqueness

Fixed-point contraction analysis of the Tirskii integral operator, parametric continuity with
respect to the melting-front parameter, envelope inequalities, melting-front root existence, and
existence of similarity PDE/ODE solutions for the nonlinear one-phase generalized Stefan problem
with prescribed heat flux (`main.tex`, `arXiv:2207.09104`).

## Main declarations

- **Contraction operator and integral solution**: `Papers.arxiv_2207_09104.heatFluxOp`,
  `Papers.arxiv_2207_09104.heatFluxOp_def`, `Papers.arxiv_2207_09104.heatFluxOp_apply`,
  `Papers.arxiv_2207_09104.contractingWith_heatFluxOp`, `Papers.arxiv_2207_09104.heatFluxSol`,
  `Papers.arxiv_2207_09104.heatFluxSol_def`, `Papers.arxiv_2207_09104.heatFluxSol_spec`,
  `Papers.arxiv_2207_09104.heatFluxSol_unique`, `Papers.arxiv_2207_09104.heatFluxSol_right`,
  `Papers.arxiv_2207_09104.existsUnique_heatFlux_integralSol`,
  `Papers.arxiv_2207_09104.existsUnique_heatFlux_integralSol_lt_xiStar`.
- **Parametric continuity in the melting-front parameter**:
  `Papers.arxiv_2207_09104.heatFluxFamilyOp`,
  `Papers.arxiv_2207_09104.heatFluxFamilyOp_def`,
  `Papers.arxiv_2207_09104.heatFluxFamilyOp_apply`,
  `Papers.arxiv_2207_09104.contractingWith_heatFluxFamilyOp`,
  `Papers.arxiv_2207_09104.dist_heatFluxFamilyOp_le`,
  `Papers.arxiv_2207_09104.heatFluxFamilySol`,
  `Papers.arxiv_2207_09104.heatFluxFamilySol_def`,
  `Papers.arxiv_2207_09104.heatFluxFamilySol_spec`,
  `Papers.arxiv_2207_09104.dist_heatFluxFamilySol_le`,
  `Papers.arxiv_2207_09104.continuousOn_heatFluxFamilySol`,
  `Papers.arxiv_2207_09104.eqOn_heatFluxSol_heatFluxFamilySol`,
  `Papers.arxiv_2207_09104.heatFluxPhiMap`,
  `Papers.arxiv_2207_09104.heatFluxPhiMap_def`,
  `Papers.arxiv_2207_09104.continuousOn_heatFluxPhiMap`.
- **Envelope bounds and melting-front roots**:
  `Papers.arxiv_2207_09104.phiLower_le_heatFluxPhiMap`,
  `Papers.arxiv_2207_09104.heatFluxPhiMap_le_phiUpper`,
  `Papers.arxiv_2207_09104.exists_heatFlux_meltingRoot`,
  `Papers.arxiv_2207_09104.exists_heatFlux_meltingRoot_of_contraction`.
- **Full heat-flux Stefan PDE/ODE existence**:
  `Papers.arxiv_2207_09104.exists_isHeatFluxStefanSol`,
  `Papers.arxiv_2207_09104.exists_isHeatFluxStefanSol_of_contraction`.

## Source correspondence

- Section 3.1 (`\eqref{31}`): `heatFluxOp`, `contractingWith_heatFluxOp`,
  `heatFluxSol`, `existsUnique_heatFlux_integralSol`,
  `existsUnique_heatFlux_integralSol_lt_xiStar`.
- Section 3.1 (`\label{lem5}`, `\eqref{40}`): `phiLower_le_heatFluxPhiMap`,
  `heatFluxPhiMap_le_phiUpper`.
- Section 3.1: `heatFluxFamilyOp`, `heatFluxFamilySol`,
  `continuousOn_heatFluxFamilySol`, `heatFluxPhiMap`, `continuousOn_heatFluxPhiMap`,
  `exists_heatFlux_meltingRoot`, `exists_heatFlux_meltingRoot_of_contraction`.
- Section 3.1 (`\label{th3}`, `\eqref{45}`–`\eqref{46}`): `exists_isHeatFluxStefanSol`,
  `exists_isHeatFluxStefanSol_of_contraction`.

## Formalization Notes

- `\label{th1}` (`main.tex`): uses `p^*` instead of `q^*` in `\eqref{38}` and writes
  `C^0[\alpha_0, \mu]` in place of `C^0[\alpha_0, \xi]`; both are repaired in
  `existsUnique_heatFlux_integralSol` and `existsUnique_heatFlux_integralSol_lt_xiStar`.
- `\label{lem5}` (`main.tex`): uses linear exponents `(\xi - \alpha_0)` and an extra shift in
  `\eqref{41}`; `phiLower_le_heatFluxPhiMap` and `heatFluxPhiMap_le_phiUpper` prove the
  quadratic-exponent bounds `\eqref{40}` using the repaired `phiLower` and `phiUpper`.
- `\label{th2}` (`main.tex`): states `\bar{\xi} \in (\xi_1, \xi_2)` (strictly open, which fails
  when `L_m = L_M` and `N_m = N_M`), assumes `\phi` is continuous and decreasing without proof,
  and inherits the `\eqref{eq1}` typo `\phi_2(\xi^*) < \xi^*` without `\alpha_0^{\nu + 1} < C_0`;
  `exists_heatFlux_meltingRoot` repairs the interval to `[\xi_1, \xi_2]` and proves continuity of
  `heatFluxPhiMap` via parametric contraction (`ContractingWith.fixedPoint_lipschitz_in_map`).
- `\label{th3}` (`main.tex`): inherits the `q^*`, `M`, `\lambda(\theta_m)` discrepancies from
  Section 2.1 and requires an additional contraction hypothesis; `exists_isHeatFluxStefanSol` and
  `exists_isHeatFluxStefanSol_of_contraction` provide repaired dimensional PDE and similarity ODE
  existence, including the constant-coefficient case `L_bar = 0, N_bar = 0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09104

open Filter MeasureTheory Set

open scoped Topology

/-! ### 1. Contraction Operator and Fixed-Point Integral Solution -/

section HeatFluxContraction

/-- Tirskii integral fixed-point operator `W` on `C(Icc α₀ ξ, ℝ)` for the heat-flux similarity
equation (`\eqref{31}`). -/
def heatFluxOp {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ q_star ξ : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) :
    C(Icc α₀ ξ, ℝ) → C(Icc α₀ ξ, ℝ) := fun u ↦
  ⟨fun x ↦
      q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u) -
        tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ u)),
    continuous_const.mul (continuous_const.sub
      ((continuousOn_tirskiiPhi hcoeff hα₀ hξ
        (continuous_clampExtend hξ u).continuousOn).comp_continuous
          continuous_subtype_val fun x ↦ x.2))⟩

/-- Definitional formula for `heatFluxOp`. -/
theorem heatFluxOp_def {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ q_star ξ : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (u : C(Icc α₀ ξ, ℝ)) :
    (heatFluxOp a ν α₀ q_star ξ hcoeff hα₀ hξ u : Icc α₀ ξ → ℝ) = fun x ↦
      q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u) -
        tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ u)) := rfl

@[simp, grind =]
theorem heatFluxOp_apply {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ q_star ξ : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (u : C(Icc α₀ ξ, ℝ)) (x : Icc α₀ ξ) :
    heatFluxOp a ν α₀ q_star ξ hcoeff hα₀ hξ u x =
      q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u) -
        tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ u)) := rfl

/-- Contraction property of `heatFluxOp` on `C(Icc α₀ ξ, ℝ)` with Lipschitz constant
`epsHeatFlux ... α₀ ξ < 1` (`\eqref{38}`). -/
theorem contractingWith_heatFluxOp {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    {a ν α₀ q_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hq : 0 ≤ q_star)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1) :
    ContractingWith
      ⟨epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ,
        epsHeatFlux_nonneg ha hν hα₀ hξ hcoeff.L_m_pos hcoeff.L_bar_nonneg
          hcoeff.N_M_pos.le hcoeff.N_bar_nonneg hq⟩
      (heatFluxOp a ν α₀ q_star ξ hcoeff hα₀ hξ) := by
  have heps_nn : 0 ≤ epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ :=
    epsHeatFlux_nonneg ha hν hα₀ hξ hcoeff.L_m_pos hcoeff.L_bar_nonneg
      hcoeff.N_M_pos.le hcoeff.N_bar_nonneg hq
  refine ⟨NNReal.coe_lt_one.mp heps, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  change dist (heatFluxOp a ν α₀ q_star ξ hcoeff hα₀ hξ u)
      (heatFluxOp a ν α₀ q_star ξ hcoeff hα₀ hξ v) ≤
    epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ * dist u v
  rw [ContinuousMap.dist_le (mul_nonneg heps_nn dist_nonneg)]
  intro x
  rw [Real.dist_eq, heatFluxOp_apply, heatFluxOp_apply,
    show q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u) -
          tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ u)) -
        q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ v) -
          tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ v)) =
      q_star * ((tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u) -
          tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ v)) -
        (tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ u) -
          tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ v))) by ring,
    abs_mul, abs_of_nonneg hq]
  have h1 := abs_tirskiiPhi_sub_le_C hcoeff ha hν hα₀ hξ (right_mem_Icc.mpr hξ) u v
  have h2 := abs_tirskiiPhi_sub_le_C hcoeff ha hν hα₀ hξ x.2 u v
  calc
    q_star * |(tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u) -
          tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ v)) -
        (tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ u) -
          tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ v))|
        ≤ q_star * (|tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u) -
              tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ v)| +
            |tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ u) -
              tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ v)|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hq
    _ ≤ q_star * (phiTilde a ν L_m L_bar N_M N_bar α₀ ξ * ‖u - v‖ +
          phiTilde a ν L_m L_bar N_M N_bar α₀ ξ * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hq
    _ = epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ * dist u v := by
          rw [epsHeatFlux_def, dist_eq_norm]
          ring

/-- Unique fixed point of `heatFluxOp` in `C(Icc α₀ ξ, ℝ)` when `epsHeatFlux ... α₀ ξ < 1`. -/
noncomputable def heatFluxSol {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ q_star ξ : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hq : 0 ≤ q_star)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1) :
    C(Icc α₀ ξ, ℝ) :=
  ContractingWith.fixedPoint
    (heatFluxOp a ν α₀ q_star ξ hcoeff hα₀ hξ)
    (contractingWith_heatFluxOp hcoeff ha hν hα₀ hξ hq heps)

/-- Definitional formula for `heatFluxSol`. -/
theorem heatFluxSol_def {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ q_star ξ : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hq : 0 ≤ q_star)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1) :
    heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ hq heps =
      ContractingWith.fixedPoint
        (heatFluxOp a ν α₀ q_star ξ hcoeff hα₀ hξ)
        (contractingWith_heatFluxOp hcoeff ha hν hα₀ hξ hq heps) := rfl

/-- `heatFluxSol` satisfies the Tirskii heat-flux integral equation on `Icc α₀ ξ` (`\eqref{27}`). -/
theorem heatFluxSol_spec {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    {a ν α₀ q_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hq : 0 ≤ q_star)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1)
    {η : ℝ} (hη : η ∈ Icc α₀ ξ) :
    heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ hq heps ⟨η, hη⟩ =
      q_star * (tirskiiPhi L_star N_star a ν α₀ ξ
          (clampExtend hξ (heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ hq heps)) -
        tirskiiPhi L_star N_star a ν α₀ η
          (clampExtend hξ (heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ hq heps))) := by
  have hfix :
      heatFluxOp a ν α₀ q_star ξ hcoeff hα₀ hξ
          (heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ hq heps) =
        heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ hq heps := by
    rw [heatFluxSol_def]
    exact (contractingWith_heatFluxOp hcoeff ha hν hα₀ hξ hq heps).fixedPoint_isFixedPt
  have hpt := congrArg (fun f : C(Icc α₀ ξ, ℝ) ↦ f ⟨η, hη⟩) hfix
  simpa only [heatFluxOp_apply] using hpt.symm

/-- Uniqueness of solutions in `C(Icc α₀ ξ, ℝ)` to the heat-flux integral equation. -/
theorem heatFluxSol_unique {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    {a ν α₀ q_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hq : 0 ≤ q_star)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1)
    {u : C(Icc α₀ ξ, ℝ)}
    (hu : ∀ η (hη : η ∈ Icc α₀ ξ), u ⟨η, hη⟩ =
      q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u) -
        tirskiiPhi L_star N_star a ν α₀ η (clampExtend hξ u))) :
    u = heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ hq heps := by
  rw [heatFluxSol_def]
  refine (contractingWith_heatFluxOp hcoeff ha hν hα₀ hξ hq heps).fixedPoint_unique ?_
  ext x
  exact (hu x.1 x.2).symm

/-- Vanishing of `heatFluxSol` at the right endpoint `ξ`. -/
@[simp]
theorem heatFluxSol_right {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    {a ν α₀ q_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hq : 0 ≤ q_star)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1) :
    heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ hq heps ⟨ξ, right_mem_Icc.mpr hξ⟩ = 0 := by
  rw [heatFluxSol_spec hcoeff ha hν hα₀ hξ hq heps (right_mem_Icc.mpr hξ), sub_self, mul_zero]

/-- Existence and uniqueness of a continuous solution on `[\alpha_0, \xi]` to the heat-flux
integral equation `\eqref{27}` whenever the contraction factor satisfies
`epsHeatFlux ... \alpha_0 \xi < 1`. -/
theorem existsUnique_heatFlux_integralSol {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ q_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hq : 0 ≤ q_star)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1) :
    ∃! u : C(Icc α₀ ξ, ℝ), ∀ η (hη : η ∈ Icc α₀ ξ), u ⟨η, hη⟩ =
      q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u) -
        tirskiiPhi L_star N_star a ν α₀ η (clampExtend hξ u)) :=
  ⟨heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ hq heps,
    fun _ hη ↦ heatFluxSol_spec hcoeff ha hν hα₀ hξ hq heps hη,
    fun _ hu ↦ heatFluxSol_unique hcoeff ha hν hα₀ hξ hq heps hu⟩

/-- Existence and uniqueness of a continuous solution on `[\alpha_0, \xi]` to the heat-flux
integral equation `\eqref{27}` for `\alpha_0 < \xi < \xi^*`, where `\xi^*` solves
`epsHeatFlux ... \alpha_0 \xi^* = 1`. -/
theorem existsUnique_heatFlux_integralSol_lt_xiStar {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ q_star ξ_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hq : 0 < q_star)
    (hξ_star : α₀ < ξ_star)
    (heq : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_star = 1)
    (hξ₀ : α₀ < ξ) (hξ : ξ < ξ_star) :
    ∃! u : C(Icc α₀ ξ, ℝ), ∀ η (hη : η ∈ Icc α₀ ξ), u ⟨η, hη⟩ =
      q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ₀.le u) -
        tirskiiPhi L_star N_star a ν α₀ η (clampExtend hξ₀.le u)) := by
  have h_pos : 0 < L_bar ∨ 0 < N_bar := by
    by_contra! hzero
    have hL0 : L_bar = 0 := le_antisymm hzero.1 hcoeff.L_bar_nonneg
    have hN0 : N_bar = 0 := le_antisymm hzero.2 hcoeff.N_bar_nonneg
    rw [hL0, hN0, epsHeatFlux_eq_zero_of_const] at heq
    exact zero_ne_one heq
  have heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1 :=
    epsHeatFlux_lt_one_of_lt_xiStar ha hν hα₀ hcoeff.L_m_pos hcoeff.L_bar_nonneg hcoeff.N_M_pos
      hcoeff.N_bar_nonneg h_pos hq hξ_star heq hξ₀.le hξ
  exact existsUnique_heatFlux_integralSol hcoeff ha hν hα₀ hξ₀.le hq.le heps

end HeatFluxContraction

/-! ### 2. Parametric Continuity in the Melting-Front Parameter -/

section ParametricContinuity

private theorem min_mem_Icc_of_mem {α₀ ξ_max x ξ : ℝ}
    (hx : x ∈ Icc α₀ ξ_max) (hξ : ξ ∈ Icc α₀ ξ_max) :
    min x ξ ∈ Icc α₀ ξ_max :=
  ⟨le_min hx.1 hξ.1, (min_le_left x ξ).trans hx.2⟩

/-- Extended fixed-point operator on the fixed space `C(Icc α₀ ξ_max, ℝ)` parametrized by
`ξ ∈ Icc α₀ ξ_max`, clamping spatial points beyond `ξ` via `min x ξ`. -/
def heatFluxFamilyOp {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ q_star ξ_max : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (ξ : ℝ) (hξ : ξ ∈ Icc α₀ ξ_max) :
    C(Icc α₀ ξ_max, ℝ) → C(Icc α₀ ξ_max, ℝ) := fun u ↦
  ⟨fun x ↦
      q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max u) -
        tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max u)),
    continuous_const.mul (continuous_const.sub
      ((continuousOn_tirskiiPhi hcoeff hα₀ hξ_max
        (continuous_clampExtend hξ_max u).continuousOn).comp_continuous
          (continuous_subtype_val.min continuous_const) fun x ↦
            ⟨le_min x.2.1 hξ.1, (min_le_left x.1 ξ).trans x.2.2⟩))⟩

/-- Definitional formula for `heatFluxFamilyOp`. -/
theorem heatFluxFamilyOp_def {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ q_star ξ_max : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (ξ : ℝ) (hξ : ξ ∈ Icc α₀ ξ_max)
    (u : C(Icc α₀ ξ_max, ℝ)) :
    (heatFluxFamilyOp a ν α₀ q_star ξ_max hcoeff hα₀ hξ_max ξ hξ u : Icc α₀ ξ_max → ℝ) =
      fun x ↦
        q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max u) -
          tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max u)) := rfl

@[simp, grind =]
theorem heatFluxFamilyOp_apply {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ q_star ξ_max : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (ξ : ℝ) (hξ : ξ ∈ Icc α₀ ξ_max)
    (u : C(Icc α₀ ξ_max, ℝ)) (x : Icc α₀ ξ_max) :
    heatFluxFamilyOp a ν α₀ q_star ξ_max hcoeff hα₀ hξ_max ξ hξ u x =
      q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max u) -
        tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max u)) := rfl

/-- Uniform contraction property of `heatFluxFamilyOp` across `ξ ∈ Icc α₀ ξ_max` with
contraction factor `epsHeatFlux ... α₀ ξ_max < 1`. -/
theorem contractingWith_heatFluxFamilyOp {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar : ℝ} {a ν α₀ q_star ξ_max ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hq : 0 ≤ q_star)
    (heps_max : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max < 1)
    (hξ : ξ ∈ Icc α₀ ξ_max) :
    ContractingWith
      ⟨epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max,
        epsHeatFlux_nonneg ha hν hα₀ hξ_max hcoeff.L_m_pos hcoeff.L_bar_nonneg
          hcoeff.N_M_pos.le hcoeff.N_bar_nonneg hq⟩
      (heatFluxFamilyOp a ν α₀ q_star ξ_max hcoeff hα₀ hξ_max ξ hξ) := by
  have heps_nn : 0 ≤ epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max :=
    epsHeatFlux_nonneg ha hν hα₀ hξ_max hcoeff.L_m_pos hcoeff.L_bar_nonneg
      hcoeff.N_M_pos.le hcoeff.N_bar_nonneg hq
  refine ⟨NNReal.coe_lt_one.mp heps_max, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  change dist (heatFluxFamilyOp a ν α₀ q_star ξ_max hcoeff hα₀ hξ_max ξ hξ u)
      (heatFluxFamilyOp a ν α₀ q_star ξ_max hcoeff hα₀ hξ_max ξ hξ v) ≤
    epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max * dist u v
  rw [ContinuousMap.dist_le (mul_nonneg heps_nn dist_nonneg)]
  intro x
  rw [Real.dist_eq, heatFluxFamilyOp_apply, heatFluxFamilyOp_apply,
    show q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max u) -
          tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max u)) -
        q_star * (tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max v) -
          tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max v)) =
      q_star * ((tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max u) -
          tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max v)) -
        (tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max u) -
          tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max v))) by ring,
    abs_mul, abs_of_nonneg hq]
  have h1 := abs_tirskiiPhi_sub_le_C hcoeff ha hν hα₀ hξ_max hξ u v
  have h2 := abs_tirskiiPhi_sub_le_C hcoeff ha hν hα₀ hξ_max (min_mem_Icc_of_mem x.2 hξ) u v
  calc
    q_star * |(tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max u) -
          tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max v)) -
        (tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max u) -
          tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max v))|
        ≤ q_star * (|tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max u) -
              tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max v)| +
            |tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max u) -
              tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max v)|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hq
    _ ≤ q_star * (phiTilde a ν L_m L_bar N_M N_bar α₀ ξ_max * ‖u - v‖ +
          phiTilde a ν L_m L_bar N_M N_bar α₀ ξ_max * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hq
    _ = epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max * dist u v := by
          rw [epsHeatFlux_def, dist_eq_norm]
          ring

private theorem abs_tirskiiPhi_sub_endpoints_le {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ ξ_max b₁ b₂ : ℝ} {U : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max)
    (hU : ContinuousOn U (Icc α₀ ξ_max)) (hb₁ : b₁ ∈ Icc α₀ ξ_max) (hb₂ : b₂ ∈ Icc α₀ ξ_max) :
    |tirskiiPhi L_star N_star a ν α₀ b₁ U - tirskiiPhi L_star N_star a ν α₀ b₂ U| ≤
      (α₀ ^ ν / L_m) * |∫ s in b₁..b₂, s ^ (-ν)| := by
  let f : ℝ → ℝ := fun s ↦ tirskiiE L_star N_star a α₀ s U / (s ^ ν * L_star (U s))
  have hf_cont : ContinuousOn f (Icc α₀ ξ_max) := by
    have hE := continuousOn_tirskiiE (a := a) hcoeff hξ_max hU
    have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ ν) (Icc α₀ ξ_max) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (hα₀.trans_le hs.1).ne'
    refine hE.div (hrpow.mul (hcoeff.continuous_L.comp_continuousOn hU)) fun s hs ↦ ?_
    exact mul_ne_zero (Real.rpow_pos_of_pos (hα₀.trans_le hs.1) ν).ne' (hcoeff.L_pos (U s)).ne'
  have hint1 : IntervalIntegrable f volume α₀ b₁ :=
    (hf_cont.mono (Icc_subset_Icc le_rfl hb₁.2)).intervalIntegrable_of_Icc hb₁.1
  have hint2 : IntervalIntegrable f volume α₀ b₂ :=
    (hf_cont.mono (Icc_subset_Icc le_rfl hb₂.2)).intervalIntegrable_of_Icc hb₂.1
  have hsub : tirskiiPhi L_star N_star a ν α₀ b₁ U - tirskiiPhi L_star N_star a ν α₀ b₂ U =
      α₀ ^ ν * ∫ s in b₂..b₁, f s := by
    rw [tirskiiPhi_def, tirskiiPhi_def, ← mul_sub,
      intervalIntegral.integral_interval_sub_left hint1 hint2]
  have h_rpow_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (-ν)) volume b₂ b₁ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -ν)
  have h_bound_int : IntervalIntegrable (fun s : ℝ ↦ (1 / L_m) * s ^ (-ν)) volume b₂ b₁ :=
    h_rpow_int.const_mul (1 / L_m)
  have h_ae : ∀ᵐ s ∂volume.restrict (uIoc b₂ b₁), ‖f s‖ ≤ (1 / L_m) * s ^ (-ν) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    have hs_icc : s ∈ Icc α₀ ξ_max :=
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc hb₂ hb₁)) hs
    have hs_pos : 0 < s := hα₀.trans_le hs_icc.1
    have hf_nonneg : 0 ≤ f s :=
      div_nonneg (tirskiiE_pos _ _ _ _ _ _).le
        (mul_nonneg (Real.rpow_nonneg hs_pos.le ν) (hcoeff.L_pos (U s)).le)
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nonneg]
    have hE_le : tirskiiE L_star N_star a α₀ s U ≤ 1 :=
      tirskiiE_le_one hcoeff ha hα₀.le hs_icc.1
    have hden_pos : 0 < s ^ ν * L_m := mul_pos (Real.rpow_pos_of_pos hs_pos ν) hcoeff.L_m_pos
    have hden_le : s ^ ν * L_m ≤ s ^ ν * L_star (U s) :=
      mul_le_mul_of_nonneg_left (hcoeff.le_L (U s)) (Real.rpow_nonneg hs_pos.le ν)
    calc
      f s ≤ 1 / (s ^ ν * L_m) := div_le_div₀ zero_le_one hE_le hden_pos hden_le
      _ = (1 / L_m) * s ^ (-ν) := by
        rw [Real.rpow_neg hs_pos.le, one_div, one_div, mul_inv, mul_comm]
  have h_int_le : |∫ s in b₂..b₁, f s| ≤ (1 / L_m) * |∫ s in b₁..b₂, s ^ (-ν)| := by
    have hnorm := intervalIntegral.norm_integral_le_abs_of_norm_le h_ae h_bound_int
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, abs_mul,
      abs_of_nonneg (div_nonneg zero_le_one hcoeff.L_m_pos.le)] at hnorm
    rw [intervalIntegral.integral_symm b₂ b₁, abs_neg]
    exact hnorm
  rw [hsub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hα₀ ν)]
  calc
    α₀ ^ ν * |∫ s in b₂..b₁, f s|
        ≤ α₀ ^ ν * ((1 / L_m) * |∫ s in b₁..b₂, s ^ (-ν)|) :=
          mul_le_mul_of_nonneg_left h_int_le (Real.rpow_nonneg hα₀.le ν)
    _ = (α₀ ^ ν / L_m) * |∫ s in b₁..b₂, s ^ (-ν)| := by ring

private theorem abs_integral_rpow_neg_min_le {ν α₀ ξ_max x ξ₁ ξ₂ : ℝ}
    (hν : ν < 1) (hα₀ : 0 < α₀) (hx : x ∈ Icc α₀ ξ_max)
    (h₁ : ξ₁ ∈ Icc α₀ ξ_max) (h₂ : ξ₂ ∈ Icc α₀ ξ_max) :
    |∫ s in min x ξ₁..min x ξ₂, s ^ (-ν)| ≤ |∫ s in ξ₁..ξ₂, s ^ (-ν)| := by
  have hpow : -1 < -ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hm1 := min_mem_Icc_of_mem hx h₁
  have hm2 := min_mem_Icc_of_mem hx h₂
  have h_eval : ∀ a b : ℝ, 0 < a → 0 < b →
      |∫ s in a..b, s ^ (-ν)| = |b ^ (1 - ν) - a ^ (1 - ν)| / (1 - ν) := by
    intro a b ha hb
    rw [integral_rpow (Or.inl hpow), show -ν + 1 = 1 - ν by ring, abs_div, abs_of_pos h1ν]
  rw [h_eval (min x ξ₁) (min x ξ₂) (hα₀.trans_le hm1.1) (hα₀.trans_le hm2.1),
    h_eval ξ₁ ξ₂ (hα₀.trans_le h₁.1) (hα₀.trans_le h₂.1)]
  refine div_le_div_of_nonneg_right ?_ h1ν.le
  have hmin_rpow : ∀ t : ℝ, 0 ≤ t → (min x t) ^ (1 - ν) = min (x ^ (1 - ν)) (t ^ (1 - ν)) := by
    intro t ht
    rcases le_total x t with hxt | htx
    · rw [min_eq_left hxt, min_eq_left (Real.rpow_le_rpow (hα₀.le.trans hx.1) hxt h1ν.le)]
    · rw [min_eq_right htx, min_eq_right (Real.rpow_le_rpow ht htx h1ν.le)]
  rw [hmin_rpow ξ₁ (hα₀.le.trans h₁.1), hmin_rpow ξ₂ (hα₀.le.trans h₂.1)]
  have hlip := abs_min_sub_min_le_max (x ^ (1 - ν)) (ξ₂ ^ (1 - ν)) (x ^ (1 - ν)) (ξ₁ ^ (1 - ν))
  simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (ξ₂ ^ (1 - ν) - ξ₁ ^ (1 - ν)))] using
    hlip

/-- Uniform Lipschitz bound in `ξ` for the family operator `heatFluxFamilyOp`. -/
theorem dist_heatFluxFamilyOp_le {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    {a ν α₀ q_star ξ_max ξ₁ ξ₂ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max)
    (hq : 0 ≤ q_star) (h₁ : ξ₁ ∈ Icc α₀ ξ_max) (h₂ : ξ₂ ∈ Icc α₀ ξ_max)
    (u : C(Icc α₀ ξ_max, ℝ)) :
    dist (heatFluxFamilyOp a ν α₀ q_star ξ_max hcoeff hα₀ hξ_max ξ₁ h₁ u)
        (heatFluxFamilyOp a ν α₀ q_star ξ_max hcoeff hα₀ hξ_max ξ₂ h₂ u) ≤
      2 * q_star * (α₀ ^ ν / L_m) * |∫ s in ξ₁..ξ₂, s ^ (-ν)| := by
  have h_rhs_nonneg : 0 ≤ 2 * q_star * (α₀ ^ ν / L_m) * |∫ s in ξ₁..ξ₂, s ^ (-ν)| :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hq)
      (div_nonneg (Real.rpow_nonneg hα₀.le ν) hcoeff.L_m_pos.le)) (abs_nonneg _)
  rw [ContinuousMap.dist_le h_rhs_nonneg]
  intro x
  have hU : ContinuousOn (clampExtend hξ_max u) (Icc α₀ ξ_max) :=
    (continuous_clampExtend hξ_max u).continuousOn
  have hA := abs_tirskiiPhi_sub_endpoints_le hcoeff ha hν hα₀ hξ_max hU h₁ h₂
  have hB := (abs_tirskiiPhi_sub_endpoints_le hcoeff ha hν hα₀ hξ_max hU
    (min_mem_Icc_of_mem x.2 h₁) (min_mem_Icc_of_mem x.2 h₂)).trans
    (mul_le_mul_of_nonneg_left (abs_integral_rpow_neg_min_le hν hα₀ x.2 h₁ h₂)
      (div_nonneg (Real.rpow_nonneg hα₀.le ν) hcoeff.L_m_pos.le))
  rw [Real.dist_eq, heatFluxFamilyOp_apply, heatFluxFamilyOp_apply,
    show q_star * (tirskiiPhi L_star N_star a ν α₀ ξ₁ (clampExtend hξ_max u) -
          tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ₁) (clampExtend hξ_max u)) -
        q_star * (tirskiiPhi L_star N_star a ν α₀ ξ₂ (clampExtend hξ_max u) -
          tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ₂) (clampExtend hξ_max u)) =
      q_star * ((tirskiiPhi L_star N_star a ν α₀ ξ₁ (clampExtend hξ_max u) -
          tirskiiPhi L_star N_star a ν α₀ ξ₂ (clampExtend hξ_max u)) -
        (tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ₁) (clampExtend hξ_max u) -
          tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ₂) (clampExtend hξ_max u))) by ring,
    abs_mul, abs_of_nonneg hq]
  calc
    q_star * |(tirskiiPhi L_star N_star a ν α₀ ξ₁ (clampExtend hξ_max u) -
          tirskiiPhi L_star N_star a ν α₀ ξ₂ (clampExtend hξ_max u)) -
        (tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ₁) (clampExtend hξ_max u) -
          tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ₂) (clampExtend hξ_max u))|
        ≤ q_star * (|tirskiiPhi L_star N_star a ν α₀ ξ₁ (clampExtend hξ_max u) -
              tirskiiPhi L_star N_star a ν α₀ ξ₂ (clampExtend hξ_max u)| +
            |tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ₁) (clampExtend hξ_max u) -
              tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ₂) (clampExtend hξ_max u)|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hq
    _ ≤ q_star * ((α₀ ^ ν / L_m) * |∫ s in ξ₁..ξ₂, s ^ (-ν)| +
          (α₀ ^ ν / L_m) * |∫ s in ξ₁..ξ₂, s ^ (-ν)|) :=
          mul_le_mul_of_nonneg_left (add_le_add hA hB) hq
    _ = 2 * q_star * (α₀ ^ ν / L_m) * |∫ s in ξ₁..ξ₂, s ^ (-ν)| := by ring

/-- Fixed point of `heatFluxFamilyOp` in `C(Icc α₀ ξ_max, ℝ)` for `ξ ∈ Icc α₀ ξ_max`. -/
noncomputable def heatFluxFamilySol {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ q_star ξ_max : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hq : 0 ≤ q_star)
    (heps_max : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max < 1)
    (ξ : ℝ) (hξ : ξ ∈ Icc α₀ ξ_max) : C(Icc α₀ ξ_max, ℝ) :=
  ContractingWith.fixedPoint
    (heatFluxFamilyOp a ν α₀ q_star ξ_max hcoeff hα₀ hξ_max ξ hξ)
    (contractingWith_heatFluxFamilyOp hcoeff ha hν hα₀ hξ_max hq heps_max hξ)

/-- Definitional formula for `heatFluxFamilySol`. -/
theorem heatFluxFamilySol_def {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ q_star ξ_max : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hq : 0 ≤ q_star)
    (heps_max : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max < 1)
    (ξ : ℝ) (hξ : ξ ∈ Icc α₀ ξ_max) :
    heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ hξ =
      ContractingWith.fixedPoint
        (heatFluxFamilyOp a ν α₀ q_star ξ_max hcoeff hα₀ hξ_max ξ hξ)
        (contractingWith_heatFluxFamilyOp hcoeff ha hν hα₀ hξ_max hq heps_max hξ) := rfl

/-- `heatFluxFamilySol` solves the extended integral equation on `Icc α₀ ξ_max`. -/
theorem heatFluxFamilySol_spec {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    {a ν α₀ q_star ξ_max ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hq : 0 ≤ q_star)
    (heps_max : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max < 1)
    (hξ : ξ ∈ Icc α₀ ξ_max) {η : ℝ} (hη : η ∈ Icc α₀ ξ_max) :
    heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ hξ ⟨η, hη⟩ =
      q_star * (tirskiiPhi L_star N_star a ν α₀ ξ
          (clampExtend hξ_max
            (heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ hξ)) -
        tirskiiPhi L_star N_star a ν α₀ (min η ξ)
          (clampExtend hξ_max
            (heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ hξ))) := by
  have hfix :
      heatFluxFamilyOp a ν α₀ q_star ξ_max hcoeff hα₀ hξ_max ξ hξ
          (heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ hξ) =
        heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ hξ := by
    rw [heatFluxFamilySol_def]
    exact (contractingWith_heatFluxFamilyOp hcoeff ha hν hα₀ hξ_max hq
      heps_max hξ).fixedPoint_isFixedPt
  have hpt := congrArg (fun f : C(Icc α₀ ξ_max, ℝ) ↦ f ⟨η, hη⟩) hfix
  simpa only [heatFluxFamilyOp_apply] using hpt.symm

/-- Explicit distance estimate between `heatFluxFamilySol` at two parameters `ξ₁, ξ₂`. -/
theorem dist_heatFluxFamilySol_le {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    {a ν α₀ q_star ξ_max ξ₁ ξ₂ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hq : 0 ≤ q_star)
    (heps_max : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max < 1)
    (h₁ : ξ₁ ∈ Icc α₀ ξ_max) (h₂ : ξ₂ ∈ Icc α₀ ξ_max) :
    dist (heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ₁ h₁)
        (heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ₂ h₂) ≤
      2 * q_star * (α₀ ^ ν / L_m) * |∫ s in ξ₁..ξ₂, s ^ (-ν)| /
        (1 - epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max) := by
  rw [heatFluxFamilySol_def, heatFluxFamilySol_def]
  exact (contractingWith_heatFluxFamilyOp hcoeff ha hν hα₀ hξ_max hq
      heps_max h₁).fixedPoint_lipschitz_in_map
    (contractingWith_heatFluxFamilyOp hcoeff ha hν hα₀ hξ_max hq heps_max h₂)
    fun u ↦ dist_heatFluxFamilyOp_le hcoeff ha hν hα₀ hξ_max hq h₁ h₂ u

/-- Continuity on `Icc α₀ ξ_max` of any family `F : ℝ → C(Icc α₀ ξ_max, ℝ)` agreeing with
`heatFluxFamilySol` on `Icc α₀ ξ_max`. -/
theorem continuousOn_heatFluxFamilySol {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar : ℝ} {a ν α₀ q_star ξ_max : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hq : 0 ≤ q_star)
    (heps_max : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max < 1)
    {F : ℝ → C(Icc α₀ ξ_max, ℝ)}
    (hF : ∀ ξ (hξ : ξ ∈ Icc α₀ ξ_max),
      F ξ = heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ hξ) :
    ContinuousOn F (Icc α₀ ξ_max) := by
  intro ξ₀ hξ₀
  have h1ν : 0 < 1 - epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max := sub_pos.mpr heps_max
  have hrpow_cont : ContinuousOn (fun ξ : ℝ ↦ ξ ^ (1 - ν)) (Icc α₀ ξ_max) :=
    continuousOn_id.rpow_const fun ξ hξ ↦ Or.inl (hα₀.trans_le hξ.1).ne'
  let C_lip : ℝ :=
    2 * q_star * (α₀ ^ ν / L_m) /
      ((1 - ν) * (1 - epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max))
  have h_tend_rpow : Tendsto (fun ξ ↦ C_lip * |ξ ^ (1 - ν) - ξ₀ ^ (1 - ν)|)
      (𝓝[Icc α₀ ξ_max] ξ₀) (𝓝 0) := by
    have hsub : Tendsto (fun ξ ↦ C_lip * |ξ ^ (1 - ν) - ξ₀ ^ (1 - ν)|)
        (𝓝[Icc α₀ ξ_max] ξ₀) (𝓝 (C_lip * |ξ₀ ^ (1 - ν) - ξ₀ ^ (1 - ν)|)) :=
      ((hrpow_cont ξ₀ hξ₀).sub tendsto_const_nhds).abs.const_mul C_lip
    simpa only [sub_self, abs_zero, mul_zero] using hsub
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' ?_ ?_ h_tend_rpow)
  · exact Eventually.of_forall fun _ ↦ dist_nonneg
  · filter_upwards [self_mem_nhdsWithin] with ξ hξ
    rw [hF ξ hξ, hF ξ₀ hξ₀]
    have hdist := dist_heatFluxFamilySol_le hcoeff ha hν hα₀ hξ_max hq heps_max hξ hξ₀
    have hint : |∫ s in ξ..ξ₀, s ^ (-ν)| = |ξ₀ ^ (1 - ν) - ξ ^ (1 - ν)| / (1 - ν) := by
      rw [integral_rpow (Or.inl (by linarith : -1 < -ν)), show -ν + 1 = 1 - ν by ring,
        abs_div, abs_of_pos (by linarith : 0 < 1 - ν)]
    rw [hint, abs_sub_comm (ξ₀ ^ (1 - ν)) (ξ ^ (1 - ν))] at hdist
    refine hdist.trans (le_of_eq ?_)
    dsimp only [C_lip]
    field_simp [(by linarith : 1 - ν ≠ 0), h1ν.ne']

/-- The restriction of `heatFluxFamilySol` to `Icc α₀ ξ` coincides with `heatFluxSol` on
`Icc α₀ ξ`. -/
theorem eqOn_heatFluxSol_heatFluxFamilySol {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar : ℝ} {a ν α₀ q_star ξ_max ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hq : 0 ≤ q_star)
    (heps_max : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max < 1)
    (hξ : ξ ∈ Icc α₀ ξ_max)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1) :
    EqOn
      (clampExtend hξ.1 (heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ.1 hq heps))
      (clampExtend hξ_max
        (heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ hξ))
      (Icc α₀ ξ) := by
  let u_fam := heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ hξ
  let incl : C(Icc α₀ ξ, Icc α₀ ξ_max) :=
    ⟨fun x ↦ ⟨x.1, x.2.1, x.2.2.trans hξ.2⟩, continuous_subtype_val.subtype_mk _⟩
  let u_res : C(Icc α₀ ξ, ℝ) := u_fam.comp incl
  have h_eqon : EqOn (clampExtend hξ_max u_fam) (clampExtend hξ.1 u_res) (Icc α₀ ξ) := by
    intro s hs
    have hs_max : s ∈ Icc α₀ ξ_max := ⟨hs.1, hs.2.trans hξ.2⟩
    rw [clampExtend_apply_mem hξ_max u_fam hs_max, clampExtend_apply_mem hξ.1 u_res hs]
    rfl
  have hu_sol : u_res = heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ.1 hq heps := by
    refine heatFluxSol_unique hcoeff ha hν hα₀ hξ.1 hq heps fun η hη ↦ ?_
    have hη_max : η ∈ Icc α₀ ξ_max := ⟨hη.1, hη.2.trans hξ.2⟩
    have hspec := heatFluxFamilySol_spec hcoeff ha hν hα₀ hξ_max hq heps_max hξ hη_max
    change u_fam ⟨η, hη_max⟩ = _ at hspec
    have hmin : min η ξ = η := min_eq_left hη.2
    have hphi_ξ : tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max u_fam) =
        tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ.1 u_res) :=
      tirskiiPhi_congrOn hξ.1 h_eqon
    have hphi_η : tirskiiPhi L_star N_star a ν α₀ η (clampExtend hξ_max u_fam) =
        tirskiiPhi L_star N_star a ν α₀ η (clampExtend hξ.1 u_res) :=
      tirskiiPhi_congrOn hη.1 (h_eqon.mono (Icc_subset_Icc le_rfl hη.2))
    rw [hmin, hphi_ξ, hphi_η] at hspec
    exact hspec
  intro s hs
  rw [← hu_sol]
  exact (h_eqon hs).symm

/-- Melting-front equation left-hand side `\phi(\xi)` (`\eqref{39}`, repaired with `M L^*(0)` in
the denominator) evaluated at the unique fixed point `heatFluxSol`. -/
noncomputable def heatFluxPhiMap {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ q_star M : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hq : 0 ≤ q_star)
    (ξ : ℝ) (hξ : α₀ ≤ ξ)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1) : ℝ :=
  q_star * α₀ ^ ν *
    tirskiiE L_star N_star a α₀ ξ
      (clampExtend hξ (heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ hq heps)) /
    (M * L_star 0)

/-- Definitional formula for `heatFluxPhiMap`. -/
theorem heatFluxPhiMap_def {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ q_star M : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hq : 0 ≤ q_star)
    (ξ : ℝ) (hξ : α₀ ≤ ξ)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1) :
    heatFluxPhiMap a ν α₀ q_star M hcoeff ha hν hα₀ hq ξ hξ heps =
      q_star * α₀ ^ ν *
        tirskiiE L_star N_star a α₀ ξ
          (clampExtend hξ (heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ hq heps)) /
        (M * L_star 0) := rfl

/-- Continuity on `Icc α₀ ξ_max` of any function `φ : ℝ → ℝ` agreeing with `heatFluxPhiMap`
on `Icc α₀ ξ_max`. -/
theorem continuousOn_heatFluxPhiMap {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    {a ν α₀ q_star : ℝ} (M : ℝ) {ξ_max : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hq : 0 ≤ q_star)
    (hξ_max : α₀ ≤ ξ_max)
    (heps_max : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max < 1)
    {φ : ℝ → ℝ}
    (hφ : ∀ ξ (hξ : α₀ ≤ ξ), ξ ≤ ξ_max →
      ∀ (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1),
        φ ξ = heatFluxPhiMap a ν α₀ q_star M hcoeff ha hν hα₀ hq ξ hξ heps) :
    ContinuousOn φ (Icc α₀ ξ_max) := by
  classical
  let F : ℝ → C(Icc α₀ ξ_max, ℝ) := fun ξ ↦
    if h : ξ ∈ Icc α₀ ξ_max then
      heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ h
    else 0
  have hF_eq : ∀ ξ (hξ : ξ ∈ Icc α₀ ξ_max),
      F ξ = heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ hξ :=
    fun ξ hξ ↦ dite_eq_left hξ
  have hF_cont : ContinuousOn F (Icc α₀ ξ_max) :=
    continuousOn_heatFluxFamilySol hcoeff ha hν hα₀ hξ_max hq heps_max hF_eq
  let ψ : ℝ → ℝ := fun ξ ↦
    q_star * α₀ ^ ν * tirskiiE L_star N_star a α₀ ξ (clampExtend hξ_max (F ξ)) / (M * L_star 0)
  have hψ_cont : ContinuousOn ψ (Icc α₀ ξ_max) := by
    refine ((continuousOn_const.mul ?_).div_const (M * L_star 0))
    intro ξ₀ hξ₀
    let U₀ := clampExtend hξ_max (F ξ₀)
    have hE_cont : ContinuousOn (fun ξ ↦ tirskiiE L_star N_star a α₀ ξ U₀) (Icc α₀ ξ_max) :=
      continuousOn_tirskiiE hcoeff hξ_max (continuous_clampExtend hξ_max (F ξ₀)).continuousOn
    let K_E : ℝ := 1 / (a * L_m) * (N_bar + N_M * L_bar / L_m) * (ξ_max ^ 2 - α₀ ^ 2)
    have h_tend_bound : Tendsto
        (fun ξ ↦ K_E * dist (F ξ) (F ξ₀) +
          dist (tirskiiE L_star N_star a α₀ ξ U₀) (tirskiiE L_star N_star a α₀ ξ₀ U₀))
        (𝓝[Icc α₀ ξ_max] ξ₀) (𝓝 0) := by
      have h1 : Tendsto (fun ξ ↦ K_E * dist (F ξ) (F ξ₀)) (𝓝[Icc α₀ ξ_max] ξ₀) (𝓝 0) := by
        simpa only [mul_zero] using
          ((tendsto_iff_dist_tendsto_zero.mp (hF_cont ξ₀ hξ₀)).const_mul K_E)
      have h2 : Tendsto
          (fun ξ ↦ dist (tirskiiE L_star N_star a α₀ ξ U₀) (tirskiiE L_star N_star a α₀ ξ₀ U₀))
          (𝓝[Icc α₀ ξ_max] ξ₀) (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp (hE_cont ξ₀ hξ₀)
      simpa only [add_zero] using h1.add h2
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' ?_ ?_ h_tend_bound)
    · exact Eventually.of_forall fun _ ↦ dist_nonneg
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have h_tri :
          dist (tirskiiE L_star N_star a α₀ ξ (clampExtend hξ_max (F ξ)))
              (tirskiiE L_star N_star a α₀ ξ₀ U₀) ≤
            dist (tirskiiE L_star N_star a α₀ ξ (clampExtend hξ_max (F ξ)))
                (tirskiiE L_star N_star a α₀ ξ U₀) +
              dist (tirskiiE L_star N_star a α₀ ξ U₀) (tirskiiE L_star N_star a α₀ ξ₀ U₀) :=
        dist_triangle _ _ _
      have h_lip := abs_tirskiiE_sub_le_C hcoeff ha hα₀.le hξ_max hξ (F ξ) (F ξ₀)
      have h_sq : ξ ^ 2 - α₀ ^ 2 ≤ ξ_max ^ 2 - α₀ ^ 2 := by nlinarith [hξ.1, hξ.2]
      have h_lip2 :
          dist (tirskiiE L_star N_star a α₀ ξ (clampExtend hξ_max (F ξ)))
              (tirskiiE L_star N_star a α₀ ξ U₀) ≤ K_E * dist (F ξ) (F ξ₀) := by
        rw [Real.dist_eq, dist_eq_norm]
        refine h_lip.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact mul_le_mul_of_nonneg_left h_sq
          (mul_nonneg (div_nonneg zero_le_one (mul_pos ha hcoeff.L_m_pos).le)
            (add_nonneg hcoeff.N_bar_nonneg
              (div_nonneg (mul_nonneg hcoeff.N_M_pos.le hcoeff.L_bar_nonneg) hcoeff.L_m_pos.le)))
      exact h_tri.trans (add_le_add h_lip2 le_rfl)
  refine hψ_cont.congr fun ξ hξ ↦ ?_
  have heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1 := by
    have hmono := phiTilde_mono hξ.1 hξ.2 hα₀ hν ha hcoeff.L_m_pos hcoeff.L_bar_nonneg
      hcoeff.N_M_pos hcoeff.N_bar_nonneg
    calc
      epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ
          = 2 * q_star * phiTilde a ν L_m L_bar N_M N_bar α₀ ξ := epsHeatFlux_def ..
      _ ≤ 2 * q_star * phiTilde a ν L_m L_bar N_M N_bar α₀ ξ_max :=
          mul_le_mul_of_nonneg_left hmono (mul_nonneg zero_le_two hq)
      _ = epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max := (epsHeatFlux_def ..).symm
      _ < 1 := heps_max
  rw [hφ ξ hξ.1 hξ.2 heps, heatFluxPhiMap_def]
  dsimp only [ψ]
  rw [hF_eq ξ hξ]
  have hE_eq :
      tirskiiE L_star N_star a α₀ ξ
          (clampExtend hξ.1 (heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ.1 hq heps)) =
        tirskiiE L_star N_star a α₀ ξ
          (clampExtend hξ_max
            (heatFluxFamilySol a ν α₀ q_star ξ_max hcoeff ha hν hα₀ hξ_max hq heps_max ξ hξ)) :=
    tirskiiE_congrOn hξ.1
      (eqOn_heatFluxSol_heatFluxFamilySol hcoeff ha hν hα₀ hξ_max hq heps_max hξ heps)
  rw [hE_eq]

end ParametricContinuity

/-! ### 3. Envelope Bounds, Melting-Front Roots, and PDE Existence -/

section HeatFluxExistence

/-- Lower envelope bound `phiLower ... ξ ≤ heatFluxPhiMap ... ξ` (`\eqref{40}`). -/
theorem phiLower_le_heatFluxPhiMap {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    {a ν α₀ q_star M ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hq : 0 ≤ q_star) (hM : 0 < M)
    (hξ : α₀ ≤ ξ) (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1) :
    phiLower (q_star * α₀ ^ ν / (M * L_star 0)) a N_M L_m α₀ ξ ≤
      heatFluxPhiMap a ν α₀ q_star M hcoeff ha hν hα₀ hq ξ hξ heps := by
  rw [phiLower_def, heatFluxPhiMap_def, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_tirskiiE hcoeff ha hα₀.le hξ)
      (mul_nonneg hq (Real.rpow_nonneg hα₀.le ν)))
    (mul_pos hM (hcoeff.L_pos 0)).le

/-- Upper envelope bound `heatFluxPhiMap ... ξ ≤ phiUpper ... ξ` (`\eqref{40}`). -/
theorem heatFluxPhiMap_le_phiUpper {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}
    {a ν α₀ q_star M ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hq : 0 ≤ q_star) (hM : 0 < M)
    (hξ : α₀ ≤ ξ) (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1) :
    heatFluxPhiMap a ν α₀ q_star M hcoeff ha hν hα₀ hq ξ hξ heps ≤
      phiUpper (q_star * α₀ ^ ν / (M * L_star 0)) a N_m L_M α₀ ξ := by
  have hu : ContinuousOn
      (clampExtend hξ (heatFluxSol a ν α₀ q_star ξ hcoeff ha hν hα₀ hξ hq heps))
      (Icc α₀ ξ) :=
    (continuous_clampExtend hξ _).continuousOn
  rw [phiUpper_def, heatFluxPhiMap_def, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tirskiiE_le hcoeff ha hα₀.le hξ hu)
      (mul_nonneg hq (Real.rpow_nonneg hα₀.le ν)))
    (mul_pos hM (hcoeff.L_pos 0)).le

private theorem exists_heatFlux_meltingRoot_between {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ q_star M C₀ ξ₁ ξ₂ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hq : 0 ≤ q_star) (hM : 0 < M)
    (hC₀ : C₀ = q_star * α₀ ^ ν / (M * L_star 0))
    (h1_gt : α₀ < ξ₁) (h12 : ξ₁ ≤ ξ₂)
    (heps₂ : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ₂ < 1)
    (heq₁ : phiLower C₀ a N_M L_m α₀ ξ₁ = ξ₁ ^ (ν + 1))
    (heq₂ : phiUpper C₀ a N_m L_M α₀ ξ₂ = ξ₂ ^ (ν + 1)) :
    ∃ ξ_bar, ξ₁ ≤ ξ_bar ∧ ξ_bar ≤ ξ₂ ∧
      ∃ (hξ_bar : α₀ ≤ ξ_bar)
        (heps_bar : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_bar < 1),
        heatFluxPhiMap a ν α₀ q_star M hcoeff ha hν hα₀ hq ξ_bar hξ_bar heps_bar =
          ξ_bar ^ (ν + 1) := by
  classical
  have hξ₂_ge : α₀ ≤ ξ₂ := h1_gt.le.trans h12
  let phi_fn : ℝ → ℝ := fun ξ ↦
    if h : α₀ ≤ ξ ∧ epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1 then
      heatFluxPhiMap a ν α₀ q_star M hcoeff ha hν hα₀ hq ξ h.1 h.2
    else 0
  let g : ℝ → ℝ := fun ξ ↦ phi_fn ξ - ξ ^ (ν + 1)
  have h_eps_icc : ∀ ξ ∈ Icc α₀ ξ₂, epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1 := by
    intro ξ hξ
    have hmono := phiTilde_mono hξ.1 hξ.2 hα₀ hν ha hcoeff.L_m_pos hcoeff.L_bar_nonneg
      hcoeff.N_M_pos hcoeff.N_bar_nonneg
    calc
      epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ
          = 2 * q_star * phiTilde a ν L_m L_bar N_M N_bar α₀ ξ := epsHeatFlux_def ..
      _ ≤ 2 * q_star * phiTilde a ν L_m L_bar N_M N_bar α₀ ξ₂ :=
          mul_le_mul_of_nonneg_left hmono (mul_nonneg zero_le_two hq)
      _ = epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ₂ := (epsHeatFlux_def ..).symm
      _ < 1 := heps₂
  have hg_eq : ∀ ξ ∈ Icc α₀ ξ₂, ∀ (hξ : α₀ ≤ ξ)
      (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1),
      g ξ = heatFluxPhiMap a ν α₀ q_star M hcoeff ha hν hα₀ hq ξ hξ heps - ξ ^ (ν + 1) := by
    intro ξ _ hξ heps
    dsimp only [g, phi_fn]
    rw [dite_eq_left ⟨hξ, heps⟩]
  have hphi_cont : ContinuousOn phi_fn (Icc α₀ ξ₂) := by
    refine continuousOn_heatFluxPhiMap M hcoeff ha hν hα₀ hq hξ₂_ge heps₂ fun ξ hξ _ heps ↦ ?_
    exact dite_eq_left ⟨hξ, heps⟩
  have hrpow_cont : ContinuousOn (fun ξ : ℝ ↦ ξ ^ (ν + 1)) (Icc α₀ ξ₂) :=
    continuousOn_id.rpow_const fun ξ hξ ↦ Or.inl (hα₀.trans_le hξ.1).ne'
  have hg_cont : ContinuousOn g (Icc ξ₁ ξ₂) :=
    (hphi_cont.sub hrpow_cont).mono (Icc_subset_Icc h1_gt.le le_rfl)
  have h1_mem : ξ₁ ∈ Icc α₀ ξ₂ := ⟨h1_gt.le, h12⟩
  have h2_mem : ξ₂ ∈ Icc α₀ ξ₂ := ⟨hξ₂_ge, le_rfl⟩
  have hg₁ : 0 ≤ g ξ₁ := by
    rw [hg_eq ξ₁ h1_mem h1_gt.le (h_eps_icc ξ₁ h1_mem), sub_nonneg, ← heq₁, hC₀]
    exact phiLower_le_heatFluxPhiMap hcoeff ha hν hα₀ hq hM h1_gt.le (h_eps_icc ξ₁ h1_mem)
  have hg₂ : g ξ₂ ≤ 0 := by
    rw [hg_eq ξ₂ h2_mem hξ₂_ge heps₂, sub_nonpos, ← heq₂, hC₀]
    exact heatFluxPhiMap_le_phiUpper hcoeff ha hν hα₀ hq hM hξ₂_ge heps₂
  obtain ⟨ξ_bar, hbar_mem, hbar_eq⟩ := intermediate_value_Icc' h12 hg_cont ⟨hg₂, hg₁⟩
  have hbar_icc : ξ_bar ∈ Icc α₀ ξ₂ := ⟨h1_gt.le.trans hbar_mem.1, hbar_mem.2⟩
  have hbar_eps := h_eps_icc ξ_bar hbar_icc
  refine ⟨ξ_bar, hbar_mem.1, hbar_mem.2, hbar_icc.1, hbar_eps, ?_⟩
  rw [hg_eq ξ_bar hbar_icc hbar_icc.1 hbar_eps] at hbar_eq
  exact sub_eq_zero.mp hbar_eq

/-- Existence of a melting-front root `\bar{\xi} \in [\xi_1, \xi_2] \subset (\alpha_0, \xi_{\max})`
solving `heatFluxPhiMap ... \bar{\xi} = \bar{\xi}^{\nu + 1}` for any upper contraction bound
`\xi_{\max}` with `epsHeatFlux ... \alpha_0 \xi_{\max} < 1` (covering also `L_bar = 0, N_bar = 0`).
-/
theorem exists_heatFlux_meltingRoot_of_contraction {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ q_star M C₀ ξ_max : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν₀ : 0 ≤ ν) (hν : ν < 1) (hα₀ : 0 < α₀) (hq : 0 < q_star) (hM : 0 < M)
    (hC₀ : C₀ = q_star * α₀ ^ ν / (M * L_star 0)) (hξ_max : α₀ < ξ_max)
    (heps_max : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max < 1)
    (h_low : α₀ ^ (ν + 1) < C₀)
    (h_high : phiUpper C₀ a N_m L_M α₀ ξ_max < ξ_max ^ (ν + 1)) :
    ∃ ξ₁ ξ₂ ξ_bar, α₀ < ξ₁ ∧ ξ₁ ≤ ξ_bar ∧ ξ_bar ≤ ξ₂ ∧ ξ₂ < ξ_max ∧
      phiLower C₀ a N_M L_m α₀ ξ₁ = ξ₁ ^ (ν + 1) ∧
      phiUpper C₀ a N_m L_M α₀ ξ₂ = ξ₂ ^ (ν + 1) ∧
      ∃ (hξ_bar : α₀ ≤ ξ_bar)
        (heps_bar : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_bar < 1),
        heatFluxPhiMap a ν α₀ q_star M hcoeff ha hν hα₀ hq.le ξ_bar hξ_bar heps_bar =
          ξ_bar ^ (ν + 1) := by
  have hC₀_pos : 0 < C₀ := by
    rw [hC₀]
    exact div_pos (mul_pos hq (Real.rpow_pos_of_pos hα₀ ν)) (mul_pos hM (hcoeff.L_pos 0))
  obtain ⟨ξ₁, ξ₂, h1_lo, h12, h2_hi, heq₁, heq₂⟩ :=
    exists_roots_phiLower_phiUpper hC₀_pos ha hcoeff.N_m_pos hcoeff.N_m_le_N_M hcoeff.L_m_pos
      hcoeff.L_m_le_L_M hα₀ (by linarith : -1 < ν) hξ_max h_low h_high
  have heps₂ : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ₂ < 1 := by
    have hmono := phiTilde_mono (h1_lo.le.trans h12) h2_hi.le hα₀ hν ha hcoeff.L_m_pos
      hcoeff.L_bar_nonneg hcoeff.N_M_pos hcoeff.N_bar_nonneg
    calc
      epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ₂
          = 2 * q_star * phiTilde a ν L_m L_bar N_M N_bar α₀ ξ₂ := epsHeatFlux_def ..
      _ ≤ 2 * q_star * phiTilde a ν L_m L_bar N_M N_bar α₀ ξ_max :=
          mul_le_mul_of_nonneg_left hmono (mul_nonneg zero_le_two hq.le)
      _ = epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max := (epsHeatFlux_def ..).symm
      _ < 1 := heps_max
  obtain ⟨ξ_bar, hbar₁, hbar₂, hξ_bar, heps_bar, heq_bar⟩ :=
    exists_heatFlux_meltingRoot_between hcoeff ha hν hα₀ hq.le hM hC₀ h1_lo h12 heps₂ heq₁ heq₂
  exact ⟨ξ₁, ξ₂, ξ_bar, h1_lo, hbar₁, hbar₂, h2_hi, heq₁, heq₂, hξ_bar, heps_bar, heq_bar⟩

/-- Existence of a melting-front root `\bar{\xi} \in [\xi_1, \xi_2] \subset (\alpha_0, \xi^*)`
solving `heatFluxPhiMap ... \bar{\xi} = \bar{\xi}^{\nu + 1}` below the contraction threshold
`\xi^*` where `epsHeatFlux ... \alpha_0 \xi^* = 1` (repaired version). -/
theorem exists_heatFlux_meltingRoot {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ q_star M C₀ ξ_star : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν₀ : 0 ≤ ν) (hν : ν < 1) (hα₀ : 0 < α₀) (hq : 0 < q_star) (hM : 0 < M)
    (hC₀ : C₀ = q_star * α₀ ^ ν / (M * L_star 0))
    (h_pos : 0 < L_bar ∨ 0 < N_bar) (hξ_star : α₀ < ξ_star)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_star = 1)
    (h_low : α₀ ^ (ν + 1) < C₀)
    (h_high : phiUpper C₀ a N_m L_M α₀ ξ_star < ξ_star ^ (ν + 1)) :
    ∃ ξ₁ ξ₂ ξ_bar, α₀ < ξ₁ ∧ ξ₁ ≤ ξ_bar ∧ ξ_bar ≤ ξ₂ ∧ ξ₂ < ξ_star ∧
      phiLower C₀ a N_M L_m α₀ ξ₁ = ξ₁ ^ (ν + 1) ∧
      phiUpper C₀ a N_m L_M α₀ ξ₂ = ξ₂ ^ (ν + 1) ∧
      ∃ (hξ_bar : α₀ ≤ ξ_bar)
        (heps_bar : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_bar < 1),
        heatFluxPhiMap a ν α₀ q_star M hcoeff ha hν hα₀ hq.le ξ_bar hξ_bar heps_bar =
          ξ_bar ^ (ν + 1) := by
  have hC₀_pos : 0 < C₀ := by
    rw [hC₀]
    exact div_pos (mul_pos hq (Real.rpow_pos_of_pos hα₀ ν)) (mul_pos hM (hcoeff.L_pos 0))
  obtain ⟨ξ₁, ξ₂, h1_lo, h12, h2_hi, heq₁, heq₂⟩ :=
    exists_roots_phiLower_phiUpper hC₀_pos ha hcoeff.N_m_pos hcoeff.N_m_le_N_M hcoeff.L_m_pos
      hcoeff.L_m_le_L_M hα₀ (by linarith : -1 < ν) hξ_star h_low h_high
  have heps₂ : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ₂ < 1 :=
    epsHeatFlux_lt_one_of_lt_xiStar ha hν hα₀ hcoeff.L_m_pos hcoeff.L_bar_nonneg hcoeff.N_M_pos
      hcoeff.N_bar_nonneg h_pos hq hξ_star heps (h1_lo.le.trans h12) h2_hi
  obtain ⟨ξ_bar, hbar₁, hbar₂, hξ_bar, heps_bar, heq_bar⟩ :=
    exists_heatFlux_meltingRoot_between hcoeff ha hν hα₀ hq.le hM hC₀ h1_lo h12 heps₂ heq₁ heq₂
  exact ⟨ξ₁, ξ₂, ξ_bar, h1_lo, hbar₁, hbar₂, h2_hi, heq₁, heq₂, hξ_bar, heps_bar, heq_bar⟩

private theorem isHeatFluxStefanSol_of_meltingRoot {c ρ lam : ℝ → ℝ}
    {ν α₀ θ_m l_m γ_m P₀ lam₀ c₀ ρ₀ a L_m L_M L_bar N_m N_M N_bar q_star M ξ_bar : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz
      (dimlessThermalCond lam lam₀ θ_m θ_m)
      (dimlessHeatCap c ρ c₀ ρ₀ θ_m θ_m) L_m L_M L_bar N_m N_M N_bar)
    (ha_pos : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hθm : θ_m ≠ 0) (hlam₀ : 0 < lam₀)
    (hc₀ : c₀ ≠ 0) (hρ₀ : ρ₀ ≠ 0) (ha : a = lam₀ / (c₀ * ρ₀))
    (hq_nonneg : 0 ≤ q_star) (hM_ne : M ≠ 0)
    (hq : q_star = P₀ * Real.exp (-α₀ ^ 2) / (lam₀ * θ_m * Real.sqrt Real.pi))
    (hM : M = 2 * l_m * γ_m / (θ_m * lam θ_m))
    (hξ_gt : α₀ < ξ_bar)
    (heps_bar : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_bar < 1)
    (hroot : heatFluxPhiMap a ν α₀ q_star M hcoeff ha_pos hν hα₀ hq_nonneg ξ_bar hξ_gt.le heps_bar =
      ξ_bar ^ (ν + 1)) :
    ∃ u₂, Continuous u₂ ∧
      IsHeatFluxODEBVP
        (dimlessThermalCond lam lam₀ θ_m θ_m)
        (dimlessHeatCap c ρ c₀ ρ₀ θ_m θ_m)
        a ν α₀ q_star M ξ_bar u₂ ∧
      IsHeatFluxStefanSol c ρ lam ν α₀ θ_m l_m γ_m P₀
        (fun z t ↦ θ_m * (u₂ (similarityVar z t) + 1))
        (fun t ↦ 2 * ξ_bar * Real.sqrt t) := by
  let L_star := dimlessThermalCond lam lam₀ θ_m θ_m
  let N_star := dimlessHeatCap c ρ c₀ ρ₀ θ_m θ_m
  let u_sol := heatFluxSol a ν α₀ q_star ξ_bar hcoeff ha_pos hν hα₀ hξ_gt.le hq_nonneg heps_bar
  let u₂ : ℝ → ℝ := clampExtend hξ_gt.le u_sol
  have hu_cont : Continuous u₂ := continuous_clampExtend hξ_gt.le u_sol
  have hu_int : ∀ η ∈ Icc α₀ ξ_bar,
      u₂ η = q_star * (tirskiiPhi L_star N_star a ν α₀ ξ_bar u₂ -
        tirskiiPhi L_star N_star a ν α₀ η u₂) := fun η hη ↦ by
    dsimp only [u₂]
    rw [clampExtend_apply_mem hξ_gt.le u_sol hη]
    exact heatFluxSol_spec hcoeff ha_pos hν hα₀ hξ_gt.le hq_nonneg heps_bar hη
  have hroot_E : q_star * α₀ ^ ν * tirskiiE L_star N_star a α₀ ξ_bar u₂ / (M * L_star 0) =
      ξ_bar ^ (ν + 1) := by
    rw [← heatFluxPhiMap_def a ν α₀ q_star M hcoeff ha_pos hν hα₀ hq_nonneg ξ_bar hξ_gt.le heps_bar]
    exact hroot
  have hode : IsHeatFluxODEBVP L_star N_star a ν α₀ q_star M ξ_bar u₂ :=
    (isHeatFluxODEBVP_iff_integral hcoeff hα₀ hξ_gt ha_pos hM_ne hu_cont.continuousOn).mpr
      ⟨hu_int, hroot_E⟩
  have hL0 : L_star 0 ≠ 0 := (hcoeff.L_pos 0).ne'
  have hlam : lam θ_m ≠ 0 := by
    intro hzero
    apply hL0
    dsimp only [L_star]
    rw [dimlessThermalCond_def, mul_zero, add_zero, hzero, zero_div]
  have hpde := isHeatFluxStefanSol_of_odeBVP hα₀ ha_pos hθm hlam₀.ne' hc₀ hρ₀ ha hlam hq hM hode
  exact ⟨u₂, hu_cont, hode, hpde⟩

private theorem heatFlux_params_pos {c ρ lam : ℝ → ℝ}
    {α₀ θ_m l_m γ_m P₀ lam₀ c₀ ρ₀ a L_m L_M L_bar N_m N_M N_bar q_star M : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz
      (dimlessThermalCond lam lam₀ θ_m θ_m)
      (dimlessHeatCap c ρ c₀ ρ₀ θ_m θ_m) L_m L_M L_bar N_m N_M N_bar)
    (hθm : 0 < θ_m) (hl_m : 0 < l_m) (hγ_m : 0 < γ_m) (hP₀ : 0 < P₀)
    (hlam₀ : 0 < lam₀) (hc₀ : 0 < c₀) (hρ₀ : 0 < ρ₀)
    (ha : a = lam₀ / (c₀ * ρ₀))
    (hq : q_star = P₀ * Real.exp (-α₀ ^ 2) / (lam₀ * θ_m * Real.sqrt Real.pi))
    (hM : M = 2 * l_m * γ_m / (θ_m * lam θ_m)) :
    0 < a ∧ 0 < q_star ∧ 0 < M := by
  have ha_pos : 0 < a := by rw [ha]; exact div_pos hlam₀ (mul_pos hc₀ hρ₀)
  have hq_pos : 0 < q_star := by
    rw [hq]
    exact div_pos (mul_pos hP₀ (Real.exp_pos _))
      (mul_pos (mul_pos hlam₀ hθm) (Real.sqrt_pos.mpr Real.pi_pos))
  have hlam_pos : 0 < lam θ_m := by
    have hL0 := hcoeff.L_pos 0
    rw [dimlessThermalCond_def, mul_zero, add_zero] at hL0
    exact (div_pos_iff_of_pos_right hlam₀).mp hL0
  have hM_pos : 0 < M := by
    rw [hM]
    exact div_pos (mul_pos (mul_pos zero_lt_two hl_m) hγ_m) (mul_pos hθm hlam_pos)
  exact ⟨ha_pos, hq_pos, hM_pos⟩

/-- Existence of a classical similarity solution to the nonlinear one-phase generalized Stefan
problem with prescribed heat flux (`\eqref{10}`–`\eqref{14}`, `\eqref{45}`–`\eqref{46}`, repaired)
for any contraction bound `\xi_{\max} > \alpha_0` with `epsHeatFlux ... \alpha_0 \xi_{\max} < 1`
(including the constant-coefficient case `L_bar = 0, N_bar = 0`). -/
theorem exists_isHeatFluxStefanSol_of_contraction {c ρ lam : ℝ → ℝ}
    {ν α₀ θ_m l_m γ_m P₀ lam₀ c₀ ρ₀ a L_m L_M L_bar N_m N_M N_bar ξ_max q_star M C₀ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz
      (dimlessThermalCond lam lam₀ θ_m θ_m)
      (dimlessHeatCap c ρ c₀ ρ₀ θ_m θ_m) L_m L_M L_bar N_m N_M N_bar)
    (hν₀ : 0 ≤ ν) (hν : ν < 1) (hα₀ : 0 < α₀) (hθm : 0 < θ_m)
    (hl_m : 0 < l_m) (hγ_m : 0 < γ_m) (hP₀ : 0 < P₀)
    (hlam₀ : 0 < lam₀) (hc₀ : 0 < c₀) (hρ₀ : 0 < ρ₀)
    (ha : a = lam₀ / (c₀ * ρ₀))
    (hq : q_star = P₀ * Real.exp (-α₀ ^ 2) / (lam₀ * θ_m * Real.sqrt Real.pi))
    (hM : M = 2 * l_m * γ_m / (θ_m * lam θ_m))
    (hC₀ : C₀ = q_star * α₀ ^ ν / (M * dimlessThermalCond lam lam₀ θ_m θ_m 0))
    (hξ_max : α₀ < ξ_max)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_max < 1)
    (h_low : α₀ ^ (ν + 1) < C₀)
    (h_high : phiUpper C₀ a N_m L_M α₀ ξ_max < ξ_max ^ (ν + 1)) :
    ∃ ξ_bar u₂, α₀ < ξ_bar ∧ ξ_bar < ξ_max ∧ Continuous u₂ ∧
      IsHeatFluxODEBVP
        (dimlessThermalCond lam lam₀ θ_m θ_m)
        (dimlessHeatCap c ρ c₀ ρ₀ θ_m θ_m)
        a ν α₀ q_star M ξ_bar u₂ ∧
      IsHeatFluxStefanSol c ρ lam ν α₀ θ_m l_m γ_m P₀
        (fun z t ↦ θ_m * (u₂ (similarityVar z t) + 1))
        (fun t ↦ 2 * ξ_bar * Real.sqrt t) := by
  obtain ⟨ha_pos, hq_pos, hM_pos⟩ :=
    heatFlux_params_pos hcoeff hθm hl_m hγ_m hP₀ hlam₀ hc₀ hρ₀ ha hq hM
  obtain ⟨ξ₁, ξ₂, ξ_bar, h1_lo, hbar₁, hbar₂, h2_hi, _, _, _, heps_bar, hroot⟩ :=
    exists_heatFlux_meltingRoot_of_contraction hcoeff ha_pos hν₀ hν hα₀ hq_pos hM_pos hC₀
      hξ_max heps h_low h_high
  have hξ_gt : α₀ < ξ_bar := h1_lo.trans_le hbar₁
  have hξ_lt : ξ_bar < ξ_max := hbar₂.trans_lt h2_hi
  obtain ⟨u₂, hu_cont, hode, hpde⟩ :=
    isHeatFluxStefanSol_of_meltingRoot hcoeff ha_pos hν hα₀ hθm.ne' hlam₀ hc₀.ne' hρ₀.ne' ha
      hq_pos.le hM_pos.ne' hq hM hξ_gt heps_bar hroot
  exact ⟨ξ_bar, u₂, hξ_gt, hξ_lt, hu_cont, hode, hpde⟩

/-- Existence of a classical similarity solution to the nonlinear one-phase generalized Stefan
problem with prescribed heat flux (`\eqref{10}`–`\eqref{14}`, `\eqref{45}`–`\eqref{46}`, repaired)
below the contraction threshold `\xi^*` satisfying `epsHeatFlux ... \alpha_0 \xi^* = 1`. -/
theorem exists_isHeatFluxStefanSol {c ρ lam : ℝ → ℝ}
    {ν α₀ θ_m l_m γ_m P₀ lam₀ c₀ ρ₀ a L_m L_M L_bar N_m N_M N_bar ξ_star q_star M C₀ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz
      (dimlessThermalCond lam lam₀ θ_m θ_m)
      (dimlessHeatCap c ρ c₀ ρ₀ θ_m θ_m) L_m L_M L_bar N_m N_M N_bar)
    (hν₀ : 0 ≤ ν) (hν : ν < 1) (hα₀ : 0 < α₀) (hθm : 0 < θ_m)
    (hl_m : 0 < l_m) (hγ_m : 0 < γ_m) (hP₀ : 0 < P₀)
    (hlam₀ : 0 < lam₀) (hc₀ : 0 < c₀) (hρ₀ : 0 < ρ₀)
    (ha : a = lam₀ / (c₀ * ρ₀))
    (hq : q_star = P₀ * Real.exp (-α₀ ^ 2) / (lam₀ * θ_m * Real.sqrt Real.pi))
    (hM : M = 2 * l_m * γ_m / (θ_m * lam θ_m))
    (hC₀ : C₀ = q_star * α₀ ^ ν / (M * dimlessThermalCond lam lam₀ θ_m θ_m 0))
    (h_pos : 0 < L_bar ∨ 0 < N_bar) (hξ_star : α₀ < ξ_star)
    (heps : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_star = 1)
    (h_low : α₀ ^ (ν + 1) < C₀)
    (h_high : phiUpper C₀ a N_m L_M α₀ ξ_star < ξ_star ^ (ν + 1)) :
    ∃ ξ_bar u₂, α₀ < ξ_bar ∧ ξ_bar < ξ_star ∧ Continuous u₂ ∧
      IsHeatFluxODEBVP
        (dimlessThermalCond lam lam₀ θ_m θ_m)
        (dimlessHeatCap c ρ c₀ ρ₀ θ_m θ_m)
        a ν α₀ q_star M ξ_bar u₂ ∧
      IsHeatFluxStefanSol c ρ lam ν α₀ θ_m l_m γ_m P₀
        (fun z t ↦ θ_m * (u₂ (similarityVar z t) + 1))
        (fun t ↦ 2 * ξ_bar * Real.sqrt t) := by
  obtain ⟨ha_pos, hq_pos, hM_pos⟩ :=
    heatFlux_params_pos hcoeff hθm hl_m hγ_m hP₀ hlam₀ hc₀ hρ₀ ha hq hM
  obtain ⟨ξ₁, ξ₂, ξ_bar, h1_lo, hbar₁, hbar₂, h2_hi, _, _, _, heps_bar, hroot⟩ :=
    exists_heatFlux_meltingRoot hcoeff ha_pos hν₀ hν hα₀ hq_pos hM_pos hC₀
      h_pos hξ_star heps h_low h_high
  have hξ_gt : α₀ < ξ_bar := h1_lo.trans_le hbar₁
  have hξ_lt : ξ_bar < ξ_star := hbar₂.trans_lt h2_hi
  obtain ⟨u₂, hu_cont, hode, hpde⟩ :=
    isHeatFluxStefanSol_of_meltingRoot hcoeff ha_pos hν hα₀ hθm.ne' hlam₀ hc₀.ne' hρ₀.ne' ha
      hq_pos.le hM_pos.ne' hq hM hξ_gt heps_bar hroot
  exact ⟨ξ_bar, u₂, hξ_gt, hξ_lt, hu_cont, hode, hpde⟩

end HeatFluxExistence

end Papers.arxiv_2207_09104

end
