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
# Nonlinear One-Phase Generalized Stefan Problem: Convective Boundary Condition Existence

Fixed-point existence and uniqueness for the convective-boundary similarity integral equation,
parametric continuity of the solution family in the melting front parameter, melting-front
root existence, and full dimensional PDE solution existence for T. A. Nauryz, *Nonlinear Stefan
Problem for one-phase generalized heat equation with heat flux and convective boundary condition*
(`main.tex`, `arXiv:2207.09104`).

## Main declarations

- **Convective contraction operator and fixed point**: `Papers.arxiv_2207_09104.convectiveOp`,
  `Papers.arxiv_2207_09104.convectiveOp_def`, `Papers.arxiv_2207_09104.convectiveOp_apply`,
  `Papers.arxiv_2207_09104.contractingWith_convectiveOp`,
  `Papers.arxiv_2207_09104.convectiveSol`,
  `Papers.arxiv_2207_09104.convectiveSol_def`, `Papers.arxiv_2207_09104.convectiveSol_spec`,
  `Papers.arxiv_2207_09104.convectiveSol_unique`,
  `Papers.arxiv_2207_09104.existsUnique_convective_integralSol`,
  `Papers.arxiv_2207_09104.convectiveSol_pos`, `Papers.arxiv_2207_09104.convectiveSol_le_one`,
  `Papers.arxiv_2207_09104.clampExtend_convectiveSol_pos`,
  `Papers.arxiv_2207_09104.clampExtend_convectiveSol_le_one`.
- **Parametric continuity in the melting front**: `Papers.arxiv_2207_09104.convectiveFamilyOp`,
  `Papers.arxiv_2207_09104.convectiveFamilyOp_def`,
  `Papers.arxiv_2207_09104.convectiveFamilyOp_apply`,
  `Papers.arxiv_2207_09104.contractingWith_convectiveFamilyOp`,
  `Papers.arxiv_2207_09104.dist_convectiveFamilyOp_le`,
  `Papers.arxiv_2207_09104.convectiveFamilySol`,
  `Papers.arxiv_2207_09104.convectiveFamilySol_def`,
  `Papers.arxiv_2207_09104.convectiveFamilySol_isFixedPt`,
  `Papers.arxiv_2207_09104.continuousOn_convectiveFamilySol`,
  `Papers.arxiv_2207_09104.convectiveFamilySol_eq_convectiveSol`,
  `Papers.arxiv_2207_09104.convectivePhiMap`,
  `Papers.arxiv_2207_09104.convectivePhiMap_def`,
  `Papers.arxiv_2207_09104.convectivePhiMap_self`,
  `Papers.arxiv_2207_09104.continuousOn_convectivePhiMap`.
- **Envelope bounds and Stefan existence**: `Papers.arxiv_2207_09104.convectivePhiMap_nonneg`,
  `Papers.arxiv_2207_09104.convectivePhiMap_le_phiUpper`,
  `Papers.arxiv_2207_09104.convectivePhiMap_lt_phiUpper`,
  `Papers.arxiv_2207_09104.exists_convective_meltingRoot_of_phiUpper_root`,
  `Papers.arxiv_2207_09104.exists_convective_meltingRoot`,
  `Papers.arxiv_2207_09104.exists_convective_meltingRoot_of_xiStar`,
  `Papers.arxiv_2207_09104.exists_isConvectiveStefanSol`.

## Source correspondence

- Section 3.2 (`\eqref{e13}`): `convectiveOp`, `contractingWith_convectiveOp`,
  `convectiveSol`, `convectiveSol_spec`, `convectiveSol_unique`,
  `existsUnique_convective_integralSol`.
- Section 3.2 (`\eqref{e15}`–`\eqref{e17}`): `convectiveFamilyOp`,
  `contractingWith_convectiveFamilyOp`, `dist_convectiveFamilyOp_le`, `convectiveFamilySol`,
  `continuousOn_convectiveFamilySol`, `convectivePhiMap`, `continuousOn_convectivePhiMap`,
  `convectivePhiMap_nonneg`, `convectivePhiMap_le_phiUpper`, `convectivePhiMap_lt_phiUpper`.
- Section 3.2 (`\label{th5}`, `\eqref{e18}`–`\eqref{e19}`):
  `exists_convective_meltingRoot_of_phiUpper_root`, `exists_convective_meltingRoot`,
  `exists_convective_meltingRoot_of_xiStar`, `exists_isConvectiveStefanSol`.

## Formalization Notes

- `\label{th4}` (`main.tex`): uses the un-repaired `\widehat{\varepsilon}` from `\eqref{e14}`
  and claims monotonicity without proof (`contractingWith_convectiveOp`,
  `existsUnique_convective_integralSol`).
- `\eqref{e16}` / `\label{lem7}` (`main.tex`): omits the `p^*` factor in the numerator of
  `\phi^c(\xi)` and evaluates against the un-repaired `\phi_2` (`convectivePhiMap`,
  `convectivePhiMap_le_phiUpper`).
- `\label{th5}` and `\label{th6}` (`main.tex`): omits the endpoint condition
  `\alpha_0^{\nu + 1} < C_c` and states uniqueness of `\widetilde{\xi}_c^*` without
  proving monotonicity of `\phi^c` (`exists_convective_meltingRoot`,
  `exists_isConvectiveStefanSol`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09104

open Filter Function MeasureTheory Set

open scoped Topology

/-! ### 1. Convective Contraction Operator and Integral Equation Fixed Point -/

section ConvectiveFixedPoint

private lemma abs_convectiveRatio_split_le {p Φ₁ Φ₂ Ψ₁ Ψ₂ B Dlb : ℝ}
    (hp : 0 ≤ p) (hΦ₂_nn : 0 ≤ Φ₂) (hΨ₁_nn : 0 ≤ Ψ₁) (hΨ₂_nn : 0 ≤ Ψ₂) (hΦ₂_le : Φ₂ ≤ Ψ₂)
    (hB : 0 ≤ B) (hΦ_diff : |Φ₁ - Φ₂| ≤ B) (hΨ_diff : |Ψ₁ - Ψ₂| ≤ B)
    (hDlb_pos : 0 < Dlb) (hDlb_le : Dlb ≤ 1 + p * Ψ₁) :
    |(1 + p * Φ₁) / (1 + p * Ψ₁) - (1 + p * Φ₂) / (1 + p * Ψ₂)| ≤ 2 * p * B / Dlb := by
  let D₁ := 1 + p * Ψ₁
  let D₂ := 1 + p * Ψ₂
  have hD₁_pos : 0 < D₁ := zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hp hΨ₁_nn))
  have hD₂_pos : 0 < D₂ := zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hp hΨ₂_nn))
  let r := (1 + p * Φ₂) / D₂
  have hr_nn : 0 ≤ r := div_nonneg (add_nonneg zero_le_one (mul_nonneg hp hΦ₂_nn)) hD₂_pos.le
  have hr_le : r ≤ 1 := (div_le_one hD₂_pos).mpr (by dsimp only [D₂]; nlinarith)
  have hsplit : (1 + p * Φ₁) / D₁ - (1 + p * Φ₂) / D₂ =
      (p * (Φ₁ - Φ₂) + r * (p * (Ψ₂ - Ψ₁))) / D₁ := by
    dsimp only [r, D₁, D₂]
    field_simp [hD₁_pos.ne', hD₂_pos.ne']
    ring
  have hΨ_comm : |Ψ₂ - Ψ₁| ≤ B := by rwa [abs_sub_comm]
  have hnum_le : |p * (Φ₁ - Φ₂) + r * (p * (Ψ₂ - Ψ₁))| ≤ 2 * p * B := by
    calc
      |p * (Φ₁ - Φ₂) + r * (p * (Ψ₂ - Ψ₁))|
          ≤ |p * (Φ₁ - Φ₂)| + |r * (p * (Ψ₂ - Ψ₁))| := abs_add_le _ _
      _ = p * |Φ₁ - Φ₂| + r * (p * |Ψ₂ - Ψ₁|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hr_nn]
      _ ≤ p * B + 1 * (p * B) := by gcongr
      _ = 2 * p * B := by ring
  rw [hsplit, abs_div, abs_of_pos hD₁_pos]
  calc
    |p * (Φ₁ - Φ₂) + r * (p * (Ψ₂ - Ψ₁))| / D₁ ≤ (2 * p * B) / D₁ :=
        div_le_div_of_nonneg_right hnum_le hD₁_pos.le
    _ ≤ (2 * p * B) / Dlb :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two hp) hB) hDlb_pos hDlb_le

private lemma abs_convectiveKernelRatio_sub_le {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ η D : ℝ} {u v : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (hη : η ∈ Icc α₀ ξ) (hu : ContinuousOn u (Icc α₀ ξ)) (hv : ContinuousOn v (Icc α₀ ξ))
    (huv : ∀ s ∈ Icc α₀ ξ, |u s - v s| ≤ D) :
    |(1 + p_star * tirskiiPhi L_star N_star a ν α₀ η u) /
          (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u) -
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ η v) /
          (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ v)| ≤
      epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ * D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (huv α₀ (left_mem_Icc.mpr hξ))
  let B := phiTilde a ν L_m L_bar N_M N_bar α₀ ξ * D
  have hB : 0 ≤ B := mul_nonneg (phiTilde_nonneg ha hν hα₀ hξ hcoeff.L_m_pos hcoeff.L_bar_nonneg
    hcoeff.N_M_pos.le hcoeff.N_bar_nonneg) hD
  have hΦ_diff : |tirskiiPhi L_star N_star a ν α₀ η u -
      tirskiiPhi L_star N_star a ν α₀ η v| ≤ B := by
    have hsub := abs_tirskiiPhi_sub_le hcoeff ha hν hα₀ hη.1
      (hu.mono (Icc_subset_Icc le_rfl hη.2)) (hv.mono (Icc_subset_Icc le_rfl hη.2))
      fun s hs ↦ huv s (Icc_subset_Icc le_rfl hη.2 hs)
    have hmono := phiTilde_mono hη.1 hη.2 hα₀ hν ha hcoeff.L_m_pos hcoeff.L_bar_nonneg
      hcoeff.N_M_pos hcoeff.N_bar_nonneg
    exact hsub.trans (mul_le_mul_of_nonneg_right hmono hD)
  have hΨ_diff : |tirskiiPhi L_star N_star a ν α₀ ξ u -
      tirskiiPhi L_star N_star a ν α₀ ξ v| ≤ B :=
    abs_tirskiiPhi_sub_le hcoeff ha hν hα₀ hξ hu hv huv
  let denomLB := 1 + α₀ ^ ν * p_star / (2 * L_M) * Real.exp (α₀ ^ 2 * N_M / (a * L_m)) *
    (N_M / (a * L_m)) ^ ((ν - 1) / 2) *
    (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 * N_M / (a * L_m)) -
      TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m)))
  have hdenomLB_pos : 0 < denomLB := zero_lt_one.trans_le
    (epsConvective_denom_ge_one ha hα₀ hξ hcoeff.L_m_pos hcoeff.L_M_pos hcoeff.N_M_pos.le hp)
  have hdenomLB_le : denomLB ≤ 1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u := by
    have hmul := mul_le_mul_of_nonneg_left (le_tirskiiPhi hcoeff ha hν hα₀ hξ hu) hp
    have hlhs : α₀ ^ ν * p_star / (2 * L_M) * Real.exp (α₀ ^ 2 * N_M / (a * L_m)) *
        (N_M / (a * L_m)) ^ ((ν - 1) / 2) *
        (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 * N_M / (a * L_m)) -
          TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m))) =
        p_star * (α₀ ^ ν / (2 * L_M) * Real.exp (α₀ ^ 2 * N_M / (a * L_m)) *
          (N_M / (a * L_m)) ^ ((ν - 1) / 2) *
          (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (ξ ^ 2 * N_M / (a * L_m)) -
            TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m)))) := by ring
    dsimp only [denomLB]
    linarith [hmul, hlhs]
  have hratio := abs_convectiveRatio_split_le hp
    (tirskiiPhi_nonneg hcoeff hα₀.le hη.1) (tirskiiPhi_nonneg hcoeff hα₀.le hξ)
    (tirskiiPhi_nonneg hcoeff hα₀.le hξ) (tirskiiPhi_mono hcoeff hα₀ hη.1 hη.2 hv)
    hB hΦ_diff hΨ_diff hdenomLB_pos hdenomLB_le
  refine hratio.trans_eq ?_
  rw [epsConvective_def]
  dsimp only [B, denomLB]
  ring

/-- Fixed-point integral operator `V : C([\alpha_0, \xi], \mathbb{R}) \to
C([\alpha_0, \xi], \mathbb{R})` for the convective boundary Stefan problem (`\eqref{e13}`). -/
def convectiveOp (L_star N_star : ℝ → ℝ) {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ p_star ξ : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star) :
    C(Icc α₀ ξ, ℝ) → C(Icc α₀ ξ, ℝ) := fun u ↦
  ⟨fun x ↦
    (1 + p_star * tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ u)) /
      (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u)), by
    let den : ℝ := 1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u)
    have hden_pos : 0 < den := add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hp (tirskiiPhi_nonneg hcoeff hα₀.le hξ))
    have hphi : ContinuousOn
        (fun η ↦ tirskiiPhi L_star N_star a ν α₀ η (clampExtend hξ u)) (Icc α₀ ξ) :=
      continuousOn_tirskiiPhi hcoeff hα₀ hξ (continuous_clampExtend hξ u).continuousOn
    have hnum : ContinuousOn
        (fun η ↦ 1 + p_star * tirskiiPhi L_star N_star a ν α₀ η (clampExtend hξ u))
        (Icc α₀ ξ) :=
      continuousOn_const.add (continuousOn_const.mul hphi)
    exact continuousOn_iff_continuous_domRestrict.mp
      (hnum.div continuousOn_const fun _ _ ↦ hden_pos.ne')⟩

/-- Definitional formula for `convectiveOp`. -/
theorem convectiveOp_def (L_star N_star : ℝ → ℝ) {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ p_star ξ : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star) (u : C(Icc α₀ ξ, ℝ)) :
    (convectiveOp L_star N_star a ν α₀ p_star ξ hcoeff hα₀ hξ hp u : Icc α₀ ξ → ℝ) =
      fun x ↦
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ u)) /
          (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u)) := rfl

@[simp, grind =]
theorem convectiveOp_apply (L_star N_star : ℝ → ℝ) {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ p_star ξ : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star) (u : C(Icc α₀ ξ, ℝ)) (x : Icc α₀ ξ) :
    convectiveOp L_star N_star a ν α₀ p_star ξ hcoeff hα₀ hξ hp u x =
      (1 + p_star * tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ u)) /
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u)) := rfl

/-- Contraction property of `convectiveOp` on `C([\alpha_0, \xi], \mathbb{R})` when
`\widehat{\varepsilon}(\alpha_0, \xi) < 1`. -/
theorem contractingWith_convectiveOp {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1) :
    ContractingWith
      ⟨epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ,
        epsConvective_nonneg ha hν hα₀ hξ hcoeff.L_m_pos hcoeff.L_M_pos
          hcoeff.L_bar_nonneg hcoeff.N_M_pos.le hcoeff.N_bar_nonneg hp⟩
      (convectiveOp L_star N_star a ν α₀ p_star ξ hcoeff hα₀ hξ hp) := by
  refine ⟨h_eps, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
  have heps_nn : 0 ≤ epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ :=
    epsConvective_nonneg ha hν hα₀ hξ hcoeff.L_m_pos hcoeff.L_M_pos
      hcoeff.L_bar_nonneg hcoeff.N_M_pos.le hcoeff.N_bar_nonneg hp
  refine (ContinuousMap.dist_le (mul_nonneg heps_nn dist_nonneg)).mpr fun x ↦ ?_
  rw [convectiveOp_apply, convectiveOp_apply, Real.dist_eq, dist_eq_norm]
  exact abs_convectiveKernelRatio_sub_le hcoeff ha hν hα₀ hξ hp x.2
    (continuous_clampExtend hξ u).continuousOn (continuous_clampExtend hξ v).continuousOn
    fun s _ ↦ abs_clampExtend_sub_le hξ u v s

/-- Unique continuous solution to the convective integral equation on `[\alpha_0, \xi]`
obtained as the Banach fixed point of `convectiveOp`. -/
def convectiveSol (L_star N_star : ℝ → ℝ) {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ p_star ξ : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1) :
    C(Icc α₀ ξ, ℝ) :=
  (contractingWith_convectiveOp hcoeff ha hν hα₀ hξ hp h_eps).fixedPoint _

/-- Definitional formula for `convectiveSol`. -/
theorem convectiveSol_def (L_star N_star : ℝ → ℝ) {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ p_star ξ : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1) :
    convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps =
      (contractingWith_convectiveOp hcoeff ha hν hα₀ hξ hp h_eps).fixedPoint _ := rfl

/-- Fixed-point property `convectiveOp ... (convectiveSol ...) = convectiveSol ...`. -/
theorem convectiveOp_convectiveSol {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1) :
    convectiveOp L_star N_star a ν α₀ p_star ξ hcoeff hα₀ hξ hp
        (convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps) =
      convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps :=
  (contractingWith_convectiveOp hcoeff ha hν hα₀ hξ hp h_eps).fixedPoint_isFixedPt

/-- Pointwise integral-equation specification of `convectiveSol` on `[\alpha_0, \xi]`. -/
theorem convectiveSol_spec {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1) :
    ∀ η (hη : η ∈ Icc α₀ ξ),
      convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps ⟨η, hη⟩ =
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ η
          (clampExtend hξ
            (convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps))) /
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ
          (clampExtend hξ
            (convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps))) := by
  intro η hη
  have hfix := DFunLike.congr_fun
    (convectiveOp_convectiveSol hcoeff ha hν hα₀ hξ hp h_eps) ⟨η, hη⟩
  simpa only [convectiveOp_apply] using hfix.symm

/-- Uniqueness of the continuous fixed-point solution `convectiveSol` in `C([\alpha_0, \xi],
\mathbb{R})`. -/
theorem convectiveSol_unique {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1)
    {u : C(Icc α₀ ξ, ℝ)}
    (hu : ∀ η (hη : η ∈ Icc α₀ ξ),
      u ⟨η, hη⟩ =
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ η (clampExtend hξ u)) /
          (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u))) :
    u = convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps := by
  refine (contractingWith_convectiveOp hcoeff ha hν hα₀ hξ hp h_eps).fixedPoint_unique ?_
  ext x
  exact (hu x.1 x.2).symm

/-- Existence and uniqueness of a continuous solution to the repaired convective integral equation
on `[\alpha_0, \xi]` when `\widehat{\varepsilon}(\alpha_0, \xi) < 1`. -/
theorem existsUnique_convective_integralSol {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1) :
    ∃! u : C(Icc α₀ ξ, ℝ), ∀ η (hη : η ∈ Icc α₀ ξ),
      u ⟨η, hη⟩ =
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ η (clampExtend hξ u)) /
          (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ u)) :=
  ⟨convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps,
    convectiveSol_spec hcoeff ha hν hα₀ hξ hp h_eps,
    fun _ hu ↦ convectiveSol_unique hcoeff ha hν hα₀ hξ hp h_eps hu⟩

/-- Any continuous function on `[\alpha_0, \xi]` solving the convective integral equation agrees
on `[\alpha_0, \xi]` with `clampExtend hξ (convectiveSol ...)`. -/
theorem eqOn_clampExtend_convectiveSol_of_integral {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ : ℝ} {u₂ : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1)
    (hu_cont : ContinuousOn u₂ (Icc α₀ ξ))
    (hu_eq : ∀ η ∈ Icc α₀ ξ,
      u₂ η = (1 + p_star * tirskiiPhi L_star N_star a ν α₀ η u₂) /
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u₂)) :
    EqOn u₂
      (clampExtend hξ
        (convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps))
      (Icc α₀ ξ) := by
  let u : C(Icc α₀ ξ, ℝ) := ⟨fun x ↦ u₂ x.1, continuousOn_iff_continuous_domRestrict.mp hu_cont⟩
  have heq : EqOn (clampExtend hξ u) u₂ (Icc α₀ ξ) := fun s hs ↦
    clampExtend_apply_mem hξ u hs
  have hu_sol : u = convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps := by
    refine convectiveSol_unique hcoeff ha hν hα₀ hξ hp h_eps fun η hη ↦ ?_
    change u₂ η = _
    rw [hu_eq η hη,
      tirskiiPhi_congrOn hη.1 (heq.mono (Icc_subset_Icc le_rfl hη.2)),
      tirskiiPhi_congrOn hξ heq]
  intro s hs
  rw [← hu_sol, clampExtend_apply_mem hξ u hs]
  rfl

/-- Strict positivity of `convectiveSol` on `[\alpha_0, \xi]`. -/
theorem convectiveSol_pos {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1)
    (x : Icc α₀ ξ) :
    0 < convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps x := by
  let sol := convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps
  rw [convectiveSol_spec hcoeff ha hν hα₀ hξ hp h_eps x.1 x.2]
  have hnum : 0 < 1 + p_star * tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ sol) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hp (tirskiiPhi_nonneg hcoeff hα₀.le x.2.1))
  have hden : 0 < 1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ sol) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hp (tirskiiPhi_nonneg hcoeff hα₀.le hξ))
  exact div_pos hnum hden

/-- Upper bound `convectiveSol \le 1` on `[\alpha_0, \xi]`. -/
theorem convectiveSol_le_one {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1)
    (x : Icc α₀ ξ) :
    convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps x ≤ 1 := by
  let sol := convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps
  rw [convectiveSol_spec hcoeff ha hν hα₀ hξ hp h_eps x.1 x.2]
  have hphi_le : tirskiiPhi L_star N_star a ν α₀ x.1 (clampExtend hξ sol) ≤
      tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ sol) :=
    tirskiiPhi_mono hcoeff hα₀ x.2.1 x.2.2 (continuous_clampExtend hξ sol).continuousOn
  have hden : 0 < 1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ sol) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hp (tirskiiPhi_nonneg hcoeff hα₀.le hξ))
  exact (div_le_one hden).mpr (by nlinarith)

/-- Global strict positivity of `clampExtend hξ (convectiveSol ...)`. -/
theorem clampExtend_convectiveSol_pos {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1)
    (s : ℝ) :
    0 < clampExtend hξ
      (convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps) s := by
  rw [clampExtend_def]
  exact convectiveSol_pos hcoeff ha hν hα₀ hξ hp h_eps _

/-- Global upper bound `clampExtend hξ (convectiveSol ...) \le 1`. -/
theorem clampExtend_convectiveSol_le_one {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1)
    (s : ℝ) :
    clampExtend hξ
      (convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ hp h_eps) s ≤ 1 := by
  rw [clampExtend_def]
  exact convectiveSol_le_one hcoeff ha hν hα₀ hξ hp h_eps _

end ConvectiveFixedPoint

/-! ### 2. Parametric Continuity in the Melting Front -/

section ParametricContinuity

/-- Family of convective fixed-point operators on the fixed Banach space
`C([\alpha_0, \xi_{\max}], \mathbb{R})`, parameterized by `\xi \in [\alpha_0, \xi_{\max}]`. -/
def convectiveFamilyOp (L_star N_star : ℝ → ℝ) {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ p_star ξ_max : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hp : 0 ≤ p_star)
    (ξ : ℝ) (hξ : ξ ∈ Icc α₀ ξ_max) :
    C(Icc α₀ ξ_max, ℝ) → C(Icc α₀ ξ_max, ℝ) := fun u ↦
  ⟨fun x ↦
    (1 + p_star * tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max u)) /
      (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max u)), by
    let den : ℝ := 1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max u)
    have hden_pos : 0 < den := add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hp (tirskiiPhi_nonneg hcoeff hα₀.le hξ.1))
    have hphi : ContinuousOn
        (fun η ↦ tirskiiPhi L_star N_star a ν α₀ η (clampExtend hξ_max u)) (Icc α₀ ξ) :=
      continuousOn_tirskiiPhi hcoeff hα₀ hξ.1
        ((continuous_clampExtend hξ_max u).continuousOn)
    have hmin_cont : Continuous (fun x : Icc α₀ ξ_max ↦ min x.1 ξ) :=
      continuous_subtype_val.min continuous_const
    have hmin_mem : ∀ x : Icc α₀ ξ_max, min x.1 ξ ∈ Icc α₀ ξ := fun x ↦
      ⟨le_min x.2.1 hξ.1, min_le_right _ _⟩
    have hnum : Continuous
        (fun x : Icc α₀ ξ_max ↦
          1 + p_star * tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max u)) :=
      continuous_const.add (continuous_const.mul (hphi.comp_continuous hmin_cont hmin_mem))
    exact hnum.div_const den⟩

/-- Definitional formula for `convectiveFamilyOp`. -/
theorem convectiveFamilyOp_def (L_star N_star : ℝ → ℝ) {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ p_star ξ_max : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hp : 0 ≤ p_star)
    (ξ : ℝ) (hξ : ξ ∈ Icc α₀ ξ_max) (u : C(Icc α₀ ξ_max, ℝ)) :
    (convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξ hξ u :
        Icc α₀ ξ_max → ℝ) =
      fun x ↦
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max u)) /
          (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max u)) := rfl

@[simp, grind =]
theorem convectiveFamilyOp_apply (L_star N_star : ℝ → ℝ) {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ p_star ξ_max : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hp : 0 ≤ p_star)
    (ξ : ℝ) (hξ : ξ ∈ Icc α₀ ξ_max) (u : C(Icc α₀ ξ_max, ℝ)) (x : Icc α₀ ξ_max) :
    convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξ hξ u x =
      (1 + p_star * tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ) (clampExtend hξ_max u)) /
        (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max u)) := rfl

/-- Contraction property of `convectiveFamilyOp` at `\xi \in [\alpha_0, \xi_{\max}]`. -/
theorem contractingWith_convectiveFamilyOp {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ_max ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hp : 0 ≤ p_star)
    (hξ : ξ ∈ Icc α₀ ξ_max)
    (h_eps : epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1) :
    ContractingWith
      ⟨epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ,
        epsConvective_nonneg ha hν hα₀ hξ.1 hcoeff.L_m_pos hcoeff.L_M_pos
          hcoeff.L_bar_nonneg hcoeff.N_M_pos.le hcoeff.N_bar_nonneg hp⟩
      (convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξ hξ) := by
  refine ⟨h_eps, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
  have heps_nn : 0 ≤ epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ :=
    epsConvective_nonneg ha hν hα₀ hξ.1 hcoeff.L_m_pos hcoeff.L_M_pos
      hcoeff.L_bar_nonneg hcoeff.N_M_pos.le hcoeff.N_bar_nonneg hp
  refine (ContinuousMap.dist_le (mul_nonneg heps_nn dist_nonneg)).mpr fun x ↦ ?_
  rw [convectiveFamilyOp_apply, convectiveFamilyOp_apply, Real.dist_eq, dist_eq_norm]
  have hmin : min x.1 ξ ∈ Icc α₀ ξ := ⟨le_min x.2.1 hξ.1, min_le_right _ _⟩
  exact abs_convectiveKernelRatio_sub_le hcoeff ha hν hα₀ hξ.1 hp hmin
    (continuous_clampExtend hξ_max u).continuousOn
    (continuous_clampExtend hξ_max v).continuousOn
    fun s _ ↦ abs_clampExtend_sub_le hξ_max u v s

private lemma abs_tirskiiPhi_sub_tirskiiPhi_le_rpow {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ η₁ η₂ : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hα₀ : 0 < α₀) (h₁ : α₀ ≤ η₁) (h₁₂ : η₁ ≤ η₂)
    (hu : ContinuousOn u (Icc α₀ η₂)) :
    |tirskiiPhi L_star N_star a ν α₀ η₁ u - tirskiiPhi L_star N_star a ν α₀ η₂ u| ≤
      (α₀ ^ ν / L_m) * ∫ s in η₁..η₂, s ^ (-ν) := by
  let g : ℝ → ℝ := fun s ↦ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s))
  have hg_cont : ContinuousOn g (Icc α₀ η₂) := by
    have hE := continuousOn_tirskiiE hcoeff (h₁.trans h₁₂) hu (a := a)
    have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ ν) (Icc α₀ η₂) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (hα₀.trans_le hs.1).ne'
    refine hE.div (hrpow.mul (hcoeff.continuous_L.comp_continuousOn hu)) fun s hs ↦ ?_
    exact mul_ne_zero (Real.rpow_pos_of_pos (hα₀.trans_le hs.1) ν).ne' (hcoeff.L_pos (u s)).ne'
  have hint1 : IntervalIntegrable g volume α₀ η₁ :=
    (hg_cont.mono (Icc_subset_Icc le_rfl h₁₂)).intervalIntegrable_of_Icc h₁
  have hint12 : IntervalIntegrable g volume η₁ η₂ :=
    (hg_cont.mono (Icc_subset_Icc h₁ le_rfl)).intervalIntegrable_of_Icc h₁₂
  have hsub : tirskiiPhi L_star N_star a ν α₀ η₂ u - tirskiiPhi L_star N_star a ν α₀ η₁ u =
      α₀ ^ ν * ∫ s in η₁..η₂, g s := by
    rw [tirskiiPhi_def, tirskiiPhi_def, ← mul_sub,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint12, add_sub_cancel_left]
  have hnonneg : 0 ≤ ∫ s in η₁..η₂, g s := by
    refine intervalIntegral.integral_nonneg h₁₂ fun s hs ↦ ?_
    exact div_nonneg (tirskiiE_pos _ _ _ _ _ _).le
      (mul_nonneg (Real.rpow_nonneg (hα₀.le.trans (h₁.trans hs.1)) ν) (hcoeff.L_pos _).le)
  have hrpow_cont : ContinuousOn (fun s : ℝ ↦ (1 / L_m) * s ^ (-ν)) (Icc η₁ η₂) :=
    continuousOn_const.mul
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (hα₀.trans_le (h₁.trans hs.1)).ne')
  have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ (1 / L_m) * s ^ (-ν)) volume η₁ η₂ :=
    hrpow_cont.intervalIntegrable_of_Icc h₁₂
  have hle : ∫ s in η₁..η₂, g s ≤ ∫ s in η₁..η₂, (1 / L_m) * s ^ (-ν) := by
    refine intervalIntegral.integral_mono_on h₁₂ hint12 hint_rpow fun s hs ↦ ?_
    have hs_pos : 0 < s := hα₀.trans_le (h₁.trans hs.1)
    have hE_le : tirskiiE L_star N_star a α₀ s u ≤ 1 :=
      tirskiiE_le_one hcoeff ha hα₀.le (h₁.trans hs.1)
    have hden_pos : 0 < s ^ ν * L_m := mul_pos (Real.rpow_pos_of_pos hs_pos ν) hcoeff.L_m_pos
    have hden_le : s ^ ν * L_m ≤ s ^ ν * L_star (u s) :=
      mul_le_mul_of_nonneg_left (hcoeff.le_L _) (Real.rpow_nonneg hs_pos.le ν)
    calc
      g s ≤ 1 / (s ^ ν * L_m) := div_le_div₀ zero_le_one hE_le hden_pos hden_le
      _ = (1 / L_m) * s ^ (-ν) := by
          rw [Real.rpow_neg hs_pos.le]
          ring
  rw [abs_sub_comm, hsub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hα₀ ν), abs_of_nonneg hnonneg]
  calc
    α₀ ^ ν * ∫ s in η₁..η₂, g s
        ≤ α₀ ^ ν * ∫ s in η₁..η₂, (1 / L_m) * s ^ (-ν) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hα₀.le ν)
    _ = α₀ ^ ν / L_m * ∫ s in η₁..η₂, s ^ (-ν) := by
          rw [intervalIntegral.integral_const_mul]
          ring

private lemma dist_convectiveFamilyOp_le_of_le {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ_max ξ₁ ξ₂ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hp : 0 ≤ p_star)
    (h₁ : ξ₁ ∈ Icc α₀ ξ_max) (h₂ : ξ₂ ∈ Icc α₀ ξ_max) (h₁₂ : ξ₁ ≤ ξ₂)
    (u : C(Icc α₀ ξ_max, ℝ)) :
    dist (convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξ₁ h₁ u)
      (convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξ₂ h₂ u) ≤
    2 * p_star * (α₀ ^ ν / L_m) * |∫ s in ξ₁..ξ₂, s ^ (-ν)| := by
  have hrpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (-ν)) (Icc ξ₁ ξ₂) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (hα₀.trans_le (h₁.1.trans hs.1)).ne'
  have hint_xi : IntervalIntegrable (fun s : ℝ ↦ s ^ (-ν)) volume ξ₁ ξ₂ :=
    hrpow_cont.intervalIntegrable_of_Icc h₁₂
  have hint_nn : 0 ≤ ∫ s in ξ₁..ξ₂, s ^ (-ν) :=
    intervalIntegral.integral_nonneg h₁₂ fun s hs ↦
      Real.rpow_nonneg (hα₀.le.trans (h₁.1.trans hs.1)) (-ν)
  have hC_nn : 0 ≤ 2 * p_star * (α₀ ^ ν / L_m) * |∫ s in ξ₁..ξ₂, s ^ (-ν)| :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp)
      (div_nonneg (Real.rpow_nonneg hα₀.le ν) hcoeff.L_m_pos.le)) (abs_nonneg _)
  let B := (α₀ ^ ν / L_m) * |∫ s in ξ₁..ξ₂, s ^ (-ν)|
  have hB : 0 ≤ B :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hα₀.le ν) hcoeff.L_m_pos.le) (abs_nonneg _)
  have hC_nn : 0 ≤ 2 * p_star * B := mul_nonneg (mul_nonneg zero_le_two hp) hB
  refine (ContinuousMap.dist_le (by dsimp only [B] at hC_nn; linarith [hC_nn])).mpr fun x ↦ ?_
  rw [convectiveFamilyOp_apply, convectiveFamilyOp_apply, Real.dist_eq]
  let v := clampExtend hξ_max u
  have hv : ContinuousOn v (Icc α₀ ξ₂) := (continuous_clampExtend hξ_max u).continuousOn
  have hΨ_diff : |tirskiiPhi L_star N_star a ν α₀ ξ₁ v -
      tirskiiPhi L_star N_star a ν α₀ ξ₂ v| ≤ B := by
    dsimp only [B]
    rw [abs_of_nonneg hint_nn]
    exact abs_tirskiiPhi_sub_tirskiiPhi_le_rpow hcoeff ha hα₀ h₁.1 h₁₂ hv
  have hΦ_diff : |tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ₁) v -
      tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ₂) v| ≤ B := by
    by_cases hx : x.1 ≤ ξ₁
    · have hmin1 : min x.1 ξ₁ = x.1 := min_eq_left hx
      have hmin2 : min x.1 ξ₂ = x.1 := min_eq_left (hx.trans h₁₂)
      rw [hmin1, hmin2, sub_self, abs_zero]
      exact hB
    · push Not at hx
      have hmin_le : min x.1 ξ₁ ≤ min x.1 ξ₂ := min_le_min le_rfl h₁₂
      have hmin_lo : α₀ ≤ min x.1 ξ₁ := le_min x.2.1 h₁.1
      have hmin_hi : min x.1 ξ₂ ≤ ξ₂ := min_le_right _ _
      have hphi : |tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ₁) v -
            tirskiiPhi L_star N_star a ν α₀ (min x.1 ξ₂) v| ≤
          (α₀ ^ ν / L_m) * ∫ s in min x.1 ξ₁..min x.1 ξ₂, s ^ (-ν) :=
        abs_tirskiiPhi_sub_tirskiiPhi_le_rpow hcoeff ha hα₀ hmin_lo hmin_le
          (hv.mono (Icc_subset_Icc le_rfl hmin_hi))
      have hint_sub : ∫ s in min x.1 ξ₁..min x.1 ξ₂, s ^ (-ν) ≤
          ∫ s in ξ₁..ξ₂, s ^ (-ν) := by
        refine intervalIntegral.integral_mono_interval (le_min hx.le le_rfl) hmin_le
          hmin_hi ?_ hint_xi
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact Real.rpow_nonneg (hα₀.le.trans (h₁.1.trans hs.1.le)) (-ν)
      dsimp only [B]
      rw [abs_of_nonneg hint_nn]
      exact hphi.trans (mul_le_mul_of_nonneg_left hint_sub
        (div_nonneg (Real.rpow_nonneg hα₀.le ν) hcoeff.L_m_pos.le))
  have hDlb : 1 ≤ 1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ₁ v :=
    le_add_of_nonneg_right (mul_nonneg hp (tirskiiPhi_nonneg hcoeff hα₀.le h₁.1))
  have hratio := abs_convectiveRatio_split_le hp
    (tirskiiPhi_nonneg hcoeff hα₀.le (le_min x.2.1 h₂.1))
    (tirskiiPhi_nonneg hcoeff hα₀.le h₁.1) (tirskiiPhi_nonneg hcoeff hα₀.le h₂.1)
    (tirskiiPhi_mono hcoeff hα₀ (le_min x.2.1 h₂.1) (min_le_right _ _) hv)
    hB hΦ_diff hΨ_diff zero_lt_one hDlb
  refine hratio.trans_eq ?_
  dsimp only [B]
  ring

/-- Uniform-in-`u` modulus estimate for `\xi \mapsto \mathrm{convectiveFamilyOp}\ \xi\ h_\xi\ u`
on `[\alpha_0, \xi_{\max}]`. -/
theorem dist_convectiveFamilyOp_le {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ_max : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hp : 0 ≤ p_star)
    {ξ₁ ξ₂ : ℝ} (h₁ : ξ₁ ∈ Icc α₀ ξ_max) (h₂ : ξ₂ ∈ Icc α₀ ξ_max)
    (u : C(Icc α₀ ξ_max, ℝ)) :
    dist (convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξ₁ h₁ u)
      (convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξ₂ h₂ u) ≤
    2 * p_star * (α₀ ^ ν / L_m) * |∫ s in ξ₁..ξ₂, s ^ (-ν)| := by
  rcases le_total ξ₁ ξ₂ with h₁₂ | h₂₁
  · exact dist_convectiveFamilyOp_le_of_le hcoeff ha hα₀ hξ_max hp h₁ h₂ h₁₂ u
  · rw [dist_comm, intervalIntegral.integral_symm ξ₂ ξ₁, abs_neg]
    exact dist_convectiveFamilyOp_le_of_le hcoeff ha hα₀ hξ_max hp h₂ h₁ h₂₁ u

/-- Solution family `\xi \mapsto u_{2(\xi)}` embedded in `C([\alpha_0, \xi_{\max}], \mathbb{R})`
(extending by `1` to the right of `\xi` and clamping `\xi` to `[\alpha_0, \xi_{\max}]`). -/
def convectiveFamilySol (L_star N_star : ℝ → ℝ) {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ p_star ξ_max : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hp : 0 ≤ p_star)
    (h_eps : ∀ ξ ∈ Icc α₀ ξ_max, epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1)
    (ξ : ℝ) : C(Icc α₀ ξ_max, ℝ) :=
  let ξc : ℝ := min (max ξ α₀) ξ_max
  have hξc : ξc ∈ Icc α₀ ξ_max := ⟨le_min (le_max_right ξ α₀) hξ_max, min_le_right _ ξ_max⟩
  (contractingWith_convectiveFamilyOp hcoeff ha hν hα₀ hξ_max hp hξc (h_eps ξc hξc)).fixedPoint _

/-- Definitional formula for `convectiveFamilySol`. -/
theorem convectiveFamilySol_def (L_star N_star : ℝ → ℝ) {L_m L_M L_bar N_m N_M N_bar : ℝ}
    (a ν α₀ p_star ξ_max : ℝ)
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hp : 0 ≤ p_star)
    (h_eps : ∀ ξ ∈ Icc α₀ ξ_max, epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1)
    (ξ : ℝ) :
    convectiveFamilySol L_star N_star a ν α₀ p_star ξ_max
        hcoeff ha hν hα₀ hξ_max hp h_eps ξ =
      (contractingWith_convectiveFamilyOp hcoeff ha hν hα₀ hξ_max hp
        ⟨le_min (le_max_right ξ α₀) hξ_max, min_le_right _ ξ_max⟩
        (h_eps (min (max ξ α₀) ξ_max)
          ⟨le_min (le_max_right ξ α₀) hξ_max, min_le_right _ ξ_max⟩)).fixedPoint _ := rfl

/-- Fixed-point property of `convectiveFamilySol` for `\xi \in [\alpha_0, \xi_{\max}]`. -/
theorem convectiveFamilySol_isFixedPt {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ_max : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hp : 0 ≤ p_star)
    (h_eps : ∀ ξ ∈ Icc α₀ ξ_max, epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1)
    {ξ : ℝ} (hξ : ξ ∈ Icc α₀ ξ_max) :
    IsFixedPt
      (convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξ hξ)
      (convectiveFamilySol L_star N_star a ν α₀ p_star ξ_max
        hcoeff ha hν hα₀ hξ_max hp h_eps ξ) := by
  let ξc : ℝ := min (max ξ α₀) ξ_max
  have hξc : ξc ∈ Icc α₀ ξ_max := ⟨le_min (le_max_right ξ α₀) hξ_max, min_le_right _ ξ_max⟩
  have hξc_eq : ξc = ξ := by simp [ξc, max_eq_left hξ.1, min_eq_left hξ.2]
  have hfix :
      IsFixedPt
        (convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξc hξc)
        (convectiveFamilySol L_star N_star a ν α₀ p_star ξ_max
          hcoeff ha hν hα₀ hξ_max hp h_eps ξ) :=
    (contractingWith_convectiveFamilyOp hcoeff ha hν hα₀ hξ_max hp hξc
      (h_eps ξc hξc)).fixedPoint_isFixedPt
  have heq_op :
      convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξc hξc =
      convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξ hξ := by
    ext u x
    simp [convectiveFamilyOp_apply, hξc_eq]
  rw [← heq_op]
  exact hfix

/-- Continuity of the parameter-dependent fixed-point family `\xi \mapsto u_{2(\xi)}` on
`[\alpha_0, \xi_{\max}]`. -/
theorem continuousOn_convectiveFamilySol {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ_max : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hp : 0 ≤ p_star)
    (h_eps : ∀ ξ ∈ Icc α₀ ξ_max, epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1) :
    ContinuousOn
      (convectiveFamilySol L_star N_star a ν α₀ p_star ξ_max hcoeff ha hν hα₀ hξ_max hp h_eps)
      (Icc α₀ ξ_max) := by
  let F := convectiveFamilySol L_star N_star a ν α₀ p_star ξ_max hcoeff ha hν hα₀ hξ_max hp h_eps
  have hrpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (-ν)) (Icc α₀ ξ_max) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (hα₀.trans_le hs.1).ne'
  have hrpow_int : IntegrableOn (fun s : ℝ ↦ s ^ (-ν)) (uIcc α₀ ξ_max) := by
    rw [uIcc_of_le hξ_max]
    exact hrpow_cont.integrableOn_Icc
  let P : ℝ → ℝ := fun t ↦ ∫ s in α₀..t, s ^ (-ν)
  have hP_cont : ContinuousOn P (Icc α₀ ξ_max) := by
    rw [← uIcc_of_le hξ_max]
    exact intervalIntegral.continuousOn_primitive_interval hrpow_int
  intro ξ hξ
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hcw := contractingWith_convectiveFamilyOp hcoeff ha hν hα₀ hξ_max hp hξ (h_eps ξ hξ)
  have hfix_ξ := convectiveFamilySol_isFixedPt hcoeff ha hν hα₀ hξ_max hp h_eps hξ
  have hbound : ∀ᶠ ξ' in 𝓝[Icc α₀ ξ_max] ξ,
      dist (F ξ') (F ξ) ≤
        (2 * p_star * (α₀ ^ ν / L_m) * |P ξ' - P ξ|) /
          (1 - epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ) := by
    filter_upwards [self_mem_nhdsWithin] with ξ' hξ'
    have hfix_ξ' := convectiveFamilySol_isFixedPt hcoeff ha hν hα₀ hξ_max hp h_eps hξ'
    have hdist_op : ∀ z,
        dist (convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξ hξ z)
          (convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξ' hξ' z) ≤
        2 * p_star * (α₀ ^ ν / L_m) * |P ξ' - P ξ| := fun z ↦ by
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (-ν)) volume α₀ ξ :=
        (hrpow_cont.mono (Icc_subset_Icc le_rfl hξ.2)).intervalIntegrable_of_Icc hξ.1
      have hint12 : IntervalIntegrable (fun s : ℝ ↦ s ^ (-ν)) volume ξ ξ' :=
        (hrpow_cont.mono (uIcc_subset_Icc hξ hξ')).intervalIntegrable
      have hP_diff : ∫ s in ξ..ξ', s ^ (-ν) = P ξ' - P ξ := by
        dsimp only [P]
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint12, add_sub_cancel_left]
      rw [← hP_diff]
      exact dist_convectiveFamilyOp_le hcoeff ha hα₀ hξ_max hp hξ hξ' z
    rw [dist_comm]
    exact hcw.dist_fixedPoint_fixedPoint_of_dist_le'
      (convectiveFamilyOp L_star N_star a ν α₀ p_star ξ_max hcoeff hα₀ hξ_max hp ξ' hξ')
      hfix_ξ hfix_ξ' hdist_op
  have hlim : Tendsto
      (fun ξ' ↦ (2 * p_star * (α₀ ^ ν / L_m) * |P ξ' - P ξ|) /
        (1 - epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ))
      (𝓝[Icc α₀ ξ_max] ξ) (𝓝 0) := by
    have hP_tend : Tendsto (fun ξ' ↦ |P ξ' - P ξ|) (𝓝[Icc α₀ ξ_max] ξ) (𝓝 0) := by
      simpa only [sub_self, abs_zero] using ((hP_cont ξ hξ).tendsto.sub_const (P ξ)).abs
    simpa only [mul_zero, zero_div] using
      (hP_tend.const_mul (2 * p_star * (α₀ ^ ν / L_m))).div_const
        (1 - epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ dist_nonneg) hbound

/-- Identification of the restriction of `convectiveFamilySol` to `[\alpha_0, \xi]` with
`convectiveSol`. -/
theorem convectiveFamilySol_eq_convectiveSol {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ξ_max ξ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hp : 0 ≤ p_star)
    (h_eps : ∀ z ∈ Icc α₀ ξ_max, epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ z < 1)
    (hξ : ξ ∈ Icc α₀ ξ_max) (x : Icc α₀ ξ) :
    convectiveFamilySol L_star N_star a ν α₀ p_star ξ_max hcoeff ha hν hα₀ hξ_max hp h_eps ξ
        ⟨x.1, x.2.1, x.2.2.trans hξ.2⟩ =
      convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ.1 hp (h_eps ξ hξ) x := by
  let F := convectiveFamilySol L_star N_star a ν α₀ p_star ξ_max hcoeff ha hν hα₀ hξ_max hp h_eps ξ
  let u_rest : C(Icc α₀ ξ, ℝ) :=
    ⟨fun y ↦ F ⟨y.1, y.2.1, y.2.2.trans hξ.2⟩,
      F.continuous.comp ((continuous_subtype_val).subtype_mk _)⟩
  have heq : EqOn (clampExtend hξ_max F) (clampExtend hξ.1 u_rest) (Icc α₀ ξ) := fun s hs ↦ by
    have hs_max : s ∈ Icc α₀ ξ_max := ⟨hs.1, hs.2.trans hξ.2⟩
    rw [clampExtend_apply_mem hξ_max F hs_max, clampExtend_apply_mem hξ.1 u_rest hs]
    rfl
  have hu_eq : u_rest =
      convectiveSol L_star N_star a ν α₀ p_star ξ hcoeff ha hν hα₀ hξ.1 hp (h_eps ξ hξ) := by
    refine convectiveSol_unique hcoeff ha hν hα₀ hξ.1 hp (h_eps ξ hξ) fun η hη ↦ ?_
    have hfix := DFunLike.congr_fun
      (convectiveFamilySol_isFixedPt hcoeff ha hν hα₀ hξ_max hp h_eps hξ)
      ⟨η, hη.1, hη.2.trans hξ.2⟩
    have hη_min : min η ξ = η := min_eq_left hη.2
    change F ⟨η, hη.1, hη.2.trans hξ.2⟩ = _
    rw [← hfix, convectiveFamilyOp_apply, hη_min,
      tirskiiPhi_congrOn hη.1 (heq.mono (Icc_subset_Icc le_rfl hη.2)),
      tirskiiPhi_congrOn hξ.1 heq]
  exact DFunLike.congr_fun hu_eq x

/-- The melting-front fixed-point map `\phi^c(\xi)` (`\eqref{e11}`, `\eqref{e16}`, repaired with
the `p^*` factor in the numerator). -/
def convectivePhiMap (L_star N_star : ℝ → ℝ) (a ν α₀ p_star ste ξ : ℝ) (u : ℝ → ℝ) : ℝ :=
  a * α₀ ^ ν * p_star * ste * tirskiiE L_star N_star a α₀ ξ u /
    (2 * (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u))

/-- Definitional formula for `convectivePhiMap`. -/
theorem convectivePhiMap_def (L_star N_star : ℝ → ℝ) (a ν α₀ p_star ste ξ : ℝ) (u : ℝ → ℝ) :
    convectivePhiMap L_star N_star a ν α₀ p_star ste ξ u =
      a * α₀ ^ ν * p_star * ste * tirskiiE L_star N_star a α₀ ξ u /
        (2 * (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u)) := rfl

@[simp, grind =]
theorem convectivePhiMap_self (L_star N_star : ℝ → ℝ) (a ν α₀ p_star ste : ℝ) (u : ℝ → ℝ) :
    convectivePhiMap L_star N_star a ν α₀ p_star ste α₀ u = a * α₀ ^ ν * p_star * ste / 2 := by
  simp [convectivePhiMap_def]

private lemma continuousOn_of_lip_family {α₀ ξ_max K : ℝ}
    {F : ℝ → C(Icc α₀ ξ_max, ℝ)} {G : ℝ → (ℝ → ℝ) → ℝ}
    (hξ_max : α₀ ≤ ξ_max) (hF : ContinuousOn F (Icc α₀ ξ_max))
    (hG_cont : ∀ ξ ∈ Icc α₀ ξ_max,
      ContinuousOn (fun s ↦ G s (clampExtend hξ_max (F ξ))) (Icc α₀ ξ_max))
    (hG_lip : ∀ ξ ∈ Icc α₀ ξ_max, ∀ ξ' ∈ Icc α₀ ξ_max,
      |G ξ' (clampExtend hξ_max (F ξ')) - G ξ' (clampExtend hξ_max (F ξ))| ≤
        K * dist (F ξ') (F ξ)) :
    ContinuousOn (fun ξ ↦ G ξ (clampExtend hξ_max (F ξ))) (Icc α₀ ξ_max) := by
  intro ξ hξ
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hbound : ∀ᶠ ξ' in 𝓝[Icc α₀ ξ_max] ξ,
      dist (G ξ' (clampExtend hξ_max (F ξ'))) (G ξ (clampExtend hξ_max (F ξ))) ≤
        K * dist (F ξ') (F ξ) +
          dist (G ξ' (clampExtend hξ_max (F ξ))) (G ξ (clampExtend hξ_max (F ξ))) := by
    filter_upwards [self_mem_nhdsWithin] with ξ' hξ'
    have h1 : dist (G ξ' (clampExtend hξ_max (F ξ'))) (G ξ' (clampExtend hξ_max (F ξ))) ≤
        K * dist (F ξ') (F ξ) := by
      rw [Real.dist_eq]
      exact hG_lip ξ hξ ξ' hξ'
    exact (dist_triangle _ (G ξ' (clampExtend hξ_max (F ξ))) _).trans (add_le_add h1 le_rfl)
  have hF_tend : Tendsto (fun ξ' ↦ dist (F ξ') (F ξ)) (𝓝[Icc α₀ ξ_max] ξ) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hF ξ hξ)
  have hGu_tend : Tendsto
      (fun ξ' ↦ dist (G ξ' (clampExtend hξ_max (F ξ))) (G ξ (clampExtend hξ_max (F ξ))))
      (𝓝[Icc α₀ ξ_max] ξ) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hG_cont ξ hξ ξ hξ)
  have hlim : Tendsto
      (fun ξ' ↦ K * dist (F ξ') (F ξ) +
        dist (G ξ' (clampExtend hξ_max (F ξ))) (G ξ (clampExtend hξ_max (F ξ))))
      (𝓝[Icc α₀ ξ_max] ξ) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hF_tend.const_mul K).add hGu_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ dist_nonneg) hbound

/-- Continuity of `\xi \mapsto \phi^c(\xi)` along the solution family on
`[\alpha_0, \xi_{\max}]`. -/
theorem continuousOn_convectivePhiMap {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ste ξ_max : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ_max : α₀ ≤ ξ_max) (hp : 0 ≤ p_star)
    (h_eps : ∀ ξ ∈ Icc α₀ ξ_max, epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1) :
    ContinuousOn
      (fun ξ ↦ convectivePhiMap L_star N_star a ν α₀ p_star ste ξ
        (clampExtend hξ_max
          (convectiveFamilySol L_star N_star a ν α₀ p_star ξ_max hcoeff ha hν hα₀ hξ_max hp
            h_eps ξ)))
      (Icc α₀ ξ_max) := by
  let F := convectiveFamilySol L_star N_star a ν α₀ p_star ξ_max hcoeff ha hν hα₀ hξ_max hp h_eps
  have hF_cont := continuousOn_convectiveFamilySol hcoeff ha hν hα₀ hξ_max hp h_eps
  let KE : ℝ := 1 / (a * L_m) * (N_bar + N_M * L_bar / L_m) * (ξ_max ^ 2 - α₀ ^ 2)
  have hE_cont : ContinuousOn
      (fun ξ ↦ tirskiiE L_star N_star a α₀ ξ (clampExtend hξ_max (F ξ))) (Icc α₀ ξ_max) := by
    refine continuousOn_of_lip_family hξ_max hF_cont (K := KE) (fun ξ _ ↦ ?_) (fun ξ _ ξ' hξ' ↦ ?_)
    · exact continuousOn_tirskiiE hcoeff hξ_max (continuous_clampExtend hξ_max (F ξ)).continuousOn
    · have hE_diff := abs_tirskiiE_sub_le hcoeff ha hα₀.le hξ'.1
        (continuous_clampExtend hξ_max (F ξ')).continuousOn
        (continuous_clampExtend hξ_max (F ξ)).continuousOn
        fun s _ ↦ abs_clampExtend_sub_le hξ_max (F ξ') (F ξ) s
      have hsq : ξ' ^ 2 - α₀ ^ 2 ≤ ξ_max ^ 2 - α₀ ^ 2 := by nlinarith [hξ'.1, hξ'.2]
      have hK_nn : 0 ≤ 1 / (a * L_m) * (N_bar + N_M * L_bar / L_m) :=
        mul_nonneg (div_nonneg zero_le_one (mul_pos ha hcoeff.L_m_pos).le)
          (add_nonneg hcoeff.N_bar_nonneg
            (div_nonneg (mul_nonneg hcoeff.N_M_pos.le hcoeff.L_bar_nonneg) hcoeff.L_m_pos.le))
      rw [dist_eq_norm]
      exact hE_diff.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq hK_nn) (norm_nonneg _))
  have hPhi_cont : ContinuousOn
      (fun ξ ↦ tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max (F ξ))) (Icc α₀ ξ_max) := by
    refine continuousOn_of_lip_family hξ_max hF_cont
      (K := phiTilde a ν L_m L_bar N_M N_bar α₀ ξ_max) (fun ξ _ ↦ ?_) (fun ξ _ ξ' hξ' ↦ ?_)
    · exact continuousOn_tirskiiPhi hcoeff hα₀ hξ_max
        (continuous_clampExtend hξ_max (F ξ)).continuousOn
    · rw [dist_eq_norm]
      exact abs_tirskiiPhi_sub_le_C hcoeff ha hν hα₀ hξ_max hξ' (F ξ') (F ξ)
  have hnum_cont : ContinuousOn
      (fun ξ ↦ a * α₀ ^ ν * p_star * ste *
        tirskiiE L_star N_star a α₀ ξ (clampExtend hξ_max (F ξ))) (Icc α₀ ξ_max) :=
    continuousOn_const.mul hE_cont
  have hden_cont : ContinuousOn
      (fun ξ ↦ 2 * (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max (F ξ))))
      (Icc α₀ ξ_max) :=
    continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hPhi_cont))
  have hdiv := hnum_cont.div hden_cont fun ξ hξ ↦ by
    have hnn : 0 ≤ tirskiiPhi L_star N_star a ν α₀ ξ (clampExtend hξ_max (F ξ)) :=
      tirskiiPhi_nonneg hcoeff hα₀.le hξ.1
    linarith [mul_nonneg hp hnn]
  exact hdiv.congr fun ξ _ ↦ convectivePhiMap_def ..

end ParametricContinuity

/-! ### 3. Envelope Bounds and Existence of Convective Stefan Solution -/

section EnvelopeAndExistence

/-- Nonnegativity of `convectivePhiMap` on `[\alpha_0, \infty)`. -/
theorem convectivePhiMap_nonneg {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ste ξ : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 ≤ a) (hα₀ : 0 ≤ α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star) (hste : 0 ≤ ste) :
    0 ≤ convectivePhiMap L_star N_star a ν α₀ p_star ste ξ u := by
  rw [convectivePhiMap_def]
  have hnum : 0 ≤ a * α₀ ^ ν * p_star * ste * tirskiiE L_star N_star a α₀ ξ u :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha (Real.rpow_nonneg hα₀ ν)) hp) hste)
      (tirskiiE_pos _ _ _ _ _ _).le
  have hden : 0 ≤ 2 * (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u) :=
    mul_nonneg zero_le_two
      (add_nonneg zero_le_one (mul_nonneg hp (tirskiiPhi_nonneg hcoeff hα₀ hξ)))
  exact div_nonneg hnum hden

/-- Envelope upper bound `\phi^c(\xi) \le \phi_2(\xi)` (`\eqref{e17}`, repaired). -/
theorem convectivePhiMap_le_phiUpper {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ste ξ : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hα₀ : 0 ≤ α₀) (hξ : α₀ ≤ ξ) (hp : 0 ≤ p_star) (hste : 0 ≤ ste)
    (hu : ContinuousOn u (Icc α₀ ξ)) :
    convectivePhiMap L_star N_star a ν α₀ p_star ste ξ u ≤
      phiUpper (a * α₀ ^ ν * p_star * ste / 2) a N_m L_M α₀ ξ := by
  rw [convectivePhiMap_def, phiUpper_def]
  have hC : 0 ≤ a * α₀ ^ ν * p_star * ste / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hα₀ ν)) hp) hste)
      zero_le_two
  have hden_ge : 2 ≤ 2 * (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u) := by
    nlinarith [mul_nonneg hp (tirskiiPhi_nonneg hcoeff hα₀ hξ (a := a) (ν := ν) (u := u))]
  have hE_le : tirskiiE L_star N_star a α₀ ξ u ≤ Real.exp (-(N_m / (a * L_M)) * (ξ ^ 2 - α₀ ^ 2)) :=
    tirskiiE_le hcoeff ha hα₀ hξ hu
  calc
    a * α₀ ^ ν * p_star * ste * tirskiiE L_star N_star a α₀ ξ u /
        (2 * (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u))
        ≤ a * α₀ ^ ν * p_star * ste * tirskiiE L_star N_star a α₀ ξ u / 2 :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hα₀ ν)) hp)
              hste) (tirskiiE_pos _ _ _ _ _ _).le) zero_lt_two hden_ge
    _ = (a * α₀ ^ ν * p_star * ste / 2) * tirskiiE L_star N_star a α₀ ξ u := by ring
    _ ≤ (a * α₀ ^ ν * p_star * ste / 2) * Real.exp (-(N_m / (a * L_M)) * (ξ ^ 2 - α₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left hE_le hC

/-- Strict envelope upper bound `\phi^c(\xi) < \phi_2(\xi)` when `\alpha_0 < \xi`, `0 < p^*`,
and `0 < \mathrm{Ste}`. -/
theorem convectivePhiMap_lt_phiUpper {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ste ξ : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hα₀ : 0 < α₀) (hξ : α₀ < ξ) (hp : 0 < p_star) (hste : 0 < ste)
    (hu : ContinuousOn u (Icc α₀ ξ)) :
    convectivePhiMap L_star N_star a ν α₀ p_star ste ξ u <
      phiUpper (a * α₀ ^ ν * p_star * ste / 2) a N_m L_M α₀ ξ := by
  have hphi_pos : 0 < tirskiiPhi L_star N_star a ν α₀ ξ u := by
    rw [tirskiiPhi_def]
    refine mul_pos (Real.rpow_pos_of_pos hα₀ ν) ?_
    have hE := continuousOn_tirskiiE hcoeff hξ.le hu (a := a)
    have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ ν) (Icc α₀ ξ) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (hα₀.trans_le hs.1).ne'
    have hg_cont : ContinuousOn
        (fun s ↦ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s))) (Icc α₀ ξ) :=
      hE.div (hrpow.mul (hcoeff.continuous_L.comp_continuousOn hu)) fun s hs ↦
        mul_ne_zero (Real.rpow_pos_of_pos (hα₀.trans_le hs.1) ν).ne' (hcoeff.L_pos _).ne'
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hg_cont.intervalIntegrable_of_Icc hξ.le) (fun s hs ↦ ?_) hξ
    exact div_pos (tirskiiE_pos _ _ _ _ _ _)
      (mul_pos (Real.rpow_pos_of_pos (hα₀.trans hs.1) ν) (hcoeff.L_pos _))
  have hC : 0 < a * α₀ ^ ν * p_star * ste / 2 :=
    div_pos (mul_pos (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hα₀ ν)) hp) hste) zero_lt_two
  have hden_gt : 2 < 2 * (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u) := by
    nlinarith [mul_pos hp hphi_pos]
  have hE_le : tirskiiE L_star N_star a α₀ ξ u ≤ Real.exp (-(N_m / (a * L_M)) * (ξ ^ 2 - α₀ ^ 2)) :=
    tirskiiE_le hcoeff ha hα₀.le hξ.le hu
  rw [convectivePhiMap_def, phiUpper_def]
  calc
    a * α₀ ^ ν * p_star * ste * tirskiiE L_star N_star a α₀ ξ u /
        (2 * (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ u))
        < a * α₀ ^ ν * p_star * ste * tirskiiE L_star N_star a α₀ ξ u / 2 :=
          div_lt_div_of_pos_left
            (mul_pos (mul_pos (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hα₀ ν)) hp) hste)
              (tirskiiE_pos _ _ _ _ _ _)) zero_lt_two hden_gt
    _ = (a * α₀ ^ ν * p_star * ste / 2) * tirskiiE L_star N_star a α₀ ξ u := by ring
    _ ≤ (a * α₀ ^ ν * p_star * ste / 2) * Real.exp (-(N_m / (a * L_M)) * (ξ ^ 2 - α₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left hE_le hC.le

/-- Core IVT melting-front root existence on `(\alpha_0, \xi_2)` given an upper-envelope root
`\xi_2` (`\eqref{44}`) on which contraction holds across `[\alpha_0, \xi_2]`. -/
theorem exists_convective_meltingRoot_of_phiUpper_root {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ste ξ₂ : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hp : 0 < p_star) (hste : 0 < ste)
    (hξ₂ : α₀ < ξ₂)
    (h_eps : ∀ ξ ∈ Icc α₀ ξ₂, epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1)
    (h_low : α₀ ^ (ν + 1) < a * α₀ ^ ν * p_star * ste / 2)
    (h_root : phiUpper (a * α₀ ^ ν * p_star * ste / 2) a N_m L_M α₀ ξ₂ = ξ₂ ^ (ν + 1)) :
    ∃ ξ_c u₂, α₀ < ξ_c ∧ ξ_c < ξ₂ ∧
      Continuous u₂ ∧ (∀ s, 0 < u₂ s ∧ u₂ s ≤ 1) ∧
      (∀ η ∈ Icc α₀ ξ_c,
        u₂ η = (1 + p_star * tirskiiPhi L_star N_star a ν α₀ η u₂) /
          (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ_c u₂)) ∧
      convectivePhiMap L_star N_star a ν α₀ p_star ste ξ_c u₂ = ξ_c ^ (ν + 1) := by
  let F := convectiveFamilySol L_star N_star a ν α₀ p_star ξ₂ hcoeff ha hν hα₀ hξ₂.le hp.le h_eps
  let g : ℝ → ℝ := fun ξ ↦
    convectivePhiMap L_star N_star a ν α₀ p_star ste ξ (clampExtend hξ₂.le (F ξ)) - ξ ^ (ν + 1)
  have hg_cont : ContinuousOn g (Icc α₀ ξ₂) :=
    (continuousOn_convectivePhiMap hcoeff ha hν hα₀ hξ₂.le hp.le h_eps).sub
      (continuousOn_id.rpow_const fun ξ hξ ↦ Or.inl (hα₀.trans_le hξ.1).ne')
  have hg_low : 0 < g α₀ := by
    dsimp only [g]
    rw [convectivePhiMap_self]
    exact sub_pos.mpr h_low
  have hg_high : g ξ₂ < 0 := by
    dsimp only [g]
    have hlt := convectivePhiMap_lt_phiUpper (ν := ν) hcoeff ha hα₀ hξ₂ hp hste
      (continuous_clampExtend hξ₂.le (F ξ₂)).continuousOn
    rw [h_root] at hlt
    exact sub_lt_zero.mpr hlt
  obtain ⟨ξ_c, hξc_mem, hξc_eq⟩ := intermediate_value_Ioo' hξ₂.le hg_cont ⟨hg_high, hg_low⟩
  have hξc_max : ξ_c ∈ Icc α₀ ξ₂ := Ioo_subset_Icc_self hξc_mem
  let sol := convectiveSol L_star N_star a ν α₀ p_star ξ_c hcoeff ha hν hα₀ hξc_mem.1.le hp.le
    (h_eps ξ_c hξc_max)
  let u₂ : ℝ → ℝ := clampExtend hξc_mem.1.le sol
  have heq_sol : EqOn (clampExtend hξ₂.le (F ξ_c)) u₂ (Icc α₀ ξ_c) := fun s hs ↦ by
    have hs_max : s ∈ Icc α₀ ξ₂ := ⟨hs.1, hs.2.trans hξc_mem.2.le⟩
    dsimp only [u₂]
    rw [clampExtend_apply_mem hξ₂.le (F ξ_c) hs_max, clampExtend_apply_mem hξc_mem.1.le sol hs]
    exact convectiveFamilySol_eq_convectiveSol hcoeff ha hν hα₀ hξ₂.le hp.le h_eps hξc_max
      ⟨s, hs⟩
  have hphi_eq : convectivePhiMap L_star N_star a ν α₀ p_star ste ξ_c u₂ = ξ_c ^ (ν + 1) := by
    have h1 : convectivePhiMap L_star N_star a ν α₀ p_star ste ξ_c
        (clampExtend hξ₂.le (F ξ_c)) = ξ_c ^ (ν + 1) := sub_eq_zero.mp hξc_eq
    rw [← h1, convectivePhiMap_def, convectivePhiMap_def,
      tirskiiE_congrOn hξc_mem.1.le heq_sol.symm,
      tirskiiPhi_congrOn hξc_mem.1.le heq_sol.symm]
  refine ⟨ξ_c, u₂, hξc_mem.1, hξc_mem.2, continuous_clampExtend hξc_mem.1.le sol,
    fun s ↦ ⟨clampExtend_convectiveSol_pos hcoeff ha hν hα₀ hξc_mem.1.le hp.le
        (h_eps ξ_c hξc_max) s,
      clampExtend_convectiveSol_le_one hcoeff ha hν hα₀ hξc_mem.1.le hp.le
        (h_eps ξ_c hξc_max) s⟩,
    fun η hη ↦ ?_, hphi_eq⟩
  have hspec := convectiveSol_spec hcoeff ha hν hα₀ hξc_mem.1.le hp.le
    (h_eps ξ_c hξc_max) η hη
  simpa only [u₂, clampExtend_apply_mem hξc_mem.1.le sol hη] using hspec

/-- Existence of a convective melting-front parameter `\xi_c \in (\alpha_0, \xi_2)` solving
`\phi^c(\xi_c) = \xi_c^{\nu + 1}` on `[\alpha_0, \xi_{\max}]` (repaired Theorem `\ref{th5}`). -/
theorem exists_convective_meltingRoot {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ste ξ_max : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν₀ : 0 ≤ ν) (hν : ν < 1) (hα₀ : 0 < α₀) (hp : 0 < p_star) (hste : 0 < ste)
    (hξ_max : α₀ < ξ_max)
    (h_eps : ∀ ξ ∈ Icc α₀ ξ_max, epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1)
    (h_low : α₀ ^ (ν + 1) < a * α₀ ^ ν * p_star * ste / 2)
    (h_high : phiUpper (a * α₀ ^ ν * p_star * ste / 2) a N_m L_M α₀ ξ_max < ξ_max ^ (ν + 1)) :
    ∃ ξ_c u₂, α₀ < ξ_c ∧ ξ_c < ξ_max ∧
      (∃ ξ₂, α₀ < ξ₂ ∧ ξ₂ < ξ_max ∧
        phiUpper (a * α₀ ^ ν * p_star * ste / 2) a N_m L_M α₀ ξ₂ = ξ₂ ^ (ν + 1) ∧
        ξ_c < ξ₂) ∧
      Continuous u₂ ∧ (∀ s, 0 < u₂ s ∧ u₂ s ≤ 1) ∧
      (∀ η ∈ Icc α₀ ξ_c,
        u₂ η = (1 + p_star * tirskiiPhi L_star N_star a ν α₀ η u₂) /
          (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ_c u₂)) ∧
      convectivePhiMap L_star N_star a ν α₀ p_star ste ξ_c u₂ = ξ_c ^ (ν + 1) := by
  have hC : 0 < a * α₀ ^ ν * p_star * ste / 2 :=
    div_pos (mul_pos (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hα₀ ν)) hp) hste) zero_lt_two
  obtain ⟨ξ₂, ⟨hξ₂_lo, hξ₂_hi, hξ₂_eq⟩, _⟩ :=
    existsUnique_root_phiUpper hC ha hcoeff.N_m_pos hcoeff.L_M_pos hα₀
      ((neg_lt_zero.mpr zero_lt_one).trans_le hν₀) hξ_max h_low h_high
  obtain ⟨ξ_c, u₂, hξc_lo, hξc_lt, hu_cont, hu_rng, hu_int, hroot⟩ :=
    exists_convective_meltingRoot_of_phiUpper_root hcoeff ha hν hα₀ hp hste hξ₂_lo
      (fun ξ hξ ↦ h_eps ξ ⟨hξ.1, hξ.2.trans hξ₂_hi.le⟩) h_low hξ₂_eq
  exact ⟨ξ_c, u₂, hξc_lo, hξc_lt.trans hξ₂_hi,
    ⟨ξ₂, hξ₂_lo, hξ₂_hi, hξ₂_eq, hξc_lt⟩, hu_cont, hu_rng, hu_int, hroot⟩

/-- Threshold-endpoint variant of `exists_convective_meltingRoot` when contraction holds on the
half-open interval `[\alpha_0, \xi_c^*)`. -/
theorem exists_convective_meltingRoot_of_xiStar {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ p_star ste ξ_c_star : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν₀ : 0 ≤ ν) (hν : ν < 1) (hα₀ : 0 < α₀) (hp : 0 < p_star) (hste : 0 < ste)
    (hξ_star : α₀ < ξ_c_star)
    (h_eps : ∀ ξ ∈ Ico α₀ ξ_c_star, epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1)
    (h_low : α₀ ^ (ν + 1) < a * α₀ ^ ν * p_star * ste / 2)
    (h_high :
      phiUpper (a * α₀ ^ ν * p_star * ste / 2) a N_m L_M α₀ ξ_c_star < ξ_c_star ^ (ν + 1)) :
    ∃ ξ_c u₂, α₀ < ξ_c ∧ ξ_c < ξ_c_star ∧
      (∃ ξ₂, α₀ < ξ₂ ∧ ξ₂ < ξ_c_star ∧
        phiUpper (a * α₀ ^ ν * p_star * ste / 2) a N_m L_M α₀ ξ₂ = ξ₂ ^ (ν + 1) ∧
        ξ_c < ξ₂) ∧
      Continuous u₂ ∧ (∀ s, 0 < u₂ s ∧ u₂ s ≤ 1) ∧
      (∀ η ∈ Icc α₀ ξ_c,
        u₂ η = (1 + p_star * tirskiiPhi L_star N_star a ν α₀ η u₂) /
          (1 + p_star * tirskiiPhi L_star N_star a ν α₀ ξ_c u₂)) ∧
      convectivePhiMap L_star N_star a ν α₀ p_star ste ξ_c u₂ = ξ_c ^ (ν + 1) := by
  have hC : 0 < a * α₀ ^ ν * p_star * ste / 2 :=
    div_pos (mul_pos (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hα₀ ν)) hp) hste) zero_lt_two
  obtain ⟨ξ₂, ⟨hξ₂_lo, hξ₂_hi, hξ₂_eq⟩, _⟩ :=
    existsUnique_root_phiUpper hC ha hcoeff.N_m_pos hcoeff.L_M_pos hα₀
      ((neg_lt_zero.mpr zero_lt_one).trans_le hν₀) hξ_star h_low h_high
  obtain ⟨ξ_c, u₂, hξc_lo, hξc_lt, hu_cont, hu_rng, hu_int, hroot⟩ :=
    exists_convective_meltingRoot_of_phiUpper_root hcoeff ha hν hα₀ hp hste hξ₂_lo
      (fun ξ hξ ↦ h_eps ξ ⟨hξ.1, hξ.2.trans_lt hξ₂_hi⟩) h_low hξ₂_eq
  exact ⟨ξ_c, u₂, hξc_lo, hξc_lt.trans hξ₂_hi,
    ⟨ξ₂, hξ₂_lo, hξ₂_hi, hξ₂_eq, hξc_lt⟩, hu_cont, hu_rng, hu_int, hroot⟩

/-- Existence of a classical similarity solution `(\theta_2, \beta)` to the one-phase generalized
Stefan problem with convective boundary condition on `z = \alpha(t)`, with `0 < u_2 \le 1`
globally (repaired Theorem `\ref{th6}`, `\eqref{e18}`–`\eqref{e19}`). -/
theorem exists_isConvectiveStefanSol {c ρ lam : ℝ → ℝ}
    {ν α₀ θ_m θ_star l_m γ_m q lam₀ c₀ ρ₀ a ste L_m L_M L_bar N_m N_M N_bar ξ_max : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz
      (dimlessThermalCond lam lam₀ θ_star (θ_m - θ_star))
      (dimlessHeatCap c ρ c₀ ρ₀ θ_star (θ_m - θ_star))
      L_m L_M L_bar N_m N_M N_bar)
    (hν₀ : 0 ≤ ν) (hν : ν < 1) (hα₀ : 0 < α₀) (hθ : θ_m ≠ θ_star)
    (hlam₀ : 0 < lam₀) (hc₀ : 0 < c₀) (hρ₀ : 0 < ρ₀) (hq : 0 < q) (hste : 0 < ste)
    (ha : a = lam₀ / (c₀ * ρ₀))
    (hste_eq : l_m * γ_m / (lam₀ * (θ_star - θ_m)) = 1 / (a * ste))
    (hξ_max : α₀ < ξ_max)
    (h_eps : ∀ ξ ∈ Icc α₀ ξ_max,
      epsConvective a ν L_m L_M L_bar N_M N_bar (q / (lam₀ * Real.sqrt Real.pi)) α₀ ξ < 1)
    (h_low : α₀ ^ (ν + 1) < a * α₀ ^ ν * (q / (lam₀ * Real.sqrt Real.pi)) * ste / 2)
    (h_high : phiUpper (a * α₀ ^ ν * (q / (lam₀ * Real.sqrt Real.pi)) * ste / 2)
      a N_m L_M α₀ ξ_max < ξ_max ^ (ν + 1)) :
    ∃ ξ_c u₂, α₀ < ξ_c ∧ ξ_c < ξ_max ∧ Continuous u₂ ∧ (∀ s, 0 < u₂ s ∧ u₂ s ≤ 1) ∧
      IsConvectiveODEBVP
        (dimlessThermalCond lam lam₀ θ_star (θ_m - θ_star))
        (dimlessHeatCap c ρ c₀ ρ₀ θ_star (θ_m - θ_star))
        a ν α₀ (q / (lam₀ * Real.sqrt Real.pi)) ste ξ_c u₂ ∧
      IsConvectiveStefanSol c ρ lam ν α₀ θ_m θ_star l_m γ_m q
        (fun z t ↦ θ_star + (θ_m - θ_star) * u₂ (similarityVar z t))
        (fun t ↦ 2 * ξ_c * Real.sqrt t) := by
  have ha_pos : 0 < a := by rw [ha]; exact div_pos hlam₀ (mul_pos hc₀ hρ₀)
  have hp_pos : 0 < q / (lam₀ * Real.sqrt Real.pi) :=
    div_pos hq (mul_pos hlam₀ (Real.sqrt_pos.mpr Real.pi_pos))
  obtain ⟨ξ_c, u₂, hξc_lo, hξc_hi, _, hu_cont, hu_rng, hu_int, hroot⟩ :=
    exists_convective_meltingRoot hcoeff ha_pos hν₀ hν hα₀ hp_pos hste hξ_max h_eps h_low h_high
  rw [convectivePhiMap_def] at hroot
  have hode : IsConvectiveODEBVP
      (dimlessThermalCond lam lam₀ θ_star (θ_m - θ_star))
      (dimlessHeatCap c ρ c₀ ρ₀ θ_star (θ_m - θ_star))
      a ν α₀ (q / (lam₀ * Real.sqrt Real.pi)) ste ξ_c u₂ :=
    (isConvectiveODEBVP_iff_integral hcoeff hα₀ hξc_lo ha_pos hp_pos.le hste.ne'
      hu_cont.continuousOn).mpr ⟨hu_int, hroot⟩
  have hpde := isConvectiveStefanSol_of_odeBVP hα₀ ha_pos hθ hlam₀.ne' hc₀.ne' hρ₀.ne' hste.ne'
    ha rfl hste_eq hode
  exact ⟨ξ_c, u₂, hξc_lo, hξc_hi, hu_cont, hu_rng, hode, hpde⟩

end EnvelopeAndExistence

end Papers.arxiv_2207_09104

end
