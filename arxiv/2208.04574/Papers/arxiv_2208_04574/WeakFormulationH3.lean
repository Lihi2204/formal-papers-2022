module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Mircea Birsan,
   Patrizio Neff, "A linear isotropic Cosserat shell model including terms up to $O(h^5)$.
   Existence and uniqueness", arXiv:2208.04574, https://arxiv.org/abs/2208.04574. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_04574.WeakFormulation

import Mathlib.Tactic.Ring

/-!
# Truncated $O(h^3)$ Variational Bilinear Form and Energy Functional

Continuous symmetric bilinear form `\mathcal{B}^{\mathrm{lin}}_{h^3}` (`\eqref{wfproblemh3}`) and
energy functional `\eqref{e89lh3}` for the linearized truncated $O(h^3)$ Cosserat shell model
(`linear-models.tex`, Section 3.3.2).

## Main declarations

- **Truncated $O(h^3)$ variational form & functional (`\eqref{e89lh3}`, `\eqref{wfproblemh3}`)**:
  `shellBilinFormH3`, `shellBilinFormH3_eq_integral`, `shellBilinFormH3_self_eq_integral`,
  `integrable_shellEnergyH3`, `shellBilinFormH3_symm`, `shellEnergyFunctionalH3`,
  `shellEnergyFunctionalH3_def`.

## Source correspondence

- `linear-models.tex` (`arXiv:2208.04574v1`, CC0 1.0):
  - Section 3.3.2 (`lines 945–984`, `\eqref{e89lh3}`, `\eqref{wfproblemh3}`).

## Formalization Notes

None for the definition of `\mathcal{B}^{\mathrm{lin}}_{h^3}` and `\eqref{e89lh3}` (`Theorem
\ref{th1h3}` existence hypotheses are analyzed in `ExistenceUniqueness.lean` and
`Th1h3Counterexample.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_04574

open Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Variational $O(h^3)$ Form `\eqref{wfproblemh3}` and Functional `\eqref{e89lh3}` -/

section VariationalFormH3

variable {ω : Opens ℝ²} {y₀ : ℝ² → ℝ³}

private lemma integral_add_eight {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) (h₆ : Integrable f₆ μ)
    (h₇ : Integrable f₇ μ) (h₈ : Integrable f₈ μ) :
    (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ) + (∫ x, f₅ x ∂μ) +
      (∫ x, f₆ x ∂μ) + (∫ x, f₇ x ∂μ) + (∫ x, f₈ x ∂μ) =
    ∫ x, (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x + f₇ x + f₈ x) ∂μ := by
  have h12 := h₁.fun_add h₂
  have h13 := h12.fun_add h₃
  have h14 := h13.fun_add h₄
  have h15 := h14.fun_add h₅
  have h16 := h15.fun_add h₆
  have h17 := h16.fun_add h₇
  rw [← integral_add h₁ h₂, ← integral_add h12 h₃, ← integral_add h13 h₄, ← integral_add h14 h₅,
    ← integral_add h15 h₆, ← integral_add h16 h₇, ← integral_add h17 h₈]

private lemma h3_integrand_factor (h K H D t1 t2 t3 t4 t5 t6 t7 t8 : ℝ) :
    (h + K * (h ^ 3 / 12)) * D * t1 + (h ^ 3 / 12) * D * t2 +
      -(h ^ 3 / 6) * H * D * t3 + -(h ^ 3 / 6) * H * D * t4 +
      (h ^ 3 / 12) * D * t5 + (h ^ 3 / 12) * D * t6 +
      (h + -(h ^ 3 / 12) * K) * D * t7 + (h ^ 3 / 12) * D * t8 =
    ((h + K * h ^ 3 / 12) * t1 + (h ^ 3 / 12) * t2 -
      (h ^ 3 / 6) * H * t3 - (h ^ 3 / 6) * H * t4 +
      (h ^ 3 / 12) * t5 + (h ^ 3 / 12) * t6 +
      (h - K * h ^ 3 / 12) * t7 + (h ^ 3 / 12) * t8) * D := by
  ring

private lemma h3_pointwise_id (μ lam μc Lc b₁ b₂ b₃ h K H D : ℝ)
    (B C E₁ K₁ E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ)
    {wPlus wMinus wSixth wH : ℝ} {S₁ S₂ SB₁ SB₂ KB₁ KB₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hwp : wPlus = (h + K * (h ^ 3 / 12)) * D)
    (hwm : wMinus = (h + -(h ^ 3 / 12) * K) * D)
    (hws : wSixth = (h ^ 3 / 12) * D)
    (hwh : wH = (-(h ^ 3 / 6) * H) * D)
    (hS₁ : S₁ = E₁ * B + C * K₁) (hS₂ : S₂ = E₂ * B + C * K₂)
    (hSB₁ : SB₁ = (E₁ * B + C * K₁) * B) (hSB₂ : SB₂ = (E₂ * B + C * K₂) * B)
    (hKB₁ : KB₁ = K₁ * B) (hKB₂ : KB₂ = K₂ * B) :
    wPlus * shellEnergyBilin μ lam μc E₁ E₂ +
      wSixth * shellEnergyBilin μ lam μc S₁ S₂ +
      wH * shellEnergyBilin μ lam μc E₁ S₂ +
      wH * shellEnergyBilin μ lam μc S₁ E₂ +
      wSixth * shellEnergyBilin μ lam μc E₁ SB₂ +
      wSixth * shellEnergyBilin μ lam μc SB₁ E₂ +
      wMinus * curvEnergyBilin μ Lc b₁ b₂ b₃ K₁ K₂ +
      wSixth * curvEnergyBilin μ Lc b₁ b₂ b₃ KB₁ KB₂ =
    shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ * D := by
  subst hwp hwm hws hwh hS₁ hS₂ hSB₁ hSB₂ hKB₁ hKB₂
  rw [shellEnergyBilinH3_def]
  dsimp only
  rw [shellEnergyBilin_symm μ lam μc (E₁ * B + C * K₁) E₂,
    shellEnergyBilin_symm μ lam μc ((E₁ * B + C * K₁) * B) E₂]
  exact h3_integrand_factor h K H D _ _ _ _ _ _ _ _

private lemma add_eight_eq {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : ℝ}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄)
    (h₅ : a₅ = b₅) (h₆ : a₆ = b₆) (h₇ : a₇ = b₇) (h₈ : a₈ = b₈) :
    a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ = b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ := by
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

private def shellBilinH3Raw {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (μ lam μc Lc b₁ b₂ b₃ : ℝ)
    {wPlus wMinus wSixth wH : ℝ² → ℝ}
    (hwPlus_m : AEStronglyMeasurable wPlus (volume.restrict (ω : Set ℝ²)))
    (hwPlus_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wPlus x| ≤ M)
    (hwMinus_m : AEStronglyMeasurable wMinus (volume.restrict (ω : Set ℝ²)))
    (hwMinus_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wMinus x| ≤ M)
    (hwSixth_m : AEStronglyMeasurable wSixth (volume.restrict (ω : Set ℝ²)))
    (hwSixth_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wSixth x| ≤ M)
    (hwH_m : AEStronglyMeasurable wH (volume.restrict (ω : Set ℝ²)))
    (hwH_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wH x| ≤ M)
    (Eop Kop Sop SBop KBop : A →L[ℝ] ShellL2Mat ω) :
    A →L[ℝ] A →L[ℝ] ℝ :=
  (weightedShellBilinL μ lam μc wPlus hwPlus_m hwPlus_b).bilinearComp Eop Eop +
    (weightedShellBilinL μ lam μc wSixth hwSixth_m hwSixth_b).bilinearComp Sop Sop +
    (weightedShellBilinL μ lam μc wH hwH_m hwH_b).bilinearComp Eop Sop +
    (weightedShellBilinL μ lam μc wH hwH_m hwH_b).bilinearComp Sop Eop +
    (weightedShellBilinL μ lam μc wSixth hwSixth_m hwSixth_b).bilinearComp Eop SBop +
    (weightedShellBilinL μ lam μc wSixth hwSixth_m hwSixth_b).bilinearComp SBop Eop +
    (weightedCurvBilinL μ Lc b₁ b₂ b₃ wMinus hwMinus_m hwMinus_b).bilinearComp Kop Kop +
    (weightedCurvBilinL μ Lc b₁ b₂ b₃ wSixth hwSixth_m hwSixth_b).bilinearComp KBop KBop

private lemma h3_integrand_ae {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ)
    (Kfn Hfn Dfn : ℝ² → ℝ) (Bmat Cmat : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    {wPlus wMinus wSixth wH : ℝ² → ℝ}
    (hwPlus_eq : ∀ x, wPlus x = (h + Kfn x * (h ^ 3 / 12)) * Dfn x)
    (hwMinus_eq : ∀ x, wMinus x = (h + -(h ^ 3 / 12) * Kfn x) * Dfn x)
    (hwSixth_eq : ∀ x, wSixth x = (h ^ 3 / 12) * Dfn x)
    (hwH_eq : ∀ x, wH x = (-(h ^ 3 / 6) * Hfn x) * Dfn x)
    (Eop Kop Sop SBop KBop : A →L[ℝ] ShellL2Mat ω)
    (hS_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (Sop z) x =
        shellL2MatEval (Eop z) x * Bmat x + Cmat x * shellL2MatEval (Kop z) x)
    (hSB_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (SBop z) x =
        (shellL2MatEval (Eop z) x * Bmat x + Cmat x * shellL2MatEval (Kop z) x) * Bmat x)
    (hKB_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (KBop z) x = shellL2MatEval (Kop z) x * Bmat x)
    (u v : A) :
    (fun x ↦
      wPlus x * shellEnergyBilin μ lam μc (shellL2MatEval (Eop u) x) (shellL2MatEval (Eop v) x) +
      wSixth x * shellEnergyBilin μ lam μc (shellL2MatEval (Sop u) x) (shellL2MatEval (Sop v) x) +
      wH x * shellEnergyBilin μ lam μc (shellL2MatEval (Eop u) x) (shellL2MatEval (Sop v) x) +
      wH x * shellEnergyBilin μ lam μc (shellL2MatEval (Sop u) x) (shellL2MatEval (Eop v) x) +
      wSixth x * shellEnergyBilin μ lam μc (shellL2MatEval (Eop u) x) (shellL2MatEval (SBop v) x) +
      wSixth x * shellEnergyBilin μ lam μc (shellL2MatEval (SBop u) x) (shellL2MatEval (Eop v) x) +
      wMinus x * curvEnergyBilin μ Lc b₁ b₂ b₃ (shellL2MatEval (Kop u) x)
        (shellL2MatEval (Kop v) x) +
      wSixth x * curvEnergyBilin μ Lc b₁ b₂ b₃ (shellL2MatEval (KBop u) x)
        (shellL2MatEval (KBop v) x)) =ᵐ[volume.restrict (ω : Set ℝ²)]
    fun x ↦
      shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h (Kfn x) (Hfn x) (Bmat x) (Cmat x)
        (shellL2MatEval (Eop u) x) (shellL2MatEval (Kop u) x)
        (shellL2MatEval (Eop v) x) (shellL2MatEval (Kop v) x) * Dfn x := by
  filter_upwards [hS_eval u, hS_eval v, hSB_eval u, hSB_eval v, hKB_eval u, hKB_eval v] with
    x hSu hSv hSBu hSBv hKBu hKBv
  exact h3_pointwise_id μ lam μc Lc b₁ b₂ b₃ h (Kfn x) (Hfn x) (Dfn x) (Bmat x) (Cmat x)
    (shellL2MatEval (Eop u) x) (shellL2MatEval (Kop u) x)
    (shellL2MatEval (Eop v) x) (shellL2MatEval (Kop v) x)
    (hwPlus_eq x) (hwMinus_eq x) (hwSixth_eq x) (hwH_eq x) hSu hSv hSBu hSBv hKBu hKBv

private lemma shellBilinH3Raw_eq_and_integrable
    {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ)
    (Kfn Hfn Dfn : ℝ² → ℝ) (Bmat Cmat : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    {wPlus wMinus wSixth wH : ℝ² → ℝ}
    (hwPlus_m : AEStronglyMeasurable wPlus (volume.restrict (ω : Set ℝ²)))
    (hwPlus_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wPlus x| ≤ M)
    (hwMinus_m : AEStronglyMeasurable wMinus (volume.restrict (ω : Set ℝ²)))
    (hwMinus_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wMinus x| ≤ M)
    (hwSixth_m : AEStronglyMeasurable wSixth (volume.restrict (ω : Set ℝ²)))
    (hwSixth_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wSixth x| ≤ M)
    (hwH_m : AEStronglyMeasurable wH (volume.restrict (ω : Set ℝ²)))
    (hwH_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wH x| ≤ M)
    (hwPlus_eq : ∀ x, wPlus x = (h + Kfn x * (h ^ 3 / 12)) * Dfn x)
    (hwMinus_eq : ∀ x, wMinus x = (h + -(h ^ 3 / 12) * Kfn x) * Dfn x)
    (hwSixth_eq : ∀ x, wSixth x = (h ^ 3 / 12) * Dfn x)
    (hwH_eq : ∀ x, wH x = (-(h ^ 3 / 6) * Hfn x) * Dfn x)
    (Eop Kop Sop SBop KBop : A →L[ℝ] ShellL2Mat ω)
    (hS_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (Sop z) x =
        shellL2MatEval (Eop z) x * Bmat x + Cmat x * shellL2MatEval (Kop z) x)
    (hSB_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (SBop z) x =
        (shellL2MatEval (Eop z) x * Bmat x + Cmat x * shellL2MatEval (Kop z) x) * Bmat x)
    (hKB_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (KBop z) x = shellL2MatEval (Kop z) x * Bmat x)
    (u v : A) :
    (shellBilinH3Raw μ lam μc Lc b₁ b₂ b₃ hwPlus_m hwPlus_b hwMinus_m hwMinus_b
      hwSixth_m hwSixth_b hwH_m hwH_b Eop Kop Sop SBop KBop u v =
      ∫ x in (ω : Set ℝ²),
        shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h (Kfn x) (Hfn x) (Bmat x) (Cmat x)
          (shellL2MatEval (Eop u) x) (shellL2MatEval (Kop u) x)
          (shellL2MatEval (Eop v) x) (shellL2MatEval (Kop v) x) * Dfn x) ∧
    Integrable (fun x ↦
      shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h (Kfn x) (Hfn x) (Bmat x) (Cmat x)
        (shellL2MatEval (Eop u) x) (shellL2MatEval (Kop u) x)
        (shellL2MatEval (Eop v) x) (shellL2MatEval (Kop v) x) * Dfn x)
      (volume.restrict (ω : Set ℝ²)) := by
  have i1 := integrable_weighted_shell μ lam μc wPlus hwPlus_m hwPlus_b (Eop u) (Eop v)
  have i2 := integrable_weighted_shell μ lam μc wSixth hwSixth_m hwSixth_b (Sop u) (Sop v)
  have i3 := integrable_weighted_shell μ lam μc wH hwH_m hwH_b (Eop u) (Sop v)
  have i4 := integrable_weighted_shell μ lam μc wH hwH_m hwH_b (Sop u) (Eop v)
  have i5 := integrable_weighted_shell μ lam μc wSixth hwSixth_m hwSixth_b (Eop u) (SBop v)
  have i6 := integrable_weighted_shell μ lam μc wSixth hwSixth_m hwSixth_b (SBop u) (Eop v)
  have i7 := integrable_weighted_curv μ Lc b₁ b₂ b₃ wMinus hwMinus_m hwMinus_b (Kop u) (Kop v)
  have i8 := integrable_weighted_curv μ Lc b₁ b₂ b₃ wSixth hwSixth_m hwSixth_b (KBop u) (KBop v)
  have hae := h3_integrand_ae μ lam μc Lc b₁ b₂ b₃ h Kfn Hfn Dfn Bmat Cmat
    hwPlus_eq hwMinus_eq hwSixth_eq hwH_eq Eop Kop Sop SBop KBop hS_eval hSB_eval hKB_eval u v
  have hexp :
      shellBilinH3Raw μ lam μc Lc b₁ b₂ b₃ hwPlus_m hwPlus_b hwMinus_m hwMinus_b
        hwSixth_m hwSixth_b hwH_m hwH_b Eop Kop Sop SBop KBop u v =
      (weightedShellBilinL μ lam μc wPlus hwPlus_m hwPlus_b).bilinearComp Eop Eop u v +
        (weightedShellBilinL μ lam μc wSixth hwSixth_m hwSixth_b).bilinearComp Sop Sop u v +
        (weightedShellBilinL μ lam μc wH hwH_m hwH_b).bilinearComp Eop Sop u v +
        (weightedShellBilinL μ lam μc wH hwH_m hwH_b).bilinearComp Sop Eop u v +
        (weightedShellBilinL μ lam μc wSixth hwSixth_m hwSixth_b).bilinearComp Eop SBop u v +
        (weightedShellBilinL μ lam μc wSixth hwSixth_m hwSixth_b).bilinearComp SBop Eop u v +
        (weightedCurvBilinL μ Lc b₁ b₂ b₃ wMinus hwMinus_m hwMinus_b).bilinearComp Kop Kop u v +
        (weightedCurvBilinL μ Lc b₁ b₂ b₃ wSixth hwSixth_m hwSixth_b).bilinearComp
          KBop KBop u v := by
    simp only [shellBilinH3Raw, add_apply]
  refine ⟨hexp.trans ((add_eight_eq
    (weightedShell_bilinearComp_eq μ lam μc wPlus hwPlus_m hwPlus_b Eop Eop u v)
    (weightedShell_bilinearComp_eq μ lam μc wSixth hwSixth_m hwSixth_b Sop Sop u v)
    (weightedShell_bilinearComp_eq μ lam μc wH hwH_m hwH_b Eop Sop u v)
    (weightedShell_bilinearComp_eq μ lam μc wH hwH_m hwH_b Sop Eop u v)
    (weightedShell_bilinearComp_eq μ lam μc wSixth hwSixth_m hwSixth_b Eop SBop u v)
    (weightedShell_bilinearComp_eq μ lam μc wSixth hwSixth_m hwSixth_b SBop Eop u v)
    (weightedCurv_bilinearComp_eq μ Lc b₁ b₂ b₃ wMinus hwMinus_m hwMinus_b Kop Kop u v)
    (weightedCurv_bilinearComp_eq μ Lc b₁ b₂ b₃ wSixth hwSixth_m hwSixth_b KBop KBop u v)).trans
    ((integral_add_eight i1 i2 i3 i4 i5 i6 i7 i8).trans (integral_congr_ae hae))), ?_⟩
  exact (((((((i1.fun_add i2).fun_add i3).fun_add i4).fun_add i5).fun_add i6).fun_add
    i7).fun_add i8).congr hae

/-- Continuous bilinear form `\mathcal{B}^{\mathrm{lin}}_{h^3}` of the truncated $O(h^3)$
linear Cosserat shell model (`\eqref{wfproblemh3}`). -/
def shellBilinFormH3 (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) :
    AdmissibleSpace ω →L[ℝ] AdmissibleSpace ω →L[ℝ] ℝ :=
  let g := geom_tensors_meas_bd hy₀ hΘ ha₀ hdet hκ
  let hB := g.1; let hC := g.2.1; let hH := g.2.2.1; let hK := g.2.2.2.1; let hD := g.2.2.2.2
  let Eop := linStrainOp hy₀ hΘ ha₀ hdet
  let Kop := linCurvOp hy₀ hΘ ha₀ hdet
  let Bop := mulMatRightL (tensorB y₀) hB.1 hB.2
  let Cop := mulMatLeftL (tensorC y₀) hC.1 hC.2
  let Sop := Bop.comp Eop + Cop.comp Kop
  let SBop := Bop.comp Sop
  let KBop := Bop.comp Kop
  let wPlus := prod_aesm_bd (add_aesm_bd (const_aesm_bd h)
    (prod_aesm_bd hK (const_aesm_bd (h ^ 3 / 12)))) hD
  let wMinus := prod_aesm_bd (add_aesm_bd (const_aesm_bd h)
    (prod_aesm_bd (const_aesm_bd (-(h ^ 3 / 12))) hK)) hD
  let wSixth := prod_aesm_bd (const_aesm_bd (h ^ 3 / 12)) hD
  let wH := prod_aesm_bd (prod_aesm_bd (const_aesm_bd (-(h ^ 3 / 6))) hH) hD
  shellBilinH3Raw μ lam μc Lc b₁ b₂ b₃ wPlus.1 wPlus.2 wMinus.1 wMinus.2
    wSixth.1 wSixth.2 wH.1 wH.2 Eop Kop Sop SBop KBop

/-- Integral representation of `shellBilinFormH3` matching `\eqref{wfproblemh3}` (`lines 965–979`).
-/
theorem shellBilinFormH3_eq_integral (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (u v : AdmissibleSpace ω) :
    shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u v =
      ∫ x in (ω : Set ℝ²),
        shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
          (tensorB y₀ x) (tensorC y₀ x)
          (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x)
          (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x)
          (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet v) x)
          (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet v) x) *
          (gradTheta0 y₀ x).det := by
  let g := geom_tensors_meas_bd hy₀ hΘ ha₀ hdet hκ
  let hB := g.1; let hC := g.2.1; let hH := g.2.2.1; let hK := g.2.2.2.1; let hD := g.2.2.2.2
  let Eop := linStrainOp hy₀ hΘ ha₀ hdet
  let Kop := linCurvOp hy₀ hΘ ha₀ hdet
  unfold shellBilinFormH3
  exact (shellBilinH3Raw_eq_and_integrable μ lam μc Lc b₁ b₂ b₃ h
    (gaussCurv y₀) (meanCurv y₀) (fun x ↦ (gradTheta0 y₀ x).det) (tensorB y₀) (tensorC y₀)
    _ _ _ _ _ _ _ _
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    Eop Kop _ _ _
    (sop_eval_ae (tensorB y₀) (tensorC y₀) hB.1 hB.2 hC.1 hC.2 Eop Kop)
    (sbop_eval_ae (tensorB y₀) (tensorC y₀) hB.1 hB.2 hC.1 hC.2 Eop Kop)
    (kbop_eval_ae (tensorB y₀) hB.1 hB.2 Kop)
    u v).1

/-- Diagonal integral representation of `shellBilinFormH3` via `shellEnergyH3`. -/
theorem shellBilinFormH3_self_eq_integral (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (u : AdmissibleSpace ω) :
    shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u u =
      ∫ x in (ω : Set ℝ²),
        shellEnergyH3 μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
          (tensorB y₀ x) (tensorC y₀ x)
          (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x)
          (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x) *
          (gradTheta0 y₀ x).det := by
  refine (shellBilinFormH3_eq_integral hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u u).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      congrArg (· * (gradTheta0 y₀ x).det)
        (shellEnergyBilinH3_self μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
          (tensorB y₀ x) (tensorC y₀ x) _ _)))

/-- Integrability of the truncated $O(h^3)$ weighted shell energy density over `\omega`. -/
theorem integrable_shellEnergyH3 (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (u : AdmissibleSpace ω) :
    Integrable
      (fun x ↦ shellEnergyH3 μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
        (tensorB y₀ x) (tensorC y₀ x)
        (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x)
        (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x) *
        (gradTheta0 y₀ x).det)
      (volume.restrict (ω : Set ℝ²)) := by
  let g := geom_tensors_meas_bd hy₀ hΘ ha₀ hdet hκ
  let hB := g.1; let hC := g.2.1; let hH := g.2.2.1; let hK := g.2.2.2.1; let hD := g.2.2.2.2
  let Eop := linStrainOp hy₀ hΘ ha₀ hdet
  let Kop := linCurvOp hy₀ hΘ ha₀ hdet
  let Bop := mulMatRightL (tensorB y₀) hB.1 hB.2
  let Cop := mulMatLeftL (tensorC y₀) hC.1 hC.2
  let Sop := Bop.comp Eop + Cop.comp Kop
  let SBop := Bop.comp Sop
  let KBop := Bop.comp Kop
  let wPlus := prod_aesm_bd (add_aesm_bd (const_aesm_bd h)
    (prod_aesm_bd hK (const_aesm_bd (h ^ 3 / 12)))) hD
  let wMinus := prod_aesm_bd (add_aesm_bd (const_aesm_bd h)
    (prod_aesm_bd (const_aesm_bd (-(h ^ 3 / 12))) hK)) hD
  let wSixth := prod_aesm_bd (const_aesm_bd (h ^ 3 / 12)) hD
  let wH := prod_aesm_bd (prod_aesm_bd (const_aesm_bd (-(h ^ 3 / 6))) hH) hD
  refine (shellBilinH3Raw_eq_and_integrable μ lam μc Lc b₁ b₂ b₃ h
    (gaussCurv y₀) (meanCurv y₀) (fun x ↦ (gradTheta0 y₀ x).det) (tensorB y₀) (tensorC y₀)
    wPlus.1 wPlus.2 wMinus.1 wMinus.2 wSixth.1 wSixth.2 wH.1 wH.2
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    Eop Kop Sop SBop KBop
    (sop_eval_ae (tensorB y₀) (tensorC y₀) hB.1 hB.2 hC.1 hC.2 Eop Kop)
    (sbop_eval_ae (tensorB y₀) (tensorC y₀) hB.1 hB.2 hC.1 hC.2 Eop Kop)
    (kbop_eval_ae (tensorB y₀) hB.1 hB.2 Kop)
    u u).2.congr (Filter.Eventually.of_forall fun x ↦
      congrArg (· * (gradTheta0 y₀ x).det)
        (shellEnergyBilinH3_self μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
          (tensorB y₀ x) (tensorC y₀ x) _ _))

/-- Symmetry of `shellBilinFormH3`. -/
theorem shellBilinFormH3_symm (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (u v : AdmissibleSpace ω) :
    shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u v =
      shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h v u :=
  (shellBilinFormH3_eq_integral hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u v).trans
    ((integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      congrArg (· * (gradTheta0 y₀ x).det)
        (shellEnergyBilinH3_symm μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
          (tensorB y₀ x) (tensorC y₀ x) _ _ _ _))).trans
      (shellBilinFormH3_eq_integral hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h v u).symm)

/-- Linearized truncated $O(h^3)$ variational energy functional (`\eqref{e89lh3}`). -/
def shellEnergyFunctionalH3 (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (PiLin : StrongDual ℝ (AdmissibleSpace ω))
    (u : AdmissibleSpace ω) : ℝ :=
  shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u u - PiLin u

theorem shellEnergyFunctionalH3_def (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (PiLin : StrongDual ℝ (AdmissibleSpace ω))
    (u : AdmissibleSpace ω) :
    shellEnergyFunctionalH3 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h PiLin u =
      shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u u - PiLin u := by
  rfl

end VariationalFormH3

end Papers.arxiv_2208_04574

end
