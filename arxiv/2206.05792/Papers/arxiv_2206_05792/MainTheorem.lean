module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Berezansky, Elena Braverman,
   "Exponential stability for a system of second and first order delay differential equations",
   arXiv:2206.05792, https://arxiv.org/abs/2206.05792, DOI:
   https://doi.org/10.1016/j.aml.2022.108127. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05792.Defs
public import Papers.arxiv_2206_05792.Theorem31

import PaperLib.LinearAlgebra.Matrix.MMatrixMinor
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Corollary 2.2 and Decoupled Remarks for Berezansky–Braverman (`arXiv:2206.05792`)

Formalization of the remaining main results in Section 2 (`\section{The Main Result}`) and the
decoupled-equation remark in `main.tex`:

* **Corollary 2.2** (`\label{c3.1}`, `main.tex:388–429`): when the second-order damping and
  stiffness terms are undelayed (`τ₁ = τ₂ = 0`, equation `(3.13)`), condition `(3.14)` guarantees
  positivity of all leading principal minors of `B = I - A` and uniform exponential stability
  (`corollary31_uniformExpStable`, `corollary31_uniformExpStable_undelayed`).
* **Remark items 1)–2)** (`main.tex:488–514`): decoupling at `a₃ ≡ 0, b₂ ≡ 0` yields stability
  criteria for the standalone scalar second-order DDE (`remark_decoupled_system_uniformExpStable`,
  `remark_scalar_secondOrder_uniformExpStable`,
  `remark_scalar_secondOrder_uniformExpStable_fiveByFive`, restoring the missing `τ₁` entry in row 2
  at `main.tex:500`) and for the standalone scalar first-order DDE under `σ₁ B₁ < 1`
  (`remark_scalar_firstOrder_uniformExpStable`).
-/

public section

namespace Papers.arxiv_2206_05792

open Filter MeasureTheory Set
open scoped ENNReal Matrix Topology

/-! ### 1. Corollary 2.2 (`\label{c3.1}`, `main.tex:388–429`) -/

section Corollary31

private lemma essSupOn_zero_div (S : Set ℝ) (f : ℝ → ℝ) : essSupOn S (0 / f) = 0 := by
  convert essSupOn_zero S using 2
  ext t
  simp

private lemma det_fin4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det = ∑ j : Fin 4, (-1) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det :=
  Matrix.det_succ_row_zero M

private lemma det_leadingPrincipalMinor_corollary31
    (c03 c10 c13 c20 c21 c23 c30 σ₁ c40 c43 : ℝ) :
    let A : Matrix (Fin 5) (Fin 5) ℝ :=
      Matrix.of
        ![![0, 0, 0, c03, 0],
          ![c10, 0, 0, c13, 0],
          ![c20, c21, 0, c23, 0],
          ![c30, 0, 0, 0, σ₁],
          ![c40, 0, 0, c43, 0]]
    let B : Matrix (Fin 5) (Fin 5) ℝ := 1 - A
    ∀ (p : ℕ) (hp : p ≤ 5),
      B.leadingPrincipalMinor hp =
        if p ≤ 3 then 1
        else if p = 4 then 1 - c03 * c30
        else 1 - (σ₁ * c43 + σ₁ * c40 * c03 + c03 * c30) := by
  intro A B p hp
  interval_cases p
  · rw [Matrix.leadingPrincipalMinor_zero]; norm_num
  · rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one]
    simp [B, A, Matrix.leadingPrincipalSubmatrix_apply]
  · rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_two]
    simp [B, A, Matrix.leadingPrincipalSubmatrix_apply]
  · rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_three]
    simp [B, A, Matrix.leadingPrincipalSubmatrix_apply]
  · rw [Matrix.leadingPrincipalMinor_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [B, A, Matrix.leadingPrincipalSubmatrix_apply, Matrix.submatrix_apply,
      Matrix.det_fin_three, Fin.succAbove]
    ring
  · rw [Matrix.leadingPrincipalMinor_self, Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp [B, A, det_fin4, Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.det_fin_three, Fin.succAbove]
    ring

/-- **Corollary 2.2** (`\label{c3.1}`, `main.tex:388–429`, `CoupledDelayEq` form):
for system `(3.13), (2.2)` with `τ₁ = 0` and `τ₂ = 0`, under `0 < αᵢ ≤ aᵢ(t) ≤ Aᵢ` (`i = 1, 2`),
`|a₃(t)| ≤ A₃`, `0 < β₁ ≤ b₁(t) ≤ B₁`, `|b₂(t)| ≤ B₂`, `4 A₂ ≤ α₁²`, and `(3.14)`:
`σ₁ ‖b₁‖ + σ₁ ‖b₂‖ ‖a₃/a₂‖ + ‖a₃/a₂‖ ‖b₂/b₁‖ < 1`,
all leading principal minors of `I - A` are strictly positive and the system is uniformly
exponentially stable. -/
theorem corollary31_uniformExpStable {eq : CoupledDelayEq} (heq : eq.IsAdmissible)
    (hτ₁ : eq.τ₁ = 0) (hτ₂ : eq.τ₂ = 0)
    {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ} (ht₀ : 0 ≤ t₀)
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂)
    (h314 :
      eq.σ₁ * essSupOn (Ici t₀) eq.b₁ +
        eq.σ₁ * essSupOn (Ici t₀) eq.b₂ * essSupOn (Ici t₀) (eq.a₃ / eq.a₂) +
        essSupOn (Ici t₀) (eq.a₃ / eq.a₂) * essSupOn (Ici t₀) (eq.b₂ / eq.b₁) < 1) :
    IsUniformlyExpStable eq := by
  have hnn := heq.stabilityMatrix_isEntrywiseNonneg t₀
  have hA_eq : stabilityMatrix t₀ eq =
      Matrix.of
        ![![0, 0, 0, essSupOn (Ici t₀) (eq.a₃ / eq.a₂), 0],
          ![essSupOn (Ici t₀) (eq.a₂ / eq.a₁), 0, 0, essSupOn (Ici t₀) (eq.a₃ / eq.a₁), 0],
          ![essSupOn (Ici t₀) eq.a₂, essSupOn (Ici t₀) eq.a₁, 0, essSupOn (Ici t₀) eq.a₃, 0],
          ![essSupOn (Ici t₀) (eq.b₂ / eq.b₁), 0, 0, 0, eq.σ₁],
          ![essSupOn (Ici t₀) eq.b₂, 0, 0, essSupOn (Ici t₀) eq.b₁, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stabilityMatrix_apply, hτ₁, hτ₂]
  have hlpm : ∀ (p : ℕ) (hp : p ≤ 5),
      0 < ((1 : Matrix (Fin 5) (Fin 5) ℝ) - stabilityMatrix t₀ eq).leadingPrincipalMinor hp := by
    intro p hp
    rw [hA_eq, det_leadingPrincipalMinor_corollary31]
    have h03 := essSupOn_nonneg (Ici t₀) (eq.a₃ / eq.a₂)
    have h40 := essSupOn_nonneg (Ici t₀) eq.b₂
    have h43 := essSupOn_nonneg (Ici t₀) eq.b₁
    have hσ₁ := heq.σ₁_nonneg
    split_ifs with h1 h2
    · exact zero_lt_one
    · have hprod1 : 0 ≤ eq.σ₁ * essSupOn (Ici t₀) eq.b₁ := mul_nonneg hσ₁ h43
      have hprod2 :
          0 ≤ eq.σ₁ * essSupOn (Ici t₀) eq.b₂ * essSupOn (Ici t₀) (eq.a₃ / eq.a₂) :=
        mul_nonneg (mul_nonneg hσ₁ h40) h03
      linarith
    · linarith
  exact theorem31_uniformExpStable heq ht₀ hb
    ((Matrix.perronRoot_lt_one_iff_forall_leadingPrincipalMinor_pos hnn).mpr hlpm)

/-- **Corollary 2.2** (`\label{c3.1}`, `main.tex:388–429`, direct undelayed-`(x, \dot{x})` form):
specialization to `x''(t) + a₁(t) x'(t) + a₂(t) x(t) + a₃(t) u(h(t)) = 0` coupled with `(2.2)`. -/
theorem corollary31_uniformExpStable_undelayed
    {a₁ a₂ a₃ b₁ b₂ h g₁ g₂ : ℝ → ℝ} {τ σ₁ σ₂ : ℝ}
    (ha₁ : MemLp a₁ ∞ (volume.restrict (Ici 0)))
    (ha₂ : MemLp a₂ ∞ (volume.restrict (Ici 0)))
    (ha₃ : MemLp a₃ ∞ (volume.restrict (Ici 0)))
    (hb₁ : MemLp b₁ ∞ (volume.restrict (Ici 0)))
    (hb₂ : MemLp b₂ ∞ (volume.restrict (Ici 0)))
    (hh : AEMeasurable h (volume.restrict (Ici 0)))
    (hg₁ : AEMeasurable g₁ (volume.restrict (Ici 0)))
    (hg₂ : AEMeasurable g₂ (volume.restrict (Ici 0)))
    (hτ : ∀ t ≥ (0 : ℝ), 0 ≤ t - h t ∧ t - h t ≤ τ)
    (hσ₁ : ∀ t ≥ (0 : ℝ), 0 ≤ t - g₁ t ∧ t - g₁ t ≤ σ₁)
    (hσ₂ : ∀ t ≥ (0 : ℝ), 0 ≤ t - g₂ t ∧ t - g₂ t ≤ σ₂)
    {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ} (ht₀ : 0 ≤ t₀)
    (hb : Theorem31Bounds
      { a₁ := a₁, a₂ := a₂, a₃ := a₃, b₁ := b₁, b₂ := b₂,
        h₁ := id, h₂ := id, h₃ := h, g₁ := g₁, g₂ := g₂,
        τ₁ := 0, τ₂ := 0, τ₃ := τ, σ₁ := σ₁, σ₂ := σ₂ }
      t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂)
    (h314 :
      σ₁ * essSupOn (Ici t₀) b₁ +
        σ₁ * essSupOn (Ici t₀) b₂ * essSupOn (Ici t₀) (a₃ / a₂) +
        essSupOn (Ici t₀) (a₃ / a₂) * essSupOn (Ici t₀) (b₂ / b₁) < 1) :
    IsUniformlyExpStable
      { a₁ := a₁, a₂ := a₂, a₃ := a₃, b₁ := b₁, b₂ := b₂,
        h₁ := id, h₂ := id, h₃ := h, g₁ := g₁, g₂ := g₂,
        τ₁ := 0, τ₂ := 0, τ₃ := τ, σ₁ := σ₁, σ₂ := σ₂ } := by
  let eq : CoupledDelayEq :=
    { a₁ := a₁, a₂ := a₂, a₃ := a₃, b₁ := b₁, b₂ := b₂,
      h₁ := id, h₂ := id, h₃ := h, g₁ := g₁, g₂ := g₂,
      τ₁ := 0, τ₂ := 0, τ₃ := τ, σ₁ := σ₁, σ₂ := σ₂ }
  have heq : eq.IsAdmissible := (eq.isAdmissible_iff).mpr
    ⟨ha₁, ha₂, ha₃, hb₁, hb₂, measurable_id.aemeasurable, measurable_id.aemeasurable,
      hh, hg₁, hg₂, fun _ _ ↦ by simp [eq], fun _ _ ↦ by simp [eq], hτ, hσ₁, hσ₂⟩
  exact corollary31_uniformExpStable heq rfl rfl ht₀ hb h314

end Corollary31

/-! ### 2. Decoupled Equations Remark (`main.tex:488–514`) -/

section DecoupledRemarks

/-- Solution predicate for the standalone homogeneous scalar second-order delay equation
`\ddot{x}(t) + a₁(t) \dot{x}(h₁(t)) + a₂(t) x(h₂(t)) = 0` on `[t₀, ∞)` with initial data
`x(t) = φ₁(t), \dot{x}(t) = φ₂(t)` for `t ≤ t₀`. -/
def IsScalarSecondOrderDelaySol (a₁ a₂ h₁ h₂ : ℝ → ℝ) (t₀ : ℝ)
    (φ₁ φ₂ x : ℝ → ℝ) : Prop :=
  (∀ t ≤ t₀, x t = φ₁ t) ∧
  ODE.IsLocallyACOnIci x t₀ ∧
  ODE.IsLocallyACOnIci (vel φ₂ t₀ x) t₀ ∧
  (∀ t ≥ t₀, HasDerivWithinAt x (vel φ₂ t₀ x t) (Ici t₀) t) ∧
  (∀ᵐ t ∂volume.restrict (Ioi t₀),
    HasDerivAt (vel φ₂ t₀ x) (-a₁ t * vel φ₂ t₀ x (h₁ t) - a₂ t * x (h₂ t)) t)

/-- Definitional unfolding of `IsScalarSecondOrderDelaySol`. -/
theorem isScalarSecondOrderDelaySol_def (a₁ a₂ h₁ h₂ : ℝ → ℝ) (t₀ : ℝ)
    (φ₁ φ₂ x : ℝ → ℝ) :
    IsScalarSecondOrderDelaySol a₁ a₂ h₁ h₂ t₀ φ₁ φ₂ x =
      ((∀ t ≤ t₀, x t = φ₁ t) ∧
      ODE.IsLocallyACOnIci x t₀ ∧
      ODE.IsLocallyACOnIci (vel φ₂ t₀ x) t₀ ∧
      (∀ t ≥ t₀, HasDerivWithinAt x (vel φ₂ t₀ x t) (Ici t₀) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioi t₀),
        HasDerivAt (vel φ₂ t₀ x) (-a₁ t * vel φ₂ t₀ x (h₁ t) - a₂ t * x (h₂ t)) t)) := by
  rfl

/-- Equivalence characterization of `IsScalarSecondOrderDelaySol`. -/
@[simp, grind =]
theorem isScalarSecondOrderDelaySol_iff (a₁ a₂ h₁ h₂ : ℝ → ℝ) (t₀ : ℝ)
    (φ₁ φ₂ x : ℝ → ℝ) :
    IsScalarSecondOrderDelaySol a₁ a₂ h₁ h₂ t₀ φ₁ φ₂ x ↔
      (∀ t ≤ t₀, x t = φ₁ t) ∧
      ODE.IsLocallyACOnIci x t₀ ∧
      ODE.IsLocallyACOnIci (vel φ₂ t₀ x) t₀ ∧
      (∀ t ≥ t₀, HasDerivWithinAt x (vel φ₂ t₀ x t) (Ici t₀) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioi t₀),
        HasDerivAt (vel φ₂ t₀ x) (-a₁ t * vel φ₂ t₀ x (h₁ t) - a₂ t * x (h₂ t)) t) := by
  rw [isScalarSecondOrderDelaySol_def]

/-- Uniform exponential stability of the scalar second-order delay differential equation
`\ddot{x}(t) + a₁(t) \dot{x}(h₁(t)) + a₂(t) x(h₂(t)) = 0`. -/
def IsScalarSecondOrderUniformlyExpStable (a₁ a₂ h₁ h₂ : ℝ → ℝ) (τ₁ τ₂ : ℝ) : Prop :=
  ∃ M > (0 : ℝ), ∃ μ > (0 : ℝ),
    ∀ t₀ ≥ (0 : ℝ), ∀ φ₁ φ₂ : ℝ → ℝ,
      Measurable (Set.domRestrict (Icc (t₀ - max τ₁ τ₂) t₀) φ₁) →
      Measurable (Set.domRestrict (Icc (t₀ - max τ₁ τ₂) t₀) φ₂) →
      (∃ C₁ : ℝ, ∀ t ∈ Icc (t₀ - max τ₁ τ₂) t₀, |φ₁ t| ≤ C₁) →
      (∃ C₂ : ℝ, ∀ t ∈ Icc (t₀ - max τ₁ τ₂) t₀, |φ₂ t| ≤ C₂) →
      ∀ x : ℝ → ℝ, IsScalarSecondOrderDelaySol a₁ a₂ h₁ h₂ t₀ φ₁ φ₂ x →
      ∀ t ≥ t₀,
        |x t| ≤ M * Real.exp (-μ * (t - t₀)) *
          sSup ((fun s ↦ |φ₁ s| + |φ₂ s|) '' Icc (t₀ - max τ₁ τ₂) t₀)

/-- Definitional unfolding of `IsScalarSecondOrderUniformlyExpStable`. -/
theorem isScalarSecondOrderUniformlyExpStable_def (a₁ a₂ h₁ h₂ : ℝ → ℝ) (τ₁ τ₂ : ℝ) :
    IsScalarSecondOrderUniformlyExpStable a₁ a₂ h₁ h₂ τ₁ τ₂ =
      (∃ M > (0 : ℝ), ∃ μ > (0 : ℝ),
        ∀ t₀ ≥ (0 : ℝ), ∀ φ₁ φ₂ : ℝ → ℝ,
          Measurable (Set.domRestrict (Icc (t₀ - max τ₁ τ₂) t₀) φ₁) →
          Measurable (Set.domRestrict (Icc (t₀ - max τ₁ τ₂) t₀) φ₂) →
          (∃ C₁ : ℝ, ∀ t ∈ Icc (t₀ - max τ₁ τ₂) t₀, |φ₁ t| ≤ C₁) →
          (∃ C₂ : ℝ, ∀ t ∈ Icc (t₀ - max τ₁ τ₂) t₀, |φ₂ t| ≤ C₂) →
          ∀ x : ℝ → ℝ, IsScalarSecondOrderDelaySol a₁ a₂ h₁ h₂ t₀ φ₁ φ₂ x →
          ∀ t ≥ t₀,
            |x t| ≤ M * Real.exp (-μ * (t - t₀)) *
              sSup ((fun s ↦ |φ₁ s| + |φ₂ s|) '' Icc (t₀ - max τ₁ τ₂) t₀)) := by
  rfl

/-- `3 × 3` stability matrix for the decoupled scalar second-order delay differential equation. -/
noncomputable def secondOrderStabilityMatrix (t₀ : ℝ) (a₁ a₂ : ℝ → ℝ) (τ₁ τ₂ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![0, τ₂, τ₁ * essSupOn (Ici t₀) (a₁ / a₂)],
      ![essSupOn (Ici t₀) (a₂ / a₁), 0, τ₁],
      ![essSupOn (Ici t₀) a₂, essSupOn (Ici t₀) a₁, 0]]

/-- Definitional unfolding of `secondOrderStabilityMatrix`. -/
theorem secondOrderStabilityMatrix_def (t₀ : ℝ) (a₁ a₂ : ℝ → ℝ) (τ₁ τ₂ : ℝ) :
    secondOrderStabilityMatrix t₀ a₁ a₂ τ₁ τ₂ =
      Matrix.of
        ![![0, τ₂, τ₁ * essSupOn (Ici t₀) (a₁ / a₂)],
          ![essSupOn (Ici t₀) (a₂ / a₁), 0, τ₁],
          ![essSupOn (Ici t₀) a₂, essSupOn (Ici t₀) a₁, 0]] := by
  rfl

/-- Complete `5 × 5` decoupled matrix from Remark item 1) (`main.tex:498–504`) with `a₃ = 0, b₂ = 0`
and the missing `τ₁` entry restored in row 2, column 3 (0-based entry `(1, 2)`). -/
noncomputable def decoupledStabilityMatrix (t₀ : ℝ) (a₁ a₂ b₁ : ℝ → ℝ) (τ₁ τ₂ σ₁ : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![0, τ₂, τ₁ * essSupOn (Ici t₀) (a₁ / a₂), 0, 0],
      ![essSupOn (Ici t₀) (a₂ / a₁), 0, τ₁, 0, 0],
      ![essSupOn (Ici t₀) a₂, essSupOn (Ici t₀) a₁, 0, 0, 0],
      ![0, 0, 0, 0, σ₁],
      ![0, 0, 0, essSupOn (Ici t₀) b₁, 0]]

/-- Definitional unfolding of `decoupledStabilityMatrix`. -/
theorem decoupledStabilityMatrix_def (t₀ : ℝ) (a₁ a₂ b₁ : ℝ → ℝ) (τ₁ τ₂ σ₁ : ℝ) :
    decoupledStabilityMatrix t₀ a₁ a₂ b₁ τ₁ τ₂ σ₁ =
      Matrix.of
        ![![0, τ₂, τ₁ * essSupOn (Ici t₀) (a₁ / a₂), 0, 0],
          ![essSupOn (Ici t₀) (a₂ / a₁), 0, τ₁, 0, 0],
          ![essSupOn (Ici t₀) a₂, essSupOn (Ici t₀) a₁, 0, 0, 0],
          ![0, 0, 0, 0, σ₁],
          ![0, 0, 0, essSupOn (Ici t₀) b₁, 0]] := by
  rfl

/-- Solution predicate for the standalone homogeneous scalar first-order delay equation
`\dot{u}(t) + b₁(t) u(g₁(t)) = 0` on `[t₀, ∞)` with initial datum `u(t) = ψ(t)` for `t ≤ t₀`. -/
def IsScalarFirstOrderDelaySol (b₁ g₁ : ℝ → ℝ) (t₀ : ℝ) (ψ u : ℝ → ℝ) : Prop :=
  (∀ t ≤ t₀, u t = ψ t) ∧
  ODE.IsLocallyACOnIci u t₀ ∧
  (∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt u (-b₁ t * u (g₁ t)) t)

/-- Definitional unfolding of `IsScalarFirstOrderDelaySol`. -/
theorem isScalarFirstOrderDelaySol_def (b₁ g₁ : ℝ → ℝ) (t₀ : ℝ) (ψ u : ℝ → ℝ) :
    IsScalarFirstOrderDelaySol b₁ g₁ t₀ ψ u =
      ((∀ t ≤ t₀, u t = ψ t) ∧
      ODE.IsLocallyACOnIci u t₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt u (-b₁ t * u (g₁ t)) t)) := by
  rfl

/-- Equivalence characterization of `IsScalarFirstOrderDelaySol`. -/
@[simp, grind =]
theorem isScalarFirstOrderDelaySol_iff (b₁ g₁ : ℝ → ℝ) (t₀ : ℝ) (ψ u : ℝ → ℝ) :
    IsScalarFirstOrderDelaySol b₁ g₁ t₀ ψ u ↔
      (∀ t ≤ t₀, u t = ψ t) ∧
      ODE.IsLocallyACOnIci u t₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt u (-b₁ t * u (g₁ t)) t) := by
  rw [isScalarFirstOrderDelaySol_def]

/-- Uniform exponential stability of the scalar first-order delay differential equation
`\dot{u}(t) + b₁(t) u(g₁(t)) = 0`. -/
def IsScalarFirstOrderUniformlyExpStable (b₁ g₁ : ℝ → ℝ) (σ₁ : ℝ) : Prop :=
  ∃ M > (0 : ℝ), ∃ μ > (0 : ℝ),
    ∀ t₀ ≥ (0 : ℝ), ∀ ψ : ℝ → ℝ,
      Measurable (Set.domRestrict (Icc (t₀ - σ₁) t₀) ψ) →
      (∃ C : ℝ, ∀ t ∈ Icc (t₀ - σ₁) t₀, |ψ t| ≤ C) →
      ∀ u : ℝ → ℝ, IsScalarFirstOrderDelaySol b₁ g₁ t₀ ψ u →
      ∀ t ≥ t₀,
        |u t| ≤ M * Real.exp (-μ * (t - t₀)) * sSup ((fun s ↦ |ψ s|) '' Icc (t₀ - σ₁) t₀)

/-- Definitional unfolding of `IsScalarFirstOrderUniformlyExpStable`. -/
theorem isScalarFirstOrderUniformlyExpStable_def (b₁ g₁ : ℝ → ℝ) (σ₁ : ℝ) :
    IsScalarFirstOrderUniformlyExpStable b₁ g₁ σ₁ =
      (∃ M > (0 : ℝ), ∃ μ > (0 : ℝ),
        ∀ t₀ ≥ (0 : ℝ), ∀ ψ : ℝ → ℝ,
          Measurable (Set.domRestrict (Icc (t₀ - σ₁) t₀) ψ) →
          (∃ C : ℝ, ∀ t ∈ Icc (t₀ - σ₁) t₀, |ψ t| ≤ C) →
          ∀ u : ℝ → ℝ, IsScalarFirstOrderDelaySol b₁ g₁ t₀ ψ u →
          ∀ t ≥ t₀,
            |u t| ≤ M * Real.exp (-μ * (t - t₀)) *
              sSup ((fun s ↦ |ψ s|) '' Icc (t₀ - σ₁) t₀)) := by
  rfl

/-- **Remark (decoupled coupled system, `main.tex:489–505`)**:
if `a₃ ≡ 0` and `b₂ ≡ 0` on `[t₀, ∞)`, then `stabilityMatrix t₀ eq` collapses to
`decoupledStabilityMatrix t₀ eq.a₁ eq.a₂ eq.b₁ eq.τ₁ eq.τ₂ eq.σ₁` (with `τ₁` in row 2), and
`perronRoot < 1` together with `0 < αᵢ ≤ aᵢ ≤ Aᵢ`, `0 < β₁ ≤ b₁ ≤ B₁`, `4 A₂ ≤ α₁²` implies
uniform exponential stability of the coupled system. -/
theorem remark_decoupled_system_uniformExpStable {eq : CoupledDelayEq} (heq : eq.IsAdmissible)
    {t₀ α₁ A₁ α₂ A₂ β₁ B₁ : ℝ} (ht₀ : 0 ≤ t₀)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (h4 : 4 * A₂ ≤ α₁ ^ 2)
    (ha₁ : ∀ t ≥ t₀, α₁ ≤ eq.a₁ t ∧ eq.a₁ t ≤ A₁)
    (ha₂ : ∀ t ≥ t₀, α₂ ≤ eq.a₂ t ∧ eq.a₂ t ≤ A₂)
    (hb₁ : ∀ t ≥ t₀, β₁ ≤ eq.b₁ t ∧ eq.b₁ t ≤ B₁)
    (ha₃ : ∀ t ≥ t₀, eq.a₃ t = 0)
    (hb₂ : ∀ t ≥ t₀, eq.b₂ t = 0)
    (hroot :
      Matrix.perronRoot
        (decoupledStabilityMatrix t₀ eq.a₁ eq.a₂ eq.b₁ eq.τ₁ eq.τ₂ eq.σ₁) < 1) :
    IsUniformlyExpStable eq := by
  have hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ 0 β₁ B₁ 0 :=
    (theorem31Bounds_iff ..).mpr ⟨hα₁, hα₂, hβ₁, h4, fun t ht ↦
      ⟨ha₁ t ht, ha₂ t ht, by simp [ha₃ t ht], hb₁ t ht, by simp [hb₂ t ht]⟩⟩
  have hst : stabilityMatrix t₀ eq =
      decoupledStabilityMatrix t₀ eq.a₁ eq.a₂ eq.b₁ eq.τ₁ eq.τ₂ eq.σ₁ := by
    have ha₃_ess : essSupOn (Ici t₀) eq.a₃ = 0 :=
      le_antisymm (essSupOn_le_of_forall measurableSet_Ici le_rfl
        fun t ht ↦ by simp [ha₃ t ht]) (essSupOn_nonneg _ _)
    have hb₂_ess : essSupOn (Ici t₀) eq.b₂ = 0 :=
      le_antisymm (essSupOn_le_of_forall measurableSet_Ici le_rfl
        fun t ht ↦ by simp [hb₂ t ht]) (essSupOn_nonneg _ _)
    have ha₃₁_ess : essSupOn (Ici t₀) (eq.a₃ / eq.a₁) = 0 :=
      le_antisymm (essSupOn_le_of_forall measurableSet_Ici le_rfl
        fun t ht ↦ by simp [ha₃ t ht]) (essSupOn_nonneg _ _)
    have ha₃₂_ess : essSupOn (Ici t₀) (eq.a₃ / eq.a₂) = 0 :=
      le_antisymm (essSupOn_le_of_forall measurableSet_Ici le_rfl
        fun t ht ↦ by simp [ha₃ t ht]) (essSupOn_nonneg _ _)
    have hb₂₁_ess : essSupOn (Ici t₀) (eq.b₂ / eq.b₁) = 0 :=
      le_antisymm (essSupOn_le_of_forall measurableSet_Ici le_rfl
        fun t ht ↦ by simp [hb₂ t ht]) (essSupOn_nonneg _ _)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stabilityMatrix_apply, decoupledStabilityMatrix,
        ha₃_ess, hb₂_ess, ha₃₁_ess, ha₃₂_ess, hb₂₁_ess]
  exact theorem31_uniformExpStable heq ht₀ hb (hst ▸ hroot)

private lemma secondOrderStabilityMatrix_isEntrywiseNonneg {t₀ : ℝ} {a₁ a₂ : ℝ → ℝ}
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    (secondOrderStabilityMatrix t₀ a₁ a₂ τ₁ τ₂).IsEntrywiseNonneg := by
  intro i j
  rw [secondOrderStabilityMatrix_def]
  fin_cases i <;> fin_cases j <;> dsimp
  all_goals first
    | exact le_rfl
    | exact hτ₁
    | exact hτ₂
    | exact essSupOn_nonneg _ _
    | exact mul_nonneg hτ₁ (essSupOn_nonneg _ _)

/-- **Remark item 1)** (`main.tex:491–509`, `3 × 3` second-order matrix form):
the standalone scalar second-order DDE `\ddot{x}(t) + a₁(t) \dot{x}(h₁(t)) + a₂(t) x(h₂(t)) = 0`
is uniformly exponentially stable whenever `0 < αᵢ ≤ aᵢ(t) ≤ Aᵢ`, `α₁² ≥ 4 A₂`, and the
`3 × 3` second-order stability matrix has Perron root `< 1`. -/
theorem remark_scalar_secondOrder_uniformExpStable
    {a₁ a₂ h₁ h₂ : ℝ → ℝ} {τ₁ τ₂ : ℝ}
    (ha₁ : MemLp a₁ ∞ (volume.restrict (Ici 0)))
    (ha₂ : MemLp a₂ ∞ (volume.restrict (Ici 0)))
    (hh₁ : AEMeasurable h₁ (volume.restrict (Ici 0)))
    (hh₂ : AEMeasurable h₂ (volume.restrict (Ici 0)))
    (hτ₁ : ∀ t ≥ (0 : ℝ), 0 ≤ t - h₁ t ∧ t - h₁ t ≤ τ₁)
    (hτ₂ : ∀ t ≥ (0 : ℝ), 0 ≤ t - h₂ t ∧ t - h₂ t ≤ τ₂)
    {t₀ α₁ A₁ α₂ A₂ : ℝ} (ht₀ : 0 ≤ t₀)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (h4 : 4 * A₂ ≤ α₁ ^ 2)
    (ha₁_bnd : ∀ t ≥ t₀, α₁ ≤ a₁ t ∧ a₁ t ≤ A₁)
    (ha₂_bnd : ∀ t ≥ t₀, α₂ ≤ a₂ t ∧ a₂ t ≤ A₂)
    (hroot : Matrix.perronRoot (secondOrderStabilityMatrix t₀ a₁ a₂ τ₁ τ₂) < 1) :
    IsScalarSecondOrderUniformlyExpStable a₁ a₂ h₁ h₂ τ₁ τ₂ := by
  let eq : CoupledDelayEq :=
    { a₁ := a₁, a₂ := a₂, a₃ := 0, b₁ := fun _ ↦ 1, b₂ := 0,
      h₁ := h₁, h₂ := h₂, h₃ := id, g₁ := id, g₂ := id,
      τ₁ := τ₁, τ₂ := τ₂, τ₃ := 0, σ₁ := 0, σ₂ := 0 }
  have heq : eq.IsAdmissible := (eq.isAdmissible_iff).mpr
    ⟨ha₁, ha₂, MemLp.zero, memLp_top_const _, MemLp.zero,
      hh₁, hh₂, measurable_id.aemeasurable, measurable_id.aemeasurable,
      measurable_id.aemeasurable, hτ₁, hτ₂, fun _ _ ↦ by simp [eq],
      fun _ _ ↦ by simp [eq], fun _ _ ↦ by simp [eq]⟩
  have hmax : eq.maxDelay = max τ₁ τ₂ := by
    have hτ₁_nn := heq.τ₁_nonneg
    have hτ₂_nn := heq.τ₂_nonneg
    simp [CoupledDelayEq.maxDelay_def, eq, max_eq_left hτ₂_nn,
      max_eq_left (le_max_of_le_left hτ₁_nn)]
  have hnn3 := secondOrderStabilityMatrix_isEntrywiseNonneg (t₀ := t₀) (a₁ := a₁) (a₂ := a₂)
    heq.τ₁_nonneg heq.τ₂_nonneg
  obtain ⟨w₃, hw₃_pos, hw₃_lt⟩ :=
    ((Matrix.tfae_perronRoot_lt hnn3 zero_lt_one).out 1 4).mp hroot
  let w₅ : Fin 5 → ℝ := ![w₃ 0, w₃ 1, w₃ 2, 1 / 2, 1]
  have hw₅_pos : ∀ i : Fin 5, 0 < w₅ i := by
    intro i; fin_cases i
    · exact hw₃_pos 0
    · exact hw₃_pos 1
    · exact hw₃_pos 2
    · norm_num [w₅]
    · norm_num [w₅]
  have hw₅_lt : ∀ i : Fin 5, (stabilityMatrix t₀ eq *ᵥ w₅) i < 1 * w₅ i := by
    have h3_0 : (stabilityMatrix t₀ eq *ᵥ w₅) 0 =
        (secondOrderStabilityMatrix t₀ a₁ a₂ τ₁ τ₂ *ᵥ w₃) 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
        stabilityMatrix_apply, secondOrderStabilityMatrix_def, essSupOn_zero_div, eq, w₅]
    have h3_1 : (stabilityMatrix t₀ eq *ᵥ w₅) 1 =
        (secondOrderStabilityMatrix t₀ a₁ a₂ τ₁ τ₂ *ᵥ w₃) 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
        stabilityMatrix_apply, secondOrderStabilityMatrix_def, essSupOn_zero_div, eq, w₅]
    have h3_2 : (stabilityMatrix t₀ eq *ᵥ w₅) 2 =
        (secondOrderStabilityMatrix t₀ a₁ a₂ τ₁ τ₂ *ᵥ w₃) 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
        stabilityMatrix_apply, secondOrderStabilityMatrix_def, essSupOn_zero_div, eq, w₅]
    intro i; fin_cases i
    · change (stabilityMatrix t₀ eq *ᵥ w₅) 0 < 1 * w₅ 0
      rw [h3_0]; simpa [w₅] using hw₃_lt 0
    · change (stabilityMatrix t₀ eq *ᵥ w₅) 1 < 1 * w₅ 1
      rw [h3_1]; simpa [w₅] using hw₃_lt 1
    · change (stabilityMatrix t₀ eq *ᵥ w₅) 2 < 1 * w₅ 2
      rw [h3_2]; simpa [w₅] using hw₃_lt 2
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, stabilityMatrix_apply,
        essSupOn_zero_div, eq, w₅]
    · have hb1_ess : essSupOn (Ici t₀) (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by simp
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, stabilityMatrix_apply,
        eq, w₅, hb1_ess]
      norm_num
  have hroot5 : Matrix.perronRoot (stabilityMatrix t₀ eq) < 1 :=
    Matrix.perronRoot_lt_of_exists_pos_mulVec_lt (heq.stabilityMatrix_isEntrywiseNonneg t₀)
      zero_lt_one hw₅_pos hw₅_lt
  have hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ 0 1 1 0 :=
    (theorem31Bounds_iff ..).mpr ⟨hα₁, hα₂, zero_lt_one, h4, fun t ht ↦
      ⟨ha₁_bnd t ht, ha₂_bnd t ht, by simp [eq], ⟨le_rfl, le_rfl⟩, by simp [eq]⟩⟩
  obtain ⟨M, hM, μ, hμ, hstab⟩ :=
    (isUniformlyExpStable_iff eq).mp (theorem31_uniformExpStable heq ht₀ hb hroot5)
  rw [isScalarSecondOrderUniformlyExpStable_def]
  refine ⟨M, hM, μ, hμ, fun s₀ hs₀ φ₁ φ₂ hm₁ hm₂ hb₁ hb₂ x hx t ht ↦ ?_⟩
  have hinit : IsAdmissibleInitial s₀ eq.maxDelay φ₁ φ₂ 0 := by
    rw [hmax]
    exact (isAdmissibleInitial_iff ..).mpr
      ⟨hm₁, hm₂, measurable_const, hb₁, hb₂, ⟨0, fun _ _ ↦ by simp⟩⟩
  have hsol : IsCoupledDelaySol eq s₀ φ₁ φ₂ 0 0 0 x 0 := by
    have hx' := (isScalarSecondOrderDelaySol_iff ..).mp hx
    refine (isCoupledDelaySol_iff ..).mpr ⟨hx'.1, fun _ _ ↦ rfl, hx'.2.1, hx'.2.2.1,
      ODE.isLocallyACOnIci_zero s₀, hx'.2.2.2.1, ?_, ?_⟩
    · filter_upwards [hx'.2.2.2.2] with r hr
      simpa [eq] using hr
    · exact Eventually.of_forall fun r ↦ (hasDerivAt_const r (0 : ℝ)).congr_deriv (by simp [eq])
  have hbound := hstab s₀ hs₀ φ₁ φ₂ 0 hinit x 0 hsol t ht
  have hsup_eq : initSupNorm s₀ eq.maxDelay φ₁ φ₂ 0 =
      sSup ((fun s ↦ |φ₁ s| + |φ₂ s|) '' Icc (s₀ - max τ₁ τ₂) s₀) := by
    simp [initSupNorm_def, hmax]
  rw [hsup_eq] at hbound
  exact (le_max_left |x t| |(0 : ℝ → ℝ) t|).trans hbound

/-- **Remark item 1)** (`main.tex:498–509`, `5 × 5` decoupled matrix form):
assuming the complete `5 × 5` decoupled matrix `decoupledStabilityMatrix t₀ a₁ a₂ b₁ τ₁ τ₂ σ₁`
has Perron root `< 1` implies `perronRoot (secondOrderStabilityMatrix t₀ a₁ a₂ τ₁ τ₂) < 1`, hence
uniform exponential stability of `\ddot{x}(t) + a₁(t) \dot{x}(h₁(t)) + a₂(t) x(h₂(t)) = 0`. -/
theorem remark_scalar_secondOrder_uniformExpStable_fiveByFive
    {a₁ a₂ b₁ h₁ h₂ : ℝ → ℝ} {τ₁ τ₂ σ₁ : ℝ}
    (ha₁ : MemLp a₁ ∞ (volume.restrict (Ici 0)))
    (ha₂ : MemLp a₂ ∞ (volume.restrict (Ici 0)))
    (hh₁ : AEMeasurable h₁ (volume.restrict (Ici 0)))
    (hh₂ : AEMeasurable h₂ (volume.restrict (Ici 0)))
    (hτ₁ : ∀ t ≥ (0 : ℝ), 0 ≤ t - h₁ t ∧ t - h₁ t ≤ τ₁)
    (hτ₂ : ∀ t ≥ (0 : ℝ), 0 ≤ t - h₂ t ∧ t - h₂ t ≤ τ₂)
    (hσ₁ : 0 ≤ σ₁)
    {t₀ α₁ A₁ α₂ A₂ : ℝ} (ht₀ : 0 ≤ t₀)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (h4 : 4 * A₂ ≤ α₁ ^ 2)
    (ha₁_bnd : ∀ t ≥ t₀, α₁ ≤ a₁ t ∧ a₁ t ≤ A₁)
    (ha₂_bnd : ∀ t ≥ t₀, α₂ ≤ a₂ t ∧ a₂ t ≤ A₂)
    (hroot :
      Matrix.perronRoot (decoupledStabilityMatrix t₀ a₁ a₂ b₁ τ₁ τ₂ σ₁) < 1) :
    IsScalarSecondOrderUniformlyExpStable a₁ a₂ h₁ h₂ τ₁ τ₂ := by
  have hτ₁_nn : 0 ≤ τ₁ := (hτ₁ 0 le_rfl).1.trans (hτ₁ 0 le_rfl).2
  have hτ₂_nn : 0 ≤ τ₂ := (hτ₂ 0 le_rfl).1.trans (hτ₂ 0 le_rfl).2
  have hnn5 : (decoupledStabilityMatrix t₀ a₁ a₂ b₁ τ₁ τ₂ σ₁).IsEntrywiseNonneg := by
    intro i j
    rw [decoupledStabilityMatrix_def]
    fin_cases i <;> fin_cases j <;> dsimp
    all_goals first
      | exact le_rfl
      | exact hτ₁_nn
      | exact hτ₂_nn
      | exact hσ₁
      | exact essSupOn_nonneg _ _
      | exact mul_nonneg hτ₁_nn (essSupOn_nonneg _ _)
  obtain ⟨w₅, hw₅_pos, hw₅_lt⟩ :=
    ((Matrix.tfae_perronRoot_lt hnn5 zero_lt_one).out 1 4).mp hroot
  let w₃ : Fin 3 → ℝ := ![w₅ 0, w₅ 1, w₅ 2]
  have hw₃_pos : ∀ i : Fin 3, 0 < w₃ i := fun i ↦ by fin_cases i <;> exact hw₅_pos _
  have hw₃_lt : ∀ i : Fin 3,
      (secondOrderStabilityMatrix t₀ a₁ a₂ τ₁ τ₂ *ᵥ w₃) i < 1 * w₃ i := fun i ↦ by
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_five,
        secondOrderStabilityMatrix, decoupledStabilityMatrix, w₃] using hw₅_lt 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_five,
        secondOrderStabilityMatrix, decoupledStabilityMatrix, w₃] using hw₅_lt 1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_five,
        secondOrderStabilityMatrix, decoupledStabilityMatrix, w₃] using hw₅_lt 2
  have hroot3 : Matrix.perronRoot (secondOrderStabilityMatrix t₀ a₁ a₂ τ₁ τ₂) < 1 :=
    Matrix.perronRoot_lt_of_exists_pos_mulVec_lt
      (secondOrderStabilityMatrix_isEntrywiseNonneg hτ₁_nn hτ₂_nn) zero_lt_one hw₃_pos hw₃_lt
  exact remark_scalar_secondOrder_uniformExpStable ha₁ ha₂ hh₁ hh₂ hτ₁ hτ₂ ht₀ hα₁ hα₂ h4
    ha₁_bnd ha₂_bnd hroot3

/-- **Remark item 2)** (`main.tex:511–513`):
the standalone scalar first-order delay differential equation `\dot{u}(t) + b₁(t) u(g₁(t)) = 0`
is uniformly exponentially stable if `0 < β ≤ b₁(t) ≤ B₁`, `0 ≤ t - g₁(t) ≤ σ₁`, and
`σ₁ * B₁ < 1`. -/
theorem remark_scalar_firstOrder_uniformExpStable
    {b₁ g₁ : ℝ → ℝ} {σ₁ : ℝ}
    (hb₁ : MemLp b₁ ∞ (volume.restrict (Ici 0)))
    (hg₁ : AEMeasurable g₁ (volume.restrict (Ici 0)))
    (hσ₁ : ∀ t ≥ (0 : ℝ), 0 ≤ t - g₁ t ∧ t - g₁ t ≤ σ₁)
    {t₀ β B₁ : ℝ} (ht₀ : 0 ≤ t₀) (hβ : 0 < β)
    (hb₁_bnd : ∀ t ≥ t₀, β ≤ b₁ t ∧ b₁ t ≤ B₁)
    (hcond : σ₁ * B₁ < 1) :
    IsScalarFirstOrderUniformlyExpStable b₁ g₁ σ₁ := by
  let eq : CoupledDelayEq :=
    { a₁ := fun _ ↦ 2, a₂ := fun _ ↦ 1, a₃ := 0, b₁ := b₁, b₂ := 0,
      h₁ := id, h₂ := id, h₃ := id, g₁ := g₁, g₂ := id,
      τ₁ := 0, τ₂ := 0, τ₃ := 0, σ₁ := σ₁, σ₂ := 0 }
  have heq : eq.IsAdmissible := (eq.isAdmissible_iff).mpr
    ⟨memLp_top_const _, memLp_top_const _, MemLp.zero, hb₁, MemLp.zero,
      measurable_id.aemeasurable, measurable_id.aemeasurable, measurable_id.aemeasurable,
      hg₁, measurable_id.aemeasurable, fun _ _ ↦ by simp [eq], fun _ _ ↦ by simp [eq],
      fun _ _ ↦ by simp [eq], hσ₁, fun _ _ ↦ by simp [eq]⟩
  have hmax : eq.maxDelay = σ₁ := by
    have hσ₁_nn : 0 ≤ σ₁ := heq.σ₁_nonneg
    simpa [CoupledDelayEq.maxDelay_def, eq] using hσ₁_nn
  have hb : Theorem31Bounds eq t₀ 2 2 1 1 0 β B₁ 0 :=
    (theorem31Bounds_iff ..).mpr ⟨by norm_num, by norm_num, hβ, by norm_num, fun t ht ↦
      ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, by simp [eq], hb₁_bnd t ht, by simp [eq]⟩⟩
  have hb₁_ess : essSupOn (Ici t₀) b₁ ≤ B₁ := hb.essSupOn_b₁_le
  have h314 :
      eq.σ₁ * essSupOn (Ici t₀) eq.b₁ +
        eq.σ₁ * essSupOn (Ici t₀) eq.b₂ * essSupOn (Ici t₀) (eq.a₃ / eq.a₂) +
        essSupOn (Ici t₀) (eq.a₃ / eq.a₂) * essSupOn (Ici t₀) (eq.b₂ / eq.b₁) < 1 := by
    have hsimp : eq.σ₁ * essSupOn (Ici t₀) eq.b₁ +
        eq.σ₁ * essSupOn (Ici t₀) eq.b₂ * essSupOn (Ici t₀) (eq.a₃ / eq.a₂) +
        essSupOn (Ici t₀) (eq.a₃ / eq.a₂) * essSupOn (Ici t₀) (eq.b₂ / eq.b₁) =
        σ₁ * essSupOn (Ici t₀) b₁ := by
      simp [eq, essSupOn_zero_div]
    rw [hsimp]
    exact (mul_le_mul_of_nonneg_left hb₁_ess heq.σ₁_nonneg).trans_lt hcond
  obtain ⟨M, hM, μ, hμ, hstab⟩ :=
    (isUniformlyExpStable_iff eq).mp
      (corollary31_uniformExpStable heq rfl rfl ht₀ hb h314)
  rw [isScalarFirstOrderUniformlyExpStable_def]
  refine ⟨M, hM, μ, hμ, fun s₀ hs₀ ψ hm hbψ u hu t ht ↦ ?_⟩
  have hinit : IsAdmissibleInitial s₀ eq.maxDelay 0 0 ψ := by
    rw [hmax]
    exact (isAdmissibleInitial_iff ..).mpr
      ⟨measurable_const, measurable_const, hm,
        ⟨0, fun _ _ ↦ by simp⟩, ⟨0, fun _ _ ↦ by simp⟩, hbψ⟩
  have hsol : IsCoupledDelaySol eq s₀ 0 0 ψ 0 0 0 u := by
    have hu' := (isScalarFirstOrderDelaySol_iff ..).mp hu
    refine (isCoupledDelaySol_iff ..).mpr ⟨fun _ _ ↦ rfl, hu'.1, ODE.isLocallyACOnIci_zero s₀,
      ?_, hu'.2.1, fun r _ ↦ ?_, ?_, ?_⟩
    · rw [vel_zero]; exact ODE.isLocallyACOnIci_zero s₀
    · rw [vel_zero]; exact hasDerivWithinAt_const r (Ici s₀) (0 : ℝ)
    · rw [vel_zero]
      exact Eventually.of_forall fun r ↦ (hasDerivAt_const r (0 : ℝ)).congr_deriv (by simp [eq])
    · filter_upwards [hu'.2.2] with r hr
      simpa [eq] using hr
  have hbound := hstab s₀ hs₀ 0 0 ψ hinit 0 u hsol t ht
  have hsup_eq : initSupNorm s₀ eq.maxDelay 0 0 ψ =
      sSup ((fun s ↦ |ψ s|) '' Icc (s₀ - σ₁) s₀) := by
    simp [initSupNorm_def, hmax]
  rw [hsup_eq] at hbound
  exact (le_max_right |(0 : ℝ → ℝ) t| |u t|).trans hbound

end DecoupledRemarks

end Papers.arxiv_2206_05792
