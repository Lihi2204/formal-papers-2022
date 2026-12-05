module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "A globally
   convergent method to accelerate large-scale optimization using on-the-fly model
   hyperreduction: application to shape optimization", arXiv:2206.09942,
   https://arxiv.org/abs/2206.09942, DOI: https://doi.org/10.1016/j.jcp.2023.112082. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09942.Defs

/-!
# Element-Wise HDM and EQP Hyperreduction Operators

This module formalizes the element-wise unassembled high-dimensional model (HDM) and
empirical quadrature procedure (EQP) hyperreduced operators from Sections 2–3.2 of
Wen and Zahr (`arXiv:2206.09942`), under standard Lean axioms.

## Main Definitions and Results

1. **Element-wise HDM and EQP operators**: `hdmResidual`, `hdmQoI`, `eqpResidual`, `eqpQoI`,
   and `unitWeights`.
2. **Recovery of ROM at unit weights (Remarks 5 and 7)**: `eqpResidual_unitWeights`,
   `eqpQoI_unitWeights`, `adjointResidual_eqp_unitWeights`, `gradReconstruct_eqp_unitWeights`,
   and `sensResidual_eqp_unitWeights`.
3. **Vanishing at zero weights**: `eqpResidual_zero`, `eqpQoI_zero`,
   `adjointResidual_eqp_zero`, and `sensResidual_eqp_zero`.
4. **Unassembled element-sum derivative formulas**: `adjointResidual_hdm_eq_sum`,
   `gradReconstruct_hdm_eq_sum`, `sensResidual_hdm_eq_sum`, `adjointResidual_eqp_eq_sum`,
   `gradReconstruct_eqp_eq_sum`, and `sensResidual_eqp_eq_sum`.
-/

public section

namespace Papers.arxiv_2206_09942

open scoped InnerProductSpace Topology

/-! ## 1. Element-Wise HDM and EQP Operators -/

section ElementWise

/-- Element-wise assembled high-dimensional model (HDM) residual. -/
noncomputable def hdmResidual {Ne Nu Nμ : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (p : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ)) :
    EuclideanSpace ℝ (Fin Nu) :=
  ∑ e : Fin Ne, P e (rElem e ((P e).adjoint p.1, (P' e).adjoint p.1, p.2))

/-- Definitional unfolding of `hdmResidual`. -/
theorem hdmResidual_def {Ne Nu Nμ : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) :
    hdmResidual rElem P P' = fun p ↦
      ∑ e : Fin Ne, P e (rElem e ((P e).adjoint p.1, (P' e).adjoint p.1, p.2)) := by
  rfl

/-- Evaluation of `hdmResidual`. -/
@[simp]
theorem hdmResidual_apply {Ne Nu Nμ : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (u : EuclideanSpace ℝ (Fin Nu)) (μ : EuclideanSpace ℝ (Fin Nμ)) :
    hdmResidual rElem P P' (u, μ) =
      ∑ e : Fin Ne, P e (rElem e ((P e).adjoint u, (P' e).adjoint u, μ)) := by
  rfl

/-- Element-wise assembled high-dimensional model (HDM) quantity of interest. -/
noncomputable def hdmQoI {Ne Nu Nμ : ℕ} {NuElem : Fin Ne → ℕ}
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (p : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ)) : ℝ :=
  ∑ e : Fin Ne, jElem e ((P e).adjoint p.1, p.2)

/-- Definitional unfolding of `hdmQoI`. -/
theorem hdmQoI_def {Ne Nu Nμ : ℕ} {NuElem : Fin Ne → ℕ}
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) :
    hdmQoI jElem P = fun p ↦ ∑ e : Fin Ne, jElem e ((P e).adjoint p.1, p.2) := by
  rfl

/-- Evaluation of `hdmQoI`. -/
@[simp]
theorem hdmQoI_apply {Ne Nu Nμ : ℕ} {NuElem : Fin Ne → ℕ}
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (u : EuclideanSpace ℝ (Fin Nu)) (μ : EuclideanSpace ℝ (Fin Nμ)) :
    hdmQoI jElem P (u, μ) = ∑ e : Fin Ne, jElem e ((P e).adjoint u, μ) := by
  rfl

/-- Hyperreduced (EQP) primal residual weighted by element quadrature weights `ρ`. -/
noncomputable def eqpResidual {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (ρ : Fin Ne → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ e : Fin Ne, ρ e •
    ((P e).adjoint.comp Φ).adjoint
      (rElem e (((P e).adjoint.comp Φ) p.1, ((P' e).adjoint.comp Φ) p.1, p.2))

/-- Definitional unfolding of `eqpResidual`. -/
theorem eqpResidual_def {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (ρ : Fin Ne → ℝ) :
    eqpResidual rElem P P' Φ ρ = fun p ↦
      ∑ e : Fin Ne, ρ e •
        ((P e).adjoint.comp Φ).adjoint
          (rElem e (((P e).adjoint.comp Φ) p.1, ((P' e).adjoint.comp Φ) p.1, p.2)) := by
  rfl

/-- Evaluation of `eqpResidual`. -/
@[simp]
theorem eqpResidual_apply {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (ρ : Fin Ne → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin Nμ)) :
    eqpResidual rElem P P' Φ ρ (y, μ) =
      ∑ e : Fin Ne, ρ e •
        ((P e).adjoint.comp Φ).adjoint
          (rElem e (((P e).adjoint.comp Φ) y, ((P' e).adjoint.comp Φ) y, μ)) := by
  rfl

/-- Hyperreduced (EQP) quantity of interest weighted by element quadrature weights `ρ`. -/
noncomputable def eqpQoI {Ne Nu Nμ n : ℕ} {NuElem : Fin Ne → ℕ}
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (ρ : Fin Ne → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ)) : ℝ :=
  ∑ e : Fin Ne, ρ e * jElem e (((P e).adjoint.comp Φ) p.1, p.2)

/-- Definitional unfolding of `eqpQoI`. -/
theorem eqpQoI_def {Ne Nu Nμ n : ℕ} {NuElem : Fin Ne → ℕ}
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (ρ : Fin Ne → ℝ) :
    eqpQoI jElem P Φ ρ = fun p ↦
      ∑ e : Fin Ne, ρ e * jElem e (((P e).adjoint.comp Φ) p.1, p.2) := by
  rfl

/-- Evaluation of `eqpQoI`. -/
@[simp]
theorem eqpQoI_apply {Ne Nu Nμ n : ℕ} {NuElem : Fin Ne → ℕ}
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (ρ : Fin Ne → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin Nμ)) :
    eqpQoI jElem P Φ ρ (y, μ) =
      ∑ e : Fin Ne, ρ e * jElem e (((P e).adjoint.comp Φ) y, μ) := by
  rfl

/-- The all-ones element weight vector $\mathbf{1} \in \mathbb{R}^{N_e}$. -/
def unitWeights {Ne : ℕ} : Fin Ne → ℝ :=
  fun _ ↦ 1

/-- Definitional unfolding of `unitWeights`. -/
theorem unitWeights_def {Ne : ℕ} : (unitWeights : Fin Ne → ℝ) = fun _ ↦ 1 := by
  rfl

/-- Every entry of `unitWeights` is `1`. -/
@[simp]
theorem unitWeights_apply {Ne : ℕ} (e : Fin Ne) : unitWeights e = 1 := by
  rfl

/-- Unassembled element-sum form of the ROM primal residual. -/
theorem romResidual_eq_sum {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (y : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin Nμ)) :
    romResidual (hdmResidual rElem P P') Φ (y, μ) =
      ∑ e : Fin Ne, ((P e).adjoint.comp Φ).adjoint
        (rElem e (((P e).adjoint.comp Φ) y, ((P' e).adjoint.comp Φ) y, μ)) := by
  simp only [romResidual_apply, hdmResidual_apply, map_sum,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply]

/-- Unassembled element-sum form of the ROM quantity of interest. -/
theorem romQoI_eq_sum {Ne Nu Nμ n : ℕ} {NuElem : Fin Ne → ℕ}
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (y : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin Nμ)) :
    romQoI (hdmQoI jElem P) Φ (y, μ) =
      ∑ e : Fin Ne, jElem e (((P e).adjoint.comp Φ) y, μ) := by
  simp [romQoI_apply, hdmQoI_apply]

/-- At unit weights, the hyperreduced primal residual recovers the ROM primal residual. -/
theorem eqpResidual_unitWeights {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) :
    eqpResidual rElem P P' Φ unitWeights = romResidual (hdmResidual rElem P P') Φ := by
  ext ⟨y, μ⟩ i
  rw [eqpResidual_apply, romResidual_eq_sum]
  simp

/-- At unit weights, the hyperreduced quantity of interest recovers the ROM quantity of
interest. -/
theorem eqpQoI_unitWeights {Ne Nu Nμ n : ℕ} {NuElem : Fin Ne → ℕ}
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) :
    eqpQoI jElem P Φ unitWeights = romQoI (hdmQoI jElem P) Φ := by
  ext ⟨y, μ⟩
  rw [eqpQoI_apply, romQoI_eq_sum]
  simp

/-- At unit weights, the hyperreduced adjoint residual recovers the ROM adjoint residual. -/
theorem adjointResidual_eqp_unitWeights {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) :
    adjointResidual (eqpResidual rElem P P' Φ unitWeights) (eqpQoI jElem P Φ unitWeights) =
      adjointResidual (romResidual (hdmResidual rElem P P') Φ) (romQoI (hdmQoI jElem P) Φ) := by
  rw [eqpResidual_unitWeights, eqpQoI_unitWeights]

/-- At unit weights, the hyperreduced gradient reconstruction recovers the ROM gradient
reconstruction. -/
theorem gradReconstruct_eqp_unitWeights {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) :
    gradReconstruct (eqpResidual rElem P P' Φ unitWeights) (eqpQoI jElem P Φ unitWeights) =
      gradReconstruct (romResidual (hdmResidual rElem P P') Φ) (romQoI (hdmQoI jElem P) Φ) := by
  rw [eqpResidual_unitWeights, eqpQoI_unitWeights]

/-- At unit weights, the hyperreduced sensitivity residual recovers the ROM sensitivity
residual. -/
theorem sensResidual_eqp_unitWeights {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) :
    sensResidual (eqpResidual rElem P P' Φ unitWeights) =
      sensResidual (romResidual (hdmResidual rElem P P') Φ) := by
  rw [eqpResidual_unitWeights]

/-- At zero weights, the hyperreduced primal residual vanishes identically. -/
@[simp]
theorem eqpResidual_zero {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ)) :
    eqpResidual rElem P P' Φ 0 p = 0 := by
  simp [eqpResidual_def]

/-- At zero weights, the hyperreduced quantity of interest vanishes identically. -/
@[simp]
theorem eqpQoI_zero {Ne Nu Nμ n : ℕ} {NuElem : Fin Ne → ℕ}
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ)) :
    eqpQoI jElem P Φ 0 p = 0 := by
  simp [eqpQoI_def]

/-- At zero weights, the hyperreduced adjoint residual vanishes identically. -/
@[simp]
theorem adjointResidual_eqp_zero {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (z y : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin Nμ)) :
    adjointResidual (eqpResidual rElem P P' Φ 0) (eqpQoI jElem P Φ 0) z y μ = 0 := by
  have hr : eqpResidual rElem P P' Φ 0 = fun _ ↦ 0 := funext (eqpResidual_zero rElem P P' Φ)
  have hj : eqpQoI jElem P Φ 0 = fun _ ↦ 0 := funext (eqpQoI_zero jElem P Φ)
  rw [hr, hj, adjointResidual_def, partDeriv₁_def, partGrad₁_def]
  simp [fderiv_const_apply]

/-- At zero weights, the hyperreduced sensitivity residual vanishes identically. -/
@[simp]
theorem sensResidual_eqp_zero {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (w : EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin Nμ)) :
    sensResidual (eqpResidual rElem P P' Φ 0) w y μ = 0 := by
  have hr : eqpResidual rElem P P' Φ 0 = fun _ ↦ 0 := funext (eqpResidual_zero rElem P P' Φ)
  rw [hr, sensResidual_def, partDeriv₁_def, partDeriv₂_def]
  simp [fderiv_const_apply]

/-! ## 2. Unassembled Element-Sum Formulas for HDM and EQP Derivatives -/

private theorem hasFDerivAt_elemTerm {H E₁ E₂ F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E₁ × E₂ × F → E₁} (A : H →L[ℝ] E₁) (B : H →L[ℝ] E₂)
    {y : H} {μ : F} (hg : DifferentiableAt ℝ g (A y, B y, μ)) :
    DifferentiableAt ℝ (fun p : H × F ↦ A.adjoint (g (A p.1, B p.1, p.2))) (y, μ) ∧
    partDeriv₁ (fun p : H × F ↦ A.adjoint (g (A p.1, B p.1, p.2))) y μ =
      A.adjoint.comp ((fderiv ℝ (fun x ↦ g (x, B y, μ)) (A y)).comp A) +
      A.adjoint.comp ((fderiv ℝ (fun x' ↦ g (A y, x', μ)) (B y)).comp B) ∧
    partDeriv₂ (fun p : H × F ↦ A.adjoint (g (A p.1, B p.1, p.2))) y μ =
      A.adjoint.comp (fderiv ℝ (fun μ' ↦ g (A y, B y, μ')) μ) := by
  let L : H × F →L[ℝ] E₁ × E₂ × F :=
    (A.comp (ContinuousLinearMap.fst ℝ H F)).prod
      ((B.comp (ContinuousLinearMap.fst ℝ H F)).prod
        (ContinuousLinearMap.snd ℝ H F))
  have hcomp : HasFDerivAt (fun p : H × F ↦ A.adjoint (g (A p.1, B p.1, p.2)))
      (A.adjoint.comp ((fderiv ℝ g (A y, B y, μ)).comp L)) (y, μ) :=
    A.adjoint.hasFDerivAt.comp (y, μ) (hg.hasFDerivAt.comp (y, μ) L.hasFDerivAt)
  have hf1 : fderiv ℝ (fun x ↦ g (x, B y, μ)) (A y) =
      (fderiv ℝ g (A y, B y, μ)).comp (ContinuousLinearMap.inl ℝ E₁ (E₂ × F)) :=
    (hg.hasFDerivAt.comp (A y) (hasFDerivAt_prodMk_left (A y) (B y, μ))).fderiv
  have hf2 : fderiv ℝ (fun x' ↦ g (A y, x', μ)) (B y) =
      (fderiv ℝ g (A y, B y, μ)).comp
        ((ContinuousLinearMap.inr ℝ E₁ (E₂ × F)).comp
          (ContinuousLinearMap.inl ℝ E₂ F)) := by
    have h2 : HasFDerivAt (fun x' : E₂ ↦ (A y, x', μ))
        ((ContinuousLinearMap.inr ℝ E₁ (E₂ × F)).comp (ContinuousLinearMap.inl ℝ E₂ F)) (B y) :=
      (hasFDerivAt_prodMk_right (A y) (B y, μ)).comp (B y) (hasFDerivAt_prodMk_left (B y) μ)
    exact (hg.hasFDerivAt.comp (B y) h2).fderiv
  have hf3 : fderiv ℝ (fun μ' ↦ g (A y, B y, μ')) μ =
      (fderiv ℝ g (A y, B y, μ)).comp
        ((ContinuousLinearMap.inr ℝ E₁ (E₂ × F)).comp
          (ContinuousLinearMap.inr ℝ E₂ F)) := by
    have h3 : HasFDerivAt (fun μ' : F ↦ (A y, B y, μ'))
        ((ContinuousLinearMap.inr ℝ E₁ (E₂ × F)).comp (ContinuousLinearMap.inr ℝ E₂ F)) μ :=
      (hasFDerivAt_prodMk_right (A y) (B y, μ)).comp μ (hasFDerivAt_prodMk_right (B y) μ)
    exact (hg.hasFDerivAt.comp μ h3).fderiv
  refine ⟨hcomp.differentiableAt, ?_, ?_⟩
  · rw [partDeriv₁_def, hcomp.fderiv, hf1, hf2]
    ext v
    have hLv : L (v, (0 : F)) = (A v, (0 : E₂), (0 : F)) + ((0 : E₁), B v, (0 : F)) := by
      ext <;> simp [L]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, add_apply]
    rw [hLv, map_add, map_add]
    rfl
  · rw [partDeriv₂_def, hcomp.fderiv, hf3]
    ext w
    simp [L]

private theorem weightedElem_adjointResidual_eq_sum {ι H F : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {E₁ E₂ : ι → Type*}
    [∀ e, NormedAddCommGroup (E₁ e)] [∀ e, InnerProductSpace ℝ (E₁ e)]
    [∀ e, CompleteSpace (E₁ e)]
    [∀ e, NormedAddCommGroup (E₂ e)] [∀ e, InnerProductSpace ℝ (E₂ e)]
    [∀ e, CompleteSpace (E₂ e)]
    (rElem : ∀ e, E₁ e × E₂ e × F → E₁ e)
    (jElem : ∀ e, E₁ e × F → ℝ)
    (A : ∀ e, H →L[ℝ] E₁ e) (B : ∀ e, H →L[ℝ] E₂ e)
    (ρ : ι → ℝ) {z y : H} {μ : F}
    (hr : ∀ e, DifferentiableAt ℝ (rElem e) (A e y, B e y, μ))
    (hj : ∀ e, DifferentiableAt ℝ (jElem e) (A e y, μ)) :
    adjointResidual
      (fun p : H × F ↦ ∑ e, ρ e • (A e).adjoint (rElem e (A e p.1, B e p.1, p.2)))
      (fun p : H × F ↦ ∑ e, ρ e * jElem e (A e p.1, p.2)) z y μ =
      ∑ e, ρ e • (-(A e).adjoint (partGrad₁ (jElem e) (A e y) μ) +
        (A e).adjoint ((fderiv ℝ (fun x ↦ rElem e (x, B e y, μ)) (A e y)).adjoint (A e z)) +
        (B e).adjoint ((fderiv ℝ (fun x' ↦ rElem e (A e y, x', μ)) (B e y)).adjoint (A e z))) := by
  have hr_diff : ∀ e ∈ (Finset.univ : Finset ι),
      DifferentiableAt ℝ (fun p : H × F ↦ ρ e • (A e).adjoint (rElem e (A e p.1, B e p.1, p.2)))
        (y, μ) := fun e _ ↦ (hasFDerivAt_elemTerm (A e) (B e) (hr e)).1.const_smul (ρ e)
  have hj_comp : ∀ e : ι, DifferentiableAt ℝ (fun p : H × F ↦ jElem e (A e p.1, p.2)) (y, μ) :=
    fun e ↦ (hj e).comp (y, μ)
      (((A e).differentiableAt.comp (y, μ) differentiableAt_fst).prodMk differentiableAt_snd)
  have hj_diff : ∀ e ∈ (Finset.univ : Finset ι),
      DifferentiableAt ℝ (fun p : H × F ↦ ρ e * jElem e (A e p.1, p.2)) (y, μ) :=
    fun e _ ↦ (hj_comp e).const_mul (ρ e)
  rw [adjointResidual_def, partDeriv₁_sum Finset.univ _ hr_diff,
    partGrad₁_sum Finset.univ _ hj_diff, map_sum, FunLike.coe_sum,
    Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  obtain ⟨hd, hpd1, _⟩ := hasFDerivAt_elemTerm (A e) (B e) (hr e)
  have h1 := partDeriv₁_smul (ρ e) hd
  have h2 := partGrad₁_smul (ρ e) (hj_comp e)
  have h3 := partGrad₁_comp_linear_left (A e) (hj e)
  rw [h1, h2, h3, hpd1]
  simp only [map_smul, map_add, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, smul_apply,
    add_apply, ContinuousLinearMap.comp_apply]
  rw [← smul_sub]
  congr 1
  abel

private theorem weightedElem_gradReconstruct_eq_sum {ι H F : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {E₁ E₂ : ι → Type*}
    [∀ e, NormedAddCommGroup (E₁ e)] [∀ e, InnerProductSpace ℝ (E₁ e)]
    [∀ e, CompleteSpace (E₁ e)]
    [∀ e, NormedAddCommGroup (E₂ e)] [∀ e, InnerProductSpace ℝ (E₂ e)]
    (rElem : ∀ e, E₁ e × E₂ e × F → E₁ e)
    (jElem : ∀ e, E₁ e × F → ℝ)
    (A : ∀ e, H →L[ℝ] E₁ e) (B : ∀ e, H →L[ℝ] E₂ e)
    (ρ : ι → ℝ) {z y : H} {μ : F}
    (hr : ∀ e, DifferentiableAt ℝ (rElem e) (A e y, B e y, μ))
    (hj : ∀ e, DifferentiableAt ℝ (jElem e) (A e y, μ)) :
    gradReconstruct
      (fun p : H × F ↦ ∑ e, ρ e • (A e).adjoint (rElem e (A e p.1, B e p.1, p.2)))
      (fun p : H × F ↦ ∑ e, ρ e * jElem e (A e p.1, p.2)) z y μ =
      ∑ e, ρ e • (partGrad₂ (jElem e) (A e y) μ -
        (fderiv ℝ (fun μ' ↦ rElem e (A e y, B e y, μ')) μ).adjoint (A e z)) := by
  have hr_diff : ∀ e ∈ (Finset.univ : Finset ι),
      DifferentiableAt ℝ (fun p : H × F ↦ ρ e • (A e).adjoint (rElem e (A e p.1, B e p.1, p.2)))
        (y, μ) := fun e _ ↦ (hasFDerivAt_elemTerm (A e) (B e) (hr e)).1.const_smul (ρ e)
  have hj_comp : ∀ e : ι, DifferentiableAt ℝ (fun p : H × F ↦ jElem e (A e p.1, p.2)) (y, μ) :=
    fun e ↦ (hj e).comp (y, μ)
      (((A e).differentiableAt.comp (y, μ) differentiableAt_fst).prodMk differentiableAt_snd)
  have hj_diff : ∀ e ∈ (Finset.univ : Finset ι),
      DifferentiableAt ℝ (fun p : H × F ↦ ρ e * jElem e (A e p.1, p.2)) (y, μ) :=
    fun e _ ↦ (hj_comp e).const_mul (ρ e)
  rw [gradReconstruct_def, partDeriv₂_sum Finset.univ _ hr_diff,
    partGrad₂_sum Finset.univ _ hj_diff, map_sum, FunLike.coe_sum,
    Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  obtain ⟨hd, _, hpd2⟩ := hasFDerivAt_elemTerm (A e) (B e) (hr e)
  have h1 := partDeriv₂_smul (ρ e) hd
  have h2 := partGrad₂_smul (ρ e) (hj_comp e)
  rw [h1, h2, hpd2, partGrad₂_comp_linear_left]
  simp only [map_smul, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    smul_apply, ContinuousLinearMap.comp_apply, smul_sub]

private theorem weightedElem_sensResidual_eq_sum {ι H F : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {E₁ E₂ : ι → Type*}
    [∀ e, NormedAddCommGroup (E₁ e)] [∀ e, InnerProductSpace ℝ (E₁ e)]
    [∀ e, CompleteSpace (E₁ e)]
    [∀ e, NormedAddCommGroup (E₂ e)] [∀ e, InnerProductSpace ℝ (E₂ e)]
    (rElem : ∀ e, E₁ e × E₂ e × F → E₁ e)
    (A : ∀ e, H →L[ℝ] E₁ e) (B : ∀ e, H →L[ℝ] E₂ e)
    (ρ : ι → ℝ) (w : F →L[ℝ] H) {y : H} {μ : F}
    (hr : ∀ e, DifferentiableAt ℝ (rElem e) (A e y, B e y, μ)) :
    sensResidual
      (fun p : H × F ↦ ∑ e, ρ e • (A e).adjoint (rElem e (A e p.1, B e p.1, p.2)))
      w y μ =
      ∑ e, ρ e • ((A e).adjoint.comp
          ((fderiv ℝ (fun x ↦ rElem e (x, B e y, μ)) (A e y)).comp ((A e).comp w)) +
        (A e).adjoint.comp
          ((fderiv ℝ (fun x' ↦ rElem e (A e y, x', μ)) (B e y)).comp ((B e).comp w)) +
        (A e).adjoint.comp (fderiv ℝ (fun μ' ↦ rElem e (A e y, B e y, μ')) μ)) := by
  have hr_diff : ∀ e ∈ (Finset.univ : Finset ι),
      DifferentiableAt ℝ (fun p : H × F ↦ ρ e • (A e).adjoint (rElem e (A e p.1, B e p.1, p.2)))
        (y, μ) := fun e _ ↦ (hasFDerivAt_elemTerm (A e) (B e) (hr e)).1.const_smul (ρ e)
  rw [sensResidual_def, partDeriv₁_sum Finset.univ _ hr_diff,
    partDeriv₂_sum Finset.univ _ hr_diff]
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  obtain ⟨hd, hpd1, hpd2⟩ := hasFDerivAt_elemTerm (A e) (B e) (hr e)
  rw [partDeriv₁_smul (ρ e) hd, partDeriv₂_smul (ρ e) hd, hpd1, hpd2]
  simp [smul_add]

/-- Unassembled element-sum formula for the HDM adjoint residual. -/
theorem adjointResidual_hdm_eq_sum {Ne Nu Nμ : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    {lam u : EuclideanSpace ℝ (Fin Nu)} {μ : EuclideanSpace ℝ (Fin Nμ)}
    (hr : ∀ e, DifferentiableAt ℝ (rElem e) ((P e).adjoint u, (P' e).adjoint u, μ))
    (hj : ∀ e, DifferentiableAt ℝ (jElem e) ((P e).adjoint u, μ)) :
    adjointResidual (hdmResidual rElem P P') (hdmQoI jElem P) lam u μ =
      ∑ e : Fin Ne, (-(P e) (partGrad₁ (jElem e) ((P e).adjoint u) μ) +
        (P e) ((fderiv ℝ (fun x ↦ rElem e (x, (P' e).adjoint u, μ))
          ((P e).adjoint u)).adjoint ((P e).adjoint lam)) +
        (P' e) ((fderiv ℝ (fun x' ↦ rElem e ((P e).adjoint u, x', μ))
          ((P' e).adjoint u)).adjoint ((P e).adjoint lam))) := by
  have h := weightedElem_adjointResidual_eq_sum rElem jElem
    (fun e ↦ (P e).adjoint) (fun e ↦ (P' e).adjoint) unitWeights (z := lam) hr hj
  simpa [hdmResidual_def, hdmQoI_def, unitWeights_apply] using h

/-- Unassembled element-sum formula for the HDM gradient reconstruction operator. -/
theorem gradReconstruct_hdm_eq_sum {Ne Nu Nμ : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    {lam u : EuclideanSpace ℝ (Fin Nu)} {μ : EuclideanSpace ℝ (Fin Nμ)}
    (hr : ∀ e, DifferentiableAt ℝ (rElem e) ((P e).adjoint u, (P' e).adjoint u, μ))
    (hj : ∀ e, DifferentiableAt ℝ (jElem e) ((P e).adjoint u, μ)) :
    gradReconstruct (hdmResidual rElem P P') (hdmQoI jElem P) lam u μ =
      ∑ e : Fin Ne, (partGrad₂ (jElem e) ((P e).adjoint u) μ -
        (fderiv ℝ (fun μ' ↦ rElem e ((P e).adjoint u, (P' e).adjoint u, μ')) μ).adjoint
          ((P e).adjoint lam)) := by
  have h := weightedElem_gradReconstruct_eq_sum rElem jElem
    (fun e ↦ (P e).adjoint) (fun e ↦ (P' e).adjoint) unitWeights (z := lam) hr hj
  simpa [hdmResidual_def, hdmQoI_def, unitWeights_apply] using h

/-- Unassembled element-sum formula for the HDM sensitivity residual. -/
theorem sensResidual_hdm_eq_sum {Ne Nu Nμ : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (w : EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    {u : EuclideanSpace ℝ (Fin Nu)} {μ : EuclideanSpace ℝ (Fin Nμ)}
    (hr : ∀ e, DifferentiableAt ℝ (rElem e) ((P e).adjoint u, (P' e).adjoint u, μ)) :
    sensResidual (hdmResidual rElem P P') w u μ =
      ∑ e : Fin Ne, ((P e).comp
          ((fderiv ℝ (fun x ↦ rElem e (x, (P' e).adjoint u, μ))
            ((P e).adjoint u)).comp ((P e).adjoint.comp w)) +
        (P e).comp
          ((fderiv ℝ (fun x' ↦ rElem e ((P e).adjoint u, x', μ))
            ((P' e).adjoint u)).comp ((P' e).adjoint.comp w)) +
        (P e).comp (fderiv ℝ (fun μ' ↦ rElem e ((P e).adjoint u, (P' e).adjoint u, μ')) μ)) := by
  have h := weightedElem_sensResidual_eq_sum rElem
    (fun e ↦ (P e).adjoint) (fun e ↦ (P' e).adjoint) unitWeights w hr
  simpa [hdmResidual_def, unitWeights_apply] using h

/-- Unassembled element-sum formula for the hyperreduced (EQP) adjoint residual. -/
theorem adjointResidual_eqp_eq_sum {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (ρ : Fin Ne → ℝ)
    {z y : EuclideanSpace ℝ (Fin n)} {μ : EuclideanSpace ℝ (Fin Nμ)}
    (hr : ∀ e, DifferentiableAt ℝ (rElem e)
      (((P e).adjoint.comp Φ) y, ((P' e).adjoint.comp Φ) y, μ))
    (hj : ∀ e, DifferentiableAt ℝ (jElem e) (((P e).adjoint.comp Φ) y, μ)) :
    adjointResidual (eqpResidual rElem P P' Φ ρ) (eqpQoI jElem P Φ ρ) z y μ =
      ∑ e : Fin Ne, ρ e • (
        -((P e).adjoint.comp Φ).adjoint (partGrad₁ (jElem e) (((P e).adjoint.comp Φ) y) μ) +
        ((P e).adjoint.comp Φ).adjoint
          ((fderiv ℝ (fun x ↦ rElem e (x, ((P' e).adjoint.comp Φ) y, μ))
            (((P e).adjoint.comp Φ) y)).adjoint (((P e).adjoint.comp Φ) z)) +
        ((P' e).adjoint.comp Φ).adjoint
          ((fderiv ℝ (fun x' ↦ rElem e (((P e).adjoint.comp Φ) y, x', μ))
            (((P' e).adjoint.comp Φ) y)).adjoint (((P e).adjoint.comp Φ) z))) := by
  rw [eqpResidual_def, eqpQoI_def]
  exact weightedElem_adjointResidual_eq_sum rElem jElem
    (fun e ↦ (P e).adjoint.comp Φ) (fun e ↦ (P' e).adjoint.comp Φ) ρ hr hj

/-- Unassembled element-sum formula for the hyperreduced (EQP) gradient reconstruction
operator. -/
theorem gradReconstruct_eqp_eq_sum {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (jElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (ρ : Fin Ne → ℝ)
    {z y : EuclideanSpace ℝ (Fin n)} {μ : EuclideanSpace ℝ (Fin Nμ)}
    (hr : ∀ e, DifferentiableAt ℝ (rElem e)
      (((P e).adjoint.comp Φ) y, ((P' e).adjoint.comp Φ) y, μ))
    (hj : ∀ e, DifferentiableAt ℝ (jElem e) (((P e).adjoint.comp Φ) y, μ)) :
    gradReconstruct (eqpResidual rElem P P' Φ ρ) (eqpQoI jElem P Φ ρ) z y μ =
      ∑ e : Fin Ne, ρ e • (partGrad₂ (jElem e) (((P e).adjoint.comp Φ) y) μ -
        (fderiv ℝ (fun μ' ↦
          rElem e (((P e).adjoint.comp Φ) y, ((P' e).adjoint.comp Φ) y, μ')) μ).adjoint
          (((P e).adjoint.comp Φ) z)) := by
  rw [eqpResidual_def, eqpQoI_def]
  exact weightedElem_gradReconstruct_eq_sum rElem jElem
    (fun e ↦ (P e).adjoint.comp Φ) (fun e ↦ (P' e).adjoint.comp Φ) ρ hr hj

/-- Unassembled element-sum formula for the hyperreduced (EQP) sensitivity residual. -/
theorem sensResidual_eqp_eq_sum {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    (rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e)))
    (P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (ρ : Fin Ne → ℝ)
    (w : EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} {μ : EuclideanSpace ℝ (Fin Nμ)}
    (hr : ∀ e, DifferentiableAt ℝ (rElem e)
      (((P e).adjoint.comp Φ) y, ((P' e).adjoint.comp Φ) y, μ)) :
    sensResidual (eqpResidual rElem P P' Φ ρ) w y μ =
      ∑ e : Fin Ne, ρ e • (
        ((P e).adjoint.comp Φ).adjoint.comp
          ((fderiv ℝ (fun x ↦ rElem e (x, ((P' e).adjoint.comp Φ) y, μ))
            (((P e).adjoint.comp Φ) y)).comp (((P e).adjoint.comp Φ).comp w)) +
        ((P e).adjoint.comp Φ).adjoint.comp
          ((fderiv ℝ (fun x' ↦ rElem e (((P e).adjoint.comp Φ) y, x', μ))
            (((P' e).adjoint.comp Φ) y)).comp (((P' e).adjoint.comp Φ).comp w)) +
        ((P e).adjoint.comp Φ).adjoint.comp
          (fderiv ℝ (fun μ' ↦
            rElem e (((P e).adjoint.comp Φ) y, ((P' e).adjoint.comp Φ) y, μ')) μ)) := by
  rw [eqpResidual_def]
  exact weightedElem_sensResidual_eq_sum rElem
    (fun e ↦ (P e).adjoint.comp Φ) (fun e ↦ (P' e).adjoint.comp Φ) ρ w hr

end ElementWise

end Papers.arxiv_2206_09942
