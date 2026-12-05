module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Umar B. Niazi, Karl Henrik
   Johansson, "Observer Design for the State Estimation of Epidemic Processes",
   arXiv:2207.11977, https://arxiv.org/abs/2207.11977v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2207_11977.ObserverArchitectures
public import Papers.arxiv_2207_11977.SystemObservability

import PaperLib.Analysis.Matrix.BlockSchur
import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Algebraic Riccati Inequalities, LMI Equivalences, and Generalized Lipschitz Observer Design

This module formalizes the Lyapunov-based algebraic Riccati inequality (ARI) and linear matrix
inequality (LMI) observer design criteria from Niazi and Johansson, "Observer Design for the State
Estimation of Epidemic Processes" (arXiv:2207.11977v1), together with the generalized Lipschitz
Young inequality, an explicit counterexample and repair for the local generalized Lipschitz
hypothesis in the error dynamics, and the conservativeness specialization recovering the standard
ARI from the generalized ARI, in Lean with standard axioms.

## Main declarations

* **Standard ARI and LMI**: `standardAriMatrix`, `standardAriMatrix_def`, `standardLmiBlock₁`,
  `standardLmiBlock₁_def`, `standardLmiBlock₂`, `standardLmiBlock₂_def`,
  `ari1_exp_decay_of_innovation_bound`, `ari1_exp_decay`, `ari1_tendsto_zero`,
  `standardAri_of_standardLmi`, `standardAri_iff_standardLmi`.
* **Generalized Lipschitz & Young Bound**: `IsGeneralizedLipschitzOn`,
  `isGeneralizedLipschitzOn_def`, `isGeneralizedLipschitzOn_iff`,
  `isGeneralizedLipschitzOn_iff_weightedNorm`, `IsInnovationGeneralizedLipschitz`,
  `isInnovationGeneralizedLipschitz_def`, `isInnovationGeneralizedLipschitz_iff`,
  `isInnovationGeneralizedLipschitz_iff_weightedNorm`,
  `isInnovationGeneralizedLipschitz_of_global`, `lemma_genLip`.
* **Generalized ARI, LMI, and Conservativeness**: `genAriMatrix`, `genAriMatrix_def`,
  `genLmiBlock₁`, `genLmiBlock₁_def`, `genLmiBlock₂`, `genLmiBlock₂_def`,
  `ari2_exp_decay_of_innovation_bound`, `ari2_exp_decay`, `ari2_tendsto_zero`,
  `genAri_of_genLmi`, `genAri_iff_genLmi`, `isGeneralizedLipschitzOn_one_sq_of_isLipschitzOn`,
  `isInnovationGeneralizedLipschitz_one_sq_of_isInnovationLipschitz`,
  `genAriMatrix_one_sq_eq_standardAriMatrix`.
* **Erratum Witness**: `erratum_thm3_local_genLipschitz_counterexample`.

## Source correspondence

- `arXiv-CDC22-25Jul22.tex`:
  - Section 5.1, Theorem 1 (`\label{thm:ARI1}`, eq. (17)): `standardAriMatrix`,
    `ari1_exp_decay_of_innovation_bound`, `ari1_exp_decay`, `ari1_tendsto_zero`.
  - Section 5.1, Corollary 1.1 (`\label{cor_LMI1}`, eqs. (19a)–(19b) / `\label{eq:lmi}`):
    `standardLmiBlock₁`, `standardLmiBlock₂`, `standardAri_of_standardLmi`,
    `standardAri_iff_standardLmi`.
  - Section 5.2, eq. (21) & Lemma 2:
    `IsGeneralizedLipschitzOn`, `isGeneralizedLipschitzOn_iff_weightedNorm`, `lemma_genLip`.
  - Section 5.2, Theorem 3 (eq. (22) / `\label{eq:ari2}`): `genAriMatrix`,
    `IsInnovationGeneralizedLipschitz`, `ari2_exp_decay_of_innovation_bound`, `ari2_exp_decay`,
    `ari2_tendsto_zero`, and `erratum_thm3_local_genLipschitz_counterexample`.
  - Section 5.2, Corollary 3.1 (eqs. (23a)–(23b) / `\label{eq:lmi_2}`): `genLmiBlock₁`,
    `genLmiBlock₂`, `genAri_of_genLmi`, `genAri_iff_genLmi`.
  - Section 5.2, conservativeness comparison: `isGeneralizedLipschitzOn_one_sq_of_isLipschitzOn`,
    `isInnovationGeneralizedLipschitz_one_sq_of_isInnovationLipschitz`,
    `genAriMatrix_one_sq_eq_standardAriMatrix`.

## Formalization Notes

- **Erratum 2** (`arXiv:2207.11977v1`, Section 4.2 eqs. (2)→(13) & Section 5.2 Theorem 3):
  Theorem 3 assumes only the non-innovation generalized Lipschitz bound `\eqref{eq:genLipschitz}`
  for `x, xhat ∈ X` (analogous to Section 4.2 claiming eq. (13) from eq. (2), refuted in
  `erratum_lipschitz_not_innovation_lipschitz`), whereas `\eqref{eq:our_error}` evaluates `f` at
  `v = H xhat + K (y - C xhat)`. Even when `(A, C)` is observable, `A` is Hurwitz, both `x(t)`
  and `xhat(t)` stay in `X = [-1, 1]^2`, and the generalized ARI holds, the error need not
  converge (`erratum_thm3_local_genLipschitz_counterexample`). The theorem holds under
  `IsInnovationGeneralizedLipschitz` (`ari2_exp_decay`, `ari2_tendsto_zero`).
-/

@[expose] public section

open Filter
open scoped Matrix MatrixOrder Topology InnerProductSpace RealInnerProductSpace
  Matrix.Norms.L2Operator

namespace Papers.arxiv_2207_11977

/-! ### 1. Standard and Generalized ARI / LMI Definitions -/

section AriLmiDefs

variable {ιx ιf ιk ιy : Type*}

/-- Standard algebraic Riccati inequality matrix associated with observer gains `(J, L, K)`,
Lyapunov weight `P`, and Lipschitz constant `ℓ`. -/
def standardAriMatrix [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [Fintype ιk] [Fintype ιy]
    (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ)
    (J L : Matrix ιx ιy ℝ) (K : Matrix ιk ιy ℝ) (P : Matrix ιx ιx ℝ) (ℓ : ℝ) :
    Matrix ιx ιx ℝ :=
  (proposedM A J L C)ᵀ * P + P * (proposedM A J L C) +
    P * (proposedN L C) * G * Gᵀ * (proposedN L C)ᵀ * P +
    (ℓ ^ 2) • ((H - K * C)ᵀ * (H - K * C))

/-- Definitional unfolding of `standardAriMatrix`. -/
theorem standardAriMatrix_def [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [Fintype ιk]
    [Fintype ιy] (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (J L : Matrix ιx ιy ℝ) (K : Matrix ιk ιy ℝ) (P : Matrix ιx ιx ℝ)
    (ℓ : ℝ) :
    standardAriMatrix A G H C J L K P ℓ =
      (proposedM A J L C)ᵀ * P + P * (proposedM A J L C) +
        P * (proposedN L C) * G * Gᵀ * (proposedN L C)ᵀ * P +
        (ℓ ^ 2) • ((H - K * C)ᵀ * (H - K * C)) := rfl

/-- First LMI block matrix corresponding to the standard ARI after change of variables `R = P * L`
and `S = P * J`. -/
def standardLmiBlock₁ [Fintype ιx] [Fintype ιy] [DecidableEq ιf]
    (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (C : Matrix ιy ιx ℝ)
    (P Q : Matrix ιx ιx ℝ) (R S : Matrix ιx ιy ℝ) : Matrix (ιx ⊕ ιf) (ιx ⊕ ιf) ℝ :=
  Matrix.fromBlocks
    ((P * A - R * C * A - S * C) + (P * A - R * C * A - S * C)ᵀ + Q)
    ((P - R * C) * G) (((P - R * C) * G)ᵀ) (-1)

/-- Definitional unfolding of `standardLmiBlock₁`. -/
theorem standardLmiBlock₁_def [Fintype ιx] [Fintype ιy] [DecidableEq ιf]
    (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (C : Matrix ιy ιx ℝ)
    (P Q : Matrix ιx ιx ℝ) (R S : Matrix ιx ιy ℝ) :
    standardLmiBlock₁ A G C P Q R S =
      Matrix.fromBlocks
        ((P * A - R * C * A - S * C) + (P * A - R * C * A - S * C)ᵀ + Q)
        ((P - R * C) * G) (((P - R * C) * G)ᵀ) (-1) := rfl

/-- Second LMI block matrix bounding `(ℓ ^ 2) • ((H - K * C)ᵀ * (H - K * C)) ≤ Q` when `0 < ℓ`. -/
noncomputable def standardLmiBlock₂ [Fintype ιy] [DecidableEq ιk]
    (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (K : Matrix ιk ιy ℝ)
    (Q : Matrix ιx ιx ℝ) (ℓ : ℝ) : Matrix (ιx ⊕ ιk) (ιx ⊕ ιk) ℝ :=
  Matrix.fromBlocks (-Q) (H - K * C)ᵀ (H - K * C) (-((ℓ⁻¹ ^ 2) • 1))

/-- Definitional unfolding of `standardLmiBlock₂`. -/
theorem standardLmiBlock₂_def [Fintype ιy] [DecidableEq ιk]
    (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (K : Matrix ιk ιy ℝ)
    (Q : Matrix ιx ιx ℝ) (ℓ : ℝ) :
    standardLmiBlock₂ H C K Q ℓ =
      Matrix.fromBlocks (-Q) (H - K * C)ᵀ (H - K * C) (-((ℓ⁻¹ ^ 2) • 1)) := rfl

/-- Generalized algebraic Riccati inequality matrix associated with observer gains `(J, L, K)`,
Lyapunov weight `P`, and metric weights `(V, W)`. -/
noncomputable def genAriMatrix [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [Fintype ιy]
    (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ)
    (J L : Matrix ιx ιy ℝ) (K : Matrix ιk ιy ℝ) (P : Matrix ιx ιx ℝ)
    (V : Matrix ιf ιf ℝ) (W : Matrix ιk ιk ℝ) : Matrix ιx ιx ℝ :=
  (proposedM A J L C)ᵀ * P + P * (proposedM A J L C) +
    P * (proposedN L C) * G * V⁻¹ * Gᵀ * (proposedN L C)ᵀ * P +
    (H - K * C)ᵀ * W * (H - K * C)

/-- Definitional unfolding of `genAriMatrix`. -/
theorem genAriMatrix_def [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [Fintype ιy]
    (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ)
    (J L : Matrix ιx ιy ℝ) (K : Matrix ιk ιy ℝ) (P : Matrix ιx ιx ℝ)
    (V : Matrix ιf ιf ℝ) (W : Matrix ιk ιk ℝ) :
    genAriMatrix A G H C J L K P V W =
      (proposedM A J L C)ᵀ * P + P * (proposedM A J L C) +
        P * (proposedN L C) * G * V⁻¹ * Gᵀ * (proposedN L C)ᵀ * P +
        (H - K * C)ᵀ * W * (H - K * C) := rfl

/-- First generalized LMI block matrix with bottom-right block `-V`. -/
def genLmiBlock₁ [Fintype ιx] [Fintype ιy]
    (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (C : Matrix ιy ιx ℝ)
    (P Q : Matrix ιx ιx ℝ) (R S : Matrix ιx ιy ℝ) (V : Matrix ιf ιf ℝ) :
    Matrix (ιx ⊕ ιf) (ιx ⊕ ιf) ℝ :=
  Matrix.fromBlocks
    ((P * A - R * C * A - S * C) + (P * A - R * C * A - S * C)ᵀ + Q)
    ((P - R * C) * G) (((P - R * C) * G)ᵀ) (-V)

/-- Definitional unfolding of `genLmiBlock₁`. -/
theorem genLmiBlock₁_def [Fintype ιx] [Fintype ιy]
    (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (C : Matrix ιy ιx ℝ)
    (P Q : Matrix ιx ιx ℝ) (R S : Matrix ιx ιy ℝ) (V : Matrix ιf ιf ℝ) :
    genLmiBlock₁ A G C P Q R S V =
      Matrix.fromBlocks
        ((P * A - R * C * A - S * C) + (P * A - R * C * A - S * C)ᵀ + Q)
        ((P - R * C) * G) (((P - R * C) * G)ᵀ) (-V) := rfl

/-- Second generalized LMI block matrix bounding `(H - K * C)ᵀ * W * (H - K * C) ≤ Q`. -/
noncomputable def genLmiBlock₂ [Fintype ιy] [Fintype ιk] [DecidableEq ιk]
    (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (K : Matrix ιk ιy ℝ)
    (Q : Matrix ιx ιx ℝ) (W : Matrix ιk ιk ℝ) :
    Matrix (ιx ⊕ ιk) (ιx ⊕ ιk) ℝ :=
  Matrix.fromBlocks (-Q) (H - K * C)ᵀ (H - K * C) (-W⁻¹)

/-- Definitional unfolding of `genLmiBlock₂`. -/
theorem genLmiBlock₂_def [Fintype ιy] [Fintype ιk] [DecidableEq ιk]
    (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (K : Matrix ιk ιy ℝ)
    (Q : Matrix ιx ιx ℝ) (W : Matrix ιk ιk ℝ) :
    genLmiBlock₂ H C K Q W =
      Matrix.fromBlocks (-Q) (H - K * C)ᵀ (H - K * C) (-W⁻¹) := rfl

/-- Specialization of `genAriMatrix` at `V = 1` and `W = (ℓ ^ 2) • 1` recovers
`standardAriMatrix`. -/
theorem genAriMatrix_one_sq_eq_standardAriMatrix
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf] [Fintype ιk] [DecidableEq ιk]
    [Fintype ιy] (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ)
    (C : Matrix ιy ιx ℝ) (J L : Matrix ιx ιy ℝ) (K : Matrix ιk ιy ℝ) (P : Matrix ιx ιx ℝ)
    (ℓ : ℝ) :
    genAriMatrix A G H C J L K P 1 ((ℓ ^ 2) • 1) = standardAriMatrix A G H C J L K P ℓ := by
  rw [genAriMatrix_def, standardAriMatrix_def, inv_one, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

end AriLmiDefs

/-! ### 2. Generalized Lipschitz Conditions and Lemma 2 -/

section GeneralizedLipschitz

private lemma weightedNorm_sq_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hM : M.PosSemidef) (u : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm M u ^ 2 = u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
  rw [Matrix.weightedNorm_sq_of_posSemidef hM]
  simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M u u

variable {ιx ιf ιk ιy : Type*}

section GenLipOn

variable [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [Fintype ιk]

/-- Generalized `(V, W)`-Lipschitz property of `f` with respect to `H` on `X`. -/
def IsGeneralizedLipschitzOn (H : Matrix ιk ιx ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) (V : Matrix ιf ιf ℝ) (W : Matrix ιk ιk ℝ) : Prop :=
  V.PosDef ∧ W.PosDef ∧ ∀ x ∈ X, ∀ xhat ∈ X,
    (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)).ofLp ⬝ᵥ
      (V *ᵥ (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)).ofLp) ≤
      (H.toEuclideanLin (x - xhat)).ofLp ⬝ᵥ (W *ᵥ (H.toEuclideanLin (x - xhat)).ofLp)

/-- Definitional unfolding of `IsGeneralizedLipschitzOn`. -/
theorem isGeneralizedLipschitzOn_def (H : Matrix ιk ιx ℝ)
    (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf) (X : Set (EuclideanSpace ℝ ιx))
    (V : Matrix ιf ιf ℝ) (W : Matrix ιk ιk ℝ) :
    IsGeneralizedLipschitzOn H f X V W = (V.PosDef ∧ W.PosDef ∧ ∀ x ∈ X, ∀ xhat ∈ X,
      (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)).ofLp ⬝ᵥ
        (V *ᵥ (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)).ofLp) ≤
        (H.toEuclideanLin (x - xhat)).ofLp ⬝ᵥ (W *ᵥ (H.toEuclideanLin (x - xhat)).ofLp)) :=
  rfl

/-- Characterization of `IsGeneralizedLipschitzOn`. -/
@[simp, grind =]
theorem isGeneralizedLipschitzOn_iff {H : Matrix ιk ιx ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    {V : Matrix ιf ιf ℝ} {W : Matrix ιk ιk ℝ} :
    IsGeneralizedLipschitzOn H f X V W ↔ V.PosDef ∧ W.PosDef ∧ ∀ x ∈ X, ∀ xhat ∈ X,
      (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)).ofLp ⬝ᵥ
        (V *ᵥ (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)).ofLp) ≤
        (H.toEuclideanLin (x - xhat)).ofLp ⬝ᵥ (W *ᵥ (H.toEuclideanLin (x - xhat)).ofLp) :=
  Iff.rfl

/-- Characterization of `IsGeneralizedLipschitzOn` in terms of `Matrix.weightedNorm`. -/
theorem isGeneralizedLipschitzOn_iff_weightedNorm [DecidableEq ιf] [DecidableEq ιk]
    {H : Matrix ιk ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} {V : Matrix ιf ιf ℝ} {W : Matrix ιk ιk ℝ} :
    IsGeneralizedLipschitzOn H f X V W ↔
      V.PosDef ∧ W.PosDef ∧ ∀ x ∈ X, ∀ xhat ∈ X,
        Matrix.weightedNorm V (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)) ≤
          Matrix.weightedNorm W (H.toEuclideanLin (x - xhat)) := by
  rw [isGeneralizedLipschitzOn_iff]
  refine and_congr_right fun hV ↦ and_congr_right fun hW ↦ ?_
  refine forall₂_congr fun x _ ↦ forall₂_congr fun xhat _ ↦ ?_
  rw [← sq_le_sq₀ (Matrix.weightedNorm_nonneg _ _) (Matrix.weightedNorm_nonneg _ _),
    weightedNorm_sq_eq_dot V hV.posSemidef, weightedNorm_sq_eq_dot W hW.posSemidef]

/-- Weighted matrix Young inequality under `IsGeneralizedLipschitzOn`: for any coupling matrix
`Γ`, `2 * (ξ ⬝ᵥ (Γᵀ *ᵥ ftilde)) ≤ (Γ *ᵥ ξ) ⬝ᵥ (V⁻¹ *ᵥ (Γ *ᵥ ξ)) + ξ ⬝ᵥ (W *ᵥ ξ)`. -/
theorem lemma_genLip [DecidableEq ιf] {H : Matrix ιk ιx ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    {V : Matrix ιf ιf ℝ} {W : Matrix ιk ιk ℝ}
    (hgen : IsGeneralizedLipschitzOn H f X V W) (Γ : Matrix ιf ιk ℝ)
    {x xhat : EuclideanSpace ℝ ιx} (hx : x ∈ X) (hxhat : xhat ∈ X) :
    let ξ : ιk → ℝ := (H.toEuclideanLin (x - xhat)).ofLp
    let ftilde : ιf → ℝ := (f (H.toEuclideanLin x) - f (H.toEuclideanLin xhat)).ofLp
    2 * (ξ ⬝ᵥ (Γᵀ *ᵥ ftilde)) ≤ (Γ *ᵥ ξ) ⬝ᵥ (V⁻¹ *ᵥ (Γ *ᵥ ξ)) + ξ ⬝ᵥ (W *ᵥ ξ) := by
  intro ξ ftilde
  have hyoung := hgen.1.two_mul_dotProduct_mulVec_le Γ ξ ftilde
  have hbound := hgen.2.2 x hx xhat hxhat
  linarith

/-- Specialization of `IsLipschitzOn` (`ℓ > 0`) to `IsGeneralizedLipschitzOn` with `V = 1` and
`W = (ℓ ^ 2) • 1`. -/
theorem isGeneralizedLipschitzOn_one_sq_of_isLipschitzOn [DecidableEq ιf] [DecidableEq ιk]
    {H : Matrix ιk ιx ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} {ℓ : ℝ} (hℓ : 0 < ℓ) (hlip : IsLipschitzOn H f X ℓ) :
    IsGeneralizedLipschitzOn H f X 1 ((ℓ ^ 2) • 1) := by
  rw [isGeneralizedLipschitzOn_iff_weightedNorm]
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (sq_pos_of_pos hℓ), fun x hx xhat hxhat ↦ ?_⟩
  rw [Matrix.weightedNorm_one, Matrix.weightedNorm_smul_pos (sq_pos_of_pos hℓ),
    Matrix.weightedNorm_one, Real.sqrt_sq hℓ.le]
  exact (isLipschitzOn_iff.mp hlip).2 x hx xhat hxhat

end GenLipOn

private lemma toEuclideanLin_innovation_sub [Fintype ιx] [DecidableEq ιx] [Fintype ιy]
    [DecidableEq ιy] (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (K : Matrix ιk ιy ℝ)
    (x xhat : EuclideanSpace ℝ ιx) :
    H.toEuclideanLin x -
      (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat))) =
      (H - K * C).toEuclideanLin (x - xhat) := by
  ext i
  have hsub : (x - xhat).ofLp = x.ofLp - xhat.ofLp := rfl
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.sub_apply, PiLp.add_apply,
    WithLp.ofLp_toLp, Matrix.sub_mulVec, hsub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Pi.sub_apply]
  ring

section InnovGenLip

variable [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [Fintype ιk] [Fintype ιy] [DecidableEq ιy]

/-- Innovation-shifted generalized `(V, W)`-Lipschitz property on `X`. -/
def IsInnovationGeneralizedLipschitz (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ)
    (K : Matrix ιk ιy ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) (V : Matrix ιf ιf ℝ) (W : Matrix ιk ιk ℝ) : Prop :=
  V.PosDef ∧ W.PosDef ∧ ∀ x ∈ X, ∀ xhat : EuclideanSpace ℝ ιx,
    (f (H.toEuclideanLin x) -
      f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))).ofLp ⬝ᵥ
      (V *ᵥ (f (H.toEuclideanLin x) -
        f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))).ofLp) ≤
      ((H - K * C).toEuclideanLin (x - xhat)).ofLp ⬝ᵥ
        (W *ᵥ ((H - K * C).toEuclideanLin (x - xhat)).ofLp)

/-- Definitional unfolding of `IsInnovationGeneralizedLipschitz`. -/
theorem isInnovationGeneralizedLipschitz_def (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ)
    (K : Matrix ιk ιy ℝ) (f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf)
    (X : Set (EuclideanSpace ℝ ιx)) (V : Matrix ιf ιf ℝ) (W : Matrix ιk ιk ℝ) :
    IsInnovationGeneralizedLipschitz H C K f X V W =
      (V.PosDef ∧ W.PosDef ∧ ∀ x ∈ X, ∀ xhat : EuclideanSpace ℝ ιx,
        (f (H.toEuclideanLin x) -
          f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))).ofLp ⬝ᵥ
          (V *ᵥ (f (H.toEuclideanLin x) -
            f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))).ofLp) ≤
          ((H - K * C).toEuclideanLin (x - xhat)).ofLp ⬝ᵥ
            (W *ᵥ ((H - K * C).toEuclideanLin (x - xhat)).ofLp)) := rfl

/-- Characterization of `IsInnovationGeneralizedLipschitz`. -/
@[simp, grind =]
theorem isInnovationGeneralizedLipschitz_iff {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ}
    {K : Matrix ιk ιy ℝ} {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf}
    {X : Set (EuclideanSpace ℝ ιx)} {V : Matrix ιf ιf ℝ} {W : Matrix ιk ιk ℝ} :
    IsInnovationGeneralizedLipschitz H C K f X V W ↔
      V.PosDef ∧ W.PosDef ∧ ∀ x ∈ X, ∀ xhat : EuclideanSpace ℝ ιx,
        (f (H.toEuclideanLin x) -
          f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))).ofLp ⬝ᵥ
          (V *ᵥ (f (H.toEuclideanLin x) -
            f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))).ofLp) ≤
          ((H - K * C).toEuclideanLin (x - xhat)).ofLp ⬝ᵥ
            (W *ᵥ ((H - K * C).toEuclideanLin (x - xhat)).ofLp) := Iff.rfl

/-- Characterization of `IsInnovationGeneralizedLipschitz` in terms of `Matrix.weightedNorm`. -/
theorem isInnovationGeneralizedLipschitz_iff_weightedNorm [DecidableEq ιf] [DecidableEq ιk]
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {K : Matrix ιk ιy ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    {V : Matrix ιf ιf ℝ} {W : Matrix ιk ιk ℝ} :
    IsInnovationGeneralizedLipschitz H C K f X V W ↔
      V.PosDef ∧ W.PosDef ∧ ∀ x ∈ X, ∀ xhat : EuclideanSpace ℝ ιx,
        Matrix.weightedNorm V (f (H.toEuclideanLin x) -
          f (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))) ≤
          Matrix.weightedNorm W ((H - K * C).toEuclideanLin (x - xhat)) := by
  rw [isInnovationGeneralizedLipschitz_iff]
  refine and_congr_right fun hV ↦ and_congr_right fun hW ↦ ?_
  refine forall₂_congr fun x _ ↦ forall_congr' fun xhat ↦ ?_
  rw [← sq_le_sq₀ (Matrix.weightedNorm_nonneg _ _) (Matrix.weightedNorm_nonneg _ _),
    weightedNorm_sq_eq_dot V hV.posSemidef, weightedNorm_sq_eq_dot W hW.posSemidef]

/-- Global generalized `(V, W)`-Lipschitzness of `f` on `EuclideanSpace ℝ ιk` implies
`IsInnovationGeneralizedLipschitz` on any state domain `X`. -/
theorem isInnovationGeneralizedLipschitz_of_global
    (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (K : Matrix ιk ιy ℝ)
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} (X : Set (EuclideanSpace ℝ ιx))
    {V : Matrix ιf ιf ℝ} {W : Matrix ιk ιk ℝ} (hV : V.PosDef) (hW : W.PosDef)
    (hf : ∀ z₁ z₂ : EuclideanSpace ℝ ιk,
      (f z₁ - f z₂).ofLp ⬝ᵥ (V *ᵥ (f z₁ - f z₂).ofLp) ≤
        (z₁ - z₂).ofLp ⬝ᵥ (W *ᵥ (z₁ - z₂).ofLp)) :
    IsInnovationGeneralizedLipschitz H C K f X V W := by
  refine ⟨hV, hW, fun x _ xhat ↦ ?_⟩
  simpa only [toEuclideanLin_innovation_sub] using
    hf (H.toEuclideanLin x)
      (H.toEuclideanLin xhat + K.toEuclideanLin (C.toEuclideanLin (x - xhat)))

/-- Specialization of `IsInnovationLipschitz` (`ℓ > 0`) to `IsInnovationGeneralizedLipschitz`
with `V = 1` and `W = (ℓ ^ 2) • 1`. -/
theorem isInnovationGeneralizedLipschitz_one_sq_of_isInnovationLipschitz
    [DecidableEq ιf] [DecidableEq ιk]
    {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ} {K : Matrix ιk ιy ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)} {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hlip : IsInnovationLipschitz H C K f X ℓ) :
    IsInnovationGeneralizedLipschitz H C K f X 1 ((ℓ ^ 2) • 1) := by
  rw [isInnovationGeneralizedLipschitz_iff_weightedNorm]
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (sq_pos_of_pos hℓ), fun x hx xhat ↦ ?_⟩
  rw [Matrix.weightedNorm_one, Matrix.weightedNorm_smul_pos (sq_pos_of_pos hℓ),
    Matrix.weightedNorm_one, Real.sqrt_sq hℓ.le]
  exact (isInnovationLipschitz_iff.mp hlip).2 x hx xhat

end InnovGenLip

end GeneralizedLipschitz

/-! ### 3. Exponential Convergence under Standard and Generalized ARIs -/

section LyapunovConvergence

variable {ιx ιf ιk ιy : Type*}

private lemma dotProduct_mulVec_symm [Fintype ιx] {P : Matrix ιx ιx ℝ} (hP : P.IsHermitian)
    (u v : ιx → ℝ) : u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  have hPT : Pᵀ = P := (Matrix.isHermitian_iff_isSymm.mp hP).eq
  calc u ⬝ᵥ (P *ᵥ v) = (u ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec u P v
    _ = (Pᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = (P *ᵥ u) ⬝ᵥ v := by rw [hPT]
    _ = v ⬝ᵥ (P *ᵥ u) := dotProduct_comm _ _

private lemma inner_toEuclideanLin_comm_real [Fintype ιx] [DecidableEq ιx]
    {P : Matrix ιx ιx ℝ} (hP : P.IsHermitian) (u v : EuclideanSpace ℝ ιx) :
    ⟪u, P.toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin u, v⟫_ℝ := by
  simpa only [Matrix.toEuclideanCLM_apply] using
    (Matrix.inner_toEuclideanCLM P u v).trans
      ((dotProduct_mulVec_symm hP u.ofLp v.ofLp).trans
        ((Matrix.inner_toEuclideanCLM P v u).symm.trans (real_inner_comm _ _)))

private lemma genAri_exp_decay_core
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [Fintype ιy] [DecidableEq ιy]
    {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ}
    {J L : Matrix ιx ιy ℝ} {K : Matrix ιk ιy ℝ} {P : Matrix ιx ιx ℝ}
    {V : Matrix ιf ιf ℝ} {W : Matrix ιk ιk ℝ}
    (hP : P.PosDef) (hV : V.PosDef)
    (hari : (-(genAriMatrix A G H C J L K P V W)).PosDef) :
    ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
      ∀ {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
        {x z xhat : ℝ → EuclideanSpace ℝ ιx} {y : ℝ → EuclideanSpace ℝ ιy}
        {v : ℝ → EuclideanSpace ℝ ιk},
        IsPlantTrajectory A G H f X x →
        (∀ t ∈ Set.Ici (0 : ℝ), y t = C.toEuclideanLin (x t)) →
        IsProposedObserverTrajectory A G H C J L K f y z v xhat →
        (∀ t ∈ Set.Ici (0 : ℝ),
          (f (H.toEuclideanLin (x t)) - f (v t)).ofLp ⬝ᵥ
            (V *ᵥ (f (H.toEuclideanLin (x t)) - f (v t)).ofLp) ≤
            ((H - K * C).toEuclideanLin (x t - xhat t)).ofLp ⬝ᵥ
              (W *ᵥ ((H - K * C).toEuclideanLin (x t - xhat t)).ofLp)) →
        ∀ t ∈ Set.Ici (0 : ℝ),
          ‖x t - xhat t‖ ≤ c * Real.exp (-α * t) * ‖x 0 - xhat 0‖ := by
  by_cases hne : Nonempty ιx
  · let Qari : Matrix ιx ιx ℝ := -(genAriMatrix A G H C J L K P V W)
    have hPT : Pᵀ = P := (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian).eq
    let Γ : Matrix ιf ιx ℝ := (P * proposedN L C * G)ᵀ
    have hΓT : Γᵀ = P * proposedN L C * G := Matrix.transpose_transpose _
    have hc₁ : 0 < Matrix.minEig P := Matrix.minEig_pos hP
    have hc₂ : 0 < ‖P‖ := by
      let u₀ : EuclideanSpace ℝ ιx := EuclideanSpace.single hne.some (1 : ℝ)
      have hu₀ : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
      have h1 := Matrix.minEig_mul_norm_sq_le_inner hP.isHermitian u₀
      have h2 := Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq hP.posSemidef u₀
      rw [hu₀, one_pow, mul_one] at h1
      rw [Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef, hu₀, one_pow, mul_one] at h2
      linarith
    have hc₃ : 0 < Matrix.minEig Qari := Matrix.minEig_pos hari
    refine ⟨Real.sqrt (‖P‖ / Matrix.minEig P), Matrix.minEig Qari / (2 * ‖P‖),
      Real.sqrt_pos.mpr (div_pos hc₂ hc₁), div_pos hc₃ (by positivity),
      fun {f X x z xhat y v} hx hy hobs hbound t ht ↦ ?_⟩
    set e : ℝ → EuclideanSpace ℝ ιx := fun s ↦ x s - xhat s
    have herr := (hasDerivWithinAt_proposed_error hx hy hobs).2
    let M : Matrix ιx ιx ℝ := proposedM A J L C
    let N : Matrix ιx ιf ℝ := proposedN L C * G
    let e' : ℝ → EuclideanSpace ℝ ιx := fun s ↦
      M.toEuclideanLin (e s) + N.toEuclideanLin (f (H.toEuclideanLin (x s)) - f (v s))
    have he_cont : ContinuousOn e (Set.Ici (0 : ℝ)) := fun s hs ↦
      (herr s hs).continuousWithinAt
    let Vlyap : ℝ → ℝ := fun s ↦ ⟪e s, P.toEuclideanLin (e s)⟫_ℝ
    let Vlyap' : ℝ → ℝ := fun s ↦ 2 * ⟪e s, P.toEuclideanLin (e' s)⟫_ℝ
    have hV_cont : ContinuousOn Vlyap (Set.Ici (0 : ℝ)) :=
      he_cont.inner (P.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn he_cont)
    have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt Vlyap (Vlyap' s) (Set.Ici s) s := fun s hs ↦ by
      have hes : HasDerivWithinAt e (e' s) (Set.Ici s) s :=
        (herr s hs).mono (Set.Ici_subset_Ici.mpr hs)
      have hPes : HasDerivWithinAt (fun r ↦ P.toEuclideanLin (e r))
          (P.toEuclideanLin (e' s)) (Set.Ici s) s :=
        P.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s hes
      have hinner := HasDerivWithinAt.inner ℝ hes hPes
      refine hinner.congr_deriv ?_
      dsimp only [Vlyap']
      rw [inner_toEuclideanLin_comm_real hP.isHermitian, real_inner_comm (P.toEuclideanLin (e s))]
      ring
    have hV_dec : ∀ s ∈ Set.Ici (0 : ℝ), Vlyap' s ≤ -(Matrix.minEig Qari) * ‖e s‖ ^ 2 := by
      intro s hs
      let ξ : ιx → ℝ := (e s).ofLp
      let ftilde : ιf → ℝ := (f (H.toEuclideanLin (x s)) - f (v s)).ofLp
      have he'_dot : ⟪e s, P.toEuclideanLin (e' s)⟫_ℝ =
          ξ ⬝ᵥ (P * M) *ᵥ ξ + ξ ⬝ᵥ (Γᵀ *ᵥ ftilde) := by
        have he'_ofLp : P *ᵥ (e' s).ofLp = (P * M) *ᵥ ξ + Γᵀ *ᵥ ftilde := by
          change (P.toEuclideanLin (e' s)).ofLp = (P * M) *ᵥ ξ + Γᵀ *ᵥ ftilde
          simp only [e', M, N, Γ, map_add, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rfl
        simpa only [Matrix.toEuclideanCLM_apply, he'_ofLp, dotProduct_add] using
          Matrix.inner_toEuclideanCLM P (e s) (e' s)
      have hlin : 2 * (ξ ⬝ᵥ (P * M) *ᵥ ξ) = ξ ⬝ᵥ (Mᵀ * P + P * M) *ᵥ ξ := by
        have hMT : ξ ⬝ᵥ (Mᵀ * P) *ᵥ ξ = ξ ⬝ᵥ (P * M) *ᵥ ξ := by
          calc ξ ⬝ᵥ (Mᵀ * P) *ᵥ ξ
              = (ξ ᵥ* Mᵀ) ⬝ᵥ (P *ᵥ ξ) := by
                rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            _ = (M *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ) := by
                rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
            _ = ξ ⬝ᵥ (P *ᵥ (M *ᵥ ξ)) := dotProduct_mulVec_symm hP.isHermitian _ _
            _ = ξ ⬝ᵥ (P * M) *ᵥ ξ := by rw [Matrix.mulVec_mulVec]
        rw [Matrix.add_mulVec, dotProduct_add, hMT]
        ring
      have hyoung := hV.two_mul_dotProduct_mulVec_le Γ ξ ftilde
      have hV_term : (Γ *ᵥ ξ) ⬝ᵥ (V⁻¹ *ᵥ (Γ *ᵥ ξ)) =
          ξ ⬝ᵥ (P * proposedN L C * G * V⁻¹ * Gᵀ * (proposedN L C)ᵀ * P) *ᵥ ξ := by
        have hΓ_eq : Γ = Gᵀ * (proposedN L C)ᵀ * P := by
          simp only [Γ, Matrix.transpose_mul, hPT, Matrix.mul_assoc]
        calc (Γ *ᵥ ξ) ⬝ᵥ (V⁻¹ *ᵥ (Γ *ᵥ ξ))
            = (ξ ᵥ* Γᵀ) ⬝ᵥ (V⁻¹ *ᵥ (Γ *ᵥ ξ)) := by
              rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          _ = ξ ⬝ᵥ (Γᵀ *ᵥ (V⁻¹ *ᵥ (Γ *ᵥ ξ))) := by rw [← Matrix.dotProduct_mulVec]
          _ = ξ ⬝ᵥ (Γᵀ * V⁻¹ * Γ) *ᵥ ξ := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = ξ ⬝ᵥ (P * proposedN L C * G * V⁻¹ * Gᵀ * (proposedN L C)ᵀ * P) *ᵥ ξ := by
              rw [hΓT, hΓ_eq]
              simp only [Matrix.mul_assoc]
      have hW_term : ((H - K * C).toEuclideanLin (e s)).ofLp ⬝ᵥ
            (W *ᵥ ((H - K * C).toEuclideanLin (e s)).ofLp) =
          ξ ⬝ᵥ ((H - K * C)ᵀ * W * (H - K * C)) *ᵥ ξ := by
        have hHKC : ((H - K * C).toEuclideanLin (e s)).ofLp = (H - K * C) *ᵥ ξ := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, ξ]
        calc ((H - K * C).toEuclideanLin (e s)).ofLp ⬝ᵥ
              (W *ᵥ ((H - K * C).toEuclideanLin (e s)).ofLp)
            = ((H - K * C) *ᵥ ξ) ⬝ᵥ (W *ᵥ ((H - K * C) *ᵥ ξ)) := by rw [hHKC]
          _ = (ξ ᵥ* (H - K * C)ᵀ) ⬝ᵥ (W *ᵥ ((H - K * C) *ᵥ ξ)) := by
              rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          _ = ξ ⬝ᵥ ((H - K * C)ᵀ * W * (H - K * C)) *ᵥ ξ := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.mul_assoc]
      have hV'_bound : Vlyap' s ≤ -⟪e s, Qari.toEuclideanLin (e s)⟫_ℝ := by
        have hQari_dot : ⟪e s, Qari.toEuclideanLin (e s)⟫_ℝ =
            -(ξ ⬝ᵥ (genAriMatrix A G H C J L K P V W) *ᵥ ξ) := by
          have hdot : ⟪e s, Qari.toEuclideanLin (e s)⟫_ℝ = ξ ⬝ᵥ (Qari *ᵥ ξ) := by
            simpa only [Matrix.toEuclideanCLM_apply] using
              Matrix.inner_toEuclideanCLM Qari (e s) (e s)
          rw [hdot]
          simp only [Qari, Matrix.neg_mulVec, dotProduct_neg]
        have hsum : Vlyap' s ≤ ξ ⬝ᵥ (genAriMatrix A G H C J L K P V W) *ᵥ ξ := by
          have hft := hbound s hs
          have hV'_eq : Vlyap' s = 2 * (ξ ⬝ᵥ (P * M) *ᵥ ξ) + 2 * (ξ ⬝ᵥ (Γᵀ *ᵥ ftilde)) := by
            dsimp only [Vlyap']
            rw [he'_dot]
            ring
          rw [hV'_eq, hlin, genAriMatrix_def]
          simp only [Matrix.add_mulVec, dotProduct_add, M]
          rw [← hV_term, ← hW_term]
          linarith
        linarith
      have hminQ := Matrix.minEig_mul_norm_sq_le_inner hari.isHermitian (e s)
      linarith
    have hlow : ∀ s ∈ Set.Ici (0 : ℝ), Matrix.minEig P * ‖e s‖ ^ 2 ≤ Vlyap s := fun s _ ↦
      Matrix.minEig_mul_norm_sq_le_inner hP.isHermitian (e s)
    have hup : ∀ s ∈ Set.Ici (0 : ℝ), Vlyap s ≤ ‖P‖ * ‖e s‖ ^ 2 := fun s _ ↦ by
      have h := Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq hP.posSemidef (e s)
      rwa [Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef] at h
    have hdec := (ODE.quadraticLyapunov_exp_decay hc₁ hc₂ hc₃.le hV_cont hV_deriv hlow hup
      hV_dec ht).2
    simpa only [sub_zero, mul_right_comm] using hdec
  · have : IsEmpty ιx := not_nonempty_iff.mp hne
    refine ⟨1, 1, one_pos, one_pos, fun {f X x z xhat y v} _ _ _ _ t _ ↦ ?_⟩
    have hsub : x t - xhat t = 0 := Subsingleton.elim _ _
    rw [hsub, norm_zero]
    positivity

private lemma tendsto_zero_of_exp_decay {E : Type*} [NormedAddCommGroup E]
    {e : ℝ → E} {c α : ℝ} (hα : 0 < α)
    (hdec : ∀ t ∈ Set.Ici (0 : ℝ), ‖e t‖ ≤ c * Real.exp (-α * t) * ‖e 0‖) :
    Tendsto e atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
    exact Real.tendsto_exp_atBot.comp hbot
  have hbound : Tendsto (fun t : ℝ ↦ c * Real.exp (-α * t) * ‖e 0‖) atTop (𝓝 0) := by
    simpa using (hexp.const_mul c).mul_const ‖e 0‖
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hdec t ht

/-- Uniform exponential decay of the proposed-observer estimation error under the standard ARI and
a pointwise innovation Lipschitz bound along trajectories. -/
theorem ari1_exp_decay_of_innovation_bound
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [Fintype ιy] [DecidableEq ιy]
    {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ}
    {J L : Matrix ιx ιy ℝ} {K : Matrix ιk ιy ℝ} {P : Matrix ιx ιx ℝ} {ℓ : ℝ}
    (hP : P.PosDef)
    (hari : (-(standardAriMatrix A G H C J L K P ℓ)).PosDef) :
    ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
      ∀ {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
        {x z xhat : ℝ → EuclideanSpace ℝ ιx} {y : ℝ → EuclideanSpace ℝ ιy}
        {v : ℝ → EuclideanSpace ℝ ιk},
        IsPlantTrajectory A G H f X x →
        (∀ t ∈ Set.Ici (0 : ℝ), y t = C.toEuclideanLin (x t)) →
        IsProposedObserverTrajectory A G H C J L K f y z v xhat →
        (∀ t ∈ Set.Ici (0 : ℝ),
          ‖f (H.toEuclideanLin (x t)) - f (v t)‖ ≤
            ℓ * ‖(H - K * C).toEuclideanLin (x t - xhat t)‖) →
        ∀ t ∈ Set.Ici (0 : ℝ),
          ‖x t - xhat t‖ ≤ c * Real.exp (-α * t) * ‖x 0 - xhat 0‖ := by
  classical
  have hari' : (-(genAriMatrix A G H C J L K P 1 ((ℓ ^ 2) • 1))).PosDef := by
    rwa [genAriMatrix_one_sq_eq_standardAriMatrix]
  obtain ⟨c, α, hc, hα, hcore⟩ := genAri_exp_decay_core hP Matrix.PosDef.one hari'
  refine ⟨c, α, hc, hα, fun {f X x z xhat y v} hx hy hobs hbound t ht ↦ ?_⟩
  refine hcore hx hy hobs (fun s hs ↦ ?_) t ht
  have hsq : ‖f (H.toEuclideanLin (x s)) - f (v s)‖ ^ 2 ≤
      ℓ ^ 2 * ‖(H - K * C).toEuclideanLin (x s - xhat s)‖ ^ 2 := by
    have h2 := sq_le_sq₀ (norm_nonneg _)
      ((norm_nonneg _).trans (hbound s hs)) |>.mpr (hbound s hs)
    rwa [mul_pow] at h2
  have hL : (f (H.toEuclideanLin (x s)) - f (v s)).ofLp ⬝ᵥ
      ((1 : Matrix ιf ιf ℝ) *ᵥ (f (H.toEuclideanLin (x s)) - f (v s)).ofLp) =
      ‖f (H.toEuclideanLin (x s)) - f (v s)‖ ^ 2 := by
    rw [← weightedNorm_sq_eq_dot 1 Matrix.PosDef.one.posSemidef, Matrix.weightedNorm_one]
  have hR : ((H - K * C).toEuclideanLin (x s - xhat s)).ofLp ⬝ᵥ
      (((ℓ ^ 2) • (1 : Matrix ιk ιk ℝ)) *ᵥ
        ((H - K * C).toEuclideanLin (x s - xhat s)).ofLp) =
      ℓ ^ 2 * ‖(H - K * C).toEuclideanLin (x s - xhat s)‖ ^ 2 := by
    rw [← weightedNorm_sq_eq_dot ((ℓ ^ 2) • 1)
      (Matrix.PosDef.one.posSemidef.smul (sq_nonneg ℓ)),
      Matrix.weightedNorm_smul_sq_of_posSemidef (sq_nonneg ℓ) Matrix.PosDef.one.posSemidef,
      Matrix.weightedNorm_one]
  rw [hL, hR]
  exact hsq

/-- Uniform exponential decay of the proposed-observer estimation error under the standard ARI and
`IsInnovationLipschitz`. -/
theorem ari1_exp_decay
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [Fintype ιy] [DecidableEq ιy]
    {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ}
    {J L : Matrix ιx ιy ℝ} {K : Matrix ιk ιy ℝ} {P : Matrix ιx ιx ℝ} {ℓ : ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    (hP : P.PosDef)
    (hari : (-(standardAriMatrix A G H C J L K P ℓ)).PosDef)
    (hlip : IsInnovationLipschitz H C K f X ℓ) :
    ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
      ∀ {x z xhat : ℝ → EuclideanSpace ℝ ιx} {y : ℝ → EuclideanSpace ℝ ιy}
        {v : ℝ → EuclideanSpace ℝ ιk},
        IsPlantTrajectory A G H f X x →
        (∀ t ∈ Set.Ici (0 : ℝ), y t = C.toEuclideanLin (x t)) →
        IsProposedObserverTrajectory A G H C J L K f y z v xhat →
        ∀ t ∈ Set.Ici (0 : ℝ),
          ‖x t - xhat t‖ ≤ c * Real.exp (-α * t) * ‖x 0 - xhat 0‖ := by
  obtain ⟨c, α, hc, hα, hdec⟩ := ari1_exp_decay_of_innovation_bound hP hari
  refine ⟨c, α, hc, hα, fun {x z xhat y v} hx hy hobs t ht ↦ ?_⟩
  refine hdec hx hy hobs (fun s hs ↦ ?_) t ht
  have hv : v s = H.toEuclideanLin (xhat s) +
      K.toEuclideanLin (C.toEuclideanLin (x s - xhat s)) := by
    rw [hobs.v_eq s hs, hy s hs, ← map_sub]
  rw [hv]
  exact (isInnovationLipschitz_iff.mp hlip).2 (x s)
    ((isPlantTrajectory_iff.mp hx).1 s hs) (xhat s)

/-- Asymptotic convergence `x(t) - xhat(t) → 0` under the standard ARI and
`IsInnovationLipschitz`. -/
theorem ari1_tendsto_zero
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [Fintype ιy] [DecidableEq ιy]
    {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ}
    {J L : Matrix ιx ιy ℝ} {K : Matrix ιk ιy ℝ} {P : Matrix ιx ιx ℝ} {ℓ : ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    {x z xhat : ℝ → EuclideanSpace ℝ ιx} {y : ℝ → EuclideanSpace ℝ ιy}
    {v : ℝ → EuclideanSpace ℝ ιk}
    (hx : IsPlantTrajectory A G H f X x)
    (hy : ∀ t ∈ Set.Ici (0 : ℝ), y t = C.toEuclideanLin (x t))
    (hobs : IsProposedObserverTrajectory A G H C J L K f y z v xhat)
    (hP : P.PosDef)
    (hari : (-(standardAriMatrix A G H C J L K P ℓ)).PosDef)
    (hlip : IsInnovationLipschitz H C K f X ℓ) :
    Tendsto (fun t ↦ x t - xhat t) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hα, hdec⟩ := ari1_exp_decay hP hari hlip
  exact tendsto_zero_of_exp_decay hα (hdec hx hy hobs)

/-- Uniform exponential decay of the proposed-observer estimation error under the generalized ARI
and a pointwise innovation generalized Lipschitz bound along trajectories. -/
theorem ari2_exp_decay_of_innovation_bound
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [Fintype ιy] [DecidableEq ιy]
    {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ}
    {J L : Matrix ιx ιy ℝ} {K : Matrix ιk ιy ℝ} {P : Matrix ιx ιx ℝ}
    {V : Matrix ιf ιf ℝ} {W : Matrix ιk ιk ℝ}
    (hP : P.PosDef) (hV : V.PosDef)
    (hari : (-(genAriMatrix A G H C J L K P V W)).PosDef) :
    ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
      ∀ {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
        {x z xhat : ℝ → EuclideanSpace ℝ ιx} {y : ℝ → EuclideanSpace ℝ ιy}
        {v : ℝ → EuclideanSpace ℝ ιk},
        IsPlantTrajectory A G H f X x →
        (∀ t ∈ Set.Ici (0 : ℝ), y t = C.toEuclideanLin (x t)) →
        IsProposedObserverTrajectory A G H C J L K f y z v xhat →
        (∀ t ∈ Set.Ici (0 : ℝ),
          (f (H.toEuclideanLin (x t)) - f (v t)).ofLp ⬝ᵥ
            (V *ᵥ (f (H.toEuclideanLin (x t)) - f (v t)).ofLp) ≤
            ((H - K * C).toEuclideanLin (x t - xhat t)).ofLp ⬝ᵥ
              (W *ᵥ ((H - K * C).toEuclideanLin (x t - xhat t)).ofLp)) →
        ∀ t ∈ Set.Ici (0 : ℝ),
          ‖x t - xhat t‖ ≤ c * Real.exp (-α * t) * ‖x 0 - xhat 0‖ :=
  genAri_exp_decay_core hP hV hari

/-- Uniform exponential decay of the proposed-observer estimation error under the generalized ARI
and `IsInnovationGeneralizedLipschitz`. -/
theorem ari2_exp_decay
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [Fintype ιy] [DecidableEq ιy]
    {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ}
    {J L : Matrix ιx ιy ℝ} {K : Matrix ιk ιy ℝ} {P : Matrix ιx ιx ℝ}
    {V : Matrix ιf ιf ℝ} {W : Matrix ιk ιk ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    (hP : P.PosDef)
    (hari : (-(genAriMatrix A G H C J L K P V W)).PosDef)
    (hlip : IsInnovationGeneralizedLipschitz H C K f X V W) :
    ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
      ∀ {x z xhat : ℝ → EuclideanSpace ℝ ιx} {y : ℝ → EuclideanSpace ℝ ιy}
        {v : ℝ → EuclideanSpace ℝ ιk},
        IsPlantTrajectory A G H f X x →
        (∀ t ∈ Set.Ici (0 : ℝ), y t = C.toEuclideanLin (x t)) →
        IsProposedObserverTrajectory A G H C J L K f y z v xhat →
        ∀ t ∈ Set.Ici (0 : ℝ),
          ‖x t - xhat t‖ ≤ c * Real.exp (-α * t) * ‖x 0 - xhat 0‖ := by
  obtain ⟨c, α, hc, hα, hdec⟩ := ari2_exp_decay_of_innovation_bound hP hlip.1 hari
  refine ⟨c, α, hc, hα, fun {x z xhat y v} hx hy hobs t ht ↦ ?_⟩
  refine hdec hx hy hobs (fun s hs ↦ ?_) t ht
  have hv : v s = H.toEuclideanLin (xhat s) +
      K.toEuclideanLin (C.toEuclideanLin (x s - xhat s)) := by
    rw [hobs.v_eq s hs, hy s hs, ← map_sub]
  rw [hv]
  exact hlip.2.2 (x s) ((isPlantTrajectory_iff.mp hx).1 s hs) (xhat s)

/-- Asymptotic convergence `x(t) - xhat(t) → 0` under the generalized ARI and
`IsInnovationGeneralizedLipschitz`. -/
theorem ari2_tendsto_zero
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [Fintype ιy] [DecidableEq ιy]
    {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ}
    {J L : Matrix ιx ιy ℝ} {K : Matrix ιk ιy ℝ} {P : Matrix ιx ιx ℝ}
    {V : Matrix ιf ιf ℝ} {W : Matrix ιk ιk ℝ}
    {f : EuclideanSpace ℝ ιk → EuclideanSpace ℝ ιf} {X : Set (EuclideanSpace ℝ ιx)}
    {x z xhat : ℝ → EuclideanSpace ℝ ιx} {y : ℝ → EuclideanSpace ℝ ιy}
    {v : ℝ → EuclideanSpace ℝ ιk}
    (hx : IsPlantTrajectory A G H f X x)
    (hy : ∀ t ∈ Set.Ici (0 : ℝ), y t = C.toEuclideanLin (x t))
    (hobs : IsProposedObserverTrajectory A G H C J L K f y z v xhat)
    (hP : P.PosDef)
    (hari : (-(genAriMatrix A G H C J L K P V W)).PosDef)
    (hlip : IsInnovationGeneralizedLipschitz H C K f X V W) :
    Tendsto (fun t ↦ x t - xhat t) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hα, hdec⟩ := ari2_exp_decay hP hari hlip
  exact tendsto_zero_of_exp_decay hα (hdec hx hy hobs)

end LyapunovConvergence

/-! ### 4. LMI Feasibility Equivalences (Corollaries 1.1 and 3.1) -/

section LmiEquivalences

variable {ιx ιf ιk ιy : Type*}

private lemma genAriMatrix_change_vars
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf] [Fintype ιk] [Fintype ιy]
    (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ)
    {P : Matrix ιx ιx ℝ} (hP : P.PosDef) (K : Matrix ιk ιy ℝ)
    (R S : Matrix ιx ιy ℝ) (V : Matrix ιf ιf ℝ) (W : Matrix ιk ιk ℝ) :
    genAriMatrix A G H C (P⁻¹ * S) (P⁻¹ * R) K P V W =
      (P * A - R * C * A - S * C) + (P * A - R * C * A - S * C)ᵀ +
        ((P - R * C) * G) * V⁻¹ * ((P - R * C) * G)ᵀ + (H - K * C)ᵀ * W * (H - K * C) := by
  let _ : Invertible P := hP.isUnit.invertible
  have hPT : Pᵀ = P := (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian).eq
  have hPM : P * proposedM A (P⁻¹ * S) (P⁻¹ * R) C = P * A - R * C * A - S * C := by
    rw [proposedM_def, Matrix.mul_sub, Matrix.mul_sub]
    simp only [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have hMP : (proposedM A (P⁻¹ * S) (P⁻¹ * R) C)ᵀ * P = (P * A - R * C * A - S * C)ᵀ := by
    calc (proposedM A (P⁻¹ * S) (P⁻¹ * R) C)ᵀ * P
        = (proposedM A (P⁻¹ * S) (P⁻¹ * R) C)ᵀ * Pᵀ := by rw [hPT]
      _ = (P * proposedM A (P⁻¹ * S) (P⁻¹ * R) C)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (P * A - R * C * A - S * C)ᵀ := by rw [hPM]
  have hPN : P * proposedN (P⁻¹ * R) C = P - R * C := by
    rw [proposedN_def, Matrix.mul_sub, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have hNP : (proposedN (P⁻¹ * R) C)ᵀ * P = (P - R * C)ᵀ := by
    calc (proposedN (P⁻¹ * R) C)ᵀ * P = (proposedN (P⁻¹ * R) C)ᵀ * Pᵀ := by rw [hPT]
      _ = (P * proposedN (P⁻¹ * R) C)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (P - R * C)ᵀ := by rw [hPN]
  rw [genAriMatrix_def, hPM, hMP, add_comm ((P * A - R * C * A - S * C)ᵀ)]
  have hG : P * proposedN (P⁻¹ * R) C * G * V⁻¹ * Gᵀ * (proposedN (P⁻¹ * R) C)ᵀ * P =
      ((P - R * C) * G) * V⁻¹ * ((P - R * C) * G)ᵀ := by
    calc P * proposedN (P⁻¹ * R) C * G * V⁻¹ * Gᵀ * (proposedN (P⁻¹ * R) C)ᵀ * P
        = ((P * proposedN (P⁻¹ * R) C) * G) * V⁻¹ *
            (Gᵀ * ((proposedN (P⁻¹ * R) C)ᵀ * P)) := by simp only [Matrix.mul_assoc]
      _ = ((P - R * C) * G) * V⁻¹ * (Gᵀ * (P - R * C)ᵀ) := by rw [hPN, hNP]
      _ = ((P - R * C) * G) * V⁻¹ * ((P - R * C) * G)ᵀ := by rw [Matrix.transpose_mul]
  rw [hG]

/-- Recovery of a feasible generalized ARI solution `(P, P⁻¹ * S, P⁻¹ * R, K)` from feasible
generalized LMIs. -/
theorem genAri_of_genLmi
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [DecidableEq ιk] [Fintype ιy]
    {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ}
    {K : Matrix ιk ιy ℝ} {P Q : Matrix ιx ιx ℝ} {R S : Matrix ιx ιy ℝ}
    {V : Matrix ιf ιf ℝ} {W : Matrix ιk ιk ℝ}
    (hP : P.PosDef) (hV : V.PosDef) (hW : W.PosDef)
    (hlmi₁ : (-(genLmiBlock₁ A G C P Q R S V)).PosDef)
    (hlmi₂ : genLmiBlock₂ H C K Q W ≤ 0) :
    (-(genAriMatrix A G H C (P⁻¹ * S) (P⁻¹ * R) K P V W)).PosDef := by
  let _ : Invertible W := hW.isUnit.invertible
  rw [genLmiBlock₁_def, Matrix.posDef_neg_fromBlocks_transpose_iff_of_posDef₂₂ _ _ hV] at hlmi₁
  have hblock₂ : genLmiBlock₂ H C K Q W =
      Matrix.fromBlocks (-Q) (H - K * C)ᵀ ((H - K * C)ᵀ)ᴴ (-W⁻¹) := by
    rw [genLmiBlock₂_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [hblock₂, Matrix.fromBlocks_conjTranspose_le_zero_iff_of_posDef₂₂ _ _ hW.inv,
    Matrix.inv_inv_of_invertible, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] at hlmi₂
  have hQsub : (Q - (H - K * C)ᵀ * W * (H - K * C)).PosSemidef := by
    rw [Matrix.le_iff] at hlmi₂
    convert hlmi₂ using 1
    abel
  have hsum :
      -(genAriMatrix A G H C (P⁻¹ * S) (P⁻¹ * R) K P V W) =
        -(((P * A - R * C * A - S * C) + (P * A - R * C * A - S * C)ᵀ + Q) +
          ((P - R * C) * G) * V⁻¹ * ((P - R * C) * G)ᵀ) +
        (Q - (H - K * C)ᵀ * W * (H - K * C)) := by
    rw [genAriMatrix_change_vars A G H C hP K R S V W]
    abel
  rw [hsum]
  exact hlmi₁.add_posSemidef hQsub

/-- Equivalence between generalized ARI feasibility and generalized LMI feasibility. -/
theorem genAri_iff_genLmi
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [DecidableEq ιk] [Fintype ιy]
    (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ)
    (V : Matrix ιf ιf ℝ) (W : Matrix ιk ιk ℝ) (hV : V.PosDef) (hW : W.PosDef) :
    (∃ (P : Matrix ιx ιx ℝ) (J L : Matrix ιx ιy ℝ) (K : Matrix ιk ιy ℝ),
      P.PosDef ∧ (-(genAriMatrix A G H C J L K P V W)).PosDef) ↔
    (∃ (P Q : Matrix ιx ιx ℝ) (K : Matrix ιk ιy ℝ) (R S : Matrix ιx ιy ℝ),
      P.PosDef ∧ Q.PosDef ∧ (-(genLmiBlock₁ A G C P Q R S V)).PosDef ∧
        genLmiBlock₂ H C K Q W ≤ 0) := by
  constructor
  · rintro ⟨P, J, L, K, hP, hari⟩
    let _ : Invertible P := hP.isUnit.invertible
    let _ : Invertible W := hW.isUnit.invertible
    obtain ⟨ε, hε, hslack⟩ := Matrix.exists_pos_posDef_neg_add_smul_one hari
    let Q : Matrix ιx ιx ℝ := (H - K * C)ᵀ * W * (H - K * C) + ε • 1
    let R : Matrix ιx ιy ℝ := P * L
    let S : Matrix ιx ιy ℝ := P * J
    have hW_psd : ((H - K * C)ᵀ * W * (H - K * C)).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hW.posSemidef.conjTranspose_mul_mul_same (H - K * C)
    have hQ : Q.PosDef := Matrix.PosDef.posSemidef_add hW_psd (Matrix.PosDef.one.smul hε)
    have hJ : P⁻¹ * S = J := by
      simp only [S, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have hL : P⁻¹ * R = L := by
      simp only [R, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have hlmi₁ : (-(genLmiBlock₁ A G C P Q R S V)).PosDef := by
      rw [genLmiBlock₁_def, Matrix.posDef_neg_fromBlocks_transpose_iff_of_posDef₂₂ _ _ hV]
      have heq : ((P * A - R * C * A - S * C) + (P * A - R * C * A - S * C)ᵀ + Q) +
          ((P - R * C) * G) * V⁻¹ * ((P - R * C) * G)ᵀ =
          genAriMatrix A G H C J L K P V W + ε • 1 := by
        have hcv := genAriMatrix_change_vars A G H C hP K R S V W
        rw [hJ, hL] at hcv
        rw [hcv]
        dsimp only [Q]
        abel
      rwa [heq]
    have hlmi₂ : genLmiBlock₂ H C K Q W ≤ 0 := by
      have hblock₂ : genLmiBlock₂ H C K Q W =
          Matrix.fromBlocks (-Q) (H - K * C)ᵀ ((H - K * C)ᵀ)ᴴ (-W⁻¹) := by
        rw [genLmiBlock₂_def, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_transpose]
      rw [hblock₂, Matrix.fromBlocks_conjTranspose_le_zero_iff_of_posDef₂₂ _ _ hW.inv,
        Matrix.inv_inv_of_invertible, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose, Matrix.le_iff]
      have hdiff : 0 - (-Q + (H - K * C)ᵀ * W * (H - K * C)) = ε • (1 : Matrix ιx ιx ℝ) := by
        dsimp only [Q]
        abel
      rw [hdiff]
      exact (Matrix.PosDef.one.smul hε).posSemidef
    exact ⟨P, Q, K, R, S, hP, hQ, hlmi₁, hlmi₂⟩
  · rintro ⟨P, Q, K, R, S, hP, _, hlmi₁, hlmi₂⟩
    exact ⟨P, P⁻¹ * S, P⁻¹ * R, K, hP, genAri_of_genLmi hP hV hW hlmi₁ hlmi₂⟩

private lemma genLmiBlock₂_sq_eq_standardLmiBlock₂
    [Fintype ιy] [Fintype ιk] [DecidableEq ιk]
    (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ) (K : Matrix ιk ιy ℝ)
    (Q : Matrix ιx ιx ℝ) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    genLmiBlock₂ H C K Q ((ℓ ^ 2) • 1) = standardLmiBlock₂ H C K Q ℓ := by
  let _ : Invertible (ℓ ^ 2) := invertibleOfNonzero (pow_ne_zero 2 hℓ)
  have hinv : ((ℓ ^ 2) • (1 : Matrix ιk ιk ℝ))⁻¹ = (ℓ⁻¹ ^ 2) • 1 := by
    have h1 : IsUnit (1 : Matrix ιk ιk ℝ).det := by rw [Matrix.det_one]; exact isUnit_one
    rw [Matrix.inv_smul 1 (ℓ ^ 2) h1, invOf_eq_inv, inv_one, inv_pow]
  rw [genLmiBlock₂_def, standardLmiBlock₂_def, hinv]

/-- Recovery of a feasible standard ARI solution `(P, P⁻¹ * S, P⁻¹ * R, K)` from feasible
standard LMIs when `0 < ℓ`. -/
theorem standardAri_of_standardLmi
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [DecidableEq ιk] [Fintype ιy]
    {A : Matrix ιx ιx ℝ} {G : Matrix ιx ιf ℝ} {H : Matrix ιk ιx ℝ} {C : Matrix ιy ιx ℝ}
    {K : Matrix ιk ιy ℝ} {P Q : Matrix ιx ιx ℝ} {R S : Matrix ιx ιy ℝ} {ℓ : ℝ}
    (hP : P.PosDef) (hℓ : 0 < ℓ)
    (hlmi₁ : (-(standardLmiBlock₁ A G C P Q R S)).PosDef)
    (hlmi₂ : standardLmiBlock₂ H C K Q ℓ ≤ 0) :
    (-(standardAriMatrix A G H C (P⁻¹ * S) (P⁻¹ * R) K P ℓ)).PosDef := by
  have h1 : (-(genLmiBlock₁ A G C P Q R S 1)).PosDef := by
    simpa only [genLmiBlock₁_def, standardLmiBlock₁_def] using hlmi₁
  have h2 : genLmiBlock₂ H C K Q ((ℓ ^ 2) • 1) ≤ 0 := by
    rwa [genLmiBlock₂_sq_eq_standardLmiBlock₂ H C K Q hℓ.ne']
  have hgen := genAri_of_genLmi hP Matrix.PosDef.one (Matrix.PosDef.one.smul (sq_pos_of_pos hℓ))
    h1 h2
  rwa [genAriMatrix_one_sq_eq_standardAriMatrix] at hgen

/-- Equivalence between standard ARI feasibility and standard LMI feasibility for `0 < ℓ`. -/
theorem standardAri_iff_standardLmi
    [Fintype ιx] [DecidableEq ιx] [Fintype ιf] [DecidableEq ιf]
    [Fintype ιk] [DecidableEq ιk] [Fintype ιy]
    (A : Matrix ιx ιx ℝ) (G : Matrix ιx ιf ℝ) (H : Matrix ιk ιx ℝ) (C : Matrix ιy ιx ℝ)
    (ℓ : ℝ) (hℓ : 0 < ℓ) :
    (∃ (P : Matrix ιx ιx ℝ) (J L : Matrix ιx ιy ℝ) (K : Matrix ιk ιy ℝ),
      P.PosDef ∧ (-(standardAriMatrix A G H C J L K P ℓ)).PosDef) ↔
    (∃ (P Q : Matrix ιx ιx ℝ) (K : Matrix ιk ιy ℝ) (R S : Matrix ιx ιy ℝ),
      P.PosDef ∧ Q.PosDef ∧ (-(standardLmiBlock₁ A G C P Q R S)).PosDef ∧
        standardLmiBlock₂ H C K Q ℓ ≤ 0) := by
  have heq := genAri_iff_genLmi A G H C (1 : Matrix ιf ιf ℝ) ((ℓ ^ 2) • 1) Matrix.PosDef.one
    (Matrix.PosDef.one.smul (sq_pos_of_pos hℓ))
  simpa only [genAriMatrix_one_sq_eq_standardAriMatrix, genLmiBlock₁_def, standardLmiBlock₁_def,
    genLmiBlock₂_sq_eq_standardLmiBlock₂ H C _ _ hℓ.ne'] using heq

end LmiEquivalences

/-! ### 5. Counterexample to Theorem 3 Under Non-Innovation Generalized Lipschitz -/

section Counterexample

private lemma counterexample_hurwitzStable :
    Matrix.IsHurwitzStable (Matrix.of ![![(-1 : ℝ), 1], ![0, -10]]) := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro lam w hw hAw
  have h0 : -w 0 + w 1 = lam * w 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAw 0
  have h1 : (-10 : ℂ) * w 1 = lam * w 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAw 1
  by_cases hw1 : w 1 = 0
  · have h0' : (lam + 1) * w 0 = 0 := by linear_combination -h0 + hw1
    have hw0 : w 0 ≠ 0 := fun h00 ↦ hw (by ext i; fin_cases i <;> assumption)
    have hlam : lam = -1 := by
      have := (mul_eq_zero.mp h0').resolve_right hw0
      linear_combination this
    simp [hlam]
  · have hlam : lam = -10 := by
      have hfac : (lam + 10) * w 1 = 0 := by linear_combination -h1
      have := (mul_eq_zero.mp hfac).resolve_right hw1
      linear_combination this
    simp [hlam]

private lemma counterexample_ari_posDef :
    (-(genAriMatrix
      (Matrix.of ![![(-1 : ℝ), 1], ![0, -10]])
      (Matrix.of ![![0], ![1]])
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of ![![1, 0]])
      (0 : Matrix (Fin 2) (Fin 1) ℝ)
      (0 : Matrix (Fin 2) (Fin 1) ℝ)
      (Matrix.of ![![0], ![-9]])
      (Matrix.diagonal ![10, 1])
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((1 / 100 : ℝ) • 1))).PosDef := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    -(genAriMatrix
      (Matrix.of ![![(-1 : ℝ), 1], ![0, -10]])
      (Matrix.of ![![0], ![1]])
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of ![![1, 0]])
      (0 : Matrix (Fin 2) (Fin 1) ℝ)
      (0 : Matrix (Fin 2) (Fin 1) ℝ)
      (Matrix.of ![![0], ![-9]])
      (Matrix.diagonal ![10, 1])
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((1 / 100 : ℝ) • 1))
  have hQ_eq : Q = Matrix.of ![![1918 / 100, -1009 / 100], ![-1009 / 100, 1899 / 100]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [Q, genAriMatrix_def, proposedM_def, proposedN_def, Matrix.mul_apply,
          Fin.sum_univ_two]
        norm_num
  change Q.PosDef
  rw [hQ_eq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u hu ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hquad : star u ⬝ᵥ
        (Matrix.of ![![(1918 / 100 : ℝ), -1009 / 100], ![-1009 / 100, 1899 / 100]] *ᵥ u) =
        (1918 / 100 : ℝ) * u 0 ^ 2 - 2 * (1009 / 100) * (u 0 * u 1) +
          (1899 / 100) * u 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial]
      ring
    have huv : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    rw [hquad]
    have hsq : 2 * (u 0 * u 1) ≤ u 0 ^ 2 + u 1 ^ 2 := by
      nlinarith [sq_nonneg (u 0 - u 1)]
    have hlow : (909 / 100 : ℝ) * u 0 ^ 2 + (890 / 100) * u 1 ^ 2 ≤
        (1918 / 100 : ℝ) * u 0 ^ 2 - 2 * (1009 / 100) * (u 0 * u 1) +
          (1899 / 100) * u 1 ^ 2 := by
      linarith
    rcases huv with h0 | h1
    · have h0pos : 0 < u 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (u 1)]
    · have h1pos : 0 < u 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (u 0)]

/-- Concrete counterexample showing that the non-innovation generalized Lipschitz hypothesis
`IsGeneralizedLipschitzOn` (on `X = [-1, 1]^2`) together with the generalized ARI does not
imply convergence of the proposed observer, even when `(A, C)` is observable and `A` is Hurwitz
stable and both trajectories remain in `X`. -/
theorem erratum_thm3_local_genLipschitz_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := ODE.boxCube (Fin 2) (-1) 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, -10]]
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ !₂[(1 / 100 : ℝ) * (z 1) ^ 3]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
    let J : Matrix (Fin 2) (Fin 1) ℝ := 0
    let L : Matrix (Fin 2) (Fin 1) ℝ := 0
    let K : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![-9]]
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let xhat : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
    let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 10]
    Matrix.IsObservable A C ∧ IsHurwitzDetectable A C ∧ Matrix.IsHurwitzStable A ∧
      P.PosDef ∧ V.PosDef ∧ W.PosDef ∧ IsGeneralizedLipschitzOn H f X V W ∧
      (-(genAriMatrix A G H C J L K P V W)).PosDef ∧
      IsPlantTrajectory A G H f X x ∧ (∀ t ∈ Set.Ici (0 : ℝ), xhat t ∈ X) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), y t = C.toEuclideanLin (x t)) ∧
      IsProposedObserverTrajectory A G H C J L K f y z v xhat ∧
      ¬ Tendsto (fun t ↦ x t - xhat t) atTop (𝓝 0) := by
  dsimp only
  let X : Set (EuclideanSpace ℝ (Fin 2)) := ODE.boxCube (Fin 2) (-1) 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, -10]]
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ !₂[(1 / 100 : ℝ) * (z 1) ^ 3]
  let V : Matrix (Fin 1) (Fin 1) ℝ := 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
  let J : Matrix (Fin 2) (Fin 1) ℝ := 0
  let L : Matrix (Fin 2) (Fin 1) ℝ := 0
  let K : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![-9]]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let xhat : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 10]
  have hobs : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_fin]
    intro u hu
    have h0 := congrFun (hu ⟨0, by decide⟩) 0
    have h1 := congrFun (hu ⟨1, by decide⟩) 0
    simp only [pow_zero, Matrix.mul_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
      Pi.zero_apply, A, C] at h0
    simp only [pow_one, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
      Pi.zero_apply, A, C] at h1
    ext i
    fin_cases i
    · exact h0
    · have hu1 : u 1 = 0 := by linarith
      exact hu1
  have hdet : IsHurwitzDetectable A C := isHurwitzDetectable_of_isObservable hobs
  have hhur : Matrix.IsHurwitzStable A := counterexample_hurwitzStable
  have hP : P.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [P]
  have hV : V.PosDef := Matrix.PosDef.one
  have hW : W.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hgen : IsGeneralizedLipschitzOn H f X V W := by
    refine ⟨hV, hW, fun u hu uhat huhat ↦ ?_⟩
    rw [ODE.mem_boxCube_iff] at hu huhat
    have hu1 := hu 1
    have huhat1 := huhat 1
    have hcub : (u 1 ^ 3 - uhat 1 ^ 3) =
        (u 1 - uhat 1) * (u 1 ^ 2 + u 1 * uhat 1 + uhat 1 ^ 2) := by ring
    have hmid_le : |u 1 ^ 2 + u 1 * uhat 1 + uhat 1 ^ 2| ≤ 3 := by
      have h1 : u 1 ^ 2 ≤ 1 := by nlinarith [hu1.1, hu1.2]
      have h2 : uhat 1 ^ 2 ≤ 1 := by nlinarith [huhat1.1, huhat1.2]
      have h12 : |u 1 * uhat 1| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_le.mpr hu1, abs_le.mpr huhat1, abs_nonneg (u 1), abs_nonneg (uhat 1)]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp h12).1, sq_nonneg (u 1), sq_nonneg (uhat 1)],
        by linarith [(abs_le.mp h12).2]⟩
    have hmid_sq : (u 1 ^ 2 + u 1 * uhat 1 + uhat 1 ^ 2) ^ 2 ≤ 9 := by
      have h := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3) |>.mpr hmid_le
      rw [sq_abs] at h
      linarith
    have hL : (f (H.toEuclideanLin u) - f (H.toEuclideanLin uhat)).ofLp ⬝ᵥ
        (V *ᵥ (f (H.toEuclideanLin u) - f (H.toEuclideanLin uhat)).ofLp) =
        (1 / 10000 : ℝ) * (u 1 ^ 3 - uhat 1 ^ 3) ^ 2 := by
      simp only [f, H, V, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, PiLp.sub_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.cons_val_zero]
      ring
    have hR : (H.toEuclideanLin (u - uhat)).ofLp ⬝ᵥ
        (W *ᵥ (H.toEuclideanLin (u - uhat)).ofLp) =
        (1 / 100 : ℝ) * ((u 0 - uhat 0) ^ 2 + (u 1 - uhat 1) ^ 2) := by
      simp only [H, W, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, PiLp.sub_apply]
      ring
    rw [hL, hR, hcub, mul_pow]
    nlinarith [sq_nonneg (u 0 - uhat 0), sq_nonneg (u 1 - uhat 1)]
  have hari : (-(genAriMatrix A G H C J L K P V W)).PosDef := counterexample_ari_posDef
  have hx_traj : IsPlantTrajectory A G H f X x := by
    rw [isPlantTrajectory_iff]
    refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [ODE.mem_boxCube_iff]
      intro i
      simp [x]
    · have hrhs : plantRhs A G H f (x t) = 0 := by
        ext i
        rw [ofLp_plantRhs]
        fin_cases i <;> simp [x, H, f, A, G]
      rw [hrhs]
      exact hasDerivWithinAt_const t (Set.Ici 0) (0 : EuclideanSpace ℝ (Fin 2))
  have hxhat_X : ∀ t ∈ Set.Ici (0 : ℝ), xhat t ∈ X := fun t _ ↦ by
    rw [ODE.mem_boxCube_iff]
    intro i
    fin_cases i <;> simp [xhat]
  have hy_eq : ∀ t ∈ Set.Ici (0 : ℝ), y t = C.toEuclideanLin (x t) := fun t _ ↦ by
    simp [x, y]
  have hobs_traj : IsProposedObserverTrajectory A G H C J L K f y z v xhat := by
    rw [isProposedObserverTrajectory_iff]
    refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hrhs : (proposedM A J L C).toEuclideanLin (z t) +
          (proposedM A J L C * L + J).toEuclideanLin (y t) +
          (proposedN L C * G).toEuclideanLin (f (v t)) = 0 := by
        ext i
        fin_cases i
        · simp [proposedM_def, proposedN_def, A, G, C, J, L, f, y, z, v,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        · simp [proposedM_def, proposedN_def, A, G, C, J, L, f, y, z, v,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          norm_num
      rw [hrhs]
      exact hasDerivWithinAt_const t (Set.Ici 0) (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))
    · ext i
      fin_cases i
      · simp [H, K, C, y, xhat, v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
      · simp [H, K, C, y, xhat, v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
        norm_num
    · ext i
      fin_cases i <;> simp [xhat, z, L, y]
  have hnot : ¬ Tendsto (fun t ↦ x t - xhat t) atTop (𝓝 0) := by
    intro htend
    have hconst : (fun t : ℝ ↦ x t - xhat t) = fun _ ↦ -(!₂[(1 : ℝ), 1]) := by
      ext t i; simp [x, xhat]
    rw [hconst] at htend
    have heq : -(!₂[(1 : ℝ), 1]) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) heq
    norm_num at h0
  exact ⟨hobs, hdet, hhur, hP, hV, hW, hgen, hari, hx_traj, hxhat_X, hy_eq, hobs_traj, hnot⟩

end Counterexample

end Papers.arxiv_2207_11977
