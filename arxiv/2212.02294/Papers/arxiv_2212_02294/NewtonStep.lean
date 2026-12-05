module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Permenter, "Log-domain interior-point
   methods for convex quadratic programming", arXiv:2212.02294,
   https://arxiv.org/abs/2212.02294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Log-Domain Central Path and Newton Direction Characterization

Formulation of convex quadratic programs in inequality form
$$\min_{x \in \mathbb{R}^\iota} \; \frac{1}{2} x^\top W x + c^\top x
\qquad \text{subject to} \qquad A x + b \ge 0,$$
standing regularity assumptions, primal–dual and log-domain central-path equations, and the
linear-system characterization and uniqueness of the log-domain Newton direction.

## Main declarations

- `Papers.arxiv_2212_02294.IsRegularQP`: standing regularity conditions.
- `Papers.arxiv_2212_02294.IsCentralPathPoint`: primal–dual central-path equations.
- `IsLogCentralPathPoint`: log-domain central-path equations and equivalence
  `isCentralPathPoint_iff_exists_logCentralPathPoint`.
- `Papers.arxiv_2212_02294.IsNewtonDirection`: defining linear system for the log-domain Newton
  direction and primal step.
- `Papers.arxiv_2212_02294.scalingDiag`, `Papers.arxiv_2212_02294.posDef_normalSystem`,
  `Papers.arxiv_2212_02294.newtonPoint`, `Papers.arxiv_2212_02294.newtonDir`,
  `Papers.arxiv_2212_02294.isNewtonDirection_iff_eq`,
  `Papers.arxiv_2212_02294.newtonDir_eq_zero_iff`,
  `Papers.arxiv_2212_02294.continuous_newtonPoint`,
  `Papers.arxiv_2212_02294.continuous_newtonDir`: normal-equation characterization, uniqueness,
  and continuity of `(x(v, μ), d(v, μ))`.

## Source correspondence

Corresponds to Sections 1 and 2 of
Frank Permenter, *Log-domain interior-point methods for convex quadratic programming*,
`arXiv:2212.02294` (submitted 2022-12-05):
- : bridged to `Optimization.qpObj` and `Optimization.IsQPFeasible (-A) b`.
- : `IsCentralPathPoint` (and `isCentralPathPoint_zero_iff_isQPKKT` at `\mu = 0`).
- : `IsRegularQP`.
- : `IsLogCentralPathPoint`,
  `isCentralPathPoint_iff_exists_logCentralPathPoint`.
- : `IsNewtonDirection`.
- : `scalingDiag`, `posDef_normalSystem`, `newtonPoint`, `newtonDir`,
  `isNewtonDirection_iff_eq`.

## Formalization Notes

None in these sections.
-/

@[expose] public section

namespace Papers.arxiv_2212_02294

open Matrix Set Filter
open scoped BigOperators Topology ComplexOrder

section VecExp

variable {κ : Type*}

/-- Componentwise exponential `fun i ↦ Real.exp (v i)` of a vector `v : κ → ℝ`. -/
noncomputable def vecExp (v : κ → ℝ) : κ → ℝ := fun i ↦ Real.exp (v i)

/-- Definitional unfolding of `vecExp`. -/
theorem vecExp_def (v : κ → ℝ) : vecExp v = fun i ↦ Real.exp (v i) := rfl

@[simp, grind =] theorem vecExp_apply (v : κ → ℝ) (i : κ) : vecExp v i = Real.exp (v i) := rfl

/-- Every coordinate of `vecExp v` is strictly positive. -/
theorem vecExp_pos (v : κ → ℝ) (i : κ) : 0 < vecExp v i := Real.exp_pos (v i)

/-- `vecExp (-v) * vecExp v = 1`. -/
@[simp, grind =] theorem vecExp_neg_mul_vecExp (v : κ → ℝ) : vecExp (-v) * vecExp v = 1 := by
  ext i
  simp [vecExp_def, ← Real.exp_add]

/-- `vecExp v * vecExp (-v) = 1`. -/
@[simp, grind =] theorem vecExp_mul_vecExp_neg (v : κ → ℝ) : vecExp v * vecExp (-v) = 1 := by
  rw [mul_comm, vecExp_neg_mul_vecExp]

/-- Diagonal scaling matrix `Q(v) = diag(exp(2 v_i))`. -/
noncomputable def scalingDiag [DecidableEq κ] (v : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal (fun i ↦ Real.exp (2 * v i))

/-- Definitional unfolding of `scalingDiag`. -/
theorem scalingDiag_def [DecidableEq κ] (v : κ → ℝ) :
    scalingDiag v = Matrix.diagonal (fun i ↦ Real.exp (2 * v i)) := rfl

@[simp, grind =] theorem scalingDiag_apply [DecidableEq κ] (v : κ → ℝ) (i j : κ) :
    scalingDiag v i j = if i = j then Real.exp (2 * v i) else 0 :=
  Matrix.diagonal_apply _ i j

end VecExp

section RegularityAndCentralPath

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Standing regularity assumptions for the convex quadratic program
`min { (1/2) xᵀ W x + cᵀ x : A x + b ≥ 0 }`:
1. `W` is symmetric positive semidefinite;
2. Slater strict feasibility: there exist `x` and `s > 0` with `A *ᵥ x + b = s`;
3. Bounded sublevel sets: `{x | qpObj W c x ≤ β ∧ IsQPFeasible (-A) b x}` is bounded for all `β`;
4. `Aᵀ * A + W` is positive definite. -/
structure IsRegularQP (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) : Prop where
  /-- Quadratic objective matrix `W` is symmetric positive semidefinite. -/
  posSemidef_W : W.PosSemidef
  /-- Strict primal feasibility (Slater condition). -/
  strict_feasible : ∃ (x : ι → ℝ) (s : κ → ℝ), (∀ i, 0 < s i) ∧ A *ᵥ x + b = s
  /-- All feasible sublevel sets are bounded. -/
  bounded_sublevel : ∀ β : ℝ,
    Bornology.IsBounded
      {x : ι → ℝ | Optimization.qpObj W c x ≤ β ∧ Optimization.IsQPFeasible (-A) b x}
  /-- Positive definiteness of `Aᵀ * A + W`. -/
  posDef_gram : (Aᵀ * A + W).PosDef

/-- Symmetry of `W` extracted from `IsRegularQP`. -/
theorem IsRegularQP.isSymm_W {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) : W.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hreg.posSemidef_W.isHermitian

/-- Primal–dual central-path conditions at centering parameter `μ`:
`Aᵀ *ᵥ lam = W *ᵥ x + c`, `s = A *ᵥ x + b`, `0 ≤ lam`, `0 ≤ s`, and `s i * lam i = μ`. -/
def IsCentralPathPoint (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (x : ι → ℝ) (s lam : κ → ℝ) : Prop :=
  Aᵀ *ᵥ lam = W *ᵥ x + c ∧
  s = A *ᵥ x + b ∧
  (∀ i, 0 ≤ lam i) ∧
  (∀ i, 0 ≤ s i) ∧
  (∀ i, s i * lam i = μ)

/-- Definitional unfolding of `IsCentralPathPoint`. -/
theorem isCentralPathPoint_def (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (x : ι → ℝ) (s lam : κ → ℝ) :
    IsCentralPathPoint W c A b μ x s lam =
      (Aᵀ *ᵥ lam = W *ᵥ x + c ∧ s = A *ᵥ x + b ∧
        (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, s i * lam i = μ)) := rfl

@[simp, grind =] theorem isCentralPathPoint_iff {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {μ : ℝ} {x : ι → ℝ} {s lam : κ → ℝ} :
    IsCentralPathPoint W c A b μ x s lam ↔
      Aᵀ *ᵥ lam = W *ᵥ x + c ∧ s = A *ᵥ x + b ∧
        (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, s i * lam i = μ) := Iff.rfl

/-- At `μ = 0`, `IsCentralPathPoint` is equivalent to the KKT conditions for
`min { (1/2) xᵀ W x + cᵀ x : A x + b ≥ 0 }` with slack `s = A x + b`. -/
theorem isCentralPathPoint_zero_iff_isQPKKT {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {x : ι → ℝ} {s lam : κ → ℝ} :
    IsCentralPathPoint W c A b 0 x s lam ↔
      s = A *ᵥ x + b ∧ Optimization.IsQPKKT W c (-A) b x lam := by
  rw [isCentralPathPoint_iff, Optimization.isQPKKT_neg_iff]
  constructor
  · rintro ⟨hdual, rfl, hlam, hs, hcomp⟩
    refine ⟨rfl, fun i ↦ ?_, hlam, fun i ↦ ?_, ?_⟩
    · simpa [add_comm] using hs i
    · have h := hcomp i
      rw [mul_comm, add_comm] at h
      exact h
    · rw [sub_eq_add_neg, add_comm c, ← hdual, add_neg_cancel]
  · rintro ⟨rfl, hfeas, hlam, hcomp, hstat⟩
    refine ⟨?_, rfl, hlam, fun i ↦ ?_, fun i ↦ ?_⟩
    · have h : c + W *ᵥ x = Aᵀ *ᵥ lam := sub_eq_zero.mp hstat
      rw [add_comm] at h
      exact h.symm
    · simpa [add_comm] using hfeas i
    · have h := hcomp i
      rw [mul_comm, add_comm] at h
      exact h

/-- Log-domain central-path equations at `μ > 0`:
`√μ • (Aᵀ *ᵥ exp(v)) = W *ᵥ x + c` and `√μ • exp(-v) = A *ᵥ x + b`. -/
def IsLogCentralPathPoint (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (v : κ → ℝ) (x : ι → ℝ) : Prop :=
  Real.sqrt μ • (Aᵀ *ᵥ vecExp v) = W *ᵥ x + c ∧
  Real.sqrt μ • vecExp (-v) = A *ᵥ x + b

/-- Definitional unfolding of `IsLogCentralPathPoint`. -/
theorem isLogCentralPathPoint_def (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (v : κ → ℝ) (x : ι → ℝ) :
    IsLogCentralPathPoint W c A b μ v x =
      (Real.sqrt μ • (Aᵀ *ᵥ vecExp v) = W *ᵥ x + c ∧
        Real.sqrt μ • vecExp (-v) = A *ᵥ x + b) := rfl

@[simp, grind =] theorem isLogCentralPathPoint_iff {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {μ : ℝ} {v : κ → ℝ} {x : ι → ℝ} :
    IsLogCentralPathPoint W c A b μ v x ↔
      Real.sqrt μ • (Aᵀ *ᵥ vecExp v) = W *ᵥ x + c ∧
        Real.sqrt μ • vecExp (-v) = A *ᵥ x + b := Iff.rfl

/-- For `μ > 0`, a primal–dual triple `(x, s, lam)` solves the central-path equations iff there
exists `v : κ → ℝ` solving the log-domain central-path equations with `s = √μ • exp(-v)` and
`lam = √μ • exp(v)`. -/
theorem isCentralPathPoint_iff_exists_logCentralPathPoint {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {μ : ℝ} (hμ : 0 < μ) {x : ι → ℝ} {s lam : κ → ℝ} :
    IsCentralPathPoint W c A b μ x s lam ↔
      ∃ v : κ → ℝ, IsLogCentralPathPoint W c A b μ v x ∧
        s = Real.sqrt μ • vecExp (-v) ∧ lam = Real.sqrt μ • vecExp v := by
  have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  constructor
  · rintro ⟨hdual, hs_eq, hlam_nn, hs_nn, hcomp⟩
    have hs_pos : ∀ i, 0 < s i := fun i ↦ by
      by_contra hle
      have h0 : s i = 0 := le_antisymm (not_lt.mp hle) (hs_nn i)
      have hmu := hcomp i
      rw [h0, zero_mul] at hmu
      linarith
    let v : κ → ℝ := fun i ↦ Real.log (lam i / Real.sqrt μ)
    have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by
      have hmu := hcomp i
      exact pos_of_mul_pos_right (hmu ▸ hμ) (hs_pos i).le
    have hlam_v : lam = Real.sqrt μ • vecExp v := by
      ext i
      simp only [Pi.smul_apply, vecExp_apply, smul_eq_mul, v]
      rw [Real.exp_log (div_pos (hlam_pos i) hsq), mul_div_cancel₀ _ hsq.ne']
    have hs_v : s = Real.sqrt μ • vecExp (-v) := by
      ext i
      have hmu := hcomp i
      have hli : lam i = Real.sqrt μ * Real.exp (v i) := by
        simpa [Pi.smul_apply, vecExp_apply, smul_eq_mul] using congr_fun hlam_v i
      simp only [Pi.smul_apply, Pi.neg_apply, vecExp_apply, smul_eq_mul, Real.exp_neg]
      apply mul_right_cancel₀ (hlam_pos i).ne'
      calc
        s i * lam i = μ := hmu
        _ = Real.sqrt μ * Real.sqrt μ := (Real.mul_self_sqrt hμ.le).symm
        _ = Real.sqrt μ * (Real.exp (v i))⁻¹ * (Real.sqrt μ * Real.exp (v i)) := by
          field_simp [hsq.ne', (Real.exp_pos (v i)).ne']
        _ = Real.sqrt μ * (Real.exp (v i))⁻¹ * lam i := by rw [← hli]
    refine ⟨v, ⟨?_, ?_⟩, hs_v, hlam_v⟩
    · rw [← Matrix.mulVec_smul, ← hlam_v, hdual]
    · rw [← hs_v, hs_eq]
  · rintro ⟨v, ⟨hdual, hs_eq⟩, rfl, rfl⟩
    refine ⟨?_, hs_eq, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Matrix.mulVec_smul, hdual]
    · exact mul_nonneg hsq.le (vecExp_pos v i).le
    · exact mul_nonneg hsq.le (vecExp_pos (-v) i).le
    · simp only [Pi.smul_apply, Pi.neg_apply, vecExp_apply, smul_eq_mul, Real.exp_neg]
      calc
        Real.sqrt μ * (Real.exp (v i))⁻¹ * (Real.sqrt μ * Real.exp (v i)) =
            (Real.sqrt μ * Real.sqrt μ) * ((Real.exp (v i))⁻¹ * Real.exp (v i)) := by ring
        _ = μ * 1 := by
          rw [Real.mul_self_sqrt hμ.le, inv_mul_cancel₀ (Real.exp_pos (v i)).ne']
        _ = μ := mul_one μ

end RegularityAndCentralPath

section NewtonCharacterization

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Defining linear system for the log-domain Newton direction
`d : κ → ℝ` and associated primal point `x : ι → ℝ` at `(v, μ)`:
`√μ • (Aᵀ *ᵥ (exp(v) + exp(v) * d)) = W *ᵥ x + c` and
`√μ • (exp(-v) - exp(-v) * d) = A *ᵥ x + b`. -/
def IsNewtonDirection (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (v : κ → ℝ) (μ : ℝ) (d : κ → ℝ) (x : ι → ℝ) : Prop :=
  Real.sqrt μ • (Aᵀ *ᵥ (vecExp v + vecExp v * d)) = W *ᵥ x + c ∧
  Real.sqrt μ • (vecExp (-v) - vecExp (-v) * d) = A *ᵥ x + b

/-- Definitional unfolding of `IsNewtonDirection`. -/
theorem isNewtonDirection_def (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (v : κ → ℝ) (μ : ℝ) (d : κ → ℝ) (x : ι → ℝ) :
    IsNewtonDirection W c A b v μ d x =
      (Real.sqrt μ • (Aᵀ *ᵥ (vecExp v + vecExp v * d)) = W *ᵥ x + c ∧
        Real.sqrt μ • (vecExp (-v) - vecExp (-v) * d) = A *ᵥ x + b) := rfl

@[simp, grind =] theorem isNewtonDirection_iff {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {v : κ → ℝ} {μ : ℝ} {d : κ → ℝ} {x : ι → ℝ} :
    IsNewtonDirection W c A b v μ d x ↔
      Real.sqrt μ • (Aᵀ *ᵥ (vecExp v + vecExp v * d)) = W *ᵥ x + c ∧
        Real.sqrt μ • (vecExp (-v) - vecExp (-v) * d) = A *ᵥ x + b := Iff.rfl

/-- Action of `scalingDiag v` on a vector `y : κ → ℝ` is `vecExp v * (vecExp v * y)`. -/
theorem scalingDiag_mulVec [DecidableEq κ] (v y : κ → ℝ) :
    scalingDiag v *ᵥ y = vecExp v * (vecExp v * y) := by
  ext i
  simp only [scalingDiag_def, Matrix.mulVec_diagonal, Pi.mul_apply, vecExp_apply]
  have hexp : Real.exp (2 * v i) = Real.exp (v i) * Real.exp (v i) := by
    rw [two_mul, Real.exp_add]
  rw [hexp, mul_assoc]

omit [Fintype ι] in
/-- Positive definiteness of the normal matrix `Aᵀ * Q(v) * A + W`
whenever `W` is symmetric positive semidefinite and `Aᵀ * A + W` is positive definite. -/
theorem posDef_normalSystem [Finite ι] [DecidableEq κ] {W : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    (hW : W.PosSemidef) (hGram : (Aᵀ * A + W).PosDef) (v : κ → ℝ) :
    (Aᵀ * scalingDiag v * A + W).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  have hQ_pos : (scalingDiag v).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ Real.exp_pos (2 * v i)
  have hAQA_psd : (Aᵀ * scalingDiag v * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ_pos.posSemidef.conjTranspose_mul_mul_same A
  have hsum_psd : (Aᵀ * scalingDiag v * A + W).PosSemidef := hAQA_psd.add hW
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hGram ⊢
  refine ⟨hsum_psd.isHermitian, fun z hz ↦ ?_⟩
  have hGram_pos : 0 < star z ⬝ᵥ ((Aᵀ * A + W) *ᵥ z) := hGram.2 hz
  have hW_nonneg : 0 ≤ star z ⬝ᵥ (W *ᵥ z) := hW.dotProduct_mulVec_nonneg z
  have h_eq_AA : star z ⬝ᵥ ((Aᵀ * A) *ᵥ z) = ∑ i : κ, (A *ᵥ z) i ^ 2 := by
    calc
      star z ⬝ᵥ ((Aᵀ * A) *ᵥ z) = z ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ z)) := by
        rw [star_trivial, ← Matrix.mulVec_mulVec]
      _ = (z ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ z) := by rw [Matrix.dotProduct_mulVec]
      _ = (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by rw [Matrix.vecMul_transpose]
      _ = ∑ i : κ, (A *ᵥ z) i ^ 2 := by simp [dotProduct, sq]
  have h_eq_AQA : star z ⬝ᵥ ((Aᵀ * scalingDiag v * A) *ᵥ z) =
      ∑ i : κ, Real.exp (2 * v i) * (A *ᵥ z) i ^ 2 := by
    calc
      star z ⬝ᵥ ((Aᵀ * scalingDiag v * A) *ᵥ z) =
          z ⬝ᵥ (Aᵀ *ᵥ (scalingDiag v *ᵥ (A *ᵥ z))) := by
        rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (z ᵥ* Aᵀ) ⬝ᵥ (scalingDiag v *ᵥ (A *ᵥ z)) := by rw [Matrix.dotProduct_mulVec]
      _ = (A *ᵥ z) ⬝ᵥ (scalingDiag v *ᵥ (A *ᵥ z)) := by rw [Matrix.vecMul_transpose]
      _ = ∑ i : κ, Real.exp (2 * v i) * (A *ᵥ z) i ^ 2 := by
        rw [scalingDiag_mulVec]
        simp only [dotProduct, Pi.mul_apply, vecExp_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [two_mul, Real.exp_add]
        ring
  rw [Matrix.add_mulVec, dotProduct_add] at hGram_pos ⊢
  rw [h_eq_AA] at hGram_pos
  rw [h_eq_AQA]
  by_cases hAz : ∀ i : κ, (A *ᵥ z) i = 0
  · have hsum0 : ∑ i : κ, (A *ᵥ z) i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hAz i]
    have hsum0' : ∑ i : κ, Real.exp (2 * v i) * (A *ᵥ z) i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hAz i]
    linarith
  · push Not at hAz
    obtain ⟨i₀, hi₀⟩ := hAz
    have hterm_pos : 0 < Real.exp (2 * v i₀) * (A *ᵥ z) i₀ ^ 2 :=
      mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hi₀)
    have hsum_pos : 0 < ∑ i : κ, Real.exp (2 * v i) * (A *ᵥ z) i ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
    linarith

/-- Associated Newton primal point `x(v, μ)`, defined as the unique
solution to `(Aᵀ * Q(v) * A + W) x = 2 √μ Aᵀ exp(v) - (c + Aᵀ Q(v) b)`. -/
noncomputable def newtonPoint [DecidableEq ι] [DecidableEq κ]
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (v : κ → ℝ) (μ : ℝ) : ι → ℝ :=
  (Aᵀ * scalingDiag v * A + W)⁻¹ *ᵥ
    ((2 * Real.sqrt μ) • (Aᵀ *ᵥ vecExp v) - (c + Aᵀ *ᵥ (scalingDiag v *ᵥ b)))

/-- Definitional unfolding of `newtonPoint`. -/
theorem newtonPoint_def [DecidableEq ι] [DecidableEq κ]
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (v : κ → ℝ) (μ : ℝ) :
    newtonPoint W c A b v μ =
      (Aᵀ * scalingDiag v * A + W)⁻¹ *ᵥ
        ((2 * Real.sqrt μ) • (Aᵀ *ᵥ vecExp v) - (c + Aᵀ *ᵥ (scalingDiag v *ᵥ b))) := rfl

/-- Log-domain Newton direction `d(v, μ) = 1 - (1 / √μ) • (exp(v) * (A *ᵥ x(v, μ) + b))`. -/
noncomputable def newtonDir [DecidableEq ι] [DecidableEq κ]
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (v : κ → ℝ) (μ : ℝ) : κ → ℝ :=
  1 - (1 / Real.sqrt μ) • (vecExp v * (A *ᵥ newtonPoint W c A b v μ + b))

/-- Definitional unfolding of `newtonDir`. -/
theorem newtonDir_def [DecidableEq ι] [DecidableEq κ]
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (v : κ → ℝ) (μ : ℝ) :
    newtonDir W c A b v μ =
      1 - (1 / Real.sqrt μ) • (vecExp v * (A *ᵥ newtonPoint W c A b v μ + b)) := rfl

/-- Normal-equation identity satisfied by `newtonPoint W c A b v μ` under `IsRegularQP`. -/
theorem normalSystem_mulVec_newtonPoint [DecidableEq ι] [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) (μ : ℝ) :
    (Aᵀ * scalingDiag v * A + W) *ᵥ newtonPoint W c A b v μ =
      (2 * Real.sqrt μ) • (Aᵀ *ᵥ vecExp v) - (c + Aᵀ *ᵥ (scalingDiag v *ᵥ b)) := by
  have hpd := posDef_normalSystem hreg.posSemidef_W hreg.posDef_gram v
  have hdet : IsUnit (Aᵀ * scalingDiag v * A + W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  rw [newtonPoint_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Theorem 2.1: for every `v : κ → ℝ` and `μ > 0`, `(d, x)` satisfies
`IsNewtonDirection W c A b v μ d x` iff `d = newtonDir W c A b v μ` and
`x = newtonPoint W c A b v μ`. -/
theorem isNewtonDirection_iff_eq [DecidableEq ι] [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (d : κ → ℝ) (x : ι → ℝ) :
    IsNewtonDirection W c A b v μ d x ↔
      d = newtonDir W c A b v μ ∧ x = newtonPoint W c A b v μ := by
  have hsq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hd_formula (x' : ι → ℝ) :
      Real.sqrt μ • (vecExp (-v) - vecExp (-v) * d) = A *ᵥ x' + b ↔
        d = 1 - (1 / Real.sqrt μ) • (vecExp v * (A *ᵥ x' + b)) := by
    constructor
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, vecExp_apply,
        smul_eq_mul, Pi.one_apply, one_div] at hi ⊢
      have hexp : Real.exp (-v i) * Real.exp (v i) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h1 : Real.exp (v i) * (A *ᵥ x' + b) i = Real.sqrt μ * (1 - d i) := by
        calc
          Real.exp (v i) * (A *ᵥ x' + b) i =
              Real.exp (v i) * (Real.sqrt μ * (Real.exp (-v i) - Real.exp (-v i) * d i)) := by
            rw [hi]
          _ = Real.sqrt μ * (Real.exp (-v i) * Real.exp (v i)) * (1 - d i) := by ring
          _ = Real.sqrt μ * (1 - d i) := by rw [hexp, mul_one]
      rw [h1]
      field_simp [hsq]
      ring
    · intro hd
      subst hd
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, vecExp_apply,
        smul_eq_mul, Pi.one_apply, one_div]
      have hexp : Real.exp (-v i) * Real.exp (v i) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        Real.sqrt μ * (Real.exp (-v i) -
            Real.exp (-v i) * (1 - (Real.sqrt μ)⁻¹ * (Real.exp (v i) * (A *ᵥ x' + b) i))) =
            (Real.sqrt μ * (Real.sqrt μ)⁻¹) * (Real.exp (-v i) * Real.exp (v i)) *
              (A *ᵥ x' + b) i := by ring
        _ = (A *ᵥ x' + b) i := by rw [mul_inv_cancel₀ hsq, hexp, one_mul, one_mul]
  have hnorm_formula (x' : ι → ℝ) :
      Real.sqrt μ • (Aᵀ *ᵥ (vecExp v + vecExp v *
          (1 - (1 / Real.sqrt μ) • (vecExp v * (A *ᵥ x' + b))))) = W *ᵥ x' + c ↔
        (Aᵀ * scalingDiag v * A + W) *ᵥ x' =
          (2 * Real.sqrt μ) • (Aᵀ *ᵥ vecExp v) - (c + Aᵀ *ᵥ (scalingDiag v *ᵥ b)) := by
    have hvec : Real.sqrt μ • (vecExp v + vecExp v *
        (1 - (1 / Real.sqrt μ) • (vecExp v * (A *ᵥ x' + b)))) =
        (2 * Real.sqrt μ) • vecExp v - scalingDiag v *ᵥ (A *ᵥ x' + b) := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply,
        vecExp_apply, smul_eq_mul, one_div]
      have hsc : (scalingDiag v *ᵥ (A *ᵥ x' + b)) i =
          Real.exp (v i) * (Real.exp (v i) * (A *ᵥ x' + b) i) := by
        simpa [Pi.mul_apply, vecExp_apply] using congr_fun (scalingDiag_mulVec v (A *ᵥ x' + b)) i
      rw [hsc]
      have h1 : Real.sqrt μ * (Real.exp (v i) * ((Real.sqrt μ)⁻¹ *
          (Real.exp (v i) * (A *ᵥ x' + b) i))) =
          (Real.sqrt μ * (Real.sqrt μ)⁻¹) *
            (Real.exp (v i) * (Real.exp (v i) * (A *ᵥ x' + b) i)) := by ring
      calc
        Real.sqrt μ * (Real.exp (v i) + Real.exp (v i) *
            (1 - (Real.sqrt μ)⁻¹ * (Real.exp (v i) * (A *ᵥ x' + b) i))) =
            2 * Real.sqrt μ * Real.exp (v i) -
              Real.sqrt μ * (Real.exp (v i) * ((Real.sqrt μ)⁻¹ *
                (Real.exp (v i) * (A *ᵥ x' + b) i))) := by ring
        _ = 2 * Real.sqrt μ * Real.exp (v i) -
              Real.exp (v i) * (Real.exp (v i) * (A *ᵥ x' + b) i) := by
          rw [h1, mul_inv_cancel₀ hsq, one_mul]
    rw [← Matrix.mulVec_smul, hvec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_add (scalingDiag v), Matrix.mulVec_add Aᵀ, Matrix.add_mulVec,
      Matrix.mulVec_mulVec (A *ᵥ x') Aᵀ (scalingDiag v),
      Matrix.mulVec_mulVec x' (Aᵀ * scalingDiag v) A]
    constructor
    · intro h
      ext j
      have hj := congr_fun h j
      simp only [Pi.sub_apply, Pi.add_apply] at hj ⊢
      linarith
    · intro h
      ext j
      have hj := congr_fun h j
      simp only [Pi.sub_apply, Pi.add_apply] at hj ⊢
      linarith
  have hpd := posDef_normalSystem hreg.posSemidef_W hreg.posDef_gram v
  have hdet : IsUnit (Aᵀ * scalingDiag v * A + W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  constructor
  · rintro ⟨h1, h2⟩
    have hd : d = 1 - (1 / Real.sqrt μ) • (vecExp v * (A *ᵥ x + b)) := (hd_formula x).mp h2
    rw [hd] at h1
    have hnorm := (hnorm_formula x).mp h1
    have hx : x = newtonPoint W c A b v μ := by
      have hinv := congr_arg ((Aᵀ * scalingDiag v * A + W)⁻¹ *ᵥ ·) hnorm
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv
      exact hinv
    exact ⟨hd.trans (by rw [hx, newtonDir_def]), hx⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, (hd_formula (newtonPoint W c A b v μ)).mpr (newtonDir_def W c A b v μ)⟩
    rw [newtonDir_def]
    exact (hnorm_formula (newtonPoint W c A b v μ)).mpr (normalSystem_mulVec_newtonPoint hreg v μ)

/-- `newtonDir W c A b v μ` and `newtonPoint W c A b v μ` always satisfy `IsNewtonDirection`. -/
theorem isNewtonDirection_newtonDir [DecidableEq ι] [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsNewtonDirection W c A b v μ (newtonDir W c A b v μ) (newtonPoint W c A b v μ) :=
  (isNewtonDirection_iff_eq hreg v hμ _ _).mpr ⟨rfl, rfl⟩

/-- `newtonDir W c A b v μ = 0` iff `(v, newtonPoint W c A b v μ)` solves the log-domain
central-path equations. -/
theorem newtonDir_eq_zero_iff [DecidableEq ι] [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    newtonDir W c A b v μ = 0 ↔ IsLogCentralPathPoint W c A b μ v (newtonPoint W c A b v μ) := by
  have hnd := isNewtonDirection_newtonDir hreg v hμ
  constructor
  · intro hd0
    simpa [isNewtonDirection_def, isLogCentralPathPoint_def, hd0] using hnd
  · intro hcp
    have hnd0 : IsNewtonDirection W c A b v μ 0 (newtonPoint W c A b v μ) := by
      simpa [isNewtonDirection_def, isLogCentralPathPoint_def] using hcp
    exact ((isNewtonDirection_iff_eq hreg v hμ 0 (newtonPoint W c A b v μ)).mp hnd0).1.symm

omit [Fintype ι] [Fintype κ] in
/-- Continuity of `v ↦ scalingDiag v`. -/
theorem continuous_scalingDiag [DecidableEq κ] :
    Continuous (fun v : κ → ℝ ↦ scalingDiag v) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [scalingDiag_apply]
  split_ifs
  · exact Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))
  · exact continuous_const

/-- Continuity of `v ↦ newtonPoint W c A b v μ` for fixed `μ > 0` under `IsRegularQP`. -/
theorem continuous_newtonPoint [DecidableEq ι] [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (μ : ℝ) :
    Continuous (fun v : κ → ℝ ↦ newtonPoint W c A b v μ) := by
  have hM1 : Continuous (fun v : κ → ℝ ↦ Aᵀ * scalingDiag v) :=
    (continuous_const (y := Aᵀ)).matrix_mul continuous_scalingDiag
  have hM : Continuous (fun v : κ → ℝ ↦ Aᵀ * scalingDiag v * A + W) :=
    (hM1.matrix_mul (continuous_const (y := A))).add (continuous_const (y := W))
  have hdet : ∀ v : κ → ℝ, (Aᵀ * scalingDiag v * A + W).det ≠ 0 := fun v ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_normalSystem hreg.posSemidef_W hreg.posDef_gram v).isUnit).ne_zero
  have hMinv : Continuous (fun v : κ → ℝ ↦ (Aᵀ * scalingDiag v * A + W)⁻¹) := by
    have heq : (fun v : κ → ℝ ↦ (Aᵀ * scalingDiag v * A + W)⁻¹) =
        fun v ↦ (Aᵀ * scalingDiag v * A + W).det⁻¹ • (Aᵀ * scalingDiag v * A + W).adjugate := by
      ext v
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact ((Continuous.matrix_det hM).inv₀ hdet).smul (Continuous.matrix_adjugate hM)
  have hexp : Continuous (vecExp (κ := κ)) :=
    continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_apply i)
  have hrhs : Continuous (fun v : κ → ℝ ↦
      (2 * Real.sqrt μ) • (Aᵀ *ᵥ vecExp v) - (c + Aᵀ *ᵥ (scalingDiag v *ᵥ b))) := by
    refine (((continuous_const (y := Aᵀ)).matrix_mulVec hexp).const_smul (2 * Real.sqrt μ)).sub ?_
    refine (continuous_const (y := c)).add ((continuous_const (y := Aᵀ)).matrix_mulVec ?_)
    exact continuous_scalingDiag.matrix_mulVec (continuous_const (y := b))
  exact hMinv.matrix_mulVec hrhs

/-- Continuity of `v ↦ newtonDir W c A b v μ` for fixed `μ > 0` under `IsRegularQP`. -/
theorem continuous_newtonDir [DecidableEq ι] [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (μ : ℝ) :
    Continuous (fun v : κ → ℝ ↦ newtonDir W c A b v μ) := by
  have hexp : Continuous (vecExp (κ := κ)) :=
    continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_apply i)
  have hAx : Continuous (fun v : κ → ℝ ↦ A *ᵥ newtonPoint W c A b v μ + b) :=
    ((continuous_const (y := A)).matrix_mulVec (continuous_newtonPoint hreg μ)).add
      (continuous_const (y := b))
  exact continuous_pi fun i ↦ continuous_const.sub (continuous_const.mul
    (((continuous_apply i).comp hexp).mul ((continuous_apply i).comp hAx)))

end NewtonCharacterization

end Papers.arxiv_2212_02294
