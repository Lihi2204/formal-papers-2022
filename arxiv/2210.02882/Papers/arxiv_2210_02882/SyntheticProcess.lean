module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Mohamad, Hamad Alamri, Abdelhamid
   Bouchachia, "Scaling up Stochastic Gradient Descent for Non-convex Optimisation",
   arXiv:2210.02882 (v1), https://arxiv.org/abs/2210.02882. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2210_02882.Defs

/-!
# Global DPSGD Synthetic Process and Convergence Assumptions

This module formalizes the coupled master-worker asynchronous distributed and lock-free parallel
synthetic sequences (Algorithms 1 and 2, Eqs. `\label{equ_2_1}` and `\label{equ_2_2}`) together
with Assumptions 1–6 of Mohamad, Alamri, and Bouchachia (`arXiv:2210.02882v1`, Section 3).

## Main declarations

- `Papers.arxiv_2210_02882.dpsgdMasterFieldSeq`,
  `Papers.arxiv_2210_02882.dpsgdWorkerWriteField`,
  `Papers.arxiv_2210_02882.dpsgdWorkerReadField`,
  `Papers.arxiv_2210_02882.dpsgdMasterSeq`, `Papers.arxiv_2210_02882.dpsgdWorkerWrite`,
  `Papers.arxiv_2210_02882.dpsgdWorkerRead`: global master iterate and per-worker write/read
  synthetic sequences for general update vector fields and component gradients.
- `Papers.arxiv_2210_02882.dpsgdMasterFieldSeq_succ_sub`,
  `Papers.arxiv_2210_02882.dpsgdMasterSeq_succ_sub`: unrolled master increment identity
  $v_{t+1} - v_t = -\eta \rho_t \sum_{m=1}^M \sum_{b=0}^{\tilde B - 1} S_{t,m,b} g_i(\hat u)$.
- `Papers.arxiv_2210_02882.dpsgdStepIdx`: lexicographic step index $(t M + m)\tilde B + b$.
- `Papers.arxiv_2210_02882.Assumption1Smooth` through
  `Papers.arxiv_2210_02882.Assumption6SamplesIndepUniform`: numbered convergence assumptions.

## Source correspondence

- `DPSGD_main.tex`, Algorithms `\label{alg21}`–`\label{alg22}` and Eqs. `\label{equ_2_1}`,
  `\label{equ_2_2}` (lines 210–276), Eq. `\label{proof_1}` (line 626): `dpsgdMasterFieldSeq`,
  `dpsgdMasterSeq`, `dpsgdWorkerWrite`, `dpsgdWorkerRead`, `dpsgdMasterSeq_succ`,
  `dpsgdMasterSeq_succ_sub`.
- `DPSGD_main.tex`, Assumptions 1–6 (lines 284–318): `Assumption1Smooth`,
  `Assumption2MaskSampleIndep`, `Assumption3MaskCondPosDef`, `Assumption4UnbiasedBoundedGrad`,
  `Assumption5BoundedDelays`, `Assumption6SamplesIndepUniform`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02882

open MeasureTheory ProbabilityTheory Matrix

/-! ### Global DPSGD synthetic write and read sequences -/

section GlobalSyntheticProcess

variable {d n : ℕ}

private noncomputable def dpsgdMasterFieldStage
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ _ ↦ v₀
  | t + 1 =>
    let prev := dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx v₀ t
    let vnext : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      prev t ω + ρ t • ∑ m : Fin M,
        (localWriteFieldSeq gradField η a (fun j r ↦ readMask t m j r ω)
            (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
            (prev (t - min t (τ t m)) ω) tildeB -
          prev (t - min t (τ t m)) ω)
    Function.update prev (t + 1) vnext

private lemma dpsgdMasterFieldStage_stable
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ {k t : ℕ}, k ≤ t →
      dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx v₀ t k =
        dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx v₀ k k := by
  intro k t hkt
  induction t with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkt
    rfl
  | succ t ih =>
    rcases Nat.of_le_succ hkt with hle | rfl
    · have hstep : dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx
          v₀ (t + 1) k =
          dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx v₀ t k := by
        dsimp only [dpsgdMasterFieldStage]
        exact Function.update_of_ne (by omega) _ _
      rw [hstep, ih hle]
    · rfl

/-- Global master parameter sequence $v_t(\omega)$ driven by an update vector field `gradField`. -/
noncomputable def dpsgdMasterFieldSeq
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx v₀ t t ω

/-- Worker synthetic write sequence $u_{t-\tau_{t,m}, m, b}(\omega)$ driven by an update vector
field `gradField`. -/
noncomputable def dpsgdWorkerWriteField
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  localWriteFieldSeq gradField η a (fun j r ↦ readMask t m j r ω)
    (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
    (dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀
      (t - min t (τ t m)) ω) b

/-- Worker shared-memory read sequence $\hat u_{t-\tau_{t,m}, m, b}(\omega)$ driven by an update
vector field `gradField`. -/
noncomputable def dpsgdWorkerReadField
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  localReadFieldSeq gradField η a (fun j r ↦ readMask t m j r ω)
    (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
    (dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀
      (t - min t (τ t m)) ω) b

theorem dpsgdWorkerWriteField_eq_localWriteFieldSeq
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) :
    dpsgdWorkerWriteField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      localWriteFieldSeq gradField η a (fun j r ↦ readMask t m j r ω)
        (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
        (dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀
          (t - min t (τ t m)) ω) b := by
  rfl

theorem dpsgdWorkerReadField_eq_localReadFieldSeq
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) :
    dpsgdWorkerReadField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      localReadFieldSeq gradField η a (fun j r ↦ readMask t m j r ω)
        (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
        (dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀
          (t - min t (τ t m)) ω) b := by
  rfl

@[simp]
theorem dpsgdMasterFieldSeq_zero
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀ 0 ω = v₀ := by
  rfl

theorem dpsgdWorkerWriteField_zero
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) {τ : ℕ → Fin M → ℕ}
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    {t : ℕ} {m : Fin M} (hτ : τ t m ≤ t) (ω : Ω) :
    dpsgdWorkerWriteField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m 0 ω =
      dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀ (t - τ t m) ω := by
  simp [dpsgdWorkerWriteField, Nat.min_eq_right hτ]

@[simp]
theorem dpsgdWorkerReadField_zero
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (ω : Ω) :
    dpsgdWorkerReadField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m 0 ω =
      dpsgdWorkerWriteField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m 0 ω := by
  simp [dpsgdWorkerReadField, dpsgdWorkerWriteField]

theorem dpsgdWorkerWriteField_succ
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) :
    dpsgdWorkerWriteField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m (b + 1) ω =
      dpsgdWorkerWriteField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m b ω -
        η • Matrix.toEuclideanLin (writeMask t m b ω)
          (gradField (idx t m b ω)
            (dpsgdWorkerReadField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) :=
  localWriteFieldSeq_succ _ _ _ _ _ _ _ b

theorem dpsgdWorkerWriteField_eq_sub_sum
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) :
    dpsgdWorkerWriteField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      dpsgdWorkerWriteField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m 0 ω -
        ∑ j ∈ Finset.range b,
          η • Matrix.toEuclideanLin (writeMask t m j ω)
            (gradField (idx t m j ω) (dpsgdWorkerReadField gradField ρ η tildeB a τ readMask
              writeMask idx v₀ t m j ω)) := by
  simpa [dpsgdWorkerWriteField, dpsgdWorkerReadField] using
    localWriteFieldSeq_eq_sub_sum gradField η a (fun j r ↦ readMask t m j r ω)
      (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
      (dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀
        (t - min t (τ t m)) ω) b

theorem dpsgdWorkerReadField_eq
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    {a : ℕ → ℕ} (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) {b : ℕ} (hab : a b ≤ b) (ω : Ω) :
    dpsgdWorkerReadField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      dpsgdWorkerWriteField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m (a b) ω -
        η • ∑ j ∈ Finset.Ico (a b) b,
          Matrix.toEuclideanLin (readMask t m b (j - a b) ω)
            (gradField (idx t m j ω)
              (dpsgdWorkerReadField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m j ω)) :=
  localReadFieldSeq_eq _ _ _ _ _ _ hab

/-- Global master update equation for general update vector fields. -/
theorem dpsgdMasterFieldSeq_succ
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) {τ : ℕ → Fin M → ℕ}
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    {t : ℕ} (hτ : ∀ m : Fin M, τ t m ≤ t) (ω : Ω) :
    dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀ (t + 1) ω =
      dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀ t ω +
        ρ t • ∑ m : Fin M,
          (dpsgdWorkerWriteField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m tildeB ω -
            dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀
              (t - τ t m) ω) := by
  have hunf : dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀ (t + 1) ω =
      dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx v₀ t t ω +
        ρ t • ∑ m : Fin M,
          (localWriteFieldSeq gradField η a (fun j r ↦ readMask t m j r ω)
              (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
              (dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx v₀ t
                (t - min t (τ t m)) ω) tildeB -
            dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx v₀ t
              (t - min t (τ t m)) ω) := by
    dsimp only [dpsgdMasterFieldSeq, dpsgdMasterFieldStage]
    rw [Function.update_self]
  rw [hunf]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hle : t - min t (τ t m) ≤ t := Nat.sub_le _ _
  rw [dpsgdMasterFieldStage_stable gradField ρ η tildeB a τ readMask writeMask idx v₀ hle]
  simp [dpsgdWorkerWriteField, dpsgdMasterFieldSeq, Nat.min_eq_right (hτ m)]

/-- Unrolled master increment identity for general update vector fields:
$v_{t+1} - v_t =
-\eta \rho_t \sum_{m=1}^M \sum_{b=0}^{\tilde B - 1} S_{t,m,b} g_{i_{t,m,b}}(\hat u)$. -/
theorem dpsgdMasterFieldSeq_succ_sub
    {Ω : Type*} {M : ℕ}
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀ (t + 1) ω -
        dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀ t ω =
      -(η * ρ t) • ∑ m : Fin M, ∑ b ∈ Finset.range tildeB,
        Matrix.toEuclideanLin (writeMask t m b ω)
          (gradField (idx t m b ω)
            (dpsgdWorkerReadField gradField ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) := by
  have hunf : dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀ (t + 1) ω -
      dpsgdMasterFieldSeq gradField ρ η tildeB a τ readMask writeMask idx v₀ t ω =
      ρ t • ∑ m : Fin M,
        (localWriteFieldSeq gradField η a (fun j r ↦ readMask t m j r ω)
            (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
            (dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx v₀ t
              (t - min t (τ t m)) ω) tildeB -
          dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx v₀ t
            (t - min t (τ t m)) ω) := by
    dsimp only [dpsgdMasterFieldSeq, dpsgdMasterFieldStage]
    rw [Function.update_self, add_sub_cancel_left]
  rw [hunf]
  have hterm : ∀ m : Fin M,
      localWriteFieldSeq gradField η a (fun j r ↦ readMask t m j r ω)
          (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
          (dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx v₀ t
            (t - min t (τ t m)) ω) tildeB -
        dpsgdMasterFieldStage gradField ρ η tildeB a τ readMask writeMask idx v₀ t
          (t - min t (τ t m)) ω =
      -(η • ∑ b ∈ Finset.range tildeB,
        Matrix.toEuclideanLin (writeMask t m b ω)
          (gradField (idx t m b ω) (dpsgdWorkerReadField gradField ρ η tildeB a τ readMask
            writeMask idx v₀ t m b ω))) := by
    intro m
    have hle : t - min t (τ t m) ≤ t := Nat.sub_le _ _
    rw [dpsgdMasterFieldStage_stable gradField ρ η tildeB a τ readMask writeMask idx v₀ hle,
      localWriteFieldSeq_eq_sub_sum, sub_sub_cancel_left, Finset.smul_sum]
    rfl
  simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.smul_sum, smul_neg, smul_smul, mul_comm (ρ t) η,
    neg_smul]

private lemma dpsgdMasterFieldStage_congr
    {Ω : Type*} {M : ℕ}
    {gradField₁ gradField₂ : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i x, gradField₁ i x = gradField₂ i x)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    dpsgdMasterFieldStage gradField₁ ρ η tildeB a τ readMask writeMask idx v₀ t =
      dpsgdMasterFieldStage gradField₂ ρ η tildeB a τ readMask writeMask idx v₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [dpsgdMasterFieldStage]
    rw [ih]
    simp_rw [localWriteFieldSeq_congr h]

theorem dpsgdMasterFieldSeq_congr
    {Ω : Type*} {M : ℕ}
    {gradField₁ gradField₂ : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i x, gradField₁ i x = gradField₂ i x)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    dpsgdMasterFieldSeq gradField₁ ρ η tildeB a τ readMask writeMask idx v₀ t ω =
      dpsgdMasterFieldSeq gradField₂ ρ η tildeB a τ readMask writeMask idx v₀ t ω := by
  dsimp only [dpsgdMasterFieldSeq]
  rw [dpsgdMasterFieldStage_congr h]

theorem dpsgdWorkerWriteField_congr
    {Ω : Type*} {M : ℕ}
    {gradField₁ gradField₂ : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i x, gradField₁ i x = gradField₂ i x)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) :
    dpsgdWorkerWriteField gradField₁ ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      dpsgdWorkerWriteField gradField₂ ρ η tildeB a τ readMask writeMask idx v₀ t m b ω := by
  dsimp only [dpsgdWorkerWriteField]
  rw [localWriteFieldSeq_congr h, dpsgdMasterFieldSeq_congr h]

theorem dpsgdWorkerReadField_congr
    {Ω : Type*} {M : ℕ}
    {gradField₁ gradField₂ : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i x, gradField₁ i x = gradField₂ i x)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) :
    dpsgdWorkerReadField gradField₁ ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      dpsgdWorkerReadField gradField₂ ρ η tildeB a τ readMask writeMask idx v₀ t m b ω := by
  dsimp only [dpsgdWorkerReadField]
  rw [localReadFieldSeq_congr h, dpsgdMasterFieldSeq_congr h]

/-- Global master parameter sequence $v_t(\omega)$ in DPSGD
(Algorithm 1 and Eq. `\label{equ_2_1}`). -/
noncomputable def dpsgdMasterSeq
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  dpsgdMasterFieldSeq (fun i ↦ gradient (fComp i)) ρ η tildeB a τ readMask writeMask idx v₀ t ω

/-- Worker synthetic write sequence $u_{t-\tau_{t,m}, m, b}(\omega)$ aggregated at master step $t$
(`DPSGD_main.tex`, Algorithm 2 and Eq. `\label{equ_2_1}`). -/
noncomputable def dpsgdWorkerWrite
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  dpsgdWorkerWriteField (fun i ↦ gradient (fComp i))
    ρ η tildeB a τ readMask writeMask idx v₀ t m b ω

/-- Worker shared-memory read sequence $\hat u_{t-\tau_{t,m}, m, b}(\omega)$ aggregated at master
step $t$ (`DPSGD_main.tex`, Eq. `\label{equ_2_2}`). -/
noncomputable def dpsgdWorkerRead
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  dpsgdWorkerReadField (fun i ↦ gradient (fComp i))
    ρ η tildeB a τ readMask writeMask idx v₀ t m b ω

theorem dpsgdMasterSeq_eq_dpsgdMasterFieldSeq
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω =
      dpsgdMasterFieldSeq (fun i ↦ gradient (fComp i))
        ρ η tildeB a τ readMask writeMask idx v₀ t ω := by
  rfl

theorem dpsgdWorkerWrite_eq_dpsgdWorkerWriteField
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) :
    dpsgdWorkerWrite fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      dpsgdWorkerWriteField (fun i ↦ gradient (fComp i))
        ρ η tildeB a τ readMask writeMask idx v₀ t m b ω := by
  rfl

theorem dpsgdWorkerRead_eq_dpsgdWorkerReadField
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) :
    dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      dpsgdWorkerReadField (fun i ↦ gradient (fComp i))
        ρ η tildeB a τ readMask writeMask idx v₀ t m b ω := by
  rfl

theorem dpsgdWorkerWrite_eq_localWriteSeq
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) :
    dpsgdWorkerWrite fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      localWriteSeq fComp η a (fun j r ↦ readMask t m j r ω)
        (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
        (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀
          (t - min t (τ t m)) ω) b := by
  exact (localWriteSeq_eq_localWriteFieldSeq fComp η a (fun j r ↦ readMask t m j r ω)
    (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
    (dpsgdMasterFieldSeq (fun i ↦ gradient (fComp i)) ρ η tildeB a τ readMask writeMask idx v₀
      (t - min t (τ t m)) ω) b).symm

theorem dpsgdWorkerRead_eq_localReadSeq
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) :
    dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      localReadSeq fComp η a (fun j r ↦ readMask t m j r ω)
        (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
        (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀
          (t - min t (τ t m)) ω) b := by
  exact (localReadSeq_eq_localReadFieldSeq fComp η a (fun j r ↦ readMask t m j r ω)
    (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω)
    (dpsgdMasterFieldSeq (fun i ↦ gradient (fComp i)) ρ η tildeB a τ readMask writeMask idx v₀
      (t - min t (τ t m)) ω) b).symm

@[simp]
theorem dpsgdMasterSeq_zero
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ 0 ω = v₀ := by
  rfl

theorem dpsgdWorkerWrite_zero
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) {τ : ℕ → Fin M → ℕ}
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    {t : ℕ} {m : Fin M} (hτ : τ t m ≤ t) (ω : Ω) :
    dpsgdWorkerWrite fComp ρ η tildeB a τ readMask writeMask idx v₀ t m 0 ω =
      dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ (t - τ t m) ω :=
  dpsgdWorkerWriteField_zero (fun i ↦ gradient (fComp i))
    ρ η tildeB a readMask writeMask idx v₀ hτ ω

@[simp]
theorem dpsgdWorkerRead_zero
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (ω : Ω) :
    dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m 0 ω =
      dpsgdWorkerWrite fComp ρ η tildeB a τ readMask writeMask idx v₀ t m 0 ω :=
  dpsgdWorkerReadField_zero (fun i ↦ gradient (fComp i))
    ρ η tildeB a τ readMask writeMask idx v₀ t m ω

theorem dpsgdWorkerWrite_succ
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) :
    dpsgdWorkerWrite fComp ρ η tildeB a τ readMask writeMask idx v₀ t m (b + 1) ω =
      dpsgdWorkerWrite fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω -
        η • Matrix.toEuclideanLin (writeMask t m b ω)
          (gradient (fComp (idx t m b ω))
            (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) :=
  dpsgdWorkerWriteField_succ (fun i ↦ gradient (fComp i))
    ρ η tildeB a τ readMask writeMask idx v₀ t m b ω

theorem dpsgdWorkerWrite_eq_sub_sum
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) (b : ℕ) (ω : Ω) :
    dpsgdWorkerWrite fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      dpsgdWorkerWrite fComp ρ η tildeB a τ readMask writeMask idx v₀ t m 0 ω -
        ∑ j ∈ Finset.range b,
          η • Matrix.toEuclideanLin (writeMask t m j ω)
            (gradient (fComp (idx t m j ω))
              (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m j ω)) :=
  dpsgdWorkerWriteField_eq_sub_sum (fun i ↦ gradient (fComp i))
    ρ η tildeB a τ readMask writeMask idx v₀ t m b ω

theorem dpsgdWorkerRead_eq
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    {a : ℕ → ℕ} (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (m : Fin M) {b : ℕ} (hab : a b ≤ b) (ω : Ω) :
    dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω =
      dpsgdWorkerWrite fComp ρ η tildeB a τ readMask writeMask idx v₀ t m (a b) ω -
        η • ∑ j ∈ Finset.Ico (a b) b,
          Matrix.toEuclideanLin (readMask t m b (j - a b) ω)
            (gradient (fComp (idx t m j ω))
              (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m j ω)) :=
  dpsgdWorkerReadField_eq (fun i ↦ gradient (fComp i))
    ρ η tildeB τ readMask writeMask idx v₀ t m hab ω

/-- Global master update equation
(`DPSGD_main.tex`, Algorithm 1 line 4 and Eq. `\label{equ_2_1}`). -/
theorem dpsgdMasterSeq_succ
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) {τ : ℕ → Fin M → ℕ}
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    {t : ℕ} (hτ : ∀ m : Fin M, τ t m ≤ t) (ω : Ω) :
    dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ (t + 1) ω =
      dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω +
        ρ t • ∑ m : Fin M,
          (dpsgdWorkerWrite fComp ρ η tildeB a τ readMask writeMask idx v₀ t m tildeB ω -
            dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ (t - τ t m) ω) :=
  dpsgdMasterFieldSeq_succ (fun i ↦ gradient (fComp i))
    ρ η tildeB a readMask writeMask idx v₀ hτ ω

/-- Unrolled master increment identity (`DPSGD_main.tex`, Eq. `\label{proof_1}`, line 626):
$v_{t+1} - v_t =
-\eta \rho_t \sum_{m=1}^M \sum_{b=0}^{\tilde B - 1} S_{t,m,b} \nabla f_{i_{t,m,b}}(\hat u)$. -/
theorem dpsgdMasterSeq_succ_sub
    {Ω : Type*} {M : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ)
    (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ (t + 1) ω -
        dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω =
      -(η * ρ t) • ∑ m : Fin M, ∑ b ∈ Finset.range tildeB,
        Matrix.toEuclideanLin (writeMask t m b ω)
          (gradient (fComp (idx t m b ω))
            (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) :=
  dpsgdMasterFieldSeq_succ_sub (fun i ↦ gradient (fComp i))
    ρ η tildeB a τ readMask writeMask idx v₀ t ω

/-- Linearized step index $(t M + m) \tilde B + b$ ordering synthetic steps lexicographically. -/
def dpsgdStepIdx (M tildeB t : ℕ) (m : Fin M) (b : ℕ) : ℕ :=
  (t * M + m.1) * tildeB + b

theorem dpsgdStepIdx_def (M tildeB t : ℕ) (m : Fin M) (b : ℕ) :
    dpsgdStepIdx M tildeB t m b = (t * M + m.1) * tildeB + b := by
  rfl

@[simp]
theorem dpsgdStepIdx_apply (M tildeB t : ℕ) (m : Fin M) (b : ℕ) :
    dpsgdStepIdx M tildeB t m b = (t * M + m.1) * tildeB + b := by
  rfl

theorem mul_le_dpsgdStepIdx (M tildeB t : ℕ) (m : Fin M) (b : ℕ) :
    t * M * tildeB ≤ dpsgdStepIdx M tildeB t m b := by
  rw [dpsgdStepIdx_apply]
  have hm : t * M ≤ t * M + m.1 := Nat.le_add_right _ _
  exact le_trans (Nat.mul_le_mul_right tildeB hm) (Nat.le_add_right _ _)

theorem dpsgdStepIdx_succ_le_mul_succ {M tildeB : ℕ} (t : ℕ) (m : Fin M)
    {b : ℕ} (hb : b < tildeB) :
    dpsgdStepIdx M tildeB t m b + 1 ≤ (t + 1) * M * tildeB := by
  rw [dpsgdStepIdx_apply]
  have hm1 : t * M + m.1 + 1 ≤ (t + 1) * M := by
    rw [add_mul, one_mul]
    omega
  calc
    (t * M + m.1) * tildeB + b + 1
        ≤ (t * M + m.1) * tildeB + tildeB := by omega
    _ = (t * M + m.1 + 1) * tildeB := by ring
    _ ≤ (t + 1) * M * tildeB := Nat.mul_le_mul_right tildeB hm1

end GlobalSyntheticProcess

/-! ### Convergence assumptions (Assumptions 1–6) -/

section Assumptions

variable {d n : ℕ}

/-- **Assumption 1** (`DPSGD_main.tex`, lines 284–293): $f$ is differentiable with $L$-Lipschitz
gradient ($L > 0$). -/
def Assumption1Smooth (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f)

theorem assumption1Smooth_def (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Assumption1Smooth L f = (0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f)) := by
  rfl

@[simp]
theorem assumption1Smooth_iff {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    Assumption1Smooth L f ↔ 0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f) := by
  rfl

/-- **Assumption 2** (`DPSGD_main.tex`, lines 297–299): per-dimension over-writing matrices
$S_{t,m,b}$ are independent of sampled data indices $i_{t',m',j}$, and each active index
$i_{t,m,b}$ is independent of the pre-step filtration together with the concurrent write mask
$S_{t,m,b}$. -/
def Assumption2MaskSampleIndep
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M tildeB : ℕ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ t m b t' m' j, ProbabilityTheory.IndepFun (writeMask t m b) (idx t' m' j) μ) ∧
    (∀ t m, ∀ b < tildeB,
      ProbabilityTheory.Indep (MeasurableSpace.comap (idx t m b) ⊤)
        (ℱ (dpsgdStepIdx M tildeB t m b) ⊔
          MeasurableSpace.comap (writeMask t m b) inferInstance) μ)

theorem assumption2MaskSampleIndep_def
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M tildeB : ℕ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) :
    Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask =
      ((∀ t m b t' m' j, ProbabilityTheory.IndepFun (writeMask t m b) (idx t' m' j) μ) ∧
        (∀ t m, ∀ b < tildeB,
          ProbabilityTheory.Indep (MeasurableSpace.comap (idx t m b) ⊤)
            (ℱ (dpsgdStepIdx M tildeB t m b) ⊔
              MeasurableSpace.comap (writeMask t m b) inferInstance) μ)) := by
  rfl

@[simp]
theorem assumption2MaskSampleIndep_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {M tildeB : ℕ}
    {idx : ℕ → Fin M → ℕ → Ω → Fin n}
    {writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} :
    Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask ↔
      (∀ t m b t' m' j, ProbabilityTheory.IndepFun (writeMask t m b) (idx t' m' j) μ) ∧
        (∀ t m, ∀ b < tildeB,
          ProbabilityTheory.Indep (MeasurableSpace.comap (idx t m b) ⊤)
            (ℱ (dpsgdStepIdx M tildeB t m b) ⊔
              MeasurableSpace.comap (writeMask t m b) inferInstance) μ) := by
  rfl

/-- **Assumption 3** (`DPSGD_main.tex`, lines 302–305): $S_{t,m,b}$ is binary diagonal, adapted to
the synthetic filtration, and has conditional expectation equal to a diagonal positive-definite
matrix $S \succ 0$ whose eigenvalues lie in $[\alpha, 1]$ with $\alpha > 0$. -/
def Assumption3MaskCondPosDef
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M tildeB : ℕ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) : Prop :=
  (∀ t m b ω, IsBinaryDiag (writeMask t m b ω)) ∧
    (∀ t m, ∀ b < tildeB, Measurable[ℱ (dpsgdStepIdx M tildeB t m b + 1)] (writeMask t m b)) ∧
    S.IsDiag ∧ S.PosDef ∧ 0 < α ∧ (∀ k : Fin d, α ≤ S k k ∧ S k k ≤ 1) ∧
    (∀ t m, ∀ b < tildeB, ∀ k l : Fin d,
      μ[(fun ω ↦ writeMask t m b ω k l) | ℱ (dpsgdStepIdx M tildeB t m b)] =ᵐ[μ]
        fun _ ↦ S k l)

theorem assumption3MaskCondPosDef_def
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M tildeB : ℕ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α =
      ((∀ t m b ω, IsBinaryDiag (writeMask t m b ω)) ∧
        (∀ t m, ∀ b < tildeB,
          Measurable[ℱ (dpsgdStepIdx M tildeB t m b + 1)] (writeMask t m b)) ∧
        S.IsDiag ∧ S.PosDef ∧ 0 < α ∧ (∀ k : Fin d, α ≤ S k k ∧ S k k ≤ 1) ∧
        (∀ t m, ∀ b < tildeB, ∀ k l : Fin d,
          μ[(fun ω ↦ writeMask t m b ω k l) | ℱ (dpsgdStepIdx M tildeB t m b)] =ᵐ[μ]
            fun _ ↦ S k l)) := by
  rfl

@[simp]
theorem assumption3MaskCondPosDef_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {M tildeB : ℕ}
    {writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} {α : ℝ} :
    Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α ↔
      (∀ t m b ω, IsBinaryDiag (writeMask t m b ω)) ∧
        (∀ t m, ∀ b < tildeB,
          Measurable[ℱ (dpsgdStepIdx M tildeB t m b + 1)] (writeMask t m b)) ∧
        S.IsDiag ∧ S.PosDef ∧ 0 < α ∧ (∀ k : Fin d, α ≤ S k k ∧ S k k ≤ 1) ∧
        (∀ t m, ∀ b < tildeB, ∀ k l : Fin d,
          μ[(fun ω ↦ writeMask t m b ω k l) | ℱ (dpsgdStepIdx M tildeB t m b)] =ᵐ[μ]
            fun _ ↦ S k l) := by
  rfl

/-- **Assumption 4** (`DPSGD_main.tex`, lines 307–310): component gradients are unbiased for
$\nabla f$, uniformly bounded by $V$, and have empirical variance bounded by $\sigma^2$. -/
def Assumption4UnbiasedBoundedGrad
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (V σ : ℝ) : Prop :=
  0 < n ∧ 0 ≤ V ∧ 0 ≤ σ ∧
    (∀ i : Fin n, Differentiable ℝ (fComp i) ∧ Continuous (gradient (fComp i))) ∧
    (∀ x, gradient f x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fComp i) x) ∧
    (∀ i x, ‖gradient (fComp i) x‖ ≤ V) ∧
    (∀ x, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (fComp i) x - gradient f x‖ ^ 2 ≤ σ ^ 2)

theorem assumption4UnbiasedBoundedGrad_def
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (V σ : ℝ) :
    Assumption4UnbiasedBoundedGrad f fComp V σ =
      (0 < n ∧ 0 ≤ V ∧ 0 ≤ σ ∧
        (∀ i : Fin n, Differentiable ℝ (fComp i) ∧ Continuous (gradient (fComp i))) ∧
        (∀ x, gradient f x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fComp i) x) ∧
        (∀ i x, ‖gradient (fComp i) x‖ ≤ V) ∧
        (∀ x, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (fComp i) x - gradient f x‖ ^ 2 ≤ σ ^ 2)) := by
  rfl

@[simp]
theorem assumption4UnbiasedBoundedGrad_iff
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {V σ : ℝ} :
    Assumption4UnbiasedBoundedGrad f fComp V σ ↔
      0 < n ∧ 0 ≤ V ∧ 0 ≤ σ ∧
        (∀ i : Fin n, Differentiable ℝ (fComp i) ∧ Continuous (gradient (fComp i))) ∧
        (∀ x, gradient f x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fComp i) x) ∧
        (∀ i x, ‖gradient (fComp i) x‖ ≤ V) ∧
        (∀ x, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (fComp i) x - gradient f x‖ ^ 2 ≤ σ ^ 2) := by
  rfl

theorem Assumption4UnbiasedBoundedGrad.norm_gradient_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {V σ : ℝ}
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x‖ ≤ V := by
  rcases h4 with ⟨hn, _, _, _, hunb, hV, _⟩
  rw [hunb x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    (n : ℝ)⁻¹ * ‖∑ i : Fin n, gradient (fComp i) x‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (fComp i) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hnR.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, V :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hV i x) (inv_nonneg.mpr hnR.le)
    _ = V := by simp [Finset.sum_const, hnR.ne']

/-- **Assumption 5** (`DPSGD_main.tex`, lines 311–314): local shared-memory read delays satisfy
$0 \le b - a(b) \le D$ with binary diagonal adapted read masks $P$, and distributed staleness
delays satisfy $0 \le \tau_{t,m} \le \min(t, D')$. -/
def Assumption5BoundedDelays
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (M tildeB D D' : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ b, a b ≤ b ∧ b - a b ≤ D) ∧
    (∀ t m, τ t m ≤ t ∧ τ t m ≤ D') ∧
    (∀ t m b r ω, IsBinaryDiag (readMask t m b r ω)) ∧
    (∀ t m, ∀ b ≤ tildeB, ∀ r, Measurable[ℱ (dpsgdStepIdx M tildeB t m b)] (readMask t m b r))

theorem assumption5BoundedDelays_def
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (M tildeB D D' : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) :
    Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask =
      ((∀ b, a b ≤ b ∧ b - a b ≤ D) ∧
        (∀ t m, τ t m ≤ t ∧ τ t m ≤ D') ∧
        (∀ t m b r ω, IsBinaryDiag (readMask t m b r ω)) ∧
        (∀ t m, ∀ b ≤ tildeB, ∀ r,
          Measurable[ℱ (dpsgdStepIdx M tildeB t m b)] (readMask t m b r))) := by
  rfl

@[simp]
theorem assumption5BoundedDelays_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {M tildeB D D' : ℕ} {a : ℕ → ℕ} {τ : ℕ → Fin M → ℕ}
    {readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} :
    Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask ↔
      (∀ b, a b ≤ b ∧ b - a b ≤ D) ∧
        (∀ t m, τ t m ≤ t ∧ τ t m ≤ D') ∧
        (∀ t m b r ω, IsBinaryDiag (readMask t m b r ω)) ∧
        (∀ t m, ∀ b ≤ tildeB, ∀ r,
          Measurable[ℱ (dpsgdStepIdx M tildeB t m b)] (readMask t m b r)) := by
  rfl

/-- **Assumption 6** (`DPSGD_main.tex`, lines 315–318, 230): sampled indices $\{i_{t,m,j}\}$ are
mutually independent, uniformly distributed on $\mathrm{Fin}\,n$, adapted to the synthetic
filtration, and independent of the pre-step filtration. -/
def Assumption6SamplesIndepUniform
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M tildeB : ℕ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n) : Prop :=
  ProbabilityTheory.iIndepFun (fun p : ℕ × Fin M × ℕ ↦ idx p.1 p.2.1 p.2.2) μ ∧
    (∀ t m b (i₀ : Fin n), μ.real {ω | idx t m b ω = i₀} = (n : ℝ)⁻¹) ∧
    (∀ t m, ∀ b < tildeB, Measurable[ℱ (dpsgdStepIdx M tildeB t m b + 1)] (idx t m b)) ∧
    (∀ t m, ∀ b < tildeB,
      ProbabilityTheory.Indep (MeasurableSpace.comap (idx t m b) ⊤)
        (ℱ (dpsgdStepIdx M tildeB t m b)) μ)

theorem assumption6SamplesIndepUniform_def
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M tildeB : ℕ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n) :
    Assumption6SamplesIndepUniform μ ℱ M tildeB idx =
      (ProbabilityTheory.iIndepFun (fun p : ℕ × Fin M × ℕ ↦ idx p.1 p.2.1 p.2.2) μ ∧
        (∀ t m b (i₀ : Fin n), μ.real {ω | idx t m b ω = i₀} = (n : ℝ)⁻¹) ∧
        (∀ t m, ∀ b < tildeB, Measurable[ℱ (dpsgdStepIdx M tildeB t m b + 1)] (idx t m b)) ∧
        (∀ t m, ∀ b < tildeB,
          ProbabilityTheory.Indep (MeasurableSpace.comap (idx t m b) ⊤)
            (ℱ (dpsgdStepIdx M tildeB t m b)) μ)) := by
  rfl

@[simp]
theorem assumption6SamplesIndepUniform_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {M tildeB : ℕ}
    {idx : ℕ → Fin M → ℕ → Ω → Fin n} :
    Assumption6SamplesIndepUniform μ ℱ M tildeB idx ↔
      ProbabilityTheory.iIndepFun (fun p : ℕ × Fin M × ℕ ↦ idx p.1 p.2.1 p.2.2) μ ∧
        (∀ t m b (i₀ : Fin n), μ.real {ω | idx t m b ω = i₀} = (n : ℝ)⁻¹) ∧
        (∀ t m, ∀ b < tildeB, Measurable[ℱ (dpsgdStepIdx M tildeB t m b + 1)] (idx t m b)) ∧
        (∀ t m, ∀ b < tildeB,
          ProbabilityTheory.Indep (MeasurableSpace.comap (idx t m b) ⊤)
            (ℱ (dpsgdStepIdx M tildeB t m b)) μ) := by
  rfl

end Assumptions

end Papers.arxiv_2210_02882
