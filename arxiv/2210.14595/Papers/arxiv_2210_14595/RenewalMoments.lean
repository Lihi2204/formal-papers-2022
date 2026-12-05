module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Lu, Yilin Mo, "Safe and Efficient
   Switching Mechanism Design for Uncertified Linear Controller", arXiv:2210.14595 (v1),
   https://arxiv.org/abs/2210.14595. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2210_14595.Safety

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Renewal-Block Independence, Block Noise Moments, and Transformed-State Tail Transfer

This module establishes prefix/interval independence for the renewal-block decomposition, second-
moment and distributional symmetry properties of the truncated block disturbance `blockNoise`, and
pathwise norm expansion and tail-bound transfer for the transformed system
$(\tilde{x}_j, \tilde{A}_j, \tilde{w}_j)$.

## Main declarations

- `Papers.«arxiv-2210.14595».indepFun_of_factors_range_Ico`: independence of a prefix-dependent
  functional (`s < k`) and a block-dependent functional (`s ∈ Finset.Ico k b`) under `iIndepFun`.
- `Papers.«arxiv-2210.14595».measurable_renewalIndex`,
  `Papers.«arxiv-2210.14595».measurable_transformedState`,
  `Papers.«arxiv-2210.14595».measurable_transformedMat`,
  `Papers.«arxiv-2210.14595».measurable_transformedNoise`: measurability of the renewal process.
- `Papers.«arxiv-2210.14595».integral_posDefVecNorm_blockNoise_sq`,
  `Papers.«arxiv-2210.14595».integral_posDefVecNorm_blockNoise_sq_le`,
  `Papers.«arxiv-2210.14595».blockNoise_symm`: second-moment and law-symmetry properties of
  `blockNoise`.
- `Papers.«arxiv-2210.14595».transformedState_norm_le_sum`,
  `Papers.«arxiv-2210.14595».indepFun_renewalBranch`,
  `Papers.«arxiv-2210.14595».transformedNoise_tail_le`: pathwise norm expansion, renewal-branch
  prefix/block independence, and transformed-noise tail preservation.

## Source correspondence

- `proof_opt.tex` (`\label{lemma:escape_prob}`, lines 94–126):
  `transformedState_norm_le_sum`, `transformedNoise_tail_le`.

## Formalization notes

None in the results proved here.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2210_14595

section PrefixIndependence

variable {n m : ℕ}

private lemma measurable_extend_finset (S : Finset ℕ) :
    Measurable (fun (u : S → EuclideanSpace ℝ (Fin n)) (s : ℕ) ↦
      if hs : s ∈ S then u ⟨s, hs⟩ else 0) := by
  classical
  refine measurable_pi_iff.mpr fun s ↦ ?_
  by_cases hs : s ∈ S
  · simp only [hs, ↓reduceDIte]
    exact measurable_pi_apply (⟨s, hs⟩ : S)
  · simp only [hs, ↓reduceDIte]
    exact measurable_const

/-- Under mutually independent noise vectors `w`, any measurable functional depending only on
`s < k` is independent of any measurable functional depending only on `s ∈ Finset.Ico k b`. -/
theorem indepFun_of_factors_range_Ico {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ) (k b : ℕ)
    {f : (ℕ → EuclideanSpace ℝ (Fin n)) → α} (hf : Measurable f)
    (hf_congr : ∀ w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n), (∀ s < k, w₁ s = w₂ s) → f w₁ = f w₂)
    {g : (ℕ → EuclideanSpace ℝ (Fin n)) → β} (hg : Measurable g)
    (hg_congr : ∀ w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ s ∈ Finset.Ico k b, w₁ s = w₂ s) → g w₁ = g w₂) :
    IndepFun (fun ω ↦ f (fun s ↦ w s ω)) (fun ω ↦ g (fun s ↦ w s ω)) μ := by
  classical
  let S : Finset ℕ := Finset.range k
  let T : Finset ℕ := Finset.Ico k b
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
    simp only [S, T, Finset.mem_range, Finset.mem_Ico] at hs₁ hs₂
    omega
  have hind := hw_indep.indepFun_finset S T hST hw_meas
  let φ : (S → EuclideanSpace ℝ (Fin n)) → α :=
    fun u ↦ f (fun s ↦ if hs : s ∈ S then u ⟨s, hs⟩ else 0)
  let ψ : (T → EuclideanSpace ℝ (Fin n)) → β :=
    fun v ↦ g (fun s ↦ if hs : s ∈ T then v ⟨s, hs⟩ else 0)
  have hφ : Measurable φ := hf.comp (measurable_extend_finset S)
  have hψ : Measurable ψ := hg.comp (measurable_extend_finset T)
  have hcomp := hind.comp hφ hψ
  have heq₁ : (φ ∘ fun ω (s : S) ↦ w s ω) = fun ω ↦ f (fun s ↦ w s ω) := by
    ext ω
    refine hf_congr _ _ fun s hs ↦ ?_
    have hsS : s ∈ S := Finset.mem_range.mpr hs
    simp [hsS]
  have heq₂ : (ψ ∘ fun ω (s : T) ↦ w s ω) = fun ω ↦ g (fun s ↦ w s ω) := by
    ext ω
    refine hg_congr _ _ fun s hs ↦ ?_
    have hsT : s ∈ T := hs
    simp [hsT]
  rwa [heq₁, heq₂] at hcomp

/-- `switchedCounter` at step `k` depends only on noise inputs `w s` for `s < k`. -/
theorem switchedCounter_congr_of_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hw : ∀ s < k, w₁ s = w₂ s) :
    switchedCounter A B K₁ K₀ M t w₁ k = switchedCounter A B K₁ K₀ M t w₂ k :=
  congrArg Prod.snd (switchedTrajectory_congr_of_lt A B K₁ K₀ M t hw)

/-- `switchedInput` at step `k` depends only on noise inputs `w s` for `s < k`. -/
theorem switchedInput_congr_of_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hw : ∀ s < k, w₁ s = w₂ s) :
    switchedInput A B K₁ K₀ M t w₁ k = switchedInput A B K₁ K₀ M t w₂ k := by
  simp only [switchedInput_def, switchedState_congr_of_lt A B K₁ K₀ M t hw,
    switchedCounter_congr_of_lt A B K₁ K₀ M t hw]

/-- `blockNoise A B K₀ w k r` depends only on `w s` for `s ∈ Finset.Ico k (k + r)`. -/
theorem blockNoise_congr_of_mem_Ico (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n)} {k r : ℕ}
    (hw : ∀ s ∈ Finset.Ico k (k + r), w₁ s = w₂ s) :
    blockNoise A B K₀ w₁ k r = blockNoise A B K₀ w₂ k r := by
  simp only [blockNoise_def]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hlt : τ < r := Finset.mem_range.mp hτ
  rw [hw (k + τ) (Finset.mem_Ico.mpr ⟨Nat.le_add_right k τ, by omega⟩)]

/-- General upper bound `renewalIndex ... j ≤ j * (t + 1)` valid for all `t : ℕ`. -/
theorem renewalIndex_le_mul_succ (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    renewalIndex A B K₁ K₀ M t w j ≤ j * (t + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [renewalIndex_succ]
    split_ifs
    · calc renewalIndex A B K₁ K₀ M t w j + 1
          ≤ j * (t + 1) + 1 := by omega
        _ ≤ (j + 1) * (t + 1) := by ring_nf; omega
    · calc renewalIndex A B K₁ K₀ M t w j + t
          ≤ j * (t + 1) + (t + 1) := by omega
        _ = (j + 1) * (t + 1) := by ring

/-- When `1 ≤ t`, the event `renewalIndex ... w j = k` depends only on `w s` for `s < k`. -/
theorem renewalIndex_eq_iff_of_eq_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n)} {j k : ℕ}
    (hw : ∀ s < k, w₁ s = w₂ s) :
    renewalIndex A B K₁ K₀ M t w₁ j = k ↔ renewalIndex A B K₁ K₀ M t w₂ j = k := by
  suffices h : ∀ (u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n)),
      (∀ s < k, u₁ s = u₂ s) →
      renewalIndex A B K₁ K₀ M t u₁ j = k → renewalIndex A B K₁ K₀ M t u₂ j = k from
    ⟨h w₁ w₂ hw, h w₂ w₁ fun s hs ↦ (hw s hs).symm⟩
  intro u₁ u₂ hu h1
  cases j with
  | zero => simpa using h1
  | succ j =>
    have hlt : renewalIndex A B K₁ K₀ M t u₁ j < renewalIndex A B K₁ K₀ M t u₁ (j + 1) :=
      renewalIndex_lt_succ A B K₁ K₀ M ht u₁ j
    rw [h1] at hlt
    have hi : renewalIndex A B K₁ K₀ M t u₁ j = renewalIndex A B K₁ K₀ M t u₂ j :=
      renewalIndex_eq_of_eq_lt A B K₁ K₀ M ht j fun s hs ↦ hu s (hs.trans hlt)
    have hx : switchedState A B K₁ K₀ M t u₁ (renewalIndex A B K₁ K₀ M t u₁ j) =
        switchedState A B K₁ K₀ M t u₂ (renewalIndex A B K₁ K₀ M t u₁ j) :=
      switchedState_congr_of_lt A B K₁ K₀ M t fun s hs ↦ hu s (hs.trans hlt)
    rw [renewalIndex_succ] at h1 ⊢
    rw [← hi, ← hx, h1]

/-- Measurability of `renewalIndex ... w j` on the noise path space. -/
theorem measurable_renewalIndex (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (j : ℕ) :
    Measurable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ renewalIndex A B K₁ K₀ M t w j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have hstep : ∀ k : ℕ, Measurable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦
        if ‖Matrix.toEuclideanLin (K₁ - K₀) (switchedState A B K₁ K₀ M t w k)‖ < M then
          k + 1
        else k + t) := by
      intro k
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_lt
        ((continuous_toEuclideanLin (K₁ - K₀)).norm.measurable.comp
          (measurable_switchedState A B K₁ K₀ M t k))
        measurable_const
    have hsum : (fun w ↦ renewalIndex A B K₁ K₀ M t w (j + 1)) =
        fun w ↦ ∑ k ∈ Finset.range (j * (t + 1) + 1),
          if k = renewalIndex A B K₁ K₀ M t w j then
            (if ‖Matrix.toEuclideanLin (K₁ - K₀) (switchedState A B K₁ K₀ M t w k)‖ < M then
              k + 1
            else k + t)
          else 0 := by
      ext w
      rw [renewalIndex_succ, Finset.sum_ite_eq' (Finset.range (j * (t + 1) + 1))
        (renewalIndex A B K₁ K₀ M t w j)
        (fun k ↦ if ‖Matrix.toEuclideanLin (K₁ - K₀) (switchedState A B K₁ K₀ M t w k)‖ < M then
          k + 1 else k + t)]
      have hmem : renewalIndex A B K₁ K₀ M t w j ∈ Finset.range (j * (t + 1) + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (renewalIndex_le_mul_succ A B K₁ K₀ M t w j))
      simp [hmem]
    rw [hsum]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact Measurable.ite (measurableSet_eq_fun measurable_const ih) (hstep k) measurable_const

/-- Measurability of `transformedState ... w j` on the noise path space. -/
theorem measurable_transformedState (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (j : ℕ) :
    Measurable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ transformedState A B K₁ K₀ M t w j) := by
  have hsum : (fun w ↦ transformedState A B K₁ K₀ M t w j) =
      fun w ↦ ∑ k ∈ Finset.range (j * (t + 1) + 1),
        if k = renewalIndex A B K₁ K₀ M t w j then switchedState A B K₁ K₀ M t w k else 0 := by
    funext w
    rw [transformedState_def, Finset.sum_ite_eq' (Finset.range (j * (t + 1) + 1))
      (renewalIndex A B K₁ K₀ M t w j) (fun k ↦ switchedState A B K₁ K₀ M t w k)]
    have hmem : renewalIndex A B K₁ K₀ M t w j ∈ Finset.range (j * (t + 1) + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (renewalIndex_le_mul_succ A B K₁ K₀ M t w j))
    simp [hmem]
  rw [hsum]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact Measurable.ite
    (measurableSet_eq_fun measurable_const (measurable_renewalIndex A B K₁ K₀ M t j))
    (measurable_switchedState A B K₁ K₀ M t k) measurable_const

/-- Measurability of `transformedMat ... w j` on the noise path space. -/
theorem measurable_transformedMat (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (j : ℕ) :
    Measurable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ transformedMat A B K₁ K₀ M t w j) := by
  have heq : (fun w ↦ transformedMat A B K₁ K₀ M t w j) =
      fun w ↦ if ‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t w j)‖ < M then
        A + B * K₁ else (A + B * K₀) ^ t := funext fun w ↦ transformedMat_def A B K₁ K₀ M t w j
  rw [heq]
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt
    ((continuous_toEuclideanLin (K₁ - K₀)).norm.measurable.comp
      (measurable_transformedState A B K₁ K₀ M t j))
    measurable_const

/-- Measurability of `transformedNoise ... w j` on the noise path space. -/
theorem measurable_transformedNoise (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (j : ℕ) :
    Measurable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ transformedNoise A B K₁ K₀ M t w j) := by
  have hsum : (fun w ↦ transformedNoise A B K₁ K₀ M t w j) =
      fun w ↦ ∑ k ∈ Finset.range (j * (t + 1) + 1),
        if k = renewalIndex A B K₁ K₀ M t w j then
          (if ‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t w j)‖ < M then
            w k
          else blockNoise A B K₀ w k t)
        else 0 := by
    funext w
    rw [transformedNoise_def, Finset.sum_ite_eq' (Finset.range (j * (t + 1) + 1))
      (renewalIndex A B K₁ K₀ M t w j)
      (fun k ↦ if ‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t w j)‖ < M then
        w k else blockNoise A B K₀ w k t)]
    have hmem : renewalIndex A B K₁ K₀ M t w j ∈ Finset.range (j * (t + 1) + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (renewalIndex_le_mul_succ A B K₁ K₀ M t w j))
    simp [hmem]
  rw [hsum]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hcond : MeasurableSet {w : ℕ → EuclideanSpace ℝ (Fin n) |
      ‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t w j)‖ < M} :=
    measurableSet_lt
      ((continuous_toEuclideanLin (K₁ - K₀)).norm.measurable.comp
        (measurable_transformedState A B K₁ K₀ M t j))
      measurable_const
  exact Measurable.ite
    (measurableSet_eq_fun measurable_const (measurable_renewalIndex A B K₁ K₀ M t j))
    (Measurable.ite hcond (measurable_pi_apply k) (measurable_blockNoise A B K₀ k t))
    measurable_const

end PrefixIndependence

section BlockNoiseProperties

variable {n m : ℕ}

/-- `MemLp` propagation to `blockNoise` for any `p : ℝ≥0∞`. -/
theorem memLp_blockNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {p : ℝ≥0∞}
    (hw_mem : ∀ k, MemLp (w k) p μ) (k r : ℕ) :
    MemLp (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k r) p μ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have heq : (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k (r + 1)) =
        fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K₀)
          (blockNoise A B K₀ (fun s ↦ w s ω) k r) + w (k + r) ω := by
      ext ω
      rw [blockNoise_succ, Matrix.toEuclideanCLM_apply]
    rw [heq]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K₀)).comp_memLp' ih).add (hw_mem (k + r))

/-- Zero-mean noise implies `blockNoise` has expectation `0`. -/
theorem integral_blockNoise_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hw_int : ∀ k, Integrable (w k) μ) (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0) (k r : ℕ) :
    ∫ ω, blockNoise A B K₀ (fun s ↦ w s ω) k r ∂μ = 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hmem : ∀ s, MemLp (w s) 1 μ := fun s ↦ memLp_one_iff_integrable.mpr (hw_int s)
    have hbn_int : Integrable (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k r) μ :=
      memLp_one_iff_integrable.mp (memLp_blockNoise A B K₀ hmem k r)
    have h1 : Integrable (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K₀)
        (blockNoise A B K₀ (fun s ↦ w s ω) k r)) μ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K₀)).integrable_comp hbn_int
    have heq : (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k (r + 1)) =
        fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K₀)
          (blockNoise A B K₀ (fun s ↦ w s ω) k r) + w (k + r) ω := by
      ext ω
      rw [blockNoise_succ, Matrix.toEuclideanCLM_apply]
    rw [heq, integral_add h1 (hw_int (k + r)),
      ContinuousLinearMap.integral_comp_comm _ hbn_int, ih, map_zero, hw_mean (k + r), add_zero]

/-- Exact second-moment trace identity for `blockNoise`:
`E[‖blockNoise w k r‖_P^2] = tr(blockNoiseCov A B K₀ W r * P)`. -/
theorem integral_posDefVecNorm_blockNoise_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) {P W : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hw_indep : iIndepFun w μ) (hw_mem : ∀ k, MemLp (w k) 2 μ)
    (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = W) (k r : ℕ) :
    ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k r) ^ 2 ∂μ =
      (blockNoiseCov A B K₀ W r * P).trace := by
  let A₀ : Matrix (Fin n) (Fin n) ℝ := A + B * K₀
  let L : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun τ ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P * A₀ ^ (r - 1 - τ))
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun τ ω ↦ L τ (w (k + τ) ω)
  have hY_mem : ∀ τ, MemLp (Y τ) 2 μ := fun τ ↦ (L τ).comp_memLp' (hw_mem (k + τ))
  have hY_mean : ∀ τ, ∫ ω, Y τ ω ∂μ = 0 := fun τ ↦ by
    change ∫ ω, L τ (w (k + τ) ω) ∂μ = 0
    rw [ContinuousLinearMap.integral_comp_comm _ ((hw_mem (k + τ)).integrable one_le_two),
      hw_mean (k + τ), map_zero]
  have hpt : ∀ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k r) ^ 2 =
      ∑ τ ∈ Finset.range r, ‖Y τ ω‖ ^ 2 +
        ∑ τ₁ ∈ Finset.range r, ∑ τ₂ ∈ Finset.range r,
          if τ₁ = τ₂ then 0 else ⟪Y τ₁ ω, Y τ₂ ω⟫_ℝ := by
    intro ω
    have hsum : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)
        (blockNoise A B K₀ (fun s ↦ w s ω) k r) = ∑ τ ∈ Finset.range r, Y τ ω := by
      rw [blockNoise_def, map_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      dsimp [Y, L, A₀]
      rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply]
    rw [posDefVecNorm_def, hsum, ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ₁ hτ₁ ↦ ?_
    have hdiag : (∑ i ∈ Finset.range r, if τ₁ = i then ⟪Y τ₁ ω, Y i ω⟫_ℝ else 0) =
        ‖Y τ₁ ω‖ ^ 2 := by
      have hite : ∀ i, (if τ₁ = i then ⟪Y τ₁ ω, Y i ω⟫_ℝ else 0) =
          (if i = τ₁ then ⟪Y τ₁ ω, Y i ω⟫_ℝ else 0) := fun i ↦ by
        simp only [eq_comm]
      simp_rw [hite]
      rw [Finset.sum_ite_eq' (Finset.range r) τ₁ (fun i ↦ ⟪Y τ₁ ω, Y i ω⟫_ℝ),
        real_inner_self_eq_norm_sq]
      simp [hτ₁]
    have hsplit : (∑ i ∈ Finset.range r, ⟪Y τ₁ ω, Y i ω⟫_ℝ) =
        (∑ i ∈ Finset.range r, if τ₁ = i then ⟪Y τ₁ ω, Y i ω⟫_ℝ else 0) +
          ∑ i ∈ Finset.range r, if τ₁ = i then 0 else ⟪Y τ₁ ω, Y i ω⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hsplit, hdiag]
  have hint_sq : ∀ τ ∈ Finset.range r, Integrable (fun ω ↦ ‖Y τ ω‖ ^ 2) μ :=
    fun τ _ ↦ (hY_mem τ).norm.integrable_sq
  have hint_cross : ∀ τ₁ ∈ Finset.range r, ∀ τ₂ ∈ Finset.range r,
      Integrable (fun ω ↦ if τ₁ = τ₂ then 0 else ⟪Y τ₁ ω, Y τ₂ ω⟫_ℝ) μ := by
    intro τ₁ _ τ₂ _
    by_cases heq : τ₁ = τ₂
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      exact ((hY_mem τ₁).norm.integrable_mul (hY_mem τ₂).norm).mono'
        ((hY_mem τ₁).aestronglyMeasurable.inner (hY_mem τ₂).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm _ _)
  have hcross_zero : ∀ τ₁ ∈ Finset.range r, ∀ τ₂ ∈ Finset.range r,
      ∫ ω, (if τ₁ = τ₂ then 0 else ⟪Y τ₁ ω, Y τ₂ ω⟫_ℝ) ∂μ = 0 := by
    intro τ₁ _ τ₂ _
    by_cases heq : τ₁ = τ₂
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      have hind : IndepFun (Y τ₁) (Y τ₂) μ :=
        (hw_indep.indepFun (by omega : k + τ₁ ≠ k + τ₂)).comp
          (L τ₁).continuous.measurable (L τ₂).continuous.measurable
      have hbil := hind.integral_bilin ((hY_mem τ₁).integrable one_le_two)
        ((hY_mem τ₂).integrable one_le_two) (innerSL ℝ)
      change ∫ ω, (innerSL ℝ) (Y τ₁ ω) (Y τ₂ ω) ∂μ = 0
      rw [hbil, hY_mean τ₁, hY_mean τ₂, map_zero]
  have hsqrt_symm : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq]
  have hsqrt_sq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hterm : ∀ τ ∈ Finset.range r,
      ∫ ω, ‖Y τ ω‖ ^ 2 ∂μ = ((A₀ ^ (r - 1 - τ) * W * (A₀ ^ (r - 1 - τ))ᵀ) * P).trace := by
    intro τ _
    let M : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt P * A₀ ^ (r - 1 - τ)
    have hY_eq : (fun ω ↦ ‖Y τ ω‖ ^ 2) = fun ω ↦ ‖M.toEuclideanLin (w (k + τ) ω)‖ ^ 2 := by
      ext ω
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P * A₀ ^ (r - 1 - τ)) (w (k + τ) ω)‖ ^ 2 =
        _
      rw [Matrix.toEuclideanCLM_apply]
    have hsec : ProbabilityTheory.secondMomentMatrix μ (w (k + τ)) = W := by
      rw [ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer (hw_mem (k + τ)),
        hw_cov (k + τ), hw_mean (k + τ)]
      ext i j; simp
    rw [hY_eq, ProbabilityTheory.integral_norm_mulVec_sq (hw_mem (k + τ)) M, hsec]
    have hMt : Mᵀ * M = (A₀ ^ (r - 1 - τ))ᵀ * P * (A₀ ^ (r - 1 - τ)) := by
      dsimp [M]
      rw [Matrix.transpose_mul, hsqrt_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt P),
        hsqrt_sq, Matrix.mul_assoc]
    rw [hMt]
    calc (((A₀ ^ (r - 1 - τ))ᵀ * P * A₀ ^ (r - 1 - τ)) * W).trace
        = (W * ((A₀ ^ (r - 1 - τ))ᵀ * P * A₀ ^ (r - 1 - τ))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (A₀ ^ (r - 1 - τ) * (W * ((A₀ ^ (r - 1 - τ))ᵀ * P))).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (A₀ ^ (r - 1 - τ) * W * (A₀ ^ (r - 1 - τ))ᵀ * P).trace := by
            simp only [Matrix.mul_assoc]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (integrable_finsetSum _ hint_sq)
      (integrable_finsetSum _ fun τ₁ hτ₁ ↦ integrable_finsetSum _ (hint_cross τ₁ hτ₁)),
    integral_finsetSum _ hint_sq,
    integral_finsetSum _ fun τ₁ hτ₁ ↦ integrable_finsetSum _ (hint_cross τ₁ hτ₁)]
  have hzero_sum : (∑ τ₁ ∈ Finset.range r, ∫ ω, ∑ τ₂ ∈ Finset.range r,
      (if τ₁ = τ₂ then 0 else ⟪Y τ₁ ω, Y τ₂ ω⟫_ℝ) ∂μ) = 0 := by
    refine Finset.sum_eq_zero fun τ₁ hτ₁ ↦ ?_
    rw [integral_finsetSum _ (hint_cross τ₁ hτ₁)]
    exact Finset.sum_eq_zero (hcross_zero τ₁ hτ₁)
  rw [hzero_sum, add_zero, Finset.sum_congr rfl hterm]
  have hrefl : (∑ τ ∈ Finset.range r, ((A₀ ^ (r - 1 - τ) * W * (A₀ ^ (r - 1 - τ))ᵀ) * P).trace) =
      ∑ s ∈ Finset.range r, ((A₀ ^ s * W * (A₀ ^ s)ᵀ) * P).trace := by
    simpa using Finset.sum_range_reflect (fun s ↦ ((A₀ ^ s * W * (A₀ ^ s)ᵀ) * P).trace) r
  rw [hrefl, blockNoiseCov_def, Finset.sum_mul, Matrix.trace_sum]

/-- Steady-state upper bound `E[‖blockNoise w k r‖_P^2] ≤ tr(steadyStateNoiseCov A B K₀ W * P)`. -/
theorem integral_posDefVecNorm_blockNoise_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) {P W : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (hW : W.PosSemidef) (hstab : (A + B * K₀).IsSchurStable)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hw_indep : iIndepFun w μ) (hw_mem : ∀ k, MemLp (w k) 2 μ)
    (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = W) (k r : ℕ) :
    ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k r) ^ 2 ∂μ ≤
      (steadyStateNoiseCov A B K₀ W * P).trace := by
  rw [integral_posDefVecNorm_blockNoise_sq A B K₀ hP hw_indep hw_mem hw_mean hw_cov k r]
  exact trace_mul_le_of_posSemidef_sub
    (posSemidef_steadyStateNoiseCov_sub_blockNoiseCov hstab hW r) hP

/-- Distributional symmetry of `blockNoise` under independent symmetric noise vectors. -/
theorem blockNoise_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_symm : ∀ k, μ.map (fun ω ↦ -w k ω) = μ.map (w k)) (k r : ℕ) :
    μ.map (fun ω ↦ -blockNoise A B K₀ (fun s ↦ w s ω) k r) =
      μ.map (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k r) := by
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  induction r with
  | zero => simp
  | succ r ih =>
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K₀)
    let X : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      L (blockNoise A B K₀ (fun s ↦ w s ω) k r)
    let Y : Ω → EuclideanSpace ℝ (Fin n) := w (k + r)
    have hm_pos : Measurable (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k r) := by
      simp only [blockNoise_def]
      exact Finset.measurable_sum _ fun τ _ ↦ (measurable_toEuclideanLin _).comp (hw_meas (k + τ))
    have hm_neg : Measurable (fun ω ↦ -blockNoise A B K₀ (fun s ↦ w s ω) k r) :=
      measurable_neg.comp hm_pos
    have hX_meas : Measurable X := L.continuous.measurable.comp hm_pos
    have hY_meas : Measurable Y := hw_meas (k + r)
    have hX_symm : μ.map (fun ω ↦ -X ω) = μ.map X := by
      have h1 : (fun ω ↦ -X ω) = L ∘ (fun ω ↦ -blockNoise A B K₀ (fun s ↦ w s ω) k r) := by
        ext ω; simp [X]
      have h2 : X = L ∘ (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k r) := rfl
      rw [h1, h2, ← Measure.map_map L.continuous.measurable hm_neg,
        ← Measure.map_map L.continuous.measurable hm_pos, ih]
    have hXY : IndepFun X Y μ := by
      refine indepFun_of_factors_range_Ico hw_meas hw_indep (k + r) (k + r + 1)
        (f := fun u ↦ L (blockNoise A B K₀ u k r))
        (L.continuous.measurable.comp (measurable_blockNoise A B K₀ k r))
        (fun u₁ u₂ hu ↦ congrArg L (blockNoise_congr_of_mem_Ico A B K₀ fun s hs ↦
          hu s (Finset.mem_Ico.mp hs).2))
        (g := fun u ↦ u (k + r)) (measurable_pi_apply (k + r))
        (fun u₁ u₂ hu ↦ hu (k + r) (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self _⟩))
    have hXY_neg : IndepFun (fun ω ↦ -X ω) (fun ω ↦ -Y ω) μ :=
      hXY.comp measurable_neg measurable_neg
    have hprod_pos : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
      (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable).mp hXY
    have hprod_neg : μ.map (fun ω ↦ (-X ω, -Y ω)) =
        (μ.map (fun ω ↦ -X ω)).prod (μ.map (fun ω ↦ -Y ω)) :=
      (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_neg.comp hX_meas).aemeasurable
        (measurable_neg.comp hY_meas).aemeasurable).mp hXY_neg
    have hadd_pos : μ.map (fun ω ↦ X ω + Y ω) =
        ((μ.map X).prod (μ.map Y)).map
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) := by
      rw [← hprod_pos, Measure.map_map measurable_add (hX_meas.prodMk hY_meas)]
      rfl
    have hadd_neg : μ.map (fun ω ↦ -X ω + -Y ω) =
        ((μ.map X).prod (μ.map Y)).map
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) := by
      have hneg_prod : Measurable (fun ω ↦ (-X ω, -Y ω)) := hX_meas.neg.prodMk hY_meas.neg
      rw [← hX_symm, ← hw_symm (k + r), ← hprod_neg, Measure.map_map measurable_add hneg_prod]
      rfl
    have heq_neg : (fun ω ↦ -blockNoise A B K₀ (fun s ↦ w s ω) k (r + 1)) =
        fun ω ↦ -X ω + -Y ω := by
      ext ω
      rw [blockNoise_succ, neg_add]
      rfl
    have heq_pos : (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k (r + 1)) =
        fun ω ↦ X ω + Y ω := by
      ext ω
      rw [blockNoise_succ]
      rfl
    rw [heq_neg, heq_pos, hadd_neg, hadd_pos]

end BlockNoiseProperties

section TransformedNormAndTail

variable {n m : ℕ}

/-- Pathwise weighted-norm expansion of the transformed state sequence (`proof_opt.tex`,
line 107):
$$\|\tilde{x}_j\|_P \le \sum_{s=0}^{j-1} \rho^{(j-1-s)/2} \|\tilde{w}_s\|_P.$$ -/
theorem transformedState_norm_le_sum (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    {t : ℕ} (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (M : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    posDefVecNorm P (transformedState A B K₁ K₀ M t w j) ≤
      ∑ s ∈ Finset.range j,
        (ρ ^ (1 / 2 : ℝ)) ^ (j - 1 - s) *
          posDefVecNorm P (transformedNoise A B K₁ K₀ M t w s) := by
  set σ : ℝ := ρ ^ (1 / 2 : ℝ)
  set x : ℕ → EuclideanSpace ℝ (Fin n) := transformedState A B K₁ K₀ M t w
  set wtilde : ℕ → EuclideanSpace ℝ (Fin n) := transformedNoise A B K₁ K₀ M t w
  have hσ_nn : 0 ≤ σ := Real.rpow_nonneg hρ_pos.le _
  have hσ_sq : σ ^ 2 = ρ := by
    dsimp [σ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    norm_num
  induction j with
  | zero =>
    have hx0 : x 0 = 0 := transformedState_zero A B K₁ K₀ M t w
    simp [hx0]
  | succ j ih =>
    have hstep_j : ∀ v : EuclideanSpace ℝ (Fin n),
        posDefVecNorm P (Matrix.toEuclideanLin (transformedMat A B K₁ K₀ M t w j) v) ≤
          σ * posDefVecNorm P v := by
      intro v
      have hsq : posDefVecNorm P
          (Matrix.toEuclideanLin (transformedMat A B K₁ K₀ M t w j) v) ^ 2 ≤
          (σ * posDefVecNorm P v) ^ 2 := by
        rw [mul_pow, hσ_sq, transformedMat_def]
        split_ifs
        · exact posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub hP hdec_K₁ v
        · exact posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub hP hdec_K₀t v
      exact le_of_sq_le_sq hsq (mul_nonneg hσ_nn (posDefVecNorm_nonneg P v))
    have hx_succ : x (j + 1) =
        Matrix.toEuclideanLin (transformedMat A B K₁ K₀ M t w j) (x j) + wtilde j :=
      transformedState_succ A B K₁ K₀ M t w j
    calc posDefVecNorm P (x (j + 1))
        = posDefVecNorm P
            (Matrix.toEuclideanLin (transformedMat A B K₁ K₀ M t w j) (x j) + wtilde j) := by
          rw [hx_succ]
      _ ≤ posDefVecNorm P
            (Matrix.toEuclideanLin (transformedMat A B K₁ K₀ M t w j) (x j)) +
            posDefVecNorm P (wtilde j) :=
          posDefVecNorm_add_le P _ _
      _ ≤ σ * posDefVecNorm P (x j) + posDefVecNorm P (wtilde j) := by
          gcongr
          exact hstep_j (x j)
      _ ≤ σ * (∑ s ∈ Finset.range j, σ ^ (j - 1 - s) * posDefVecNorm P (wtilde s)) +
            posDefVecNorm P (wtilde j) := by
          gcongr
      _ = ∑ s ∈ Finset.range (j + 1), σ ^ (j + 1 - 1 - s) * posDefVecNorm P (wtilde s) := by
          rw [Finset.sum_range_succ, Finset.mul_sum]
          simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hlt : s < j := Finset.mem_range.mp hs
          rw [← mul_assoc, ← pow_succ', show j - 1 - s + 1 = j - s by omega]

private lemma measureReal_inter_eq_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hind : IndepFun (A.indicator (fun _ ↦ (1 : ℝ))) (B.indicator (fun _ ↦ (1 : ℝ))) μ) :
    μ.real (A ∩ B) = μ.real A * μ.real B := by
  have hintA : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ := (integrable_const 1).indicator hA
  have hintB : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ := (integrable_const 1).indicator hB
  have hprod : (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * B.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  have heq : μ.real (A ∩ B) = ∫ ω, (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
    (integral_indicator_one (hA.inter hB)).symm
  rw [heq, hprod,
    hind.integral_fun_mul_eq_mul_integral hintA.aestronglyMeasurable hintB.aestronglyMeasurable,
    show ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real A from integral_indicator_one hA,
    show ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real B from integral_indicator_one hB]

/-- Event predicate that renewal index `s` equals `k` and does not trigger fallback. -/
def renewalNoFallbackPred (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t s k : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  renewalIndex A B K₁ K₀ M t u s = k ∧
    ‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t u s)‖ < M

/-- Event predicate that renewal index `s` equals `k` and triggers fallback. -/
def renewalFallbackPred (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t s k : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  renewalIndex A B K₁ K₀ M t u s = k ∧
    ¬‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t u s)‖ < M

/-- Measurability of `renewalNoFallbackPred` on the path space. -/
theorem measurableSet_renewalNoFallbackPred (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t s k : ℕ) :
    MeasurableSet {u : ℕ → EuclideanSpace ℝ (Fin n) | renewalNoFallbackPred A B K₁ K₀ M t s k u} :=
  (measurableSet_eq_fun (measurable_renewalIndex A B K₁ K₀ M t s) measurable_const).inter
    (measurableSet_lt
      ((continuous_toEuclideanLin (K₁ - K₀)).norm.measurable.comp
        (measurable_transformedState A B K₁ K₀ M t s))
      measurable_const)

/-- Measurability of `renewalFallbackPred` on the path space. -/
theorem measurableSet_renewalFallbackPred (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t s k : ℕ) :
    MeasurableSet {u : ℕ → EuclideanSpace ℝ (Fin n) | renewalFallbackPred A B K₁ K₀ M t s k u} :=
  (measurableSet_eq_fun (measurable_renewalIndex A B K₁ K₀ M t s) measurable_const).inter
    (measurableSet_lt
      ((continuous_toEuclideanLin (K₁ - K₀)).norm.measurable.comp
        (measurable_transformedState A B K₁ K₀ M t s))
      measurable_const).compl

/-- Prefix invariance (`q < k`) of `renewalNoFallbackPred`. -/
theorem renewalNoFallbackPred_congr (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (s k : ℕ) {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hu : ∀ q < k, u₁ q = u₂ q) :
    renewalNoFallbackPred A B K₁ K₀ M t s k u₁ ↔ renewalNoFallbackPred A B K₁ K₀ M t s k u₂ := by
  have hidx := renewalIndex_eq_iff_of_eq_lt A B K₁ K₀ M ht (j := s) (k := k) hu
  constructor
  · rintro ⟨h1, hlt⟩
    have h2 := hidx.mp h1
    have hx : transformedState A B K₁ K₀ M t u₁ s = transformedState A B K₁ K₀ M t u₂ s := by
      simp only [transformedState_def, h1, h2]
      exact switchedState_congr_of_lt A B K₁ K₀ M t hu
    exact ⟨h2, hx ▸ hlt⟩
  · rintro ⟨h2, hlt⟩
    have h1 := hidx.mpr h2
    have hx : transformedState A B K₁ K₀ M t u₁ s = transformedState A B K₁ K₀ M t u₂ s := by
      simp only [transformedState_def, h1, h2]
      exact switchedState_congr_of_lt A B K₁ K₀ M t hu
    exact ⟨h1, hx.symm ▸ hlt⟩

/-- Prefix invariance (`q < k`) of `renewalFallbackPred`. -/
theorem renewalFallbackPred_congr (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (s k : ℕ) {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hu : ∀ q < k, u₁ q = u₂ q) :
    renewalFallbackPred A B K₁ K₀ M t s k u₁ ↔ renewalFallbackPred A B K₁ K₀ M t s k u₂ := by
  have hidx := renewalIndex_eq_iff_of_eq_lt A B K₁ K₀ M ht (j := s) (k := k) hu
  constructor
  · rintro ⟨h1, hge⟩
    have h2 := hidx.mp h1
    have hx : transformedState A B K₁ K₀ M t u₁ s = transformedState A B K₁ K₀ M t u₂ s := by
      simp only [transformedState_def, h1, h2]
      exact switchedState_congr_of_lt A B K₁ K₀ M t hu
    exact ⟨h2, hx ▸ hge⟩
  · rintro ⟨h2, hge⟩
    have h1 := hidx.mpr h2
    have hx : transformedState A B K₁ K₀ M t u₁ s = transformedState A B K₁ K₀ M t u₂ s := by
      simp only [transformedState_def, h1, h2]
      exact switchedState_congr_of_lt A B K₁ K₀ M t hu
    exact ⟨h1, hx.symm ▸ hge⟩

/-- Independence between a renewal-branch prefix functional (`q < k`) and a future block
functional (`q ∈ Finset.Ico k b`). -/
theorem indepFun_renewalBranch {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ} (ht : 1 ≤ t)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (s k b : ℕ) (isFallback : Bool)
    [DecidablePred fun u ↦ if isFallback then renewalFallbackPred A B K₁ K₀ M t s k u
      else renewalNoFallbackPred A B K₁ K₀ M t s k u]
    {f : (ℕ → EuclideanSpace ℝ (Fin n)) → α} (hf_meas : Measurable f)
    (hf_congr : ∀ u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ q < k, u₁ q = u₂ q) →
      (if isFallback then renewalFallbackPred A B K₁ K₀ M t s k u₁
        else renewalNoFallbackPred A B K₁ K₀ M t s k u₁) →
      f u₁ = f u₂)
    {g : (ℕ → EuclideanSpace ℝ (Fin n)) → β} (hg_meas : Measurable g)
    (hg_congr : ∀ u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ q ∈ Finset.Ico k b, u₁ q = u₂ q) → g u₁ = g u₂) (z₀ : α) :
    IndepFun
      (fun ω ↦ if (if isFallback then renewalFallbackPred A B K₁ K₀ M t s k (fun u ↦ w u ω)
          else renewalNoFallbackPred A B K₁ K₀ M t s k (fun u ↦ w u ω)) then
        f (fun u ↦ w u ω) else z₀)
      (fun ω ↦ g (fun u ↦ w u ω)) μ := by
  let P : (ℕ → EuclideanSpace ℝ (Fin n)) → Prop := fun u ↦
    if isFallback then renewalFallbackPred A B K₁ K₀ M t s k u
    else renewalNoFallbackPred A B K₁ K₀ M t s k u
  have hP_meas : MeasurableSet {u | P u} := by
    cases isFallback
    · simpa [P] using measurableSet_renewalNoFallbackPred A B K₁ K₀ M t s k
    · simpa [P] using measurableSet_renewalFallbackPred A B K₁ K₀ M t s k
  have hP_iff : ∀ u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ q < k, u₁ q = u₂ q) → (P u₁ ↔ P u₂) := fun u₁ u₂ hu ↦ by
    cases isFallback
    · simpa [P] using renewalNoFallbackPred_congr A B K₁ K₀ M ht s k hu
    · simpa [P] using renewalFallbackPred_congr A B K₁ K₀ M ht s k hu
  refine indepFun_of_factors_range_Ico hw_meas hw_indep k b
    (f := fun u ↦ if P u then f u else z₀)
    (Measurable.ite hP_meas hf_meas measurable_const)
    (fun u₁ u₂ hu ↦ by
      have hiff := hP_iff u₁ u₂ hu
      by_cases h1 : P u₁
      · have h2 := hiff.mp h1
        have hf12 := hf_congr u₁ u₂ hu (by simpa [P] using h1)
        simp [h1, h2, hf12]
      · have h2 : ¬P u₂ := fun x ↦ h1 (hiff.mpr x)
        simp [h1, h2])
    hg_meas hg_congr

/-- Tail bound transfer to the transformed noise $\tilde{w}_s$: if both $w_k$ and `blockNoise w k t`
satisfy $\mathbb{P}(\|\cdot\|_P \ge b) \le B_{\mathrm{tail}}$ for all $k$, then
$\mathbb{P}(\|\tilde{w}_s\|_P \ge b) \le B_{\mathrm{tail}}$ for every $s \in \mathbb{N}$. -/
theorem transformedNoise_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) {b B_tail : ℝ}
    (hw_tail : ∀ k, μ.real {ω | b ≤ posDefVecNorm P (w k ω)} ≤ B_tail)
    (hbn_tail : ∀ k,
      μ.real {ω | b ≤ posDefVecNorm P (blockNoise A B K₀ (fun u ↦ w u ω) k t)} ≤ B_tail)
    (s : ℕ) :
    μ.real {ω | b ≤ posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun u ↦ w u ω) s)} ≤
      B_tail := by
  classical
  have hw_path : Measurable (fun ω : Ω ↦ (fun u : ℕ ↦ w u ω)) := measurable_pi_iff.mpr hw_meas
  let N : ℕ := s * (t + 1) + 1
  let A₀ : ℕ → Set Ω := fun k ↦
    (fun ω u ↦ w u ω) ⁻¹' {u | renewalNoFallbackPred A B K₁ K₀ M t s k u}
  let A₁ : ℕ → Set Ω := fun k ↦
    (fun ω u ↦ w u ω) ⁻¹' {u | renewalFallbackPred A B K₁ K₀ M t s k u}
  have hA₀_meas : ∀ k, MeasurableSet (A₀ k) := fun k ↦
    (measurableSet_renewalNoFallbackPred A B K₁ K₀ M t s k).preimage hw_path
  have hA₁_meas : ∀ k, MeasurableSet (A₁ k) := fun k ↦
    (measurableSet_renewalFallbackPred A B K₁ K₀ M t s k).preimage hw_path
  let B₀ : ℕ → Set Ω := fun k ↦ {ω | b ≤ posDefVecNorm P (w k ω)}
  let B₁ : ℕ → Set Ω := fun k ↦
    {ω | b ≤ posDefVecNorm P (blockNoise A B K₀ (fun u ↦ w u ω) k t)}
  have hnorm_p_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P y) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.norm.measurable
  have hB₀_meas : ∀ k, MeasurableSet (B₀ k) := fun k ↦
    measurableSet_le measurable_const (hnorm_p_meas.comp (hw_meas k))
  have hB₁_meas : ∀ k, MeasurableSet (B₁ k) := fun k ↦
    measurableSet_le measurable_const
      ((hnorm_p_meas.comp (measurable_blockNoise A B K₀ k t)).comp hw_path)
  let T : Set Ω :=
    {ω | b ≤ posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun u ↦ w u ω) s)}
  have hT_meas : MeasurableSet T :=
    measurableSet_le measurable_const
      ((hnorm_p_meas.comp (measurable_transformedNoise A B K₁ K₀ M t s)).comp hw_path)
  have hpart_one : (fun _ : Ω ↦ (1 : ℝ)) =
      fun ω ↦ ∑ k ∈ Finset.range N,
        ((A₀ k).indicator (fun _ ↦ (1 : ℝ)) ω + (A₁ k).indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω
    let k₀ := renewalIndex A B K₁ K₀ M t (fun u ↦ w u ω) s
    have hk₀_mem : k₀ ∈ Finset.range N :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (renewalIndex_le_mul_succ A B K₁ K₀ M t _ s))
    symm
    rw [Finset.sum_eq_single k₀]
    · by_cases hlt : ‖Matrix.toEuclideanLin (K₁ - K₀)
          (transformedState A B K₁ K₀ M t (fun u ↦ w u ω) s)‖ < M
      · have h0 : ω ∈ A₀ k₀ := ⟨rfl, hlt⟩
        have h1 : ω ∉ A₁ k₀ := fun h ↦ h.2 hlt
        simp [h0, h1]
      · have h0 : ω ∉ A₀ k₀ := fun h ↦ hlt h.2
        have h1 : ω ∈ A₁ k₀ := ⟨rfl, hlt⟩
        simp [h0, h1]
    · intro k _ hne
      have h0 : ω ∉ A₀ k := fun h ↦ hne h.1.symm
      have h1 : ω ∉ A₁ k := fun h ↦ hne h.1.symm
      simp [h0, h1]
    · intro hnot; exact (hnot hk₀_mem).elim
  have hpart_T : T.indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ ∑ k ∈ Finset.range N,
        ((A₀ k ∩ B₀ k).indicator (fun _ ↦ (1 : ℝ)) ω +
          (A₁ k ∩ B₁ k).indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω
    let k₀ := renewalIndex A B K₁ K₀ M t (fun u ↦ w u ω) s
    have hk₀_mem : k₀ ∈ Finset.range N :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (renewalIndex_le_mul_succ A B K₁ K₀ M t _ s))
    symm
    rw [Finset.sum_eq_single k₀]
    · by_cases hlt : ‖Matrix.toEuclideanLin (K₁ - K₀)
          (transformedState A B K₁ K₀ M t (fun u ↦ w u ω) s)‖ < M
      · have h0 : ω ∈ A₀ k₀ := ⟨rfl, hlt⟩
        have h1 : ω ∉ A₁ k₀ := fun h ↦ h.2 hlt
        have hw_eq : transformedNoise A B K₁ K₀ M t (fun u ↦ w u ω) s = w k₀ ω := by
          rw [transformedNoise_def, ite_eq_left hlt]
        have hT_iff : ω ∈ T ↔ ω ∈ B₀ k₀ := by simp [T, B₀, hw_eq]
        by_cases hB : ω ∈ B₀ k₀
        · have hT : ω ∈ T := hT_iff.mpr hB
          simp [hT, h0, h1, hB]
        · have hT : ω ∉ T := fun h ↦ hB (hT_iff.mp h)
          simp [hT, h0, h1, hB]
      · have h0 : ω ∉ A₀ k₀ := fun h ↦ hlt h.2
        have h1 : ω ∈ A₁ k₀ := ⟨rfl, hlt⟩
        have hw_eq : transformedNoise A B K₁ K₀ M t (fun u ↦ w u ω) s =
            blockNoise A B K₀ (fun u ↦ w u ω) k₀ t := by
          rw [transformedNoise_def, ite_eq_right hlt]
        have hT_iff : ω ∈ T ↔ ω ∈ B₁ k₀ := by simp [T, B₁, hw_eq]
        by_cases hB : ω ∈ B₁ k₀
        · have hT : ω ∈ T := hT_iff.mpr hB
          simp [hT, h0, h1, hB]
        · have hT : ω ∉ T := fun h ↦ hB (hT_iff.mp h)
          simp [hT, h0, h1, hB]
    · intro k _ hne
      have h0 : ω ∉ A₀ k := fun h ↦ hne h.1.symm
      have h1 : ω ∉ A₁ k := fun h ↦ hne h.1.symm
      simp [h0, h1]
    · intro hnot; exact (hnot hk₀_mem).elim
  have hind₀ : ∀ k, IndepFun ((A₀ k).indicator (fun _ ↦ (1 : ℝ)))
      ((B₀ k).indicator (fun _ ↦ (1 : ℝ))) μ := by
    intro k
    have hind := indepFun_renewalBranch A B K₁ K₀ M ht hw_meas hw_indep s k (k + 1) false
      (f := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ _ ↦ rfl)
      (g := fun u ↦ {u' : ℕ → EuclideanSpace ℝ (Fin n) | b ≤ posDefVecNorm P (u' k)}.indicator
        (fun _ ↦ (1 : ℝ)) u)
      (measurable_const.indicator
        (measurableSet_le measurable_const (hnorm_p_meas.comp (measurable_pi_apply k))))
      (fun u₁ u₂ hu ↦ by
        have hk : u₁ k = u₂ k := hu k (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩)
        simp [Set.indicator_apply, hk])
      (0 : ℝ)
    have h1 : (A₀ k).indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ if renewalNoFallbackPred A B K₁ K₀ M t s k (fun u ↦ w u ω) then 1 else 0 :=
      funext fun ω ↦ by simp [A₀, Set.indicator_apply]
    have h2 : (B₀ k).indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ if b ≤ posDefVecNorm P (w k ω) then 1 else 0 :=
      funext fun ω ↦ by simp [B₀, Set.indicator_apply]
    rw [h1, h2]
    simpa [Set.indicator_apply] using hind
  have hind₁ : ∀ k, IndepFun ((A₁ k).indicator (fun _ ↦ (1 : ℝ)))
      ((B₁ k).indicator (fun _ ↦ (1 : ℝ))) μ := by
    intro k
    have hind := indepFun_renewalBranch A B K₁ K₀ M ht hw_meas hw_indep s k (k + t) true
      (f := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ _ ↦ rfl)
      (g := fun u ↦ {u' : ℕ → EuclideanSpace ℝ (Fin n) |
        b ≤ posDefVecNorm P (blockNoise A B K₀ u' k t)}.indicator (fun _ ↦ (1 : ℝ)) u)
      (measurable_const.indicator
        (measurableSet_le measurable_const (hnorm_p_meas.comp (measurable_blockNoise A B K₀ k t))))
      (fun u₁ u₂ hu ↦ by
        have hbn := blockNoise_congr_of_mem_Ico A B K₀ (k := k) (r := t) hu
        simp [Set.indicator_apply, hbn])
      (0 : ℝ)
    have h1 : (A₁ k).indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ if renewalFallbackPred A B K₁ K₀ M t s k (fun u ↦ w u ω) then 1 else 0 :=
      funext fun ω ↦ by simp [A₁, Set.indicator_apply]
    have h2 : (B₁ k).indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ if b ≤ posDefVecNorm P (blockNoise A B K₀ (fun u ↦ w u ω) k t) then 1 else 0 :=
      funext fun ω ↦ by simp [B₁, Set.indicator_apply]
    rw [h1, h2]
    simpa [Set.indicator_apply] using hind
  have hint_one : ∀ k ∈ Finset.range N,
      Integrable (fun ω ↦ (A₀ k).indicator (fun _ ↦ (1 : ℝ)) ω +
        (A₁ k).indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun k _ ↦
    ((integrable_const 1).indicator (hA₀_meas k)).add ((integrable_const 1).indicator (hA₁_meas k))
  have hint_AB : ∀ k ∈ Finset.range N,
      Integrable (fun ω ↦ (A₀ k ∩ B₀ k).indicator (fun _ ↦ (1 : ℝ)) ω +
        (A₁ k ∩ B₁ k).indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun k _ ↦
    ((integrable_const 1).indicator ((hA₀_meas k).inter (hB₀_meas k))).add
      ((integrable_const 1).indicator ((hA₁_meas k).inter (hB₁_meas k)))
  have hsum_meas : ∑ k ∈ Finset.range N, (μ.real (A₀ k) + μ.real (A₁ k)) = 1 := by
    have h1 : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 := by simp
    have h1' := congrArg (fun f ↦ ∫ ω, f ω ∂μ) hpart_one
    rw [h1, integral_finsetSum _ hint_one] at h1'
    have hterm_eq : ∀ k ∈ Finset.range N,
        ∫ ω, ((A₀ k).indicator (fun _ ↦ (1 : ℝ)) ω + (A₁ k).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ =
          μ.real (A₀ k) + μ.real (A₁ k) := fun k _ ↦ by
      rw [integral_add ((integrable_const 1).indicator (hA₀_meas k))
        ((integrable_const 1).indicator (hA₁_meas k)),
        show ∫ ω, (A₀ k).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real (A₀ k) from
          integral_indicator_one (hA₀_meas k),
        show ∫ ω, (A₁ k).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real (A₁ k) from
          integral_indicator_one (hA₁_meas k)]
    rw [Finset.sum_congr rfl hterm_eq] at h1'
    exact h1'.symm
  rw [← integral_indicator_one hT_meas]
  change ∫ ω, T.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤ B_tail
  rw [hpart_T, integral_finsetSum _ hint_AB]
  calc ∑ k ∈ Finset.range N,
        ∫ ω, ((A₀ k ∩ B₀ k).indicator (fun _ ↦ (1 : ℝ)) ω +
          (A₁ k ∩ B₁ k).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ
      = ∑ k ∈ Finset.range N, (μ.real (A₀ k ∩ B₀ k) + μ.real (A₁ k ∩ B₁ k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_add ((integrable_const 1).indicator ((hA₀_meas k).inter (hB₀_meas k)))
            ((integrable_const 1).indicator ((hA₁_meas k).inter (hB₁_meas k))),
            show ∫ ω, (A₀ k ∩ B₀ k).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real (A₀ k ∩ B₀ k) from
              integral_indicator_one ((hA₀_meas k).inter (hB₀_meas k)),
            show ∫ ω, (A₁ k ∩ B₁ k).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real (A₁ k ∩ B₁ k) from
              integral_indicator_one ((hA₁_meas k).inter (hB₁_meas k))]
    _ = ∑ k ∈ Finset.range N, (μ.real (A₀ k) * μ.real (B₀ k) + μ.real (A₁ k) * μ.real (B₁ k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [measureReal_inter_eq_mul_of_indepFun (hA₀_meas k) (hB₀_meas k) (hind₀ k),
            measureReal_inter_eq_mul_of_indepFun (hA₁_meas k) (hB₁_meas k) (hind₁ k)]
    _ ≤ ∑ k ∈ Finset.range N, (μ.real (A₀ k) * B_tail + μ.real (A₁ k) * B_tail) := by
          refine Finset.sum_le_sum fun k _ ↦ add_le_add
            (mul_le_mul_of_nonneg_left (hw_tail k) ENNReal.toReal_nonneg)
            (mul_le_mul_of_nonneg_left (hbn_tail k) ENNReal.toReal_nonneg)
    _ = (∑ k ∈ Finset.range N, (μ.real (A₀ k) + μ.real (A₁ k))) * B_tail := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = B_tail := by rw [hsum_meas, one_mul]

end TransformedNormAndTail

end Papers.arxiv_2210_14595
