module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, Chenghui Li, Swati
   Padmanabhan, Chaobing Song, "A Fast Scale-Invariant Algorithm for Non-negative Least Squares
   with Non-negative Data", arXiv:2203.03808, https://arxiv.org/abs/2203.03808. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03808.LazyImplementation
public import Papers.arxiv_2203_03808.RestartEpoch

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Multi-Epoch Probability Space and Single-Epoch Conditioning for Restarted SI-NNLS+

Formalization under standard Lean axioms of the single-epoch Lazy SI-NNLS+ halving routine, its
uniform expected sparse arithmetic-operation bound, and the canonical multi-epoch product
probability space for Algorithm $\mathcal{A}$ ("SI-NNLS+ with Restarts"):

1. **Single-epoch Lazy SI-NNLS+ halving**: `lazyHalvingOutput`, pathwise equivalence
   `lazyHalvingOutput_eq_halvingOutput`, sparse operation counter `epochLazyOps`, Bochner
   integrability `integrable_epochLazyOps`, and uniform expected cost bound
   `integral_epochLazyOps_le` (`≤ 576 * nnz(A) * (log n + √n / μ)`).
2. **Continuity and joint measurability**: continuity of `naturalResidual A`
   (`continuous_naturalResidual`) and joint `(x₀, ξ)` measurability of `sinnlsPrimalAvg`,
   `halvingStopTime`, `lazyHalvingOutput`, and `epochLazyOps`.
3. **Multi-epoch product space and epoch trajectory**: canonical i.i.d. epoch product measure
   `restartMeasure`, epoch-prefix predicate `DependsOnEpochs`, epoch iterates `restartEpochIter`,
   pointwise box/orthant invariance, Fubini/Tonelli single-epoch conditioning
   (`ae_restartEpoch_halving_step`), geometric natural-residual decay
   (`ae_naturalResidual_restartEpochIter_le`), and per-epoch expected cost conditioning
   (`lintegral_epochLazyOps_restartEpochIter_le`).

## Main declarations

- `lazyHalvingOutput`, `lazyHalvingOutput_eq_halvingOutput`, `epochLazyOps`,
  `measurable_epochLazyOps`, `integrable_epochLazyOps`, `integral_epochLazyOps_le`.
- `continuous_naturalResidual`, `measurable_uncurry_sinnlsPrimalAvg`,
  `measurable_uncurry_halvingStopTime`, `measurable_uncurry_lazyHalvingOutput`,
  `measurable_uncurry_epochLazyOps`.
- `restartMeasure`, `DependsOnEpochs`, `restartEpochIter`, `restartEpochIter_mem_optBox`,
  `restartEpochIter_mem_nonnegOrthantSet`, `measurable_restartEpochIter`,
  `ae_restartEpoch_halving_step`, `ae_naturalResidual_restartEpochIter_le`,
  `lintegral_epochLazyOps_restartEpochIter_le`.

## Source correspondence

- `analysis.tex`:  (lines 321–353).
- `appendices.tex`: proof of  (lines 424–463).

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2203_03808

/-! ### Single-epoch Lazy SI-NNLS+ halving output and expected sparse arithmetic cost -/

section SingleEpochLazy

/-- Single-epoch Lazy SI-NNLS+ halving output: returns `x₀` if `halvingStopTime A x₀ ξ = ⊤`,
otherwise returns `lazySINNLSOutput A x₀ ξ (halvingStopTime A x₀ ξ).toNat`. -/
noncomputable def lazyHalvingOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) : EuclideanSpace ℝ (Fin n) :=
  if halvingStopTime A x₀ ξ = ⊤ then x₀
  else lazySINNLSOutput A x₀ ξ (halvingStopTime A x₀ ξ).toNat

lemma lazyHalvingOutput_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) :
    lazyHalvingOutput A x₀ ξ = if halvingStopTime A x₀ ξ = ⊤ then x₀
      else lazySINNLSOutput A x₀ ξ (halvingStopTime A x₀ ξ).toNat := by rfl

/-- Pathwise equivalence between `lazyHalvingOutput` and `halvingOutput` for `n ≥ 2`. -/
theorem lazyHalvingOutput_eq_halvingOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (hn : 2 ≤ n) :
    lazyHalvingOutput A x₀ ξ = halvingOutput A x₀ ξ := by
  rw [lazyHalvingOutput_def, halvingOutput_def]
  split_ifs with htop
  · rfl
  · rw [lazySINNLSOutput_eq_primalAvg A x₀ ξ hn, sinnlsPrimalAvg_def]

/-- Single-epoch lazy arithmetic-operation counter evaluated at the halving stopping time
`(halvingStopTime A x₀ ξ).toNat`. -/
noncomputable def epochLazyOps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) : ℕ :=
  lazyTotalOps A ξ (halvingStopTime A x₀ ξ).toNat

lemma epochLazyOps_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) :
    epochLazyOps A x₀ ξ = lazyTotalOps A ξ (halvingStopTime A x₀ ξ).toNat := by rfl

private lemma measurable_piecewise_toNat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {τ : α → ℕ∞} {g : ℕ → α → β} (hτ : Measurable τ) (hg : ∀ d, Measurable (g d)) :
    Measurable (fun a ↦ g (τ a).toNat a) := by
  intro U hU
  have htoNat := (Measurable.of_discrete (f := ENat.toNat)).comp hτ
  have hdecomp : (fun a ↦ g (τ a).toNat a) ⁻¹' U =
      ⋃ d : ℕ, ({a | (τ a).toNat = d} ∩ g d ⁻¹' U) := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨d, hd, h⟩ ↦ hd.symm ▸ h⟩
  rw [hdecomp]
  exact MeasurableSet.iUnion fun d ↦ (htoNat (measurableSet_singleton d)).inter (hg d hU)

private lemma measurable_enat_of_lt {α : Type*} [MeasurableSpace α] {τ : α → ℕ∞}
    (hlt : ∀ i : ℕ, MeasurableSet {a | (i : ℕ∞) < τ a}) : Measurable τ := by
  refine ENat.measurable_iff.mpr fun d ↦ ?_
  change MeasurableSet {a | τ a = (d : ℕ∞)}
  rcases d with _ | d
  · have : {a | τ a = ((0 : ℕ) : ℕ∞)} = {a | ((0 : ℕ) : ℕ∞) < τ a}ᶜ := by
      ext a; simp [nonpos_iff_eq_zero]
    rw [this]; exact (hlt 0).compl
  · have : {a | τ a = ((d + 1 : ℕ) : ℕ∞)} =
        {a | (d : ℕ∞) < τ a} ∩ {a | ((d + 1 : ℕ) : ℕ∞) < τ a}ᶜ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_lt]
      cases h : τ a with
      | top => exact iff_of_false (ENat.top_ne_natCast (d + 1)) (by simp)
      | coe r => simp only [Nat.cast_inj, Nat.cast_lt, Nat.cast_le]; omega
    rw [this]; exact (hlt d).inter (hlt (d + 1)).compl

/-- Measurability of the single-epoch lazy arithmetic-operation counter `epochLazyOps A x₀`. -/
theorem measurable_epochLazyOps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Measurable (epochLazyOps A x₀) :=
  measurable_piecewise_toNat (measurable_halvingStopTime A x₀) fun d ↦
    (dependsOnPrefix_iff.mpr fun ξ₁ ξ₂ h ↦ Nat.cast_injective
      (dependsOnPrefix_iff.mp (dependsOnPrefix_lazyTotalOps A d) ξ₁ ξ₂ h)).measurable

private lemma epochLazyOps_cast_le_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) :
    (epochLazyOps A x₀ ξ : ℝ) ≤ ((lazyInitOps A + lazyReconOps n : ℕ) : ℝ) +
      ∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, (8 * (colNNZ A (ξ i) : ℝ) + 16) := by
  set K := (halvingStopTime A x₀ ξ).toNat
  rw [epochLazyOps_def, lazyTotalOps_def]
  change ((if K = 0 then 0
    else lazyInitOps A + (∑ k ∈ Finset.Icc 1 K, lazyIterOps A ξ k) + lazyReconOps n : ℕ) : ℝ) ≤ _
  split_ifs with hK
  · simp only [Nat.cast_zero]
    exact add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  · have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum : ∑ k ∈ Finset.Icc 1 K, lazyIterOps A ξ k =
        ∑ i ∈ Finset.Icc 2 K, (8 * colNNZ A (ξ i) + 16) := by
      rw [hsplit, Finset.sum_insert (by simp), lazyIterOps_def]
      simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [lazyIterOps_def, (Finset.mem_Icc.mp hi).1]
    rw [hsum]; push_cast; linarith

/-- Bochner integrability of `(epochLazyOps A x₀ · : ℝ)` under `iidCoordMeasure n` (`n ≥ 4`). -/
theorem integrable_epochLazyOps {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ}
    (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ ↦ (epochLazyOps A x₀ ξ : ℝ)) (iidCoordMeasure n) := by
  have : NeZero n := ⟨by omega⟩
  have hdom := (integrable_const ((lazyInitOps A + lazyReconOps n : ℕ) : ℝ)).add
    (integrable_sum_halvingStopTime_weight hA hμ hn x₀
      (w := fun j ↦ 8 * (colNNZ A j : ℝ) + 16) fun _ ↦ by positivity)
  exact hdom.mono' (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_epochLazyOps A x₀)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact epochLazyOps_cast_le_sum A x₀ ξ)

private lemma one_lt_log_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 < Real.log (n : ℝ) := by
  have : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

/-- Uniform-in-`x₀` expected single-epoch sparse arithmetic-operation bound (`n ≥ 4`):
`𝔼[epochLazyOps A x₀ ξ] ≤ 576 * matrixNNZ A * (log n + √n / μ)`. -/
theorem integral_epochLazyOps_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ}
    (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∫ ξ, (epochLazyOps A x₀ ξ : ℝ) ∂(iidCoordMeasure n) ≤
      576 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) := by
  have : NeZero n := ⟨by omega⟩
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnnz : (n : ℝ) ≤ (matrixNNZ A : ℝ) := Nat.cast_le.mpr hA.le_matrixNNZ
  have hlog : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le hn
  have hμ_pos : 0 < μ := hμ.pos
  let w : Fin n → ℝ := fun j ↦ 8 * (colNNZ A j : ℝ) + 16
  have hw : ∀ j, 0 ≤ w j := fun _ ↦ by dsimp [w]; positivity
  have hw_avg_le : (n : ℝ)⁻¹ * ∑ j : Fin n, w j ≤ 24 * (matrixNNZ A : ℝ) / (n : ℝ) := by
    have hsum_w : ∑ j : Fin n, w j = 8 * (matrixNNZ A : ℝ) + 16 * (n : ℝ) := by
      simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
        sum_colNNZ_eq_matrixNNZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    rw [hsum_w]
    exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hn_pos.le)).trans_eq
      (inv_mul_eq_div _ _)
  have hmono : ∫ ξ, (epochLazyOps A x₀ ξ : ℝ) ∂(iidCoordMeasure n) ≤
      ((lazyInitOps A + lazyReconOps n : ℕ) : ℝ) +
        ∫ ξ, (∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i))
          ∂(iidCoordMeasure n) := by
    have hdom : Integrable (fun ξ ↦ ((lazyInitOps A + lazyReconOps n : ℕ) : ℝ) +
        ∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i)) (iidCoordMeasure n) :=
      (integrable_const _).add (integrable_sum_halvingStopTime_weight hA hμ hn x₀ hw)
    have h1 := integral_mono (integrable_epochLazyOps hA hμ hn x₀) hdom
      (epochLazyOps_cast_le_sum A x₀)
    rwa [integral_add (integrable_const _) (integrable_sum_halvingStopTime_weight hA hμ hn x₀ hw),
      integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have hinit_le : ((lazyInitOps A + lazyReconOps n : ℕ) : ℝ) ≤ 12 * (matrixNNZ A : ℝ) := by
    rw [lazyInitOps_def, lazyReconOps_def]; push_cast; linarith
  have hwald_le :
      ∫ ξ, (∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i)) ∂(iidCoordMeasure n) ≤
        (matrixNNZ A : ℝ) *
          (576 * (Real.sqrt (n : ℝ) / μ) + 60 * Real.log (n : ℝ) + 48 / (n : ℝ)) :=
    ((integral_sum_halvingStopTime_weight_le_explicit hA hμ hn x₀ hw).trans
      (mul_le_mul_of_nonneg_right hw_avg_le (by positivity))).trans_eq
      (by field_simp [hn_pos.ne', hμ_pos.ne']; ring)
  have h48 : 48 / (n : ℝ) ≤ 12 := (div_le_iff₀ hn_pos).mpr (by linarith)
  calc
    ∫ ξ, (epochLazyOps A x₀ ξ : ℝ) ∂(iidCoordMeasure n)
      ≤ (matrixNNZ A : ℝ) *
          (12 + (576 * (Real.sqrt (n : ℝ) / μ) + 60 * Real.log (n : ℝ) + 48 / (n : ℝ))) := by
        linarith
    _ ≤ (matrixNNZ A : ℝ) * (576 * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = 576 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) := by ring

end SingleEpochLazy

/-! ### Multi-epoch probability space and Algorithm $\mathcal{A}$ ("SI-NNLS+ with Restarts") -/

section MultiEpochRestart

/-- Canonical multi-epoch probability measure on `ℕ → ℕ → Fin n`: an i.i.d. sequence of
single-epoch uniform coordinate-sampling trajectories (`iidCoordMeasure n`). -/
noncomputable def restartMeasure (n : ℕ) : Measure (ℕ → ℕ → Fin n) :=
  Measure.infinitePi (fun _ : ℕ ↦ iidCoordMeasure n)

lemma restartMeasure_def (n : ℕ) :
    restartMeasure n = Measure.infinitePi (fun _ : ℕ ↦ iidCoordMeasure n) := by rfl

/-- For `n > 0` (`[NeZero n]`), `restartMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureRestartMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (restartMeasure n) := by
  rw [restartMeasure_def]; infer_instance

/-- Predicate expressing that `F : (ℕ → ℕ → Fin n) → α` depends only on epochs `0, ..., t - 1`. -/
def DependsOnEpochs {n : ℕ} (t : ℕ) {α : Type*} (F : (ℕ → ℕ → Fin n) → α) : Prop :=
  ∀ ω₁ ω₂, (∀ s < t, ω₁ s = ω₂ s) → F ω₁ = F ω₂

lemma dependsOnEpochs_def {n : ℕ} (t : ℕ) {α : Type*} (F : (ℕ → ℕ → Fin n) → α) :
    DependsOnEpochs t F = ∀ ω₁ ω₂, (∀ s < t, ω₁ s = ω₂ s) → F ω₁ = F ω₂ := by rfl

@[simp, grind =]
lemma dependsOnEpochs_iff {n t : ℕ} {α : Type*} {F : (ℕ → ℕ → Fin n) → α} :
    DependsOnEpochs t F ↔ ∀ ω₁ ω₂, (∀ s < t, ω₁ s = ω₂ s) → F ω₁ = F ω₂ := by rfl

/-- Constant functions depend on any epoch prefix `t`. -/
theorem dependsOnEpochs_const {n : ℕ} (t : ℕ) {α : Type*} (c : α) :
    DependsOnEpochs t (fun _ : ℕ → ℕ → Fin n ↦ c) := fun _ _ _ ↦ rfl

/-- Monotonicity of `DependsOnEpochs` in the prefix length. -/
theorem DependsOnEpochs.mono {n t₁ t₂ : ℕ} {α : Type*} {F : (ℕ → ℕ → Fin n) → α}
    (hle : t₁ ≤ t₂) (hF : DependsOnEpochs t₁ F) : DependsOnEpochs t₂ F :=
  fun ω₁ ω₂ h ↦ hF ω₁ ω₂ fun s hs ↦ h s (lt_of_lt_of_le hs hle)

/-- Post-composition preserves `DependsOnEpochs`. -/
theorem DependsOnEpochs.comp {n t : ℕ} {α β : Type*} (g : α → β) {F : (ℕ → ℕ → Fin n) → α}
    (hF : DependsOnEpochs t F) : DependsOnEpochs t (fun ω ↦ g (F ω)) :=
  fun ω₁ ω₂ h ↦ congrArg g (hF ω₁ ω₂ h)

/-! #### Joint measurability of single-epoch maps and finite-epoch product splitting -/

private lemma continuous_boxProj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hp : Continuous p) :
    Continuous (fun x₀ : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 fun j ↦
      max 0 (min (x₀ j - (colNormSq A j)⁻¹ * p x₀ j) (colNormSq A j)⁻¹)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun j ↦
    continuous_const.max ((((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).sub
      (continuous_const.mul ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hp)))).min
      continuous_const))

private lemma continuous_primalAvg_arg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Fin n) :
    ∀ k : ℕ, Continuous (fun x₀ : EuclideanSpace ℝ (Fin n) ↦
      primalLinSlope A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ k) ∧
      Continuous (fun x₀ : EuclideanSpace ℝ (Fin n) ↦
        primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ k) ∧
      Continuous (fun x₀ : EuclideanSpace ℝ (Fin n) ↦
        primalAvg A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ k) ∧
      Continuous (fun x₀ : EuclideanSpace ℝ (Fin n) ↦
        dualIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ k) ∧
      Continuous (fun x₀ : EuclideanSpace ℝ (Fin n) ↦
        dualExtrap A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ k)
  | 0 => by
    have hA : Continuous (fun x₀ ↦ A.toEuclideanLin x₀) :=
      A.toEuclideanLin.continuous_of_finiteDimensional
    exact ⟨by simpa only [primalLinSlope_zero] using continuous_const,
      by simpa only [primalIter_zero] using continuous_id',
      by simpa only [primalAvg_zero] using continuous_id',
      by simpa only [dualIter_zero] using hA, by simpa only [dualExtrap_zero] using hA⟩
  | 1 => by
    have hA : Continuous (fun x₀ ↦ A.toEuclideanLin x₀) :=
      A.toEuclideanLin.continuous_of_finiteDimensional
    have hAt : Continuous (fun y ↦ Aᵀ.toEuclideanLin y) :=
      Aᵀ.toEuclideanLin.continuous_of_finiteDimensional
    have hp1 : Continuous (fun x₀ ↦
        primalLinSlope A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1) := by
      rw [show (fun x₀ ↦ primalLinSlope A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1) =
        fun x₀ ↦ stepSeq n 1 • (Aᵀ.toEuclideanLin (A.toEuclideanLin x₀) - onesVec n) from
        funext fun x₀ ↦ primalLinSlope_one A x₀ _ _ ξ]; fun_prop
    have hx1 : Continuous (fun x₀ ↦
        primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1) := by
      rw [show (fun x₀ ↦ primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1) =
        fun x₀ ↦ WithLp.toLp 2 fun j ↦ max 0 (min (x₀ j - (colNormSq A j)⁻¹ *
          primalLinSlope A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1 j)
          (colNormSq A j)⁻¹) from by ext x₀ j; exact primalIter_apply_of_one_le A x₀ _ _ ξ le_rfl j]
      exact continuous_boxProj A hp1
    have havg1 : Continuous (fun x₀ ↦
        primalAvg A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1) := by
      simpa [primalAvg_one] using hx1
    have hy1 : Continuous (fun x₀ ↦
        dualIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1) := by
      rw [show (fun x₀ ↦ dualIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1) =
        fun x₀ ↦ A.toEuclideanLin (primalAvg A x₀ (A.toEuclideanLin x₀)
          (A.toEuclideanLin x₀) ξ 1) from
        funext fun x₀ ↦ dualIter_eq_toEuclideanLin_primalAvg A x₀ _ _ ξ le_rfl]
      exact hA.comp havg1
    have hyb1 : Continuous (fun x₀ ↦
        dualExtrap A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1) := by
      rw [show (fun x₀ ↦ dualExtrap A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1) =
        fun x₀ ↦ dualIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1 +
          (stepSeq n 1 / stepSeq n 2) • (dualIter A x₀ (A.toEuclideanLin x₀)
            (A.toEuclideanLin x₀) ξ 1 - A.toEuclideanLin x₀) from funext fun x₀ ↦ by
        simpa [Nat.sub_self, dualIter_zero] using
          dualExtrap_of_one_le A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ le_rfl]
      fun_prop
    exact ⟨hp1, hx1, havg1, hy1, hyb1⟩
  | d + 2 => by
    obtain ⟨hpPrev, -, -, hyPrev, hybPrev⟩ := continuous_primalAvg_arg A ξ (d + 1)
    have hA : Continuous (fun x₀ ↦ A.toEuclideanLin x₀) :=
      A.toEuclideanLin.continuous_of_finiteDimensional
    have hAt : Continuous (fun y ↦ Aᵀ.toEuclideanLin y) :=
      Aᵀ.toEuclideanLin.continuous_of_finiteDimensional
    have hsingle : Continuous (fun c : ℝ ↦ EuclideanSpace.single (ξ (d + 2)) c) := by
      rw [show (fun c : ℝ ↦ EuclideanSpace.single (ξ (d + 2)) c) =
        fun c ↦ c • EuclideanSpace.single (ξ (d + 2)) (1 : ℝ) from funext fun c ↦ by
        ext j; simp [PiLp.single_apply]]; fun_prop
    have hpNext : Continuous (fun x₀ ↦
        primalLinSlope A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (d + 2)) := by
      rw [show (fun x₀ ↦ primalLinSlope A x₀ (A.toEuclideanLin x₀)
          (A.toEuclideanLin x₀) ξ (d + 2)) =
        fun x₀ ↦ primalLinSlope A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (d + 1) +
          EuclideanSpace.single (ξ (d + 2)) ((n : ℝ) * stepSeq n (d + 2) *
            (Aᵀ.toEuclideanLin (dualExtrap A x₀ (A.toEuclideanLin x₀)
              (A.toEuclideanLin x₀) ξ (d + 1)) - onesVec n) (ξ (d + 2))) from
        funext fun x₀ ↦ primalLinSlope_of_two_le A x₀ _ _ ξ (k := d + 2) (by omega)]
      exact hpPrev.add (hsingle.comp (continuous_const.mul ((continuous_apply (ξ (d + 2))).comp
        ((PiLp.continuous_ofLp 2 _).comp ((hAt.comp hybPrev).sub continuous_const)))))
    have hxNext : Continuous (fun x₀ ↦
        primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (d + 2)) := by
      rw [show (fun x₀ ↦ primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (d + 2)) =
        fun x₀ ↦ WithLp.toLp 2 fun j ↦ max 0 (min (x₀ j - (colNormSq A j)⁻¹ *
          primalLinSlope A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (d + 2) j)
          (colNormSq A j)⁻¹) from by
        ext x₀ j; exact primalIter_apply_of_one_le A x₀ _ _ ξ (by omega) j]
      exact continuous_boxProj A hpNext
    have havgNext : Continuous (fun x₀ ↦
        primalAvg A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (d + 2)) := by
      rw [show (fun x₀ ↦ primalAvg A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (d + 2)) =
        fun x₀ ↦ (cumStepSeq n (d + 2))⁻¹ • ∑ i ∈ Finset.Icc 1 (d + 2), primalWeight n (d + 2) i •
          primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ i from
        funext fun x₀ ↦ primalAvg_eq_sum A x₀ _ _ ξ (by omega)]
      have hterm : ∀ i ∈ Finset.Icc 1 (d + 2), Continuous (fun x₀ ↦ primalWeight n (d + 2) i •
          primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ i) := fun i hi ↦ by
        have hxi : Continuous (fun x₀ ↦
            primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ i) := by
          rcases lt_or_eq_of_le (Finset.mem_Icc.mp hi).2 with _ | rfl
          · exact (continuous_primalAvg_arg A ξ i).2.1
          · exact hxNext
        fun_prop
      have hsum := continuous_finsetSum _ hterm
      fun_prop
    have hyNext : Continuous (fun x₀ ↦
        dualIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (d + 2)) := by
      rw [show (fun x₀ ↦ dualIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (d + 2)) =
        fun x₀ ↦ A.toEuclideanLin (primalAvg A x₀ (A.toEuclideanLin x₀)
          (A.toEuclideanLin x₀) ξ (d + 2)) from
        funext fun x₀ ↦ dualIter_eq_toEuclideanLin_primalAvg A x₀ _ _ ξ (by omega)]
      exact hA.comp havgNext
    have hybNext : Continuous (fun x₀ ↦
        dualExtrap A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (d + 2)) := by
      rw [show (fun x₀ ↦ dualExtrap A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (d + 2)) =
        fun x₀ ↦ dualIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (d + 2) +
          (stepSeq n (d + 2) / stepSeq n (d + 3)) • (dualIter A x₀ (A.toEuclideanLin x₀)
            (A.toEuclideanLin x₀) ξ (d + 2) - dualIter A x₀ (A.toEuclideanLin x₀)
            (A.toEuclideanLin x₀) ξ (d + 1)) from
        funext fun x₀ ↦ dualExtrap_of_one_le A x₀ _ _ ξ (by omega)]
      fun_prop
    exact ⟨hpNext, hxNext, havgNext, hyNext, hybNext⟩

/-- Continuity of the natural residual `naturalResidual A` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_naturalResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (naturalResidual A) := by
  have hgrad : Continuous (scaledGrad A) := by
    have : scaledGrad A = fun x ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin x) - onesVec n :=
      funext fun x ↦ scaledGrad_def A x
    rw [this]
    exact (Aᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp
      A.toEuclideanLin.continuous_of_finiteDimensional).sub continuous_const
  have hmap : Continuous (naturalMap A) := by
    have : naturalMap A = fun x ↦ WithLp.toLp 2 fun j ↦
        min (x j) ((colNormSq A j)⁻¹ * scaledGrad A x j) := by
      ext x j; exact naturalMap_apply A x j
    rw [this]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun j ↦
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).min
        (continuous_const.mul ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hgrad))))
  have hres : naturalResidual A = fun x ↦ Real.sqrt (∑ j : Fin n,
      colNormSq A j * (naturalMap A x j) ^ 2) := funext fun x ↦ by
    rw [naturalResidual_def, lambdaNorm_def, lambdaNormSq_def]
  rw [hres]
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hmap)).pow 2))

/-- Joint `(x₀, ξ)` measurability of `sinnlsPrimalAvg A · · k`. -/
theorem measurable_uncurry_sinnlsPrimalAvg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × (ℕ → Fin n) ↦
      sinnlsPrimalAvg A p.1 p.2 k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro U _
    have : (fun p : EuclideanSpace ℝ (Fin 0) × (ℕ → Fin 0) ↦ sinnlsPrimalAvg A p.1 p.2 k) ⁻¹' U =
        ∅ := Set.eq_empty_of_forall_notMem fun p _ ↦ (p.2 0).elim0
    rw [this]; exact MeasurableSet.empty
  · let extP : (∀ _ : Finset.range (k + 1), Fin n) → (ℕ → Fin n) :=
      fun w i ↦ if hi : i ∈ Finset.range (k + 1) then w ⟨i, hi⟩ else ⟨0, hn⟩
    let F : EuclideanSpace ℝ (Fin n) × (∀ _ : Finset.range (k + 1), Fin n) →
        EuclideanSpace ℝ (Fin n) := fun q ↦ sinnlsPrimalAvg A q.1 (extP q.2) k
    have hF_meas : Measurable F := by
      intro U hU
      have hdecomp : F ⁻¹' U = ⋃ w : (∀ _ : Finset.range (k + 1), Fin n),
          ((fun x ↦ sinnlsPrimalAvg A x (extP w) k) ⁻¹' U) ×ˢ ({w} : Set _) := by
        ext ⟨x, w⟩
        simp only [F, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨w, h, rfl⟩, fun ⟨w', h, hw⟩ ↦ hw ▸ h⟩
      rw [hdecomp]
      refine MeasurableSet.iUnion fun w ↦ ?_
      have hcont : Continuous (fun x ↦ sinnlsPrimalAvg A x (extP w) k) := by
        simpa only [sinnlsPrimalAvg_def] using (continuous_primalAvg_arg A (extP w) k).2.2.1
      exact (hcont.measurable hU).prod (measurableSet_singleton w)
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × (ℕ → Fin n) ↦ sinnlsPrimalAvg A p.1 p.2 k) =
        F ∘ fun p ↦ (p.1, (Finset.range (k + 1)).restrict p.2) :=
      funext fun ⟨x, ξ⟩ ↦ (dependsOnPrefix_iff.mp (dependsOnPrefix_sinnlsPrimalAvg A x k)
        (extP ((Finset.range (k + 1)).restrict ξ)) ξ fun i hi ↦ by
          dsimp only [extP]; rw [dite_eq_left (Finset.mem_range.mpr hi)]; rfl).symm
    rw [heq]
    exact hF_meas.comp
      (measurable_fst.prodMk ((Finset.measurable_restrict _).comp measurable_snd))

/-- Joint `(x₀, ξ)` measurability of `halvingStopTime A`. -/
theorem measurable_uncurry_halvingStopTime {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × (ℕ → Fin n) ↦
      halvingStopTime A p.1 p.2) := by
  refine measurable_enat_of_lt fun i ↦ ?_
  have heq : {p : EuclideanSpace ℝ (Fin n) × (ℕ → Fin n) |
      (i : ℕ∞) < halvingStopTime A p.1 p.2} = ⋂ j ∈ Finset.range (i + 1),
      {p | naturalResidual A p.1 / 2 < naturalResidual A (sinnlsPrimalAvg A p.1 p.2 j)} := by
    ext ⟨x, ξ⟩
    simp only [Set.mem_ofPred_eq, natCast_lt_halvingStopTime_iff, Set.mem_iInter,
      Finset.mem_range, Nat.lt_succ_iff]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt
    (((continuous_naturalResidual A).measurable.comp measurable_fst).div_const 2)
    ((continuous_naturalResidual A).measurable.comp (measurable_uncurry_sinnlsPrimalAvg A j))

/-- Joint `(x₀, ξ)` measurability of `lazyHalvingOutput A` (`n ≥ 2`). -/
theorem measurable_uncurry_lazyHalvingOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hn : 2 ≤ n) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × (ℕ → Fin n) ↦
      lazyHalvingOutput A p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × (ℕ → Fin n) ↦ lazyHalvingOutput A p.1 p.2) =
      fun p ↦ sinnlsPrimalAvg A p.1 p.2 (halvingStopTime A p.1 p.2).toNat := funext fun p ↦ by
    rw [lazyHalvingOutput_eq_halvingOutput A p.1 p.2 hn, halvingOutput_eq_sinnlsPrimalAvg_toNat]
  rw [heq]
  exact measurable_piecewise_toNat (measurable_uncurry_halvingStopTime A)
    (measurable_uncurry_sinnlsPrimalAvg A)

/-- Joint `(x₀, ξ)` measurability of `epochLazyOps A`. -/
theorem measurable_uncurry_epochLazyOps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × (ℕ → Fin n) ↦
      epochLazyOps A p.1 p.2) :=
  measurable_piecewise_toNat (measurable_uncurry_halvingStopTime A) fun d ↦
    ((dependsOnPrefix_iff.mpr fun ξ₁ ξ₂ h ↦ Nat.cast_injective
      (dependsOnPrefix_iff.mp (dependsOnPrefix_lazyTotalOps A d) ξ₁ ξ₂ h)).measurable).comp
      measurable_snd

/-! #### Finite-epoch product decomposition for `restartMeasure` -/

private noncomputable def epochSplitEquiv (n t : ℕ) :
    (∀ _ : Finset.range (t + 1), ℕ → Fin n) ≃ᵐ
      (∀ _ : Finset.range t, ℕ → Fin n) × (ℕ → Fin n) :=
  { toFun := fun w ↦
      (fun s ↦ w ⟨s.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp s.2))⟩,
        w ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩)
    invFun := fun p s ↦ if hs : s.1 < t then p.1 ⟨s.1, Finset.mem_range.mpr hs⟩ else p.2
    left_inv := fun w ↦ by
      ext ⟨s, hs⟩ i
      simp only [Finset.mem_range] at hs
      by_cases hst : s < t
      · simp [hst]
      · have hseq : s = t := by omega
        subst hseq; simp
    right_inv := fun ⟨w, ξ⟩ ↦ by
      ext1
      · ext ⟨s, hs⟩ i; simp [Finset.mem_range.mp hs]
      · simp
    measurable_toFun :=
      (Measurable.of_eval fun s ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
    measurable_invFun := by
      refine Measurable.of_eval fun s ↦ ?_
      by_cases hs : s.1 < t
      · have heq : (fun p : (∀ _ : Finset.range t, ℕ → Fin n) × (ℕ → Fin n) ↦
            if h : s.1 < t then p.1 ⟨s.1, Finset.mem_range.mpr h⟩ else p.2) =
            fun p ↦ p.1 ⟨s.1, Finset.mem_range.mpr hs⟩ := funext fun p ↦ dite_eq_left hs
        exact heq ▸ (measurable_pi_apply _).comp measurable_fst
      · have heq : (fun p : (∀ _ : Finset.range t, ℕ → Fin n) × (ℕ → Fin n) ↦
            if h : s.1 < t then p.1 ⟨s.1, Finset.mem_range.mpr h⟩ else p.2) =
            fun p ↦ p.2 := funext fun p ↦ dite_eq_right hs
        exact heq ▸ measurable_snd }

private lemma epochSplitEquiv_symm_apply (n t : ℕ)
    (w : ∀ _ : Finset.range t, ℕ → Fin n) (ξ : ℕ → Fin n) (s : Finset.range (t + 1)) :
    (epochSplitEquiv n t).symm (w, ξ) s =
      if hs : s.1 < t then w ⟨s.1, Finset.mem_range.mpr hs⟩ else ξ := rfl

private lemma measurePreserving_epochSplitEquiv {n : ℕ} [NeZero n] (t : ℕ) :
    MeasurePreserving (epochSplitEquiv n t)
      (Measure.pi fun _ : Finset.range (t + 1) ↦ iidCoordMeasure n)
      ((Measure.pi fun _ : Finset.range t ↦ iidCoordMeasure n).prod (iidCoordMeasure n)) := by
  let e := (epochSplitEquiv n t).symm
  refine MeasurePreserving.symm (epochSplitEquiv n t).symm ?_
  refine ⟨e.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : e ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Finset.range t ↦
          s ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩) ×ˢ
        s ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩ := by
    ext ⟨w, ξ⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
      · have h1 := h ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))⟩
        rwa [epochSplitEquiv_symm_apply, dite_eq_left (Finset.mem_range.mp hi)] at h1
      · have h2 := h ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩
        rwa [epochSplitEquiv_symm_apply, dite_eq_right (lt_irrefl t)] at h2
    · rintro ⟨hw, hξ⟩ ⟨i, hi⟩
      rw [epochSplitEquiv_symm_apply]
      by_cases hit : i < t
      · rw [dite_eq_left hit]; exact hw ⟨i, Finset.mem_range.mpr hit⟩
      · rw [dite_eq_right hit]
        have heq : i = t := by have := Finset.mem_range.mp hi; omega
        subst heq; exact hξ
  rw [e.map_apply, hpre, Measure.prod_prod, Measure.pi_pi]
  let f : ℕ → ℝ≥0∞ := fun i ↦
    if hi : i < t + 1 then iidCoordMeasure n (s ⟨i, Finset.mem_range.mpr hi⟩) else 1
  have h1 : ∏ i : Finset.range (t + 1), iidCoordMeasure n (s i) =
      ∏ i ∈ Finset.range (t + 1), f i := by
    rw [← Finset.prod_attach (Finset.range (t + 1)) f]
    exact Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [f]; rw [dite_eq_left (Finset.mem_range.mp i.2)]
  have h2 : ∏ i : Finset.range t, iidCoordMeasure n
      (s ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩) =
      ∏ i ∈ Finset.range t, f i := by
    rw [← Finset.prod_attach (Finset.range t) f]
    exact Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [f]; rw [dite_eq_left (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))]
  rw [h1, Finset.prod_range_succ, h2]
  dsimp only [f]; rw [dite_eq_left (Nat.lt_succ_self t)]

private lemma measurePreserving_restrict_epoch_split {n : ℕ} [NeZero n] (t : ℕ) :
    MeasurePreserving
      (fun ω : ℕ → ℕ → Fin n ↦ ((Finset.range t).restrict ω, ω t))
      (restartMeasure n)
      ((Measure.pi fun _ : Finset.range t ↦ iidCoordMeasure n).prod (iidCoordMeasure n)) := by
  have hrestrict : MeasurePreserving
      ((Finset.range (t + 1)).restrict (π := fun _ : ℕ ↦ ℕ → Fin n))
      (restartMeasure n)
      (Measure.pi fun _ : Finset.range (t + 1) ↦ iidCoordMeasure n) :=
    ⟨Finset.measurable_restrict _,
      Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ iidCoordMeasure n)⟩
  have hcomp := (measurePreserving_epochSplitEquiv (n := n) t).comp hrestrict
  have heq : ⇑(epochSplitEquiv n t) ∘ (Finset.range (t + 1)).restrict =
      fun ω : ℕ → ℕ → Fin n ↦ ((Finset.range t).restrict ω, ω t) := by ext ω <;> rfl
  rwa [heq] at hcomp

private def extendEpochPrefix {n : ℕ} [NeZero n] (t : ℕ)
    (w : ∀ _ : Finset.range t, ℕ → Fin n) : ℕ → ℕ → Fin n :=
  fun s ↦ if hs : s ∈ Finset.range t then w ⟨s, hs⟩ else fun _ ↦ 0

private lemma measurable_extendEpochPrefix {n : ℕ} [NeZero n] (t : ℕ) :
    Measurable (extendEpochPrefix (n := n) t) := by
  refine Measurable.of_eval fun s ↦ ?_
  by_cases hs : s ∈ Finset.range t
  · simp only [extendEpochPrefix, dite_eq_left hs]
    exact measurable_pi_apply (⟨s, hs⟩ : Finset.range t)
  · simp only [extendEpochPrefix, dite_eq_right hs]
    exact measurable_const

private lemma extendEpochPrefix_restrict_eq {n t : ℕ} [NeZero n] {α : Type*}
    {F : (ℕ → ℕ → Fin n) → α} (hF : DependsOnEpochs t F) (ω : ℕ → ℕ → Fin n) :
    F (extendEpochPrefix t ((Finset.range t).restrict ω)) = F ω :=
  hF _ _ fun s hs ↦ by simp [extendEpochPrefix, Finset.mem_range.mpr hs]

/-- Epoch iterate sequence `restartEpochIter A x₀ ω : ℕ → EuclideanSpace ℝ (Fin n)` of
Algorithm $\mathcal{A}$ ("SI-NNLS+ with Restarts"): `x_0 = x₀` and
`x_{t+1} = lazyHalvingOutput A x_t (ω t)`. -/
noncomputable def restartEpochIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 => lazyHalvingOutput A (restartEpochIter A x₀ ω t) (ω t)

@[simp, grind =]
theorem restartEpochIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) :
    restartEpochIter A x₀ ω 0 = x₀ := by rfl

@[simp, grind =]
theorem restartEpochIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) (t : ℕ) :
    restartEpochIter A x₀ ω (t + 1) =
      lazyHalvingOutput A (restartEpochIter A x₀ ω t) (ω t) := by rfl

/-- `restartEpochIter A x₀ · t` depends only on epochs `0, ..., t - 1`. -/
theorem dependsOnEpochs_restartEpochIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ t : ℕ, DependsOnEpochs t (fun ω ↦ restartEpochIter A x₀ ω t)
  | 0 => dependsOnEpochs_const 0 x₀
  | t + 1 => by
    intro ω₁ ω₂ h
    have hprev : restartEpochIter A x₀ ω₁ t = restartEpochIter A x₀ ω₂ t :=
      dependsOnEpochs_restartEpochIter A x₀ t ω₁ ω₂ fun s hs ↦ h s (Nat.lt_succ_of_lt hs)
    dsimp only
    rw [restartEpochIter_succ, restartEpochIter_succ, hprev, h t (Nat.lt_succ_self t)]

/-- Pointwise box invariance of `restartEpochIter`: if `x₀ ∈ optBox A` and `n ≥ 2`, then
`restartEpochIter A x₀ ω t ∈ optBox A` for every `ω` and `t`. -/
theorem restartEpochIter_mem_optBox {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ optBox A) (hn : 2 ≤ n)
    (ω : ℕ → ℕ → Fin n) :
    ∀ t : ℕ, restartEpochIter A x₀ ω t ∈ optBox A
  | 0 => hx₀
  | t + 1 => by
    rw [restartEpochIter_succ, lazyHalvingOutput_eq_halvingOutput A _ _ hn]
    exact halvingOutput_mem_optBox (restartEpochIter_mem_optBox hx₀ hn ω t) hn (ω t)

/-- Pointwise orthant invariance of `restartEpochIter`: if `x₀ ∈ nonnegOrthantSet n` and `n ≥ 2`,
then `restartEpochIter A x₀ ω t ∈ nonnegOrthantSet n` for every `ω` and `t`. -/
theorem restartEpochIter_mem_nonnegOrthantSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegOrthantSet n) (hn : 2 ≤ n)
    (ω : ℕ → ℕ → Fin n) :
    ∀ t : ℕ, restartEpochIter A x₀ ω t ∈ nonnegOrthantSet n
  | 0 => hx₀
  | t + 1 => by
    rw [restartEpochIter_succ, lazyHalvingOutput_eq_halvingOutput A _ _ hn]
    exact halvingOutput_mem_nonnegOrthantSet A
      (restartEpochIter_mem_nonnegOrthantSet A hx₀ hn ω t) hn (ω t)

/-- Measurability of `restartEpochIter A x₀ · t` for every `t : ℕ` (`n ≥ 2`). -/
theorem measurable_restartEpochIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n) :
    ∀ t : ℕ, Measurable (fun ω ↦ restartEpochIter A x₀ ω t)
  | 0 => measurable_const
  | t + 1 =>
    (measurable_uncurry_lazyHalvingOutput A hn).comp
      ((measurable_restartEpochIter A x₀ hn t).prodMk (measurable_pi_apply t))

/-- Almost-sure termination and residual halving at epoch `t` (`n ≥ 4`): for
`restartMeasure n`-almost every `ω`, the `t`-th epoch terminates in finitely many iterations and
halves the natural residual. -/
theorem ae_restartEpoch_halving_step {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ}
    (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ∀ᵐ ω ∂(restartMeasure n),
      halvingStopTime A (restartEpochIter A x₀ ω t) (ω t) < ⊤ ∧
        naturalResidual A (restartEpochIter A x₀ ω (t + 1)) ≤
          naturalResidual A (restartEpochIter A x₀ ω t) / 2 := by
  have : NeZero n := ⟨by omega⟩
  let f : (∀ _ : Finset.range t, ℕ → Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ restartEpochIter A x₀ (extendEpochPrefix t w) t
  have hf_meas : Measurable f :=
    (measurable_restartEpochIter A x₀ (by omega) t).comp (measurable_extendEpochPrefix t)
  have hpair : Measurable (fun p : (∀ _ : Finset.range t, ℕ → Fin n) × (ℕ → Fin n) ↦
      (f p.1, p.2)) := (hf_meas.comp measurable_fst).prodMk measurable_snd
  let S : Set ((∀ _ : Finset.range t, ℕ → Fin n) × (ℕ → Fin n)) :=
    {p | halvingStopTime A (f p.1) p.2 < ⊤ ∧
      naturalResidual A (lazyHalvingOutput A (f p.1) p.2) ≤ naturalResidual A (f p.1) / 2}
  have hS_meas : MeasurableSet S := by
    have hstop : Measurable (fun p : (∀ _ : Finset.range t, ℕ → Fin n) × (ℕ → Fin n) ↦
        halvingStopTime A (f p.1) p.2) := (measurable_uncurry_halvingStopTime A).comp hpair
    have hlt_top : MeasurableSet {p : (∀ _ : Finset.range t, ℕ → Fin n) × (ℕ → Fin n) |
        halvingStopTime A (f p.1) p.2 < ⊤} := by
      rw [show {p : (∀ _ : Finset.range t, ℕ → Fin n) × (ℕ → Fin n) |
        halvingStopTime A (f p.1) p.2 < ⊤} =
        ⋃ d : ℕ, (fun p ↦ halvingStopTime A (f p.1) p.2) ⁻¹' {(d : ℕ∞)} by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
        cases halvingStopTime A (f p.1) p.2 with
        | top => simp
        | coe d => exact ⟨fun _ ↦ ⟨d, rfl⟩, fun _ ↦ ENat.natCast_lt_top d⟩]
      exact MeasurableSet.iUnion fun d ↦ hstop (measurableSet_singleton (d : ℕ∞))
    exact hlt_top.inter (measurableSet_le
      ((continuous_naturalResidual A).measurable.comp
        ((measurable_uncurry_lazyHalvingOutput A (by omega)).comp hpair))
      (((continuous_naturalResidual A).measurable.comp (hf_meas.comp measurable_fst)).div_const 2))
  have hprod_ae : ∀ᵐ p ∂((Measure.pi fun _ : Finset.range t ↦ iidCoordMeasure n).prod
      (iidCoordMeasure n)), p ∈ S := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hS_meas]
    refine Filter.Eventually.of_forall fun w ↦ ?_
    filter_upwards [ae_halvingStopTime_lt_top hA hμ hn (f w),
      ae_naturalResidual_halvingOutput_le hA hμ hn (f w)] with ξ htop hres
    exact ⟨htop, by rwa [lazyHalvingOutput_eq_halvingOutput A (f w) ξ (by omega)]⟩
  have hpull : ∀ᵐ ω ∂(restartMeasure n),
      (((Finset.range t).restrict ω, ω t) :
        (∀ _ : Finset.range t, ℕ → Fin n) × (ℕ → Fin n)) ∈ S :=
    (measurePreserving_restrict_epoch_split (n := n) t).quasiMeasurePreserving.ae hprod_ae
  filter_upwards [hpull] with ω hω
  have hfeq : f ((Finset.range t).restrict ω) = restartEpochIter A x₀ ω t :=
    extendEpochPrefix_restrict_eq (dependsOnEpochs_restartEpochIter A x₀ t) ω
  simpa [S, hfeq, restartEpochIter_succ] using hω

/-- Almost-sure geometric natural-residual decay along `restartEpochIter` (`n ≥ 4`):
`r(x_t) ≤ r(x₀) / 2^t` for `restartMeasure n`-almost every `ω`. -/
theorem ae_naturalResidual_restartEpochIter_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ}
    (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ t : ℕ, ∀ᵐ ω ∂(restartMeasure n),
      naturalResidual A (restartEpochIter A x₀ ω t) ≤ naturalResidual A x₀ / (2 : ℝ) ^ t
  | 0 => Filter.Eventually.of_forall fun _ ↦ by simp
  | t + 1 => by
    filter_upwards [ae_naturalResidual_restartEpochIter_le hA hμ hn x₀ t,
      ae_restartEpoch_halving_step hA hμ hn x₀ t] with ω hprev hstep
    exact hstep.2.trans ((div_le_div_of_nonneg_right hprev (by norm_num)).trans_eq
      (by rw [div_div, pow_succ]))

/-- Tonelli conditioning bound on the expected arithmetic operations of the `t`-th epoch (`n ≥ 4`):
`∫⁻ ω, epochLazyOps A (restartEpochIter A x₀ ω t) (ω t) ≤ 576 * nnz(A) * (log n + √n / μ)`. -/
theorem lintegral_epochLazyOps_restartEpochIter_le {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (hA : IsNNLSPlusMatrix A)
    (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (∫⁻ ω, (epochLazyOps A (restartEpochIter A x₀ ω t) (ω t) : ℝ≥0∞) ∂(restartMeasure n)) ≤
      ENNReal.ofReal
        (576 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ)) := by
  have : NeZero n := ⟨by omega⟩
  let f : (∀ _ : Finset.range t, ℕ → Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ restartEpochIter A x₀ (extendEpochPrefix t w) t
  have hf_meas : Measurable f :=
    (measurable_restartEpochIter A x₀ (by omega) t).comp (measurable_extendEpochPrefix t)
  let G : (∀ _ : Finset.range t, ℕ → Fin n) × (ℕ → Fin n) → ℝ≥0∞ :=
    fun p ↦ (epochLazyOps A (f p.1) p.2 : ℝ≥0∞)
  have hG_meas : Measurable G :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp
      ((measurable_uncurry_epochLazyOps A).comp
        ((hf_meas.comp measurable_fst).prodMk measurable_snd))
  have hcomp_eq : (fun ω : ℕ → ℕ → Fin n ↦
        (epochLazyOps A (restartEpochIter A x₀ ω t) (ω t) : ℝ≥0∞)) =
      fun ω ↦ G ((Finset.range t).restrict ω, ω t) := funext fun ω ↦ by
    have hfeq : f ((Finset.range t).restrict ω) = restartEpochIter A x₀ ω t :=
      extendEpochPrefix_restrict_eq (dependsOnEpochs_restartEpochIter A x₀ t) ω
    simp only [G, hfeq]
  rw [hcomp_eq, (measurePreserving_restrict_epoch_split (n := n) t).lintegral_comp hG_meas,
    lintegral_prod _ hG_meas.aemeasurable]
  set C : ℝ := 576 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ)
  have hinner : ∀ w, (∫⁻ ξ, G (w, ξ) ∂(iidCoordMeasure n)) ≤ ENNReal.ofReal C := fun w ↦ by
    rw [show (fun ξ ↦ G (w, ξ)) = fun ξ ↦ ENNReal.ofReal (epochLazyOps A (f w) ξ : ℝ) from
        funext fun ξ ↦ by simp [G],
      ← ofReal_integral_eq_lintegral_ofReal (integrable_epochLazyOps hA hμ hn (f w))
        (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_epochLazyOps_le hA hμ hn (f w))
  exact (lintegral_mono hinner).trans_eq (by simp)

end MultiEpochRestart

end Papers.arxiv_2203_03808
