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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2203_03808.ComplementarityBound
public import Papers.arxiv_2203_03808.Convergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Single-Epoch Adaptive Restart Stopping-Time and Wald Step-Weight Bounds

Formalization under standard Lean axioms of a single adaptive-restart halving epoch of
Scale-Invariant Non-negative Least Squares with Non-negative Data (SI-NNLS+), establishing the
expected squared natural-residual sandwich inequalities, Markov tail bounds, stopping-time
measurability and almost-sure finiteness, the explicit expected stopping-time bound, output
regularity and almost-sure residual halving, and Wald's step-weight expectation inequality:

1. **Canonical SI-NNLS+ primal average and expected natural-residual sandwich bounds**:
   `DependsOnPrefix.measurable`, `sinnlsPrimalAvg` (initializing `y₀ = yBar₀ = A x₀`), box and
   orthant feasibility `sinnlsPrimalAvg_mem_optBox` and `sinnlsPrimalAvg_mem_nonnegOrthantSet` for
   all `k : ℕ`, prefix dependence `dependsOnPrefix_sinnlsPrimalAvg`, and the expected squared
   natural-residual bounds `integral_cumStepSeq_mul_naturalResidual_sq_le_lambdaNormSq`,
   `integral_cumStepSeq_mul_naturalResidual_sq_le`, and
   `integral_naturalResidual_sq_sinnlsPrimalAvg_le`.
2. **Markov tail bound and halving stopping time**: Markov tail bound
   `measureReal_naturalResidual_gt_half_le`, stopping time `halvingStopTime` in `ℕ∞`, immediate
   halting `halvingStopTime_eq_zero_iff` and `halvingStopTime_eq_zero_of_naturalResidual_eq_zero`,
   non-halted event characterization `natCast_lt_halvingStopTime_iff`, prefix dependence
   `dependsOnPrefix_lt_halvingStopTime`, measurability `measurableSet_lt_halvingStopTime`,
   `measurableSet_halvingStopTime_eq_natCast`, and `measurable_halvingStopTime`, and stopping-time
   tail bound `measureReal_lt_halvingStopTime_le`.
3. **Almost-sure termination, expected stopping-time bound, and halving output**: telescoping tail
   series bound `tsum_inv_cumStepSeq_tail_le` (splitting at
   `M = ⌈12 n √n / μ + (5/2) n log n⌉`), summability
   `summable_measureReal_lt_halvingStopTime`, series bound `tsum_measureReal_lt_halvingStopTime_le`,
   almost-sure finiteness `ae_halvingStopTime_lt_top`, integrability
   `integrable_halvingStopTime_toNat`, tail-sum identity `integral_halvingStopTime_toNat_eq_tsum`,
   unconditional expected iteration bound `integral_halvingStopTime_toNat_le`, and epoch output
   `halvingOutput` with `measurable_halvingOutput`, `halvingOutput_mem_optBox`,
   `halvingOutput_mem_nonnegOrthantSet`, and `ae_naturalResidual_halvingOutput_le`.
4. **Wald's step-weight expectation inequality and non-vacuity witness**: measurability
   `measurable_sum_halvingStopTime_weight`, integrability `integrable_sum_halvingStopTime_weight`,
   exact pre-stopped expectation identity `integral_sum_halvingStopTime_weight_eq`, Wald's
   inequality `integral_sum_halvingStopTime_weight_le` and explicit complexity form
   `integral_sum_halvingStopTime_weight_le_explicit`, and the non-diagonal `4 × 4` intended-domain
   witness `finFour_nonDiag_restartEpoch_witness`.

## Main declarations

- SI-NNLS+ primal average and expected residual bounds: `DependsOnPrefix.measurable`,
  `sinnlsPrimalAvg`, `sinnlsPrimalAvg_mem_optBox`, `dependsOnPrefix_sinnlsPrimalAvg`,
  `integral_cumStepSeq_mul_naturalResidual_sq_le_lambdaNormSq`,
  `integral_cumStepSeq_mul_naturalResidual_sq_le`,
  `integral_naturalResidual_sq_sinnlsPrimalAvg_le`.
- Stopping time and Markov tail bounds: `measureReal_naturalResidual_gt_half_le`,
  `halvingStopTime`, `halvingStopTime_eq_zero_iff`,
  `halvingStopTime_eq_zero_of_naturalResidual_eq_zero`, `natCast_lt_halvingStopTime_iff`,
  `dependsOnPrefix_lt_halvingStopTime`, `measurableSet_lt_halvingStopTime`,
  `measurable_halvingStopTime`, `measureReal_lt_halvingStopTime_le`.
- Termination, expected stopping time, and epoch output: `tsum_inv_cumStepSeq_tail_le`,
  `summable_measureReal_lt_halvingStopTime`, `tsum_measureReal_lt_halvingStopTime_le`,
  `ae_halvingStopTime_lt_top`, `integrable_halvingStopTime_toNat`,
  `integral_halvingStopTime_toNat_eq_tsum`, `integral_halvingStopTime_toNat_le`, `halvingOutput`,
  `measurable_halvingOutput`, `halvingOutput_mem_optBox`, `ae_naturalResidual_halvingOutput_le`.
- Wald step-weight bounds and witness: `integrable_sum_halvingStopTime_weight`,
  `integral_sum_halvingStopTime_weight_eq`, `integral_sum_halvingStopTime_weight_le`,
  `integral_sum_halvingStopTime_weight_le_explicit`, `finFour_nonDiag_restartEpoch_witness`.

## Source correspondence

- `analysis.tex`: , .
- `appendices.tex`: ,
  , and the single-epoch stopping-time, Markov, and per-iteration cost
  derivations in lines 424–439.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2203_03808

/-! ### Prefix measurability, `sinnlsPrimalAvg`, and expected natural-residual sandwich bounds -/

section ResidualSandwich

/-- Any map `f : (ℕ → Fin n) → α` into a measurable space `α` that depends only on a finite prefix
`0, ..., k - 1` of the coordinate trajectory is measurable. -/
theorem DependsOnPrefix.measurable {n k : ℕ} {α : Type*} [MeasurableSpace α]
    {f : (ℕ → Fin n) → α} (hf : DependsOnPrefix k f) :
    Measurable f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro s _
    have hempty : f ⁻¹' s = ∅ := Set.eq_empty_of_forall_notMem fun ξ _ ↦ (ξ 0).elim0
    rw [hempty]
    exact MeasurableSet.empty
  · let z0 : Fin n := ⟨0, hn⟩
    let extPref : (∀ _ : Finset.range k, Fin n) → (ℕ → Fin n) :=
      fun w i ↦ if hi : i ∈ Finset.range k then w ⟨i, hi⟩ else z0
    let g : (∀ _ : Finset.range k, Fin n) → α := fun w ↦ f (extPref w)
    have hg : Measurable g := Measurable.of_discrete
    have hcomp : Measurable (g ∘ (Finset.range k).restrict (π := fun _ : ℕ ↦ Fin n)) :=
      hg.comp (Finset.measurable_restrict (X := fun _ : ℕ ↦ Fin n) (Finset.range k))
    have heq : g ∘ (Finset.range k).restrict (π := fun _ : ℕ ↦ Fin n) = f := funext fun ξ ↦
      dependsOnPrefix_iff.mp hf _ _ fun i hi ↦ by
        dsimp only [extPref]
        split_ifs with hmem
        · simp
        · exact False.elim (hmem (Finset.mem_range.mpr hi))
    rwa [heq] at hcomp

/-- Averaged primal iterate `x̃_k` of SI-NNLS+ initialized at `x₀` with canonical dual
initializations `y₀ = yBar₀ = A x₀`. -/
noncomputable def sinnlsPrimalAvg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  primalAvg A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ k

lemma sinnlsPrimalAvg_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (k : ℕ) :
    sinnlsPrimalAvg A x₀ ξ k =
      primalAvg A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ k := by rfl

/-- At `k = 0`, `sinnlsPrimalAvg A x₀ ξ 0` equals the initial point `x₀`. -/
@[simp, grind =]
theorem sinnlsPrimalAvg_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) :
    sinnlsPrimalAvg A x₀ ξ 0 = x₀ :=
  primalAvg_zero A x₀ _ _ ξ

/-- At `k = 1`, `sinnlsPrimalAvg A x₀ ξ 1` equals the first primal iterate. -/
theorem sinnlsPrimalAvg_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) :
    sinnlsPrimalAvg A x₀ ξ 1 =
      primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1 :=
  primalAvg_one A x₀ _ _ ξ

/-- For `n ≥ 2` and `k ≥ 1`, `sinnlsPrimalAvg A x₀ ξ k` belongs to `optBox A` for every `x₀`. -/
theorem sinnlsPrimalAvg_mem_optBox_of_one_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n) (ξ : ℕ → Fin n) {k : ℕ} (hk : 1 ≤ k) :
    sinnlsPrimalAvg A x₀ ξ k ∈ optBox A :=
  primalAvg_mem_optBox A x₀ _ _ ξ hn hk

/-- When `x₀ ∈ optBox A` and `n ≥ 2`, `sinnlsPrimalAvg A x₀ ξ k` belongs to `optBox A` for every
`k : ℕ` (including `k = 0`). -/
theorem sinnlsPrimalAvg_mem_optBox {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ optBox A) (hn : 2 ≤ n)
    (ξ : ℕ → Fin n) (k : ℕ) :
    sinnlsPrimalAvg A x₀ ξ k ∈ optBox A := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hx₀
  · exact sinnlsPrimalAvg_mem_optBox_of_one_le A x₀ hn ξ hk

/-- For `n ≥ 2` and `k ≥ 1`, `sinnlsPrimalAvg A x₀ ξ k` belongs to `nonnegOrthantSet n` for every
`x₀`. -/
theorem sinnlsPrimalAvg_mem_nonnegOrthantSet_of_one_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n) (ξ : ℕ → Fin n) {k : ℕ} (hk : 1 ≤ k) :
    sinnlsPrimalAvg A x₀ ξ k ∈ nonnegOrthantSet n :=
  optBox_subset_nonnegOrthantSet A (sinnlsPrimalAvg_mem_optBox_of_one_le A x₀ hn ξ hk)

/-- When `x₀ ∈ nonnegOrthantSet n` and `n ≥ 2`, `sinnlsPrimalAvg A x₀ ξ k` belongs to
`nonnegOrthantSet n` for every `k : ℕ` (including `k = 0`). -/
theorem sinnlsPrimalAvg_mem_nonnegOrthantSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegOrthantSet n) (hn : 2 ≤ n)
    (ξ : ℕ → Fin n) (k : ℕ) :
    sinnlsPrimalAvg A x₀ ξ k ∈ nonnegOrthantSet n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hx₀
  · exact sinnlsPrimalAvg_mem_nonnegOrthantSet_of_one_le A x₀ hn ξ hk

/-- `sinnlsPrimalAvg A x₀ · k` depends only on coordinates `0, ..., k` of the sampling trajectory.
-/
theorem dependsOnPrefix_sinnlsPrimalAvg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    DependsOnPrefix (k + 1) (fun ξ ↦ sinnlsPrimalAvg A x₀ ξ k) :=
  dependsOnPrefix_primalAvg A x₀ _ _ k

/-- `sinnlsPrimalAvg A x₀ · k` is measurable for every `k : ℕ`. -/
theorem measurable_sinnlsPrimalAvg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Measurable (fun ξ ↦ sinnlsPrimalAvg A x₀ ξ k) :=
  (dependsOnPrefix_sinnlsPrimalAvg A x₀ k).measurable

/-- Expected `A_k`-scaled squared natural-residual bound in terms of the `Λ`-norm distance to any
scaled NNLS+ optimal solution `xStar` (`n ≥ 4`, `k ≥ 2`):
`𝔼[A_k r(x̃_k)^2] ≤ n ‖x_0 - x⋆‖_Λ^2`. -/
theorem integral_cumStepSeq_mul_naturalResidual_sq_le_lambdaNormSq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsNNLSPlusMatrix A)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 2 ≤ k) :
    ∫ ξ, cumStepSeq n k * (naturalResidual A (sinnlsPrimalAvg A x₀ ξ k)) ^ 2
        ∂(iidCoordMeasure n) ≤
      (n : ℝ) * lambdaNormSq A (x₀ - xStar) := by
  have : NeZero n := ⟨by omega⟩
  have hAk_pos : 0 < cumStepSeq n k := cumStepSeq_pos (by omega) (by omega)
  have hpt : ∀ ξ, cumStepSeq n k * (naturalResidual A (sinnlsPrimalAvg A x₀ ξ k)) ^ 2 ≤
      (2 * (n : ℝ) * cumStepSeq n k) *
        (scaledObj A (sinnlsPrimalAvg A x₀ ξ k) - scaledObj A xStar) := fun ξ ↦ by
    have hfeas : sinnlsPrimalAvg A x₀ ξ k ∈ nonnegOrthantSet n :=
      sinnlsPrimalAvg_mem_nonnegOrthantSet_of_one_le A x₀ (by omega) ξ (by omega)
    have hres := naturalResidual_sq_le_two_mul_scaledObj_sub hA hxStar hfeas
    have hmul := mul_le_mul_of_nonneg_left hres hAk_pos.le
    linarith
  have hd_lhs : DependsOnPrefix (k + 1)
      (fun ξ ↦ cumStepSeq n k * (naturalResidual A (sinnlsPrimalAvg A x₀ ξ k)) ^ 2) :=
    (dependsOnPrefix_sinnlsPrimalAvg A x₀ k).comp
      (fun x ↦ cumStepSeq n k * (naturalResidual A x) ^ 2)
  have hd_gap : DependsOnPrefix (k + 1)
      (fun ξ ↦ scaledObj A (sinnlsPrimalAvg A x₀ ξ k) - scaledObj A xStar) :=
    (dependsOnPrefix_sinnlsPrimalAvg A x₀ k).comp (fun x ↦ scaledObj A x - scaledObj A xStar)
  have hd_rhs : DependsOnPrefix (k + 1)
      (fun ξ ↦ (2 * (n : ℝ) * cumStepSeq n k) *
        (scaledObj A (sinnlsPrimalAvg A x₀ ξ k) - scaledObj A xStar)) :=
    hd_gap.comp ((2 * (n : ℝ) * cumStepSeq n k) * ·)
  have hmono : (∫ ξ, cumStepSeq n k * (naturalResidual A (sinnlsPrimalAvg A x₀ ξ k)) ^ 2
        ∂(iidCoordMeasure n)) ≤
      ∫ ξ, (2 * (n : ℝ) * cumStepSeq n k) *
        (scaledObj A (sinnlsPrimalAvg A x₀ ξ k) - scaledObj A xStar) ∂(iidCoordMeasure n) :=
    integral_mono hd_lhs.integrable hd_rhs.integrable hpt
  rw [integral_const_mul (2 * (n : ℝ) * cumStepSeq n k)] at hmono
  have hopt := integral_scaledObj_primalAvg_sub_le x₀ hA hxStar hn hk rfl rfl
  simp_rw [← sinnlsPrimalAvg_def] at hopt
  have hcoeff_nn : 0 ≤ 2 * (n : ℝ) * cumStepSeq n k := by positivity
  have hstep := hmono.trans (mul_le_mul_of_nonneg_left hopt hcoeff_nn)
  have hrhs : (2 * (n : ℝ) * cumStepSeq n k) * (phiZero A x₀ xStar / cumStepSeq n k) =
      (n : ℝ) * lambdaNormSq A (x₀ - xStar) := by
    have hAk_ne : cumStepSeq n k ≠ 0 := hAk_pos.ne'
    calc (2 * (n : ℝ) * cumStepSeq n k) * (phiZero A x₀ xStar / cumStepSeq n k)
        = (n : ℝ) * (2 * phiZero A x₀ xStar) := by field_simp [hAk_ne]
      _ = (n : ℝ) * lambdaNormSq A (x₀ - xStar) := by
          rw [two_mul_phiZero_eq_lambdaNormSq_sub]
  exact hstep.trans_eq hrhs

/-- Expected `A_k`-scaled squared natural-residual bound in terms of the initial natural residual
(`n ≥ 4`, `k ≥ 2`): `𝔼[A_k r(x̃_k)^2] ≤ (n / μ^2) r(x_0)^2`. -/
theorem integral_cumStepSeq_mul_naturalResidual_sq_le {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (hA : IsNNLSPlusMatrix A)
    (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 2 ≤ k) :
    ∫ ξ, cumStepSeq n k * (naturalResidual A (sinnlsPrimalAvg A x₀ ξ k)) ^ 2
        ∂(iidCoordMeasure n) ≤
      ((n : ℝ) / μ ^ 2) * (naturalResidual A x₀) ^ 2 := by
  obtain ⟨xStar, hxStar, -, hsq⟩ := hμ.exists_isScaledNNLSOpt_bound x₀
  exact (integral_cumStepSeq_mul_naturalResidual_sq_le_lambdaNormSq hA hxStar hn x₀ hk).trans <|
    (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)).trans_eq (by ring)

/-- Expected squared natural-residual bound at step `k ≥ 2` (`n ≥ 4`):
`𝔼[r(x̃_k)^2] ≤ (n / (μ^2 A_k)) r(x_0)^2`. -/
theorem integral_naturalResidual_sq_sinnlsPrimalAvg_le {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (hA : IsNNLSPlusMatrix A)
    (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 2 ≤ k) :
    ∫ ξ, (naturalResidual A (sinnlsPrimalAvg A x₀ ξ k)) ^ 2 ∂(iidCoordMeasure n) ≤
      ((n : ℝ) / (μ ^ 2 * cumStepSeq n k)) * (naturalResidual A x₀) ^ 2 := by
  have hAk_pos : 0 < cumStepSeq n k := cumStepSeq_pos (by omega) (by omega)
  have hscaled := integral_cumStepSeq_mul_naturalResidual_sq_le hA hμ hn x₀ hk
  rw [integral_const_mul] at hscaled
  have hdiv := (le_div_iff₀' hAk_pos).mpr hscaled
  exact hdiv.trans_eq (by ring)

end ResidualSandwich

/-! ### Markov tail bound and halving stopping time `halvingStopTime` -/

section HalvingStopTime

/-- Markov tail bound on the probability that iteration `k ≥ 2` fails to halve a strictly positive
initial natural residual `r(x₀) > 0` (`n ≥ 4`):
`ℙ(r(x̃_k) > r(x₀) / 2) ≤ min 1 (4 n / (μ^2 A_k))`. -/
theorem measureReal_naturalResidual_gt_half_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hr₀ : 0 < naturalResidual A x₀) {k : ℕ} (hk : 2 ≤ k) :
    (iidCoordMeasure n).real
      {ξ | naturalResidual A x₀ / 2 < naturalResidual A (sinnlsPrimalAvg A x₀ ξ k)} ≤
      min 1 (4 * (n : ℝ) / (μ ^ 2 * cumStepSeq n k)) := by
  have : NeZero n := ⟨by omega⟩
  refine le_min measureReal_le_one ?_
  set S : Set (ℕ → Fin n) :=
    {ξ | naturalResidual A x₀ / 2 < naturalResidual A (sinnlsPrimalAvg A x₀ ξ k)}
  have hAk_pos : 0 < cumStepSeq n k := cumStepSeq_pos (by omega) (by omega)
  let c : ℝ := cumStepSeq n k * (naturalResidual A x₀ / 2) ^ 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hdep_r : DependsOnPrefix (k + 1)
      (fun ξ ↦ naturalResidual A (sinnlsPrimalAvg A x₀ ξ k)) :=
    (dependsOnPrefix_sinnlsPrimalAvg A x₀ k).comp (naturalResidual A)
  have hS_meas : MeasurableSet S :=
    hdep_r.measurable measurableSet_Ioi
  have hdep_ind : DependsOnPrefix (k + 1) (S.indicator fun _ ↦ c) := by
    rw [dependsOnPrefix_iff]
    intro ξ₁ ξ₂ h
    have hr_eq := dependsOnPrefix_iff.mp hdep_r ξ₁ ξ₂ h
    by_cases h1 : ξ₁ ∈ S
    · have h2 : ξ₂ ∈ S := by simpa only [S, Set.mem_ofPred_eq, ← hr_eq] using h1
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h2 : ξ₂ ∉ S := by simpa only [S, Set.mem_ofPred_eq, ← hr_eq] using h1
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hd_rhs : DependsOnPrefix (k + 1)
      (fun ξ ↦ cumStepSeq n k * (naturalResidual A (sinnlsPrimalAvg A x₀ ξ k)) ^ 2) :=
    hdep_r.comp (fun r ↦ cumStepSeq n k * r ^ 2)
  have hpt : ∀ ξ, S.indicator (fun _ ↦ c) ξ ≤
      cumStepSeq n k * (naturalResidual A (sinnlsPrimalAvg A x₀ ξ k)) ^ 2 := fun ξ ↦ by
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem hξ]
      have hlt : naturalResidual A x₀ / 2 < naturalResidual A (sinnlsPrimalAvg A x₀ ξ k) := hξ
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hlt.le 2) hAk_pos.le
    · rw [Set.indicator_of_notMem hξ]
      exact mul_nonneg hAk_pos.le (sq_nonneg _)
  have hint_le : (iidCoordMeasure n).real S * c ≤
      ((n : ℝ) / μ ^ 2) * (naturalResidual A x₀) ^ 2 := by
    have h1 := integral_mono hdep_ind.integrable hd_rhs.integrable hpt
    rw [integral_indicator_const c hS_meas, smul_eq_mul] at h1
    exact h1.trans (integral_cumStepSeq_mul_naturalResidual_sq_le hA hμ hn x₀ hk)
  have hdiv : (iidCoordMeasure n).real S ≤
      (((n : ℝ) / μ ^ 2) * (naturalResidual A x₀) ^ 2) / c :=
    (le_div_iff₀ hc_pos).mpr hint_le
  refine hdiv.trans_eq ?_
  dsimp [c]
  have hr_ne : naturalResidual A x₀ ≠ 0 := hr₀.ne'
  have hμ_ne : μ ≠ 0 := hμ.pos.ne'
  have hAk_ne : cumStepSeq n k ≠ 0 := hAk_pos.ne'
  field_simp [hr_ne, hμ_ne, hAk_ne]
  ring

/-- Stopping time `K ∈ ℕ∞` of a single SI-NNLS+ halving epoch initialized at `x₀`: the infimum of
all finite iteration counts `m : ℕ` for which `r(x̃_m) ≤ r(x₀) / 2` (equal to `⊤` if no such `m`
exists). -/
noncomputable def halvingStopTime {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧
    naturalResidual A (sinnlsPrimalAvg A x₀ ξ m) ≤ naturalResidual A x₀ / 2}

lemma halvingStopTime_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) :
    halvingStopTime A x₀ ξ =
      sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧
        naturalResidual A (sinnlsPrimalAvg A x₀ ξ m) ≤ naturalResidual A x₀ / 2} := by rfl

/-- `halvingStopTime A x₀ ξ = 0` if and only if `naturalResidual A x₀ = 0`. -/
theorem halvingStopTime_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) :
    halvingStopTime A x₀ ξ = 0 ↔ naturalResidual A x₀ = 0 := by
  rw [halvingStopTime_def, ENat.sInf_eq_zero]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨d, hd0, hle⟩ ↦ ?_, fun hr0 ↦ ⟨0, rfl, by simp [hr0]⟩⟩
  have hd : d = 0 := by exact_mod_cast hd0.symm
  subst hd
  rw [sinnlsPrimalAvg_zero] at hle
  linarith [naturalResidual_nonneg A x₀]

/-- When `naturalResidual A x₀ = 0`, the halving stopping time is `0` for every trajectory `ξ`. -/
theorem halvingStopTime_eq_zero_of_naturalResidual_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hr₀ : naturalResidual A x₀ = 0) (ξ : ℕ → Fin n) :
    halvingStopTime A x₀ ξ = 0 :=
  (halvingStopTime_eq_zero_iff A x₀ ξ).mpr hr₀

/-- When `0 < naturalResidual A x₀`, `0 < halvingStopTime A x₀ ξ` for every trajectory `ξ`. -/
theorem halvingStopTime_pos_of_naturalResidual_pos {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hr₀ : 0 < naturalResidual A x₀) (ξ : ℕ → Fin n) :
    0 < halvingStopTime A x₀ ξ :=
  pos_iff_ne_zero.mpr ((halvingStopTime_eq_zero_iff A x₀ ξ).not.mpr hr₀.ne')

/-- If iteration `d` achieves `r(x̃_d) ≤ r(x₀) / 2`, then `halvingStopTime A x₀ ξ ≤ d`. -/
theorem halvingStopTime_le_of_naturalResidual_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) {d : ℕ}
    (hd : naturalResidual A (sinnlsPrimalAvg A x₀ ξ d) ≤ naturalResidual A x₀ / 2) :
    halvingStopTime A x₀ ξ ≤ (d : ℕ∞) :=
  sInf_le ⟨d, rfl, hd⟩

/-- `halvingStopTime A x₀ ξ < ⊤` if and only if some finite iteration `d : ℕ` achieves
`r(x̃_d) ≤ r(x₀) / 2`. -/
theorem halvingStopTime_lt_top_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) :
    halvingStopTime A x₀ ξ < ⊤ ↔
      ∃ d : ℕ, naturalResidual A (sinnlsPrimalAvg A x₀ ξ d) ≤ naturalResidual A x₀ / 2 := by
  refine ⟨fun hlt ↦ ?_, fun ⟨d, hd⟩ ↦
    lt_of_le_of_lt (halvingStopTime_le_of_naturalResidual_le A x₀ ξ hd) (ENat.natCast_lt_top d)⟩
  by_contra hne
  push Not at hne
  have hempty : {k : ℕ∞ | ∃ d : ℕ, k = (d : ℕ∞) ∧
      naturalResidual A (sinnlsPrimalAvg A x₀ ξ d) ≤ naturalResidual A x₀ / 2} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro d _ hle
    exact (hne d).not_ge hle
  rw [halvingStopTime_def, hempty, sInf_empty] at hlt
  exact lt_irrefl ⊤ hlt

/-- Whenever `halvingStopTime A x₀ ξ < ⊤`, the iterate `(halvingStopTime A x₀ ξ).toNat` achieves
`r(x̃_K) ≤ r(x₀) / 2`. -/
theorem naturalResidual_sinnlsPrimalAvg_toNat_le_of_lt_top {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Fin n}
    (hlt : halvingStopTime A x₀ ξ < ⊤) :
    naturalResidual A (sinnlsPrimalAvg A x₀ ξ (halvingStopTime A x₀ ξ).toNat) ≤
      naturalResidual A x₀ / 2 := by
  classical
  have hex := (halvingStopTime_lt_top_iff A x₀ ξ).mp hlt
  let d₀ := Nat.find hex
  have hd₀_spec : naturalResidual A (sinnlsPrimalAvg A x₀ ξ d₀) ≤ naturalResidual A x₀ / 2 :=
    Nat.find_spec hex
  have heq : halvingStopTime A x₀ ξ = (d₀ : ℕ∞) := by
    refine le_antisymm (halvingStopTime_le_of_naturalResidual_le A x₀ ξ hd₀_spec) ?_
    rw [halvingStopTime_def, le_sInf_iff]
    rintro k ⟨d, rfl, hd⟩
    exact Nat.cast_le.mpr (Nat.find_min' hex hd)
  rw [heq, ENat.toNat_natCast]
  exact hd₀_spec

/-- Event equivalence: `(i : ℕ∞) < halvingStopTime A x₀ ξ` holds if and only if every iteration
`j ≤ i` has `r(x₀) / 2 < r(x̃_j)`. -/
theorem natCast_lt_halvingStopTime_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (i : ℕ) :
    (i : ℕ∞) < halvingStopTime A x₀ ξ ↔
      ∀ j ≤ i, naturalResidual A x₀ / 2 < naturalResidual A (sinnlsPrimalAvg A x₀ ξ j) := by
  have hsucc : (i : ℕ∞) < halvingStopTime A x₀ ξ ↔
      ((i + 1 : ℕ) : ℕ∞) ≤ halvingStopTime A x₀ ξ := by
    cases h : halvingStopTime A x₀ ξ with
    | top => simp
    | coe d =>
      simp only [Nat.cast_lt, Nat.cast_le]
      omega
  rw [hsucc, halvingStopTime_def, le_sInf_iff]
  refine ⟨fun h j hj ↦ ?_, fun h k hk ↦ ?_⟩
  · by_contra hle
    push Not at hle
    have hge : ((i + 1 : ℕ) : ℕ∞) ≤ (j : ℕ∞) := h (j : ℕ∞) ⟨j, rfl, hle⟩
    have hj_ge : i + 1 ≤ j := Nat.cast_le.mp hge
    omega
  · obtain ⟨j, rfl, hj⟩ := hk
    by_contra hlt
    have hj_le : j ≤ i := by
      have : j < i + 1 := Nat.cast_lt.mp (lt_of_not_ge hlt)
      omega
    exact (h j hj_le).not_ge hj

/-- For every `i : ℕ`, the non-halted indicator
`ξ ↦ if (i : ℕ∞) < halvingStopTime A x₀ ξ then (1 : ℝ) else 0` depends only on prefix coordinates
`0, ..., i` (`DependsOnPrefix (i + 1)`). -/
theorem dependsOnPrefix_lt_halvingStopTime {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    DependsOnPrefix (i + 1)
      (fun ξ ↦ if (i : ℕ∞) < halvingStopTime A x₀ ξ then (1 : ℝ) else 0) := by
  rw [dependsOnPrefix_iff]
  intro ξ₁ ξ₂ h
  have hiff : ((i : ℕ∞) < halvingStopTime A x₀ ξ₁) ↔
      ((i : ℕ∞) < halvingStopTime A x₀ ξ₂) := by
    rw [natCast_lt_halvingStopTime_iff, natCast_lt_halvingStopTime_iff]
    refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
    have havg := dependsOnPrefix_iff.mp (dependsOnPrefix_sinnlsPrimalAvg A x₀ j) ξ₁ ξ₂
      fun r hr ↦ h r (by omega)
    rw [havg]
  by_cases h1 : (i : ℕ∞) < halvingStopTime A x₀ ξ₁
  · have h2 := hiff.mp h1
    simp [h1, h2]
  · have h2 := hiff.not.mp h1
    simp [h1, h2]

/-- Measurability of the non-halted event `{ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ}` for every
`i : ℕ`. -/
theorem measurableSet_lt_halvingStopTime {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    MeasurableSet {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ} := by
  let ind : (ℕ → Fin n) → ℝ :=
    fun ξ ↦ if (i : ℕ∞) < halvingStopTime A x₀ ξ then (1 : ℝ) else 0
  have hind : Measurable ind := (dependsOnPrefix_lt_halvingStopTime A x₀ i).measurable
  have hpre : ind ⁻¹' {(1 : ℝ)} = {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ} := by
    ext ξ
    simp only [ind, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    split_ifs with h
    · simp [h]
    · norm_num [h]
  rw [← hpre]
  exact hind (measurableSet_singleton 1)

/-- Measurability of the exact halting-step event `{ξ | halvingStopTime A x₀ ξ = (d : ℕ∞)}` for
every `d : ℕ`. -/
theorem measurableSet_halvingStopTime_eq_natCast {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (d : ℕ) :
    MeasurableSet {ξ | halvingStopTime A x₀ ξ = (d : ℕ∞)} := by
  rcases d with _ | d
  · have heq : {ξ | halvingStopTime A x₀ ξ = ((0 : ℕ) : ℕ∞)} =
        {ξ | ((0 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ}ᶜ := by
      ext ξ
      simp only [Nat.cast_zero, Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, nonpos_iff_eq_zero]
    rw [heq]
    exact (measurableSet_lt_halvingStopTime A x₀ 0).compl
  · have heq : {ξ | halvingStopTime A x₀ ξ = ((d + 1 : ℕ) : ℕ∞)} =
        {ξ | (d : ℕ∞) < halvingStopTime A x₀ ξ} ∩
          {ξ | ((d + 1 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ}ᶜ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_lt]
      cases h : halvingStopTime A x₀ ξ with
      | top => exact iff_of_false (ENat.top_ne_natCast (d + 1)) (by simp)
      | coe r =>
        simp only [Nat.cast_inj, Nat.cast_lt, Nat.cast_le]
        omega
    rw [heq]
    exact (measurableSet_lt_halvingStopTime A x₀ d).inter
      (measurableSet_lt_halvingStopTime A x₀ (d + 1)).compl

/-- `halvingStopTime A x₀` is a measurable `ℕ∞`-valued random variable. -/
theorem measurable_halvingStopTime {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Measurable (halvingStopTime A x₀) :=
  ENat.measurable_iff.mpr (measurableSet_halvingStopTime_eq_natCast A x₀)

/-- Tail-event inclusion `{ξ | i < halvingStopTime A x₀ ξ} ⊆ {ξ | r(x₀) / 2 < r(x̃_i)}`. -/
theorem setOf_lt_halvingStopTime_subset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ} ⊆
      {ξ | naturalResidual A x₀ / 2 < naturalResidual A (sinnlsPrimalAvg A x₀ ξ i)} :=
  fun ξ hξ ↦ (natCast_lt_halvingStopTime_iff A x₀ ξ i).mp hξ i le_rfl

/-- Markov tail bound for the halving stopping time at iteration `i ≥ 2` when `r(x₀) > 0`
(`n ≥ 4`): `ℙ(K > i) ≤ min 1 (4 n / (μ^2 A_i))`. -/
theorem measureReal_lt_halvingStopTime_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hr₀ : 0 < naturalResidual A x₀) {i : ℕ} (hi : 2 ≤ i) :
    (iidCoordMeasure n).real {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ} ≤
      min 1 (4 * (n : ℝ) / (μ ^ 2 * cumStepSeq n i)) := by
  have : NeZero n := ⟨by omega⟩
  exact (measureReal_mono (setOf_lt_halvingStopTime_subset A x₀ i)).trans
    (measureReal_naturalResidual_gt_half_le hA hμ hn x₀ hr₀ hi)

end HalvingStopTime

/-! ### Series bound, almost-sure termination, expected stopping time, and `halvingOutput` -/

section ExpectedStopTimeAndOutput

private lemma one_lt_log_nat_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hexp_lt : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp_lt

private lemma inv_cumStepSeq_tail_term_le {n : ℕ} {μ : ℝ} (hn : 4 ≤ n) (hμ : 0 < μ) (j : ℕ) :
    let B : ℝ := 12 * (n : ℝ) * Real.sqrt (n : ℝ) / μ
    let L : ℝ := (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)
    let M : ℕ := Nat.ceil (B + L)
    4 * (n : ℝ) / (μ ^ 2 * cumStepSeq n (M + 1 + j)) ≤
      B ^ 2 / (B + (j : ℝ)) - B ^ 2 / (B + ((j + 1 : ℕ) : ℝ)) := by
  intro B L M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : 1 < Real.log (n : ℝ) := one_lt_log_nat_of_four_le hn
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hM_ge : B + L ≤ (M : ℝ) := Nat.le_ceil (B + L)
  have hBj_pos : 0 < B + (j : ℝ) := by positivity
  have hBj1_pos : 0 < B + (j : ℝ) + 1 := by positivity
  have hdiff_ge : B + (j : ℝ) + 1 ≤ ((M + 1 + j : ℕ) : ℝ) - L := by
    push_cast
    linarith
  have hlog_bound : L ≤ ((M + 1 + j : ℕ) : ℝ) := by linarith
  have hA_ge : (B + (j : ℝ) + 1) ^ 2 / (36 * (n : ℝ) ^ 2) ≤ cumStepSeq n (M + 1 + j) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hBj1_pos.le hdiff_ge 2) (by positivity)).trans
      (cumStepSeq_ge_of_log_bound hn hlog_bound)
  have hB_sq : B ^ 2 = 4 * (n : ℝ) * (36 * (n : ℝ) ^ 2) / μ ^ 2 := by
    dsimp [B]
    have hμ_ne : μ ≠ 0 := hμ.ne'
    field_simp [hμ_ne]
    rw [Real.sq_sqrt hn_pos.le]
    ring
  have hstep1 : 4 * (n : ℝ) / (μ ^ 2 * cumStepSeq n (M + 1 + j)) ≤
      B ^ 2 / (B + (j : ℝ) + 1) ^ 2 := by
    have hdenom_pos : 0 < μ ^ 2 * ((B + (j : ℝ) + 1) ^ 2 / (36 * (n : ℝ) ^ 2)) := by positivity
    have h1 : 4 * (n : ℝ) / (μ ^ 2 * cumStepSeq n (M + 1 + j)) ≤
        4 * (n : ℝ) / (μ ^ 2 * ((B + (j : ℝ) + 1) ^ 2 / (36 * (n : ℝ) ^ 2))) :=
      div_le_div_of_nonneg_left (by positivity) hdenom_pos
        (mul_le_mul_of_nonneg_left hA_ge (sq_nonneg μ))
    refine h1.trans_eq ?_
    rw [hB_sq]
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hBj1_ne : B + (j : ℝ) + 1 ≠ 0 := hBj1_pos.ne'
    field_simp [hμ_ne, hn_ne, hBj1_ne]
  have htele : B ^ 2 / (B + (j : ℝ) + 1) ^ 2 ≤
      B ^ 2 / (B + (j : ℝ)) - B ^ 2 / (B + ((j + 1 : ℕ) : ℝ)) := by
    push_cast
    rw [div_sub_div _ _ hBj_pos.ne' (by linarith : B + ((j : ℝ) + 1) ≠ 0)]
    have hnum : B ^ 2 * (B + ((j : ℝ) + 1)) - (B + (j : ℝ)) * B ^ 2 = B ^ 2 := by ring
    rw [hnum]
    refine div_le_div_of_nonneg_left (sq_nonneg B) (by positivity) ?_
    nlinarith
  exact hstep1.trans htele

/-- Telescoping tail-series bound above the split index
`M = ⌈12 n √n / μ + (5 / 2) n log n⌉` (`n ≥ 4`, `μ > 0`):
`∑' j, 4 n / (μ^2 A_{M + 1 + j}) ≤ 12 n √n / μ`. -/
theorem tsum_inv_cumStepSeq_tail_le {n : ℕ} {μ : ℝ} (hn : 4 ≤ n) (hμ : 0 < μ) :
    let M : ℕ := Nat.ceil
      (12 * (n : ℝ) * Real.sqrt (n : ℝ) / μ + (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ))
    (∑' j : ℕ, 4 * (n : ℝ) / (μ ^ 2 * cumStepSeq n (M + 1 + j))) ≤
      12 * (n : ℝ) * Real.sqrt (n : ℝ) / μ := by
  intro M
  let B : ℝ := 12 * (n : ℝ) * Real.sqrt (n : ℝ) / μ
  have hB_pos : 0 < B := by dsimp [B]; positivity
  refine Real.tsum_le_of_sum_range_le
    (fun j ↦ div_nonneg (by positivity) (mul_nonneg (sq_nonneg μ)
      (cumStepSeq_nonneg (by omega) _))) fun N ↦ ?_
  let g : ℕ → ℝ := fun j ↦ B ^ 2 / (B + (j : ℝ))
  have hsum_le : ∑ j ∈ Finset.range N, 4 * (n : ℝ) / (μ ^ 2 * cumStepSeq n (M + 1 + j)) ≤
      ∑ j ∈ Finset.range N, (g j - g (j + 1)) :=
    Finset.sum_le_sum fun j _ ↦ inv_cumStepSeq_tail_term_le hn hμ j
  rw [Finset.sum_range_sub' g N] at hsum_le
  have hg0 : g 0 = B := by dsimp [g]; simp [sq, mul_div_cancel_right₀ _ hB_pos.ne']
  have hgN_nn : 0 ≤ g N := by dsimp [g]; positivity
  linarith

private lemma sum_range_measureReal_lt_halvingStopTime_le {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (hA : IsNNLSPlusMatrix A)
    (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    (∑ i ∈ Finset.range N,
        (iidCoordMeasure n).real {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ}) ≤
      24 * (n : ℝ) * Real.sqrt (n : ℝ) / μ + (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 2 := by
  have : NeZero n := ⟨by omega⟩
  have hμ_pos : 0 < μ := hμ.pos
  have hlog : 1 < Real.log (n : ℝ) := one_lt_log_nat_of_four_le hn
  let B : ℝ := 12 * (n : ℝ) * Real.sqrt (n : ℝ) / μ
  let L : ℝ := (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hL_pos : 0 < L := by dsimp [L]; positivity
  rcases eq_or_lt_of_le (naturalResidual_nonneg A x₀) with hr0 | hr_pos
  · have hzero : ∀ i : ℕ,
        (iidCoordMeasure n).real {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ} = 0 := fun i ↦ by
      have hempty : {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ} = ∅ := by
        ext ξ
        simp [halvingStopTime_eq_zero_of_naturalResidual_eq_zero A hr0.symm ξ]
      simp [hempty]
    simp only [hzero, Finset.sum_const_zero]
    positivity
  · let M : ℕ := Nat.ceil (B + L)
    let p : ℕ → ℝ := fun i ↦ (iidCoordMeasure n).real {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ}
    have hp_nn : ∀ i, 0 ≤ p i := fun _ ↦ measureReal_nonneg
    have hM_lt : (M : ℝ) < B + L + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM_ge1 : 1 ≤ M := by
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by
        have hL4 : (10 : ℝ) < L := by dsimp [L]; nlinarith
        linarith [Nat.le_ceil (B + L)]
      exact_mod_cast h1
    have hM_ge2 : 2 ≤ M + 1 := by omega
    have hsub_range : ∑ i ∈ Finset.range N, p i ≤ ∑ i ∈ Finset.range ((M + 1) + N), p i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ ↦ hp_nn i
    rw [Finset.sum_range_add] at hsub_range
    have hhead : ∑ i ∈ Finset.range (M + 1), p i ≤ B + L + 2 := by
      have h1 : ∑ i ∈ Finset.range (M + 1), p i ≤ ∑ _ ∈ Finset.range (M + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ measureReal_le_one
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
        Nat.cast_one] at h1
      linarith
    let g : ℕ → ℝ := fun j ↦ B ^ 2 / (B + (j : ℝ))
    have htail : ∑ j ∈ Finset.range N, p (M + 1 + j) ≤ B := by
      have hterm : ∀ j ∈ Finset.range N, p (M + 1 + j) ≤ g j - g (j + 1) := fun j _ ↦ by
        have hmarkov := measureReal_lt_halvingStopTime_le hA hμ hn x₀ hr_pos
          (i := M + 1 + j) (by omega)
        exact (hmarkov.trans (min_le_right _ _)).trans (inv_cumStepSeq_tail_term_le hn hμ_pos j)
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_range_sub' g N] at hsum
      have hg0 : g 0 = B := by dsimp [g]; simp [sq, mul_div_cancel_right₀ _ hB_pos.ne']
      have hgN_nn : 0 ≤ g N := by dsimp [g]; positivity
      linarith
    have htot : (B + L + 2) + B =
        24 * (n : ℝ) * Real.sqrt (n : ℝ) / μ +
          (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 2 := by
      dsimp [B, L]; ring
    linarith

/-- Summability of the stopping-time tail probabilities `∑' i, ℙ(K > i)` for any `x₀` (`n ≥ 4`). -/
theorem summable_measureReal_lt_halvingStopTime {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Summable (fun i : ℕ ↦
      (iidCoordMeasure n).real {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ}) :=
  summable_of_sum_range_le (fun _ ↦ measureReal_nonneg)
    (sum_range_measureReal_lt_halvingStopTime_le hA hμ hn x₀)

/-- Explicit upper bound on the tail-probability series `∑' i, ℙ(K > i)` (`n ≥ 4`):
`∑' i, ℙ(K > i) ≤ 24 n √n / μ + (5 / 2) n log n + 2`. -/
theorem tsum_measureReal_lt_halvingStopTime_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∑' i : ℕ, (iidCoordMeasure n).real {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ}) ≤
      24 * (n : ℝ) * Real.sqrt (n : ℝ) / μ +
        (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 2 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ measureReal_nonneg)
    (sum_range_measureReal_lt_halvingStopTime_le hA hμ hn x₀)

/-- Almost-sure termination of a single SI-NNLS+ halving epoch (`n ≥ 4`):
`halvingStopTime A x₀ ξ < ⊤` for `iidCoordMeasure n`-almost every `ξ`. -/
theorem ae_halvingStopTime_lt_top {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ξ ∂(iidCoordMeasure n), halvingStopTime A x₀ ξ < ⊤ := by
  have : NeZero n := ⟨by omega⟩
  rw [ae_iff]
  have hset : {ξ | ¬ halvingStopTime A x₀ ξ < ⊤} = {ξ | halvingStopTime A x₀ ξ = ⊤} := by
    ext ξ; simp [lt_top_iff_ne_top]
  rw [hset]
  set S_top : Set (ℕ → Fin n) := {ξ | halvingStopTime A x₀ ξ = ⊤}
  let p : ℕ → ℝ := fun i ↦ (iidCoordMeasure n).real {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ}
  have hle : ∀ i : ℕ, (iidCoordMeasure n).real S_top ≤ p i := fun i ↦
    measureReal_mono fun ξ (hξ : halvingStopTime A x₀ ξ = ⊤) ↦ by
      simp [Set.mem_ofPred_eq, hξ]
  have htend := (summable_measureReal_lt_halvingStopTime hA hμ hn x₀).tendsto_atTop_zero
  have hle0 : (iidCoordMeasure n).real S_top ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hle)
  have hreal0 : (iidCoordMeasure n).real S_top = 0 :=
    le_antisymm hle0 measureReal_nonneg
  rw [measureReal_def] at hreal0
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)

private lemma lintegral_halvingStopTime_toNat_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∫⁻ ξ, ((halvingStopTime A x₀ ξ).toNat : ℝ≥0∞) ∂(iidCoordMeasure n)) =
      ENNReal.ofReal
        (∑' i : ℕ, (iidCoordMeasure n).real {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ}) := by
  have : NeZero n := ⟨by omega⟩
  let E : ℕ → Set (ℕ → Fin n) := fun i ↦ {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ}
  have hE_meas : ∀ i, MeasurableSet (E i) := measurableSet_lt_halvingStopTime A x₀
  have hae : (fun ξ ↦ ((halvingStopTime A x₀ ξ).toNat : ℝ≥0∞)) =ᵐ[iidCoordMeasure n]
      fun ξ ↦ ∑' i : ℕ, (E i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ := by
    filter_upwards [ae_halvingStopTime_lt_top hA hμ hn x₀] with ξ hξ
    let τ := (halvingStopTime A x₀ ξ).toNat
    have hτ : halvingStopTime A x₀ ξ = (τ : ℕ∞) := (ENat.natCast_toNat hξ.ne).symm
    have hsum : (∑' i : ℕ, (E i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ) =
        ∑ i ∈ Finset.range τ, (E i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ := by
      refine tsum_eq_sum fun i hi ↦ ?_
      rw [Finset.mem_range, not_lt] at hi
      have hnot : ξ ∉ E i := by
        simp only [E, Set.mem_ofPred_eq, hτ, Nat.cast_lt, not_lt]
        exact hi
      exact Set.indicator_of_notMem hnot _
    rw [hsum]
    have hones : ∀ i ∈ Finset.range τ,
        (E i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ = (1 : ℝ≥0∞) :=
      fun i hi ↦ by
        rw [Finset.mem_range] at hi
        have hmem : ξ ∈ E i := by simp [E, hτ, hi]
        exact Set.indicator_of_mem hmem _
    rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_range, nsmul_one]
  rw [lintegral_congr_ae hae, lintegral_tsum fun i ↦
    (measurable_const.indicator (hE_meas i)).aemeasurable]
  have hterm : ∀ i : ℕ,
      (∫⁻ ξ, (E i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ ∂(iidCoordMeasure n)) =
        ENNReal.ofReal ((iidCoordMeasure n).real (E i)) := fun i ↦ by
    rw [lintegral_indicator_const (hE_meas i) 1, one_mul,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [tsum_congr hterm]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg)
    (summable_measureReal_lt_halvingStopTime hA hμ hn x₀)).symm

/-- Bochner integrability of the stopping time `ξ ↦ ((halvingStopTime A x₀ ξ).toNat : ℝ)` under
`iidCoordMeasure n` (`n ≥ 4`). -/
theorem integrable_halvingStopTime_toNat {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ ↦ ((halvingStopTime A x₀ ξ).toNat : ℝ)) (iidCoordMeasure n) := by
  let g : (ℕ → Fin n) → ℝ≥0∞ := fun ξ ↦ ((halvingStopTime A x₀ ξ).toNat : ℝ≥0∞)
  have hg_meas : Measurable g :=
    (Measurable.of_discrete (f := fun k : ℕ∞ ↦ (k.toNat : ℝ≥0∞))).comp
      (measurable_halvingStopTime A x₀)
  have hfi : (∫⁻ ξ, g ξ ∂(iidCoordMeasure n)) ≠ ∞ := by
    rw [lintegral_halvingStopTime_toNat_eq hA hμ hn x₀]
    exact ENNReal.ofReal_ne_top
  simpa [g, ENNReal.toReal_natCast] using
    integrable_toReal_of_lintegral_ne_top hg_meas.aemeasurable hfi

/-- Tail-probability series identity for the expected stopping time (`n ≥ 4`):
`𝔼[K] = ∑' i, ℙ(K > i)`. -/
theorem integral_halvingStopTime_toNat_eq_tsum {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ, ((halvingStopTime A x₀ ξ).toNat : ℝ) ∂(iidCoordMeasure n)) =
      ∑' i : ℕ, (iidCoordMeasure n).real {ξ | (i : ℕ∞) < halvingStopTime A x₀ ξ} := by
  let g : (ℕ → Fin n) → ℝ≥0∞ := fun ξ ↦ ((halvingStopTime A x₀ ξ).toNat : ℝ≥0∞)
  have hg_meas : Measurable g :=
    (Measurable.of_discrete (f := fun k : ℕ∞ ↦ (k.toNat : ℝ≥0∞))).comp
      (measurable_halvingStopTime A x₀)
  have hlt : ∀ᵐ ξ ∂(iidCoordMeasure n), g ξ < ∞ :=
    Filter.Eventually.of_forall fun ξ ↦ ENNReal.natCast_lt_top _
  have htoReal : (∫ ξ, (g ξ).toReal ∂(iidCoordMeasure n)) =
      (∫⁻ ξ, g ξ ∂(iidCoordMeasure n)).toReal :=
    integral_toReal hg_meas.aemeasurable hlt
  simp only [g, ENNReal.toReal_natCast] at htoReal
  rw [htoReal, lintegral_halvingStopTime_toNat_eq hA hμ hn x₀,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)]

/-- When `naturalResidual A x₀ = 0`, the expected stopping time is `0`. -/
theorem integral_halvingStopTime_toNat_eq_zero_of_naturalResidual_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hr₀ : naturalResidual A x₀ = 0) :
    (∫ ξ, ((halvingStopTime A x₀ ξ).toNat : ℝ) ∂(iidCoordMeasure n)) = 0 := by
  have hzero : (fun ξ : ℕ → Fin n ↦ ((halvingStopTime A x₀ ξ).toNat : ℝ)) = fun _ ↦ 0 := by
    ext ξ
    rw [halvingStopTime_eq_zero_of_naturalResidual_eq_zero A hr₀ ξ, ENat.toNat_zero, Nat.cast_zero]
  rw [hzero, integral_zero]

/-- Unconditional expected iteration bound for a single SI-NNLS+ halving epoch (`n ≥ 4`, valid for
every `x₀ ∈ ℝ^n` whether `r(x₀) > 0` or `r(x₀) = 0`):
`𝔼[K] ≤ 24 n √n / μ + (5 / 2) n log n + 2`. -/
theorem integral_halvingStopTime_toNat_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ, ((halvingStopTime A x₀ ξ).toNat : ℝ) ∂(iidCoordMeasure n)) ≤
      24 * (n : ℝ) * Real.sqrt (n : ℝ) / μ +
        (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 2 := by
  rw [integral_halvingStopTime_toNat_eq_tsum hA hμ hn x₀]
  exact tsum_measureReal_lt_halvingStopTime_le hA hμ hn x₀

/-- Output iterate of a single SI-NNLS+ halving epoch initialized at `x₀`: equals
`sinnlsPrimalAvg A x₀ ξ (halvingStopTime A x₀ ξ).toNat` when `halvingStopTime A x₀ ξ < ⊤`, and
defaults to `x₀` if `halvingStopTime A x₀ ξ = ⊤`. -/
noncomputable def halvingOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) : EuclideanSpace ℝ (Fin n) :=
  if halvingStopTime A x₀ ξ = ⊤ then x₀
  else sinnlsPrimalAvg A x₀ ξ (halvingStopTime A x₀ ξ).toNat

lemma halvingOutput_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) :
    halvingOutput A x₀ ξ =
      if halvingStopTime A x₀ ξ = ⊤ then x₀
      else sinnlsPrimalAvg A x₀ ξ (halvingStopTime A x₀ ξ).toNat := by rfl

/-- Uniform representation `halvingOutput A x₀ ξ = sinnlsPrimalAvg A x₀ ξ K.toNat` (since
`(⊤ : ℕ∞).toNat = 0` and `sinnlsPrimalAvg A x₀ ξ 0 = x₀`). -/
theorem halvingOutput_eq_sinnlsPrimalAvg_toNat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) :
    halvingOutput A x₀ ξ = sinnlsPrimalAvg A x₀ ξ (halvingStopTime A x₀ ξ).toNat := by
  rw [halvingOutput_def]
  split_ifs with htop
  · rw [htop, ENat.toNat_top, sinnlsPrimalAvg_zero]
  · rfl

/-- When `naturalResidual A x₀ = 0`, `halvingOutput A x₀ ξ = x₀` for every trajectory `ξ`. -/
theorem halvingOutput_of_naturalResidual_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hr₀ : naturalResidual A x₀ = 0) (ξ : ℕ → Fin n) :
    halvingOutput A x₀ ξ = x₀ := by
  rw [halvingOutput_eq_sinnlsPrimalAvg_toNat,
    halvingStopTime_eq_zero_of_naturalResidual_eq_zero A hr₀ ξ, ENat.toNat_zero,
    sinnlsPrimalAvg_zero]

/-- `halvingOutput A x₀` is measurable from `(ℕ → Fin n)` to `EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_halvingOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Measurable (halvingOutput A x₀) := by
  intro U hU
  have htoNat_meas : Measurable (fun ξ ↦ (halvingStopTime A x₀ ξ).toNat) :=
    (Measurable.of_discrete (f := ENat.toNat)).comp (measurable_halvingStopTime A x₀)
  have hdecomp : halvingOutput A x₀ ⁻¹' U =
      ⋃ d : ℕ, ({ξ | (halvingStopTime A x₀ ξ).toNat = d} ∩
        (fun ξ ↦ sinnlsPrimalAvg A x₀ ξ d) ⁻¹' U) := by
    ext ξ
    simp only [Set.mem_preimage, halvingOutput_eq_sinnlsPrimalAvg_toNat, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨d, hd, h⟩ ↦ hd.symm ▸ h⟩
  rw [hdecomp]
  exact MeasurableSet.iUnion fun d ↦
    (htoNat_meas (measurableSet_singleton d)).inter (measurable_sinnlsPrimalAvg A x₀ d hU)

/-- Pointwise box invariance: if `x₀ ∈ optBox A` and `n ≥ 2`, then `halvingOutput A x₀ ξ ∈ optBox A`
for every trajectory `ξ`. -/
theorem halvingOutput_mem_optBox {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ optBox A) (hn : 2 ≤ n) (ξ : ℕ → Fin n) :
    halvingOutput A x₀ ξ ∈ optBox A := by
  rw [halvingOutput_eq_sinnlsPrimalAvg_toNat]
  exact sinnlsPrimalAvg_mem_optBox hx₀ hn ξ _

/-- Pointwise orthant invariance: if `x₀ ∈ nonnegOrthantSet n` and `n ≥ 2`, then
`halvingOutput A x₀ ξ ∈ nonnegOrthantSet n` for every trajectory `ξ`. -/
theorem halvingOutput_mem_nonnegOrthantSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegOrthantSet n) (hn : 2 ≤ n)
    (ξ : ℕ → Fin n) :
    halvingOutput A x₀ ξ ∈ nonnegOrthantSet n := by
  rw [halvingOutput_eq_sinnlsPrimalAvg_toNat]
  exact sinnlsPrimalAvg_mem_nonnegOrthantSet A hx₀ hn ξ _

/-- Almost-sure residual halving of `halvingOutput` (`n ≥ 4`, valid for every `x₀ ∈ ℝ^n`):
`r(halvingOutput A x₀ ξ) ≤ r(x₀) / 2` for `iidCoordMeasure n`-almost every `ξ`. -/
theorem ae_naturalResidual_halvingOutput_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ξ ∂(iidCoordMeasure n),
      naturalResidual A (halvingOutput A x₀ ξ) ≤ naturalResidual A x₀ / 2 := by
  filter_upwards [ae_halvingStopTime_lt_top hA hμ hn x₀] with ξ hξ
  rw [halvingOutput_eq_sinnlsPrimalAvg_toNat]
  exact naturalResidual_sinnlsPrimalAvg_toNat_le_of_lt_top A x₀ hξ

end ExpectedStopTimeAndOutput

/-! ### Wald's step-weight expectation inequality for `halvingStopTime` -/

section WaldStepWeight

/-- Measurability of the stopped coordinate-weight sum
`ξ ↦ ∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i)`. -/
theorem measurable_sum_halvingStopTime_weight {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) :
    Measurable (fun ξ ↦ ∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i)) := by
  intro U hU
  have htoNat_meas : Measurable (fun ξ ↦ (halvingStopTime A x₀ ξ).toNat) :=
    (Measurable.of_discrete (f := ENat.toNat)).comp (measurable_halvingStopTime A x₀)
  have hfixed_meas : ∀ d : ℕ, Measurable (fun ξ : ℕ → Fin n ↦ ∑ i ∈ Finset.Icc 2 d, w (ξ i)) :=
    fun d ↦ (DependsOnPrefix.finset_sum (Finset.Icc 2 d) fun i hi ↦
      (dependsOnPrefix_eval (k := d + 1)
        (by rw [Finset.mem_Icc] at hi; omega)).comp w).measurable
  have hdecomp : (fun ξ ↦ ∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i)) ⁻¹' U =
      ⋃ d : ℕ, ({ξ | (halvingStopTime A x₀ ξ).toNat = d} ∩
        (fun ξ ↦ ∑ i ∈ Finset.Icc 2 d, w (ξ i)) ⁻¹' U) := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨d, hd, h⟩ ↦ hd.symm ▸ h⟩
  rw [hdecomp]
  exact MeasurableSet.iUnion fun d ↦
    (htoNat_meas (measurableSet_singleton d)).inter (hfixed_meas d hU)

private lemma lintegral_ofReal_sum_halvingStopTime_weight_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (hA : IsNNLSPlusMatrix A)
    (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (∫⁻ ξ, ENNReal.ofReal
        (∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i))
        ∂(iidCoordMeasure n)) =
      ENNReal.ofReal (((n : ℝ)⁻¹ * ∑ j : Fin n, w j) *
        ∑' k : ℕ, (iidCoordMeasure n).real
          {ξ | ((k + 1 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ}) := by
  have : NeZero n := ⟨by omega⟩
  let wBar : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, w j
  have hwBar_nn : 0 ≤ wBar :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun j _ ↦ hw j)
  let f : ℕ → (ℕ → Fin n) → ℝ := fun k ξ ↦
    if ((k + 1 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ then w (ξ (k + 2)) else 0
  have hf_nn : ∀ k ξ, 0 ≤ f k ξ := fun k ξ ↦ by
    dsimp [f]
    split_ifs
    · exact hw _
    · exact le_rfl
  have hf_dep : ∀ k : ℕ, DependsOnPrefix (k + 3) (f k) := fun k ↦ by
    let ind := fun ξ ↦ if ((k + 1 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ then (1 : ℝ) else 0
    have hind : DependsOnPrefix (k + 3) ind :=
      (dependsOnPrefix_lt_halvingStopTime A x₀ (k + 1)).mono (by omega)
    have hw_dep : DependsOnPrefix (k + 3) (fun ξ : ℕ → Fin n ↦ w (ξ (k + 2))) :=
      (dependsOnPrefix_eval (by omega)).comp w
    have hmul : f k = fun ξ ↦ ind ξ * w (ξ (k + 2)) := by
      ext ξ; dsimp [f, ind]; split_ifs <;> ring
    rw [hmul]
    exact DependsOnPrefix.comp₂ (· * ·) hind hw_dep
  have hf_int_eq : ∀ k : ℕ, ∫ ξ, f k ξ ∂(iidCoordMeasure n) =
      wBar * (iidCoordMeasure n).real
        {ξ | ((k + 1 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ} := fun k ↦ by
    let ind := fun ξ ↦ if ((k + 1 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ then (1 : ℝ) else 0
    let H : (ℕ → Fin n) → Fin n → ℝ := fun ξ j ↦ ind ξ * w j
    have hH_dep : ∀ j, DependsOnPrefix (k + 2) (fun ξ ↦ H ξ j) := fun j ↦
      (dependsOnPrefix_lt_halvingStopTime A x₀ (k + 1)).comp (· * w j)
    have hf_H : f k = fun ξ ↦ H ξ (ξ (k + 2)) := by
      ext ξ; dsimp [f, H, ind]; split_ifs <;> ring
    rw [hf_H, integral_eval_coord_of_dependsOnPrefix hH_dep]
    let E : Set (ℕ → Fin n) := {ξ | ((k + 1 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ}
    have havg : (fun ξ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, H ξ j) = E.indicator (fun _ ↦ wBar) := by
      ext ξ
      by_cases hξ : ((k + 1 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ
      · have hmem : ξ ∈ E := hξ
        rw [Set.indicator_of_mem hmem]
        dsimp [H, ind, wBar]
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hξ)]
        simp
      · have hnot : ξ ∉ E := hξ
        rw [Set.indicator_of_notMem hnot]
        dsimp [H, ind]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hξ h)]
        simp
    rw [havg, integral_indicator_const wBar (measurableSet_lt_halvingStopTime A x₀ (k + 1)),
      smul_eq_mul, mul_comm]
  have hae : (fun ξ ↦ ENNReal.ofReal
      (∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i))) =ᵐ[iidCoordMeasure n]
      fun ξ ↦ ∑' k : ℕ, ENNReal.ofReal (f k ξ) := by
    filter_upwards [ae_halvingStopTime_lt_top hA hμ hn x₀] with ξ hξ
    set τ := (halvingStopTime A x₀ ξ).toNat
    have hτ : halvingStopTime A x₀ ξ = (τ : ℕ∞) := (ENat.natCast_toNat hξ.ne).symm
    have hsum_eq : (∑' k : ℕ, ENNReal.ofReal (f k ξ)) =
        ∑ k ∈ Finset.range (τ - 1), ENNReal.ofReal (f k ξ) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      have hnot : ¬ (((k + 1 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ) := by
        rw [hτ, Nat.cast_lt]
        omega
      dsimp [f]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), ENNReal.ofReal_zero]
    rw [hsum_eq]
    have hterm_eq : ∀ k ∈ Finset.range (τ - 1),
        ENNReal.ofReal (f k ξ) = ENNReal.ofReal (w (ξ (k + 2))) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hlt : ((k + 1 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ := by
        rw [hτ, Nat.cast_lt]
        omega
      dsimp [f]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]
    rw [Finset.sum_congr rfl hterm_eq, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw (ξ (k + 2))]
    congr 1
    have hshift : ∀ d : ℕ, ∑ i ∈ Finset.Icc 2 d, w (ξ i) =
        ∑ k ∈ Finset.range (d - 1), w (ξ (k + 2)) := by
      intro d
      rcases d with _ | _ | d
      · simp
      · simp
      · induction d with
        | zero => simp [Finset.Icc_self]
        | succ d ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ d + 1 + 2), ih]
          have hsub1 : d + 1 + 2 - 1 = (d + 2 - 1) + 1 := by omega
          have hsub2 : (d + 2 - 1) + 2 = d + 1 + 2 := by omega
          rw [hsub1, Finset.sum_range_succ, hsub2]
    exact hshift τ
  rw [lintegral_congr_ae hae,
    lintegral_tsum fun k ↦ ((hf_dep k).measurable.ennreal_ofReal).aemeasurable]
  have hlint : ∀ k : ℕ, (∫⁻ ξ, ENNReal.ofReal (f k ξ) ∂(iidCoordMeasure n)) =
      ENNReal.ofReal (wBar * (iidCoordMeasure n).real
        {ξ | ((k + 1 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ}) := fun k ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_dep k).integrable
      (Filter.Eventually.of_forall (hf_nn k)), hf_int_eq k]
  simp_rw [hlint]
  let p : ℕ → ℝ := fun m ↦ (iidCoordMeasure n).real {ξ | (m : ℕ∞) < halvingStopTime A x₀ ξ}
  have hp_sum : Summable p := summable_measureReal_lt_halvingStopTime hA hμ hn x₀
  have hp_shift : Summable (fun k : ℕ ↦ p (k + 1)) := by
    refine summable_of_sum_range_le (c := ∑' m, p m) (fun _ ↦ measureReal_nonneg) fun N ↦ ?_
    have hsub : ∑ k ∈ Finset.range N, p (k + 1) ≤ ∑ m ∈ Finset.range (N + 1), p m := by
      rw [Finset.sum_range_succ']
      linarith [measureReal_nonneg (μ := iidCoordMeasure n)
        (s := {ξ | ((0 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ})]
    exact hsub.trans (hp_sum.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ measureReal_nonneg)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hwBar_nn measureReal_nonneg)
    (hp_shift.mul_left wBar), tsum_mul_left]

/-- Bochner integrability of the stopped coordinate-weight sum
`∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i)` for any nonnegative weight
`w : Fin n → ℝ` (`n ≥ 4`). -/
theorem integrable_sum_halvingStopTime_weight {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j) :
    Integrable (fun ξ ↦ ∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i))
      (iidCoordMeasure n) := by
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ ∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i))
      (iidCoordMeasure n) :=
    (measurable_sum_halvingStopTime_weight A x₀ w).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[iidCoordMeasure n]
      fun ξ ↦ ∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i) :=
    Filter.Eventually.of_forall fun ξ ↦ Finset.sum_nonneg fun i _ ↦ hw (ξ i)
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas hnn,
    lintegral_ofReal_sum_halvingStopTime_weight_eq hA hμ hn x₀ hw]
  exact ENNReal.ofReal_ne_top

/-- Exact Wald identity for the expected coordinate-weight sum over randomized iterations
`2 ≤ i ≤ K` (`n ≥ 4`, `w ≥ 0`):
`𝔼[∑_{i=2}^K w(ξ_i)] = (n⁻¹ ∑_j w_j) ∑'_{k=0}^∞ ℙ(K > k + 1)`. -/
theorem integral_sum_halvingStopTime_weight_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (∫ ξ, (∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i)) ∂(iidCoordMeasure n)) =
      ((n : ℝ)⁻¹ * ∑ j : Fin n, w j) *
        ∑' k : ℕ, (iidCoordMeasure n).real
          {ξ | ((k + 1 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ} := by
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ ∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i))
      (iidCoordMeasure n) :=
    (measurable_sum_halvingStopTime_weight A x₀ w).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[iidCoordMeasure n]
      fun ξ ↦ ∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i) :=
    Filter.Eventually.of_forall fun ξ ↦ Finset.sum_nonneg fun i _ ↦ hw (ξ i)
  have hwBar_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, w j :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun j _ ↦ hw j)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas,
    lintegral_ofReal_sum_halvingStopTime_weight_eq hA hμ hn x₀ hw,
    ENNReal.toReal_ofReal (mul_nonneg hwBar_nn (tsum_nonneg fun _ ↦ measureReal_nonneg))]

/-- Wald's step-weight expectation inequality for `halvingStopTime` (`n ≥ 4`, `w ≥ 0`):
`𝔼[∑_{i=2}^K w(ξ_i)] ≤ (n⁻¹ ∑_j w_j) 𝔼[K]`. -/
theorem integral_sum_halvingStopTime_weight_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (∫ ξ, (∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i)) ∂(iidCoordMeasure n)) ≤
      ((n : ℝ)⁻¹ * ∑ j : Fin n, w j) *
        ∫ ξ, ((halvingStopTime A x₀ ξ).toNat : ℝ) ∂(iidCoordMeasure n) := by
  rw [integral_sum_halvingStopTime_weight_eq hA hμ hn x₀ hw,
    integral_halvingStopTime_toNat_eq_tsum hA hμ hn x₀]
  have hwBar_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, w j :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun j _ ↦ hw j)
  refine mul_le_mul_of_nonneg_left ?_ hwBar_nn
  let p : ℕ → ℝ := fun m ↦ (iidCoordMeasure n).real {ξ | (m : ℕ∞) < halvingStopTime A x₀ ξ}
  have hp_sum : Summable p := summable_measureReal_lt_halvingStopTime hA hμ hn x₀
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ measureReal_nonneg) fun N ↦ ?_
  have hsub : ∑ k ∈ Finset.range N, p (k + 1) ≤ ∑ m ∈ Finset.range (N + 1), p m := by
    rw [Finset.sum_range_succ']
    linarith [measureReal_nonneg (μ := iidCoordMeasure n)
      (s := {ξ | ((0 : ℕ) : ℕ∞) < halvingStopTime A x₀ ξ})]
  exact hsub.trans (hp_sum.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ measureReal_nonneg)

/-- Combined Wald and single-epoch stopping-time bound (`n ≥ 4`, `w ≥ 0`):
`𝔼[∑_{i=2}^K w(ξ_i)] ≤ (n⁻¹ ∑_j w_j) (24 n √n / μ + (5 / 2) n log n + 2)`. -/
theorem integral_sum_halvingStopTime_weight_le_explicit {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (hA : IsNNLSPlusMatrix A)
    (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (∫ ξ, (∑ i ∈ Finset.Icc 2 (halvingStopTime A x₀ ξ).toNat, w (ξ i)) ∂(iidCoordMeasure n)) ≤
      ((n : ℝ)⁻¹ * ∑ j : Fin n, w j) *
        (24 * (n : ℝ) * Real.sqrt (n : ℝ) / μ +
          (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 2) := by
  have hwBar_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, w j :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun j _ ↦ hw j)
  exact (integral_sum_halvingStopTime_weight_le hA hμ hn x₀ hw).trans
    (mul_le_mul_of_nonneg_left (integral_halvingStopTime_toNat_le hA hμ hn x₀) hwBar_nn)

end WaldStepWeight

/-! ### Non-vacuity witness on a non-diagonal `4 × 4` NNLS+ matrix -/

section Witness

/-- Concrete intended-domain witness on `EuclideanSpace ℝ (Fin 4)` (`n = 4 ≥ 4`) with the
non-diagonal strictly positive matrix `A_{i,j} = 2` on the diagonal and `1` off the diagonal,
verifying positive initial natural residual at `0`, box invariance of `halvingOutput`, almost-sure
termination and residual halving, the explicit expected stopping-time bound, and Wald's inequality
for a unit per-column weight. -/
theorem finFour_nonDiag_restartEpoch_witness :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let μ : ℝ := nnlsErrorModulus A
    4 ≤ (4 : ℕ) ∧
      IsNondegenerateNNMatrix A ∧
      0 < naturalResidual A 0 ∧
      (∀ ξ, halvingOutput A 0 ξ ∈ optBox A) ∧
      (∀ᵐ ξ ∂(iidCoordMeasure 4),
        halvingStopTime A 0 ξ < ⊤ ∧
          naturalResidual A (halvingOutput A 0 ξ) ≤ naturalResidual A 0 / 2) ∧
      (∫ ξ, ((halvingStopTime A 0 ξ).toNat : ℝ) ∂(iidCoordMeasure 4)) ≤
        24 * (4 : ℝ) * Real.sqrt (4 : ℝ) / μ +
          (5 / 2 : ℝ) * (4 : ℝ) * Real.log (4 : ℝ) + 2 ∧
      (∫ ξ, (∑ i ∈ Finset.Icc 2 (halvingStopTime A 0 ξ).toNat, (fun _ : Fin 4 ↦ (4 : ℝ)) (ξ i))
          ∂(iidCoordMeasure 4)) ≤
        4 * ∫ ξ, ((halvingStopTime A 0 ξ).toNat : ℝ) ∂(iidCoordMeasure 4) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hA_nd : IsNondegenerateNNMatrix A := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ⟨i, by simp [A]⟩, fun j ↦ ⟨j, by simp [A]⟩⟩
    dsimp [A]; split_ifs <;> norm_num
  have hA : IsNNLSPlusMatrix A := hA_nd.isNNLSPlusMatrix
  have hμ : IsNNLSErrorBoundConst A (nnlsErrorModulus A) :=
    isNNLSErrorBoundConst_nnlsErrorModulus hA
  have h0_box : (0 : EuclideanSpace ℝ (Fin 4)) ∈ optBox A :=
    fun j ↦ ⟨le_rfl, inv_nonneg.mpr (colNormSq_nonneg A j)⟩
  have hae := (ae_halvingStopTime_lt_top hA hμ (by decide) 0).and
    (ae_naturalResidual_halvingOutput_le hA hμ (by decide) 0)
  have hwald := integral_sum_halvingStopTime_weight_le hA hμ (by decide) 0
    (w := fun _ : Fin 4 ↦ (4 : ℝ)) (fun _ ↦ by norm_num)
  have hwavg : (((4 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin 4, (4 : ℝ)) = 4 := by norm_num
  rw [hwavg] at hwald
  exact ⟨by decide, hA_nd, naturalResidual_zero_pos hA,
    fun ξ ↦ halvingOutput_mem_optBox h0_box (by decide) ξ, hae,
    integral_halvingStopTime_toNat_le hA hμ (by decide) 0, hwald⟩

end Witness

end Papers.arxiv_2203_03808
