module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Dolhare, Vivek Borkar, "A
   Concentration Bound for Distributed Stochastic Approximation", arXiv:2210.04253 (v1),
   https://arxiv.org/abs/2210.04253. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04253.MainConcentration
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Harmonic Step-Size Span Bound & Non-Degenerate Distributed SA Witnesses

Establishes three complementary instantiations of the repaired concentration and local Lyapunov
trapping theorems in `LyapunovTrapping.lean` and `MainConcentration.lean`:

1. **`blockSpan_one_div_succ_le` & `summable_harmonic_concentration_tail`**:
   for the canonical Robbins–Monro harmonic step size `harmonicStep n = 1 / (n + 1)`
   (`Allerton-paper.tex`, line 141), proves the explicit polynomial block-span bound
   `(blockSpan harmonicStep T n₀ k : ℝ) ≤ Real.exp T * ((blockIndex harmonicStep T n₀ k : ℝ) + 1)`
   (repairing Discrepancy 2) and proves that for every positive rate `r > 0`, the resulting
   index-summed tail `∑' m, (n₀ + m + 1) * exp(-r / harmonicStep (n₀ + m))` converges and tends to
   `0` as `n₀ → ∞`.
2. **`exists_local_multiequilibrium_lyapunov_witness`**:
   verifies that the localized basin Lyapunov structure `IsAveragedLyapunov` holds for the
   multi-equilibrium globally Lipschitz drift `f(x) = -sin(x_0)` (which has infinitely many unstable
   and stable equilibria at integer multiples of `π` outside `U = {x | ‖x‖ < 2}`) with non-global
   local Lyapunov function `V₀(x) = 1 - cos(x_0)` on `U`.
3. **`exists_nondegenerate_distributed_sa_witness`**:
   constructs a concrete non-degenerate two-agent (`ι = Fin 2`, `κ = Fin 1`) distributed stochastic
   approximation system on the infinite product probability space `(ℕ → Bool, Measure.infinitePi)`
   with primitive lazy-gossip matrix `P = ![![3/4, 1/4], ![1/4, 3/4]]` (`gossipResidual P ≠ 0`),
   harmonic step sizes `1 / (n + 1)`, heterogeneous agent drifts (`h 0 0 ≠ h 1 0`) with stationary
   average `-x`, quadratic Lyapunov function `V₀ x = ‖x‖ ^ 2` (which is **not** globally Lipschitz
   on `ℝ¹`) on the bounded basin `U = {x | ‖x‖ < 4}`, and **persistent i.i.d. Rademacher martingale
   difference noise** satisfying `∀ n : ℕ, ∃ ω, M (n + 1) ω ≠ 0` at **every** step `n` (including
   every post-`n₀` block `k ≥ 0`), jointly satisfying every hypothesis of
   `main_concentration_bound_of_blockSpan_le` with strictly positive conditional trapping
   probability lower bound `0 < p_low`.

## Main declarations

* `harmonicStep`, `harmonicStep_def`, `blockSpan_one_div_succ_le`,
  `summable_harmonic_concentration_tail`
* `exists_local_multiequilibrium_lyapunov_witness`
* `exists_nondegenerate_distributed_sa_witness`

## Source correspondence

* `Allerton-paper.tex` (`arXiv:2210.04253v1`), Section 2 (lines 138–141), Section 3 (lines 277–295),
  and Section 4 (`\eqref{pre-main}`, lines 412–423).

## Formalization Notes

* `blockSpan_one_div_succ_le` establishes the true linear-in-`n + 1` block-span growth
  `υ_k ≤ exp T * (n_k + 1)` for `harmonicStep n = 1 / (n + 1)`, replacing the uniform
  `m(n) - n ≤ C^* T` claim in `\eqref{stepbdd}` (see `README.md#formalization-notes`,
  Discrepancy 2).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_04253

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

section HarmonicStepSpan

/-- Harmonic step-size sequence `a n = 1 / (n + 1)`. -/
def harmonicStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem harmonicStep_def (n : ℕ) : harmonicStep n = 1 / ((n : ℝ) + 1) := rfl

theorem harmonicStep_pos (n : ℕ) : 0 < harmonicStep n := by
  unfold harmonicStep; positivity

theorem harmonicStep_le_one (n : ℕ) : harmonicStep n ≤ 1 := by
  rw [harmonicStep_def]
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

theorem harmonicStep_antitone : Antitone harmonicStep := by
  intro n m hnm
  unfold harmonicStep
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)

/-- **Polynomial Block-Span Bound for Harmonic Step Sizes**: for `harmonicStep n = 1 / (n + 1)` and
any `T > 0`, every block `[n_k, n_{k+1}]` satisfies
`(blockSpan harmonicStep T n₀ k : ℝ) ≤ Real.exp T * ((blockIndex harmonicStep T n₀ k : ℝ) + 1)`. -/
theorem blockSpan_one_div_succ_le {T : ℝ} (hT : 0 < T) (n₀ k : ℕ) :
    (blockSpan harmonicStep T n₀ k : ℝ) ≤
      Real.exp T * ((blockIndex harmonicStep T n₀ k : ℝ) + 1) := by
  have ha_rm : IsRobbinsMonroStepSize harmonicStep := isRobbinsMonroStepSize_one_div_succ
  let n := blockIndex harmonicStep T n₀ k
  let m := nextBlockIndex harmonicStep T n
  have hm_def : blockIndex harmonicStep T n₀ (k + 1) = m := rfl
  obtain ⟨hlt, _, hmin⟩ := nextBlockIndex_spec ha_rm.nonneg ha_rm.not_summable hT n
  change ((m - n : ℕ) : ℝ) ≤ Real.exp T * ((n : ℝ) + 1)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hm_eq | hm_gt
  · have hsub1 : m - n = 1 := by omega
    rw [hsub1, Nat.cast_one]
    have hexp1 : 1 ≤ Real.exp T := Real.one_le_exp hT.le
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  · have hm1_ge : n ≤ m - 1 := by omega
    have hm1_lt : m - 1 < m := by omega
    have hlt_T : stepClock harmonicStep (m - 1) - stepClock harmonicStep n < T := by
      have h1 := hmin (m - 1) hm1_ge hm1_lt
      linarith
    rw [stepClock_sub_of_le hm1_ge] at hlt_T
    have hlog_step : ∀ j : ℕ,
        Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1) ≤ harmonicStep j := fun j ↦ by
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < ((j : ℝ) + 1) / ((j : ℝ) + 2) := div_pos hj1 hj2
      have h1 := Real.one_sub_inv_le_log_of_pos hdiv_pos
      rw [inv_div, Real.log_div hj1.ne' hj2.ne'] at h1
      have h2 : 1 - (((j : ℝ) + 2) / ((j : ℝ) + 1)) = -(1 / ((j : ℝ) + 1)) := by
        field_simp [hj1.ne']; ring
      rw [h2] at h1
      unfold harmonicStep
      linarith
    have htele : ∀ r : ℕ,
        Real.log (((n + r : ℕ) : ℝ) + 1) - Real.log ((n : ℝ) + 1) ≤
          ∑ j ∈ Finset.Ico n (n + r), harmonicStep j := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
        have hs := hlog_step (n + r)
        have hcast : (((n + r + 1 : ℕ) : ℝ) + 1) = (((n + r : ℕ) : ℝ) + 2) := by
          push_cast; ring
        rw [hcast]; linarith
    have hm1_eq : n + (m - 1 - n) = m - 1 := Nat.add_sub_of_le hm1_ge
    have hlog_lt : Real.log (((m - 1 : ℕ) : ℝ) + 1) - Real.log ((n : ℝ) + 1) < T := by
      have ht := htele (m - 1 - n)
      rw [hm1_eq] at ht
      exact ht.trans_lt hlt_T
    have hm1_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      have hm_pos : 1 ≤ m := by omega
      exact_mod_cast Nat.sub_add_cancel hm_pos
    rw [hm1_cast] at hlog_lt
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [← Real.log_div hm_pos_r.ne' hn1_pos.ne'] at hlog_lt
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (div_pos hm_pos_r hn1_pos)] at hexp
    have hm_le : (m : ℝ) ≤ Real.exp T * ((n : ℝ) + 1) := ((div_lt_iff₀ hn1_pos).mp hexp).le
    have hsub_cast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hlt.le
    rw [hsub_cast]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- For any rate `r > 0` and prefactor `C ≥ 0`, the harmonic tail series
`fun n : ℕ ↦ C * ((n : ℝ) + 1) * Real.exp (-r / harmonicStep n)` is summable and its tail sum
`∑' m, g (n₀ + m)` tends to `0` as `n₀ → ∞`. -/
theorem summable_harmonic_concentration_tail {C r : ℝ} (_hC : 0 ≤ C) (hr : 0 < r) :
    let g : ℕ → ℝ := fun n ↦ C * ((n : ℝ) + 1) * Real.exp (-r / harmonicStep n)
    Summable g ∧ Tendsto (fun n₀ : ℕ ↦ ∑' m : ℕ, g (n₀ + m)) atTop (𝓝 0) :=
  summable_robbinsMonro_concentration_tail harmonicStep_pos isRobbinsMonroStepSize_one_div_succ
    le_rfl (fun n m hnm ↦ by rw [one_mul]; exact harmonicStep_antitone hnm) C hr

end HarmonicStepSpan

section LocalMultiEquilibriumWitness

/-- **Local Multi-Equilibrium Basin Witness (`f(x) = -sin(x_0)`)**:
demonstrates that `IsAveragedLyapunov` accommodates genuinely multi-equilibrium globally Lipschitz
ODEs around a local attractor `A = {0}`: `f(x) = -sin(x_0)` vanishes at `z = π ∉ U` (`f z = 0`), yet
on the bounded open basin `U = {x | ‖x‖ < 2}` the local Lyapunov function `V₀(x) = 1 - cos(x_0)`
satisfies `IsAveragedLyapunov` with strictly positive finite-time drop `Δ > 0`. -/
theorem exists_local_multiequilibrium_lyapunov_witness :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 (fun _ ↦ -Real.sin (x 0))
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | ‖x‖ < 2}
    let V₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - Real.cos (x 0)
    let gradV : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 (fun _ ↦ Real.sin (x 0))
    LipschitzWith 1 f ∧
      (∃ z : EuclideanSpace ℝ (Fin 1), z ∉ U ∧ f z = 0) ∧
      ∃ (Δ δ : ℝ), 0 < Δ ∧ 0 < δ ∧
        IsAveragedLyapunov f U V₀ gradV (1 / 4) Δ 1 (3 / 4) δ := by
  intro f U V₀ gradV
  have hnorm_eq : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg v, abs_nonneg (v 0)]
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, hnorm_eq, hnorm_eq]
    simp only [f, PiLp.sub_apply, neg_sub_neg]
    exact (abs_sub_comm (Real.sin (y 0)) (Real.sin (x 0))) ▸ Real.abs_sin_sub_sin_le (x 0) (y 0)
  have hz_eq : ∃ z : EuclideanSpace ℝ (Fin 1), z ∉ U ∧ f z = 0 := by
    refine ⟨WithLp.toLp 2 (fun _ ↦ Real.pi), ?_, ?_⟩
    · change ¬ ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.pi)‖ < 2
      rw [hnorm_eq, not_lt]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hval : (WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.pi)) 0 = Real.pi := rfl
      rw [hval, abs_of_pos (by linarith)]; linarith
    · ext i; simp [f, Real.sin_pi]
  have hgrad : ∀ x ∈ U, HasGradientAt V₀ (gradV x) x := fun x _ ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (Real.sin (proj x)) (proj x) := by
      simpa using (Real.hasDerivAt_cos (proj x)).const_sub 1
    have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (proj z))
        ((Real.sin (proj x)) • proj) x := h1.comp_hasFDerivAt x proj.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp [proj, gradV, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]
  have hnonneg : ∀ x ∈ U, 0 ≤ V₀ x := fun x _ ↦ sub_nonneg.mpr (Real.cos_le_one (x 0))
  have hdrift : ∀ x ∈ U, ⟪gradV x, f x⟫ ≤ 0 := fun x _ ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    change -Real.sin (x 0) * Real.sin (x 0) ≤ 0
    nlinarith [sq_nonneg (Real.sin (x 0))]
  have hstrict : ∀ x ∈ U, (1 / 4 : ℝ) / 2 < V₀ x → V₀ x ≤ 3 / 4 →
      ⟪gradV x, f x⟫ ≤ -(5 / 32) := fun x _ hgt hle ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    change -Real.sin (x 0) * Real.sin (x 0) ≤ -(5 / 32)
    have hcos_ge : 1 / 4 ≤ Real.cos (x 0) := by dsimp [V₀] at hle; linarith
    have h1mcos : 1 / 8 < 1 - Real.cos (x 0) := by dsimp [V₀] at hgt; linarith
    have hsin_sq : Real.sin (x 0) ^ 2 = (1 - Real.cos (x 0)) * (1 + Real.cos (x 0)) := by
      linear_combination Real.sin_sq_add_cos_sq (x 0)
    nlinarith
  let Δ : ℝ := min ((1 / 4 : ℝ) / 2) ((5 / 32 : ℝ) * 1)
  let δ : ℝ := 1 / 100
  have htube : ∀ x ∈ U, V₀ x ≤ 3 / 4 → ∀ y, ‖y - x‖ ≤ δ →
      y ∈ U ∧ |V₀ x - V₀ y| ≤ 1 * ‖y - x‖ := fun x hxU hxV y hyx ↦ by
    have hx_abs_lt2 : |x 0| < 2 := by
      have h1 : ‖x‖ < 2 := hxU
      rwa [hnorm_eq] at h1
    have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hx_le_pi : |x 0| ≤ Real.pi := by linarith
    have hcos_ub := Real.cos_le_one_sub_mul_cos_sq hx_le_pi
    have hsq_bound : 2 / Real.pi ^ 2 * (x 0) ^ 2 ≤ 3 / 4 := by
      dsimp [V₀] at hxV; linarith
    have hx_sq : (x 0) ^ 2 ≤ 3 * Real.pi ^ 2 / 8 := by
      have hpi2_pos : 0 < Real.pi ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq_bound hpi2_pos.le
      have hlhs : Real.pi ^ 2 * (2 / Real.pi ^ 2 * (x 0) ^ 2) = 2 * (x 0) ^ 2 := by
        field_simp [hpi2_pos.ne']
      linarith
    have hx_abs_le : |x 0| ≤ 39 / 20 := by
      have hpi2_lt : Real.pi ^ 2 < (315 / 100) ^ 2 :=
        pow_lt_pow_left₀ hpi_lt (by linarith) (by norm_num)
      have hsq_lt : |x 0| ^ 2 < (39 / 20) ^ 2 := by
        rw [sq_abs]; linarith
      nlinarith [abs_nonneg (x 0)]
    have hyx_abs : |y 0 - x 0| ≤ δ := by
      have h1 : ‖y - x‖ = |y 0 - x 0| := by rw [hnorm_eq]; rfl
      rwa [← h1]
    have hy_in_U : y ∈ U := by
      change ‖y‖ < 2
      rw [hnorm_eq]
      have htri : |y 0| ≤ |x 0| + |y 0 - x 0| := by
        simpa only [add_sub_cancel] using abs_add_le (x 0) (y 0 - x 0)
      dsimp [δ] at hyx_abs
      linarith
    have hosc : |V₀ x - V₀ y| ≤ 1 * ‖y - x‖ := by
      dsimp [V₀]
      have hsub : 1 - Real.cos (x 0) - (1 - Real.cos (y 0)) = Real.cos (y 0) - Real.cos (x 0) := by
        ring
      rw [hsub, one_mul, hnorm_eq]
      exact Real.abs_cos_sub_cos_le (y 0) (x 0)
    exact ⟨hy_in_U, hosc⟩
  refine ⟨hf_lip, hz_eq, Δ, δ, by dsimp [Δ]; norm_num, by dsimp [δ]; norm_num, ?_⟩
  exact IsAveragedLyapunov.of_strict_descent_on hf_lip hgrad hnonneg hdrift hstrict htube
    (by norm_num) (by norm_num) one_pos (by dsimp [δ]; norm_num) zero_le_one
    (by dsimp [δ]; norm_num)

end LocalMultiEquilibriumWitness

section PersistentIIDConcreteWitness

/-- Single-coordinate fair Rademacher law on `Bool`. -/
private def coinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure := by
  refine ⟨?_⟩
  simp only [coinMeasure, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Infinite product probability measure on `ℕ → Bool` generating an i.i.d. Rademacher sequence. -/
private def iidCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ coinMeasure)

private instance instIsProbabilityMeasureIidCoinMeasure : IsProbabilityMeasure iidCoinMeasure := by
  unfold iidCoinMeasure; infer_instance

private def rademacherCoord (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω k then 1 else -1

private lemma stronglyMeasurable_rademacherCoord (k : ℕ) :
    StronglyMeasurable (rademacherCoord k) := by
  have : DiscreteMeasurableSpace Bool := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have hpi : Measurable (fun ω : ℕ → Bool ↦ ω k) := measurable_pi_apply k
  exact ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
    hpi).stronglyMeasurable

private lemma iIndepFun_rademacherCoord : iIndepFun rademacherCoord iidCoinMeasure := by
  have : DiscreteMeasurableSpace Bool := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have heval := @TauCeti.Probability.iIndepFun_eval_infinitePi ℕ (fun _ ↦ Bool) _
    (fun _ ↦ coinMeasure) _
  exact heval.comp (fun _ : ℕ ↦ fun b : Bool ↦ if b then (1 : ℝ) else -1)
    (fun _ ↦ Measurable.of_discrete)

private lemma integral_rademacherCoord_eq_zero (k : ℕ) :
    ∫ ω, rademacherCoord k ω ∂iidCoinMeasure = 0 := by
  have : DiscreteMeasurableSpace Bool := ⟨fun s ↦ s.toFinite.measurableSet⟩
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hcomp : ∀ ω : ℕ → Bool, rademacherCoord k ω = g (ω k) := fun _ ↦ rfl
  simp_rw [hcomp]
  have hmap : Measure.map (fun ω : ℕ → Bool ↦ ω k) iidCoinMeasure = coinMeasure :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ coinMeasure) k
  have hint_map := integral_map (measurable_pi_apply k).aemeasurable
    (Measurable.of_discrete (f := g)).aestronglyMeasurable (μ := iidCoinMeasure)
  rw [hmap] at hint_map
  rw [← hint_map, coinMeasure, integral_smul_measure]
  have h1 : Integrable g (Measure.dirac true) := Integrable.of_finite
  have h2 : Integrable g (Measure.dirac false) := Integrable.of_finite
  simp only [integral_add_measure h1 h2, integral_dirac, g]
  norm_num

/-- Coordinate-prefix filtration `ℱ 0 = ⊥`, `ℱ (n + 1) = Filtration.natural rademacherCoord _ n`
so `rademacherCoord n` is `ℱ (n + 1)`-measurable and independent of `ℱ n` for **every** `n : ℕ`. -/
private def iidFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq
    | 0 => ⊥
    | n + 1 => Filtration.natural rademacherCoord stronglyMeasurable_rademacherCoord n
  mono' m n hmn := by
    rcases m with _ | m
    · exact bot_le
    · rcases n with _ | n
      · omega
      · exact (Filtration.natural rademacherCoord stronglyMeasurable_rademacherCoord).mono
          (by omega)
  le' n := by
    rcases n with _ | n
    · exact bot_le
    · exact (Filtration.natural rademacherCoord stronglyMeasurable_rademacherCoord).le n

private lemma measurable_rademacherCoord_succ (n : ℕ) :
    Measurable[iidFiltration (n + 1)] (rademacherCoord n) := by
  change Measurable[Filtration.natural rademacherCoord stronglyMeasurable_rademacherCoord n]
    (rademacherCoord n)
  rw [Filtration.natural_eq_comap]
  let idx : Set.Iic n := ⟨n, Set.self_mem_Iic⟩
  have hpi : Measurable (fun f : Set.Iic n → ℝ ↦ f idx) := measurable_pi_apply idx
  exact hpi.comp (Measurable.of_comap_le le_rfl)

private lemma condExp_rademacherCoord_eq_zero (n : ℕ) :
    iidCoinMeasure[rademacherCoord n | iidFiltration n] =ᵐ[iidCoinMeasure] 0 := by
  rcases n with _ | k
  · change iidCoinMeasure[rademacherCoord 0 | ⊥] =ᵐ[iidCoinMeasure] 0
    rw [condExp_bot, integral_rademacherCoord_eq_zero 0]
    exact ae_of_all _ fun _ ↦ rfl
  · change iidCoinMeasure[rademacherCoord (k + 1) |
        Filtration.natural rademacherCoord stronglyMeasurable_rademacherCoord k] =ᵐ[iidCoinMeasure]
      0
    refine (iIndepFun_rademacherCoord.condExp_natural_ae_eq_of_lt
      stronglyMeasurable_rademacherCoord (Nat.lt_succ_self k)).trans ?_
    rw [integral_rademacherCoord_eq_zero (k + 1)]
    exact ae_of_all _ fun _ ↦ rfl

private def iidMeanSeq (ε_M : ℝ) (ω : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      (1 - harmonicStep n) * iidMeanSeq ε_M ω n +
        harmonicStep n * (ε_M * rademacherCoord n ω)

private def witnessDiffSeq (ε_h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 / 2 - harmonicStep n) * witnessDiffSeq ε_h n - harmonicStep n * ε_h

private lemma abs_iidMeanSeq_le {ε_M : ℝ} (hε : 0 ≤ ε_M) (ω : ℕ → Bool) (n : ℕ) :
    |iidMeanSeq ε_M ω n| ≤ ε_M := by
  induction n with
  | zero => simp [iidMeanSeq, hε]
  | succ n ih =>
    simp only [iidMeanSeq]
    have ha_pos := harmonicStep_pos n
    have ha_le := harmonicStep_le_one n
    have hrad : |rademacherCoord n ω| = 1 := by
      unfold rademacherCoord; split_ifs <;> norm_num
    calc
      |(1 - harmonicStep n) * iidMeanSeq ε_M ω n + harmonicStep n * (ε_M * rademacherCoord n ω)|
          ≤ |(1 - harmonicStep n) * iidMeanSeq ε_M ω n| +
              |harmonicStep n * (ε_M * rademacherCoord n ω)| := abs_add_le _ _
      _ = (1 - harmonicStep n) * |iidMeanSeq ε_M ω n| + harmonicStep n * ε_M := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith),
              abs_of_pos ha_pos, abs_of_nonneg hε, hrad, mul_one]
      _ ≤ (1 - harmonicStep n) * ε_M + harmonicStep n * ε_M :=
            add_le_add_left (mul_le_mul_of_nonneg_left ih (by linarith)) _
      _ = ε_M := by ring

private lemma measurable_iidMeanSeq (ε_M : ℝ) (n : ℕ) :
    Measurable[iidFiltration n] (fun ω ↦ iidMeanSeq ε_M ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ih' : Measurable[iidFiltration (n + 1)] (fun ω ↦ iidMeanSeq ε_M ω n) :=
      ih.mono (iidFiltration.mono (Nat.le_succ n)) le_rfl
    have hrad : Measurable[iidFiltration (n + 1)] (rademacherCoord n) :=
      measurable_rademacherCoord_succ n
    exact (ih'.const_mul (1 - harmonicStep n)).add
      ((hrad.const_mul ε_M).const_mul (harmonicStep n))

private lemma abs_witnessDiffSeq_le {ε_h : ℝ} (hε : 0 ≤ ε_h) (n : ℕ) :
    |witnessDiffSeq ε_h n| ≤ 2 * ε_h := by
  induction n with
  | zero => simp [witnessDiffSeq, hε]
  | succ n ih =>
    simp only [witnessDiffSeq]
    have ha_le1 := harmonicStep_le_one n
    have ha_pos := harmonicStep_pos n
    have hfac : |1 / 2 - harmonicStep n| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc
      |(1 / 2 - harmonicStep n) * witnessDiffSeq ε_h n - harmonicStep n * ε_h|
          ≤ |(1 / 2 - harmonicStep n) * witnessDiffSeq ε_h n| + |harmonicStep n * ε_h| :=
            abs_sub _ _
      _ = |1 / 2 - harmonicStep n| * |witnessDiffSeq ε_h n| + harmonicStep n * ε_h := by
            rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_nonneg hε]
      _ ≤ (1 / 2) * (2 * ε_h) + 1 * ε_h :=
            add_le_add (mul_le_mul hfac ih (abs_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_right ha_le1 hε)
      _ = 2 * ε_h := by ring

/-- **Concrete Non-Degenerate Distributed Stochastic Approximation Witness**:
constructs an explicit two-agent (`Fin 2`) system on `ℝ¹` (`EuclideanSpace ℝ (Fin 1)`) over the
infinite product probability space `(ℕ → Bool, iidCoinMeasure)` with:
- primitive lazy-gossip matrix `P = ![![3/4, 1/4], ![1/4, 3/4]]` (`gossipResidual P ≠ 0`);
- harmonic Robbins–Monro step sizes `harmonicStep n = 1 / (n + 1)`;
- heterogeneous local drifts `h 0 0 ≠ h 1 0` whose stationary average is `-x`;
- non-globally-Lipschitz quadratic Lyapunov function `V₀ x = ‖x‖ ^ 2` localized to the bounded
  open basin `U = {x | ‖x‖ < 4}`;
- **persistent post-`n₀` i.i.d. Rademacher martingale-difference noise** satisfying
  `∀ n : ℕ, ∃ ω, M (n + 1) ω ≠ 0` at **every** step `n : ℕ`;
such that all hypotheses of `main_concentration_bound_of_blockSpan_le` hold simultaneously on
`B_init = Set.univ` and yield a **strictly positive** high-probability trapping lower bound
`0 < p_low`. -/
theorem exists_nondegenerate_distributed_sa_witness :
    ∃ (P_prob : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P_prob)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P : Matrix (Fin 2) (Fin 2) ℝ) (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
      (h : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (U : Set (EuclideanSpace ℝ (Fin 1)))
      (V₀ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradV : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (X M : ℕ → (ℕ → Bool) → Matrix (Fin 2) (Fin 1) ℝ)
      (Δ : ℝ) (n₀ : ℕ) (p_low : ℝ),
      gossipResidual P hStoch hPrim ≠ 0 ∧
      h 0 0 ≠ h 1 0 ∧
      (∀ n : ℕ, ∃ ω : ℕ → Bool, M (n + 1) ω ≠ 0) ∧
      IsAveragedLyapunov (averagedDrift (stationaryDist hStoch hPrim) h)
        U V₀ gradV 1 Δ 1 (max 1 (1 + 2 * Δ / 3)) (1 / 48) ∧
      IsDistributedSANoise P_prob ℱ P harmonicStep h X M 1 1 (Real.exp 1) ∧
      0 < p_low ∧
      p_low ≤ P_prob.real (Set.univ ∩ {ω : ℕ → Bool |
        ∀ t ≥ stepClock harmonicStep n₀ +
            repairedTrappingTime 1 1 Δ (1 + 1 * harmonicStep 0),
          ∃ y ∈ U, V₀ y ≤ 1 + 2 * Δ / 3 ∧
            matHNorm (lyapunovH hStoch hPrim)
              (interpolatedPath harmonicStep (fun n ↦ X n ω) t -
                replicateRow (Fin 2) y) ≤ 1 / 48}) /
        P_prob.real Set.univ := by
  -- 1. Primitive lazy-gossip matrix `P = ![![3/4, 1/4], ![1/4, 3/4]]`:
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
  have hStoch : IsStochasticMatrix P :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
      fun i ↦ by fin_cases i <;> norm_num [P, Fin.sum_univ_two]⟩
  have hPrim : P.IsPrimitive :=
    ⟨hStoch.nonneg, ⟨1, Nat.one_pos,
      fun i j ↦ by rw [pow_one]; fin_cases i <;> fin_cases j <;> norm_num [P]⟩⟩
  have hπ : stationaryDist hStoch hPrim = fun _ ↦ (1 / 2 : ℝ) := by
    rw [stationaryDist_def]; symm
    refine (hPrim.isIrreducible.isUnichain hStoch).eq_stationary ?_ ?_
    · rw [isProbDist_iff]; exact ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
    · rw [isStationaryMeasure_iff]
      ext j; fin_cases j <;> norm_num [P, vecMul, dotProduct, Fin.sum_univ_two]
  have hQ_ne : gossipResidual P hStoch hPrim ≠ 0 := by
    intro h0
    have h00 : gossipResidual P hStoch hPrim 0 0 = 0 := by rw [h0]; rfl
    rw [gossipResidual_def, Matrix.sub_apply, stationaryProj_apply, hπ] at h00
    norm_num [P] at h00
  let α := gossipContractionFactor hStoch hPrim
  obtain ⟨hα_pos, _⟩ := gossipContractionFactor_mem_Ioo hStoch hPrim
  -- 2. Fix `δ := 1 / 48`, `G_exp`, and `c_cons`:
  let δ : ℝ := 1 / 48
  let T_max : ℝ := 1 + 1 * harmonicStep 0
  have hTmax_pos : 0 < T_max := by dsimp [T_max]; linarith [harmonicStep_pos 0]
  let G_exp : ℝ := blockGronwallFactor hStoch hPrim 1 T_max
  have hG_pos : 0 < G_exp :=
    lt_of_lt_of_le zero_lt_one (one_le_blockGronwallFactor hStoch hPrim zero_le_one hTmax_pos.le)
  let c_cons : ℝ := δ / (3 * G_exp * (1 + α))
  have hc_cons_pos : 0 < c_cons := by dsimp [c_cons, δ]; positivity
  have hc_cons_le : G_exp * (1 + α) * c_cons ≤ δ / 3 := by
    dsimp [c_cons]
    have h1a_pos : 0 < 1 + α := by linarith
    exact (by field_simp [hG_pos.ne', h1a_pos.ne'] :
      G_exp * (1 + α) * (δ / (3 * G_exp * (1 + α))) = δ / 3).le
  let K_entry : ℝ := √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian *
    (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 1) : ℝ))
  have hKentry_pos : 0 < K_entry := by
    have hΛ : 0 < lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian :=
      lt_of_lt_of_le zero_lt_one (one_le_lyapunovCondRatio_lyapunovH hStoch hPrim)
    dsimp [K_entry]; positivity
  let ε_h : ℝ := c_cons / (4 * K_entry)
  have hεh_pos : 0 < ε_h := by dsimp [ε_h]; positivity
  -- 3. Heterogeneous local drifts on `EuclideanSpace ℝ (Fin 1)` with stationary average `-x`:
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun i x ↦ if i = 0 then -x - ε_h • e₀ else -x + ε_h • e₀
  have hh_het : h 0 0 ≠ h 1 0 := by
    intro heq
    have h0_val : (h 0 0) 0 = -ε_h := by simp [h, e₀]
    have h1_val : (h 1 0) 0 = ε_h := by simp [h, e₀]
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    linarith
  have hLip : ∀ i x y, ‖h i x - h i y‖ ≤ 1 * ‖x - y‖ := fun i x y ↦ by
    fin_cases i
    · dsimp [h]
      have hsub : (-x - ε_h • e₀) - (-y - ε_h • e₀) = -(x - y) := by abel
      rw [hsub, norm_neg, one_mul]
    · dsimp [h]
      have hadd : (-x + ε_h • e₀) - (-y + ε_h • e₀) = -(x - y) := by abel
      rw [hadd, norm_neg, one_mul]
  have havg_eq : averagedDrift (stationaryDist hStoch hPrim) h = fun x ↦ -x := by
    ext x j
    rw [averagedDrift_def, hπ, Fin.sum_univ_two]
    have hh0 : (h 0 x) j = -x j - ε_h * e₀ j := by simp [h]
    have hh1 : (h 1 x) j = -x j + ε_h * e₀ j := by simp [h]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, hh0, hh1]
    ring
  have hLip_avg := lipschitzWith_averagedDrift (isProbDist_stationaryDist hStoch hPrim)
    zero_le_one hLip
  -- 4. Quadratic Lyapunov function `V₀ x = ‖x‖ ^ 2` on bounded open basin `U = {x | ‖x‖ < 4}`:
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | ‖x‖ < 4}
  let V₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
  let gradV : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (2 : ℝ) • x
  let Δ : ℝ := min ((1 : ℝ) / 2) ((1 : ℝ) * 1)
  have hΔ_eq : Δ = 1 / 2 := by dsimp [Δ]; norm_num
  let M_lvl : ℝ := max 1 (1 + 2 * Δ / 3)
  have hM_eq : M_lvl = 4 / 3 := by dsimp [M_lvl]; rw [hΔ_eq]; norm_num
  have hLyap : IsAveragedLyapunov (averagedDrift (stationaryDist hStoch hPrim) h)
      U V₀ gradV 1 Δ 1 M_lvl δ := by
    refine IsAveragedLyapunov.of_strict_descent_on hLip_avg
      (Δ_rate := 1) (L_V := 8)
      (fun x _ ↦ ?_) (fun x _ ↦ sq_nonneg ‖x‖) (fun x _ ↦ ?_) (fun x _ hgt _ ↦ ?_)
      (fun x _ hxV y hyx ↦ ?_) one_pos one_pos one_pos (by dsimp [δ]; norm_num) (by norm_num)
      (by dsimp [δ]; norm_num)
    · have hq : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) / 2 * ‖z‖ ^ 2 + 0)
          ((2 : ℝ) • x) x := TauCeti.hasGradientAt_mul_norm_sq_add 2 0 x
      simpa only [div_self (two_ne_zero' ℝ), one_mul, add_zero] using hq
    · rw [havg_eq]
      dsimp [gradV]
      rw [real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖x‖]
    · rw [havg_eq]
      dsimp [V₀, gradV] at hgt ⊢
      rw [real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq]
      linarith
    · -- On `V₀ x = ‖x‖^2 ≤ 4 / 3`, `‖x‖ ≤ 2`, so for `‖y - x‖ ≤ 1 / 48`, `‖y‖ ≤ 2 + 1/48 < 4`
      -- (`y ∈ U`) and `|‖x‖^2 - ‖y‖^2| = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) ≤ 8 * ‖y - x‖`!
      have hx_le2 : ‖x‖ ≤ 2 := by
        have hsq : ‖x‖ ^ 2 ≤ 4 / 3 := by dsimp [V₀] at hxV; rw [hM_eq] at hxV; exact hxV
        nlinarith [norm_nonneg x]
      have hy_le3 : ‖y‖ ≤ 3 := by
        have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
          simpa only [add_sub_cancel] using norm_add_le x (y - x)
        dsimp [δ] at hyx; linarith
      refine ⟨by change ‖y‖ < 4; linarith, ?_⟩
      dsimp [V₀]
      have hdiff_sq : |‖x‖ ^ 2 - ‖y‖ ^ 2| = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
        calc
          |‖x‖ ^ 2 - ‖y‖ ^ 2| = |(‖x‖ - ‖y‖) * (‖x‖ + ‖y‖)| := by ring_nf
          _ = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
                rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
      rw [hdiff_sq]
      have h1 : |‖x‖ - ‖y‖| ≤ ‖y - x‖ := by
        rw [norm_sub_rev]; exact abs_norm_sub_norm_le x y
      nlinarith [abs_nonneg (‖x‖ - ‖y‖), norm_nonneg (y - x)]
  -- 5. Persistent i.i.d. Rademacher distributed SA process `(X, M)` on `ℕ → Bool`:
  let ε_M : ℝ := 1 / 2
  let M : ℕ → (ℕ → Bool) → Matrix (Fin 2) (Fin 1) ℝ := fun n ω ↦
    match n with
    | 0 => 0
    | k + 1 => Matrix.of fun _ _ ↦ ε_M * rademacherCoord k ω
  have hM_persist : ∀ n : ℕ, ∃ ω : ℕ → Bool, M (n + 1) ω ≠ 0 := fun n ↦ by
    refine ⟨fun _ ↦ true, fun h0 ↦ ?_⟩
    have hval : M (n + 1) (fun _ ↦ true) 0 0 = 0 := by rw [h0]; rfl
    norm_num [M, ε_M, rademacherCoord] at hval
  let X : ℕ → (ℕ → Bool) → Matrix (Fin 2) (Fin 1) ℝ :=
    Nat.rec (fun _ ↦ 0) (fun n Xn ω ↦
      P * Xn ω + harmonicStep n • (distributedDrift h (Xn ω) + M (n + 1) ω))
  have hSA : ∀ ω : ℕ → Bool, IsDistributedSA P harmonicStep h (fun n ↦ X n ω) (fun n ↦ M n ω) :=
    fun _ _ ↦ rfl
  have hX_entries : ∀ (ω : ℕ → Bool) (n : ℕ),
      X n ω 0 0 = iidMeanSeq ε_M ω n + witnessDiffSeq ε_h n ∧
      X n ω 1 0 = iidMeanSeq ε_M ω n - witnessDiffSeq ε_h n := by
    intro ω n
    induction n with
    | zero => simp [X, iidMeanSeq, witnessDiffSeq]
    | succ n ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hrec : X (n + 1) ω =
          P * X n ω + harmonicStep n • (distributedDrift h (X n ω) + M (n + 1) ω) := rfl
      have hdr0 : distributedDrift h (X n ω) 0 0 = -X n ω 0 0 - ε_h := by
        simp [distributedDrift_apply, h, e₀]
      have hdr1 : distributedDrift h (X n ω) 1 0 = -X n ω 1 0 + ε_h := by
        simp [distributedDrift_apply, h, e₀]
      have hP0 : (P * X n ω) 0 0 = (3 / 4) * X n ω 0 0 + (1 / 4) * X n ω 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, P]
      have hP1 : (P * X n ω) 1 0 = (1 / 4) * X n ω 0 0 + (3 / 4) * X n ω 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, P]
      have hMn0 : M (n + 1) ω 0 0 = ε_M * rademacherCoord n ω := rfl
      have hMn1 : M (n + 1) ω 1 0 = ε_M * rademacherCoord n ω := rfl
      have hm_succ : iidMeanSeq ε_M ω (n + 1) =
          (1 - harmonicStep n) * iidMeanSeq ε_M ω n +
            harmonicStep n * (ε_M * rademacherCoord n ω) :=
        rfl
      have hd_succ : witnessDiffSeq ε_h (n + 1) =
          (1 / 2 - harmonicStep n) * witnessDiffSeq ε_h n - harmonicStep n * ε_h := rfl
      rw [hrec]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hP0, hP1, hdr0, hdr1,
        hMn0, hMn1, ih0, ih1, hm_succ, hd_succ]
      constructor <;> ring
  have hNoise : IsDistributedSANoise iidCoinMeasure iidFiltration P harmonicStep h X M
      1 1 (Real.exp 1) := by
    refine ⟨hSA, ?_, ?_, ?_, ?_, ?_, zero_le_one, ?_, ?_, one_pos, Real.exp_pos 1⟩
    · intro n i j
      have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      fin_cases i
      · simp only [Fin.zero_eta]
        have hfn : (fun ω ↦ X n ω 0 0) = fun ω ↦ iidMeanSeq ε_M ω n + witnessDiffSeq ε_h n := by
          ext ω; exact (hX_entries ω n).1
        rw [hfn]; exact (measurable_iidMeanSeq ε_M n).add_const _
      · simp only [Fin.mk_one]
        have hfn : (fun ω ↦ X n ω 1 0) = fun ω ↦ iidMeanSeq ε_M ω n - witnessDiffSeq ε_h n := by
          ext ω; exact (hX_entries ω n).2
        rw [hfn]; exact (measurable_iidMeanSeq ε_M n).sub_const _
    · intro n i j
      exact (measurable_rademacherCoord_succ n).const_mul ε_M
    · intro n i j
      refine Integrable.of_bound
        ((stronglyMeasurable_rademacherCoord n).const_mul ε_M).aestronglyMeasurable
        ε_M (ae_of_all _ fun ω ↦ ?_)
      change ‖ε_M * rademacherCoord n ω‖ ≤ ε_M
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp [ε_M]; norm_num)]
      unfold rademacherCoord; split_ifs <;> norm_num [ε_M]
    · intro n i j
      change iidCoinMeasure[fun ω ↦ ε_M * rademacherCoord n ω | iidFiltration n] =ᵐ[iidCoinMeasure]
        0
      refine (condExp_smul ε_M (rademacherCoord n) (iidFiltration n)).trans ?_
      filter_upwards [condExp_rademacherCoord_eq_zero n] with ω hω
      simp [hω]
    · intro n ω
      rw [rowSupNorm_le_iff]
      intro i
      have hrow_sq : ‖agentRow (M (n + 1) ω) i‖ ^ 2 ≤ 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        change ‖ε_M * rademacherCoord n ω‖ ^ 2 ≤ 1
        unfold rademacherCoord; split_ifs <;> norm_num [ε_M]
      have hrow : ‖agentRow (M (n + 1) ω) i‖ ≤ 1 := by
        nlinarith [norm_nonneg (agentRow (M (n + 1) ω) i)]
      linarith [rowSupNorm_nonneg (X n ω)]
    · intro n i j
      have hconst : (fun ω : ℕ → Bool ↦ Real.exp (1 * |M (n + 1) ω i j|)) =
          fun _ ↦ Real.exp ε_M := by
        ext ω
        change Real.exp (1 * |ε_M * rademacherCoord n ω|) = Real.exp ε_M
        congr 1
        unfold rademacherCoord; split_ifs <;> norm_num [ε_M]
      rw [hconst]
      exact integrable_const _
    · intro n i j
      have hle : (fun ω : ℕ → Bool ↦ Real.exp (1 * |M (n + 1) ω i j|)) ≤ᵐ[iidCoinMeasure]
          fun _ ↦ Real.exp 1 := by
        refine ae_of_all _ fun ω ↦ Real.exp_le_exp.mpr ?_
        change 1 * |ε_M * rademacherCoord n ω| ≤ 1
        unfold rademacherCoord; split_ifs <;> norm_num [ε_M]
      have hconst : (fun ω : ℕ → Bool ↦ Real.exp (1 * |M (n + 1) ω i j|)) =
          fun _ ↦ Real.exp ε_M := by
        ext ω
        change Real.exp (1 * |ε_M * rademacherCoord n ω|) = Real.exp ε_M
        congr 1
        unfold rademacherCoord; split_ifs <;> norm_num [ε_M]
      have hint1 : Integrable (fun ω : ℕ → Bool ↦ Real.exp (1 * |M (n + 1) ω i j|))
          iidCoinMeasure := by
        rw [hconst]; exact integrable_const _
      have hmono := condExp_mono (m := iidFiltration n) hint1
        (integrable_const (Real.exp 1)) hle
      rwa [condExp_const (iidFiltration.le n) (Real.exp 1)] at hmono
  -- 6. Verify `B_init = Set.univ` domain bounds for EVERY `n : ℕ` and `ω : ℕ → Bool`:
  have hB_dom_all : ∀ (n : ℕ) (ω : ℕ → Bool),
      WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n ω) ∈ U ∧
      V₀ (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n ω)) ≤ 1 ∧
      matHNorm (lyapunovH hStoch hPrim) ((1 - stationaryProj hStoch hPrim) * X n ω) ≤ c_cons := by
    intro n ω
    obtain ⟨h00, h10⟩ := hX_entries ω n
    have hmean_eq : (stationaryDist hStoch hPrim ᵥ* X n ω) 0 = iidMeanSeq ε_M ω n := by
      simp only [hπ, vecMul, dotProduct, Fin.sum_univ_two, h00, h10]; ring
    have hnorm_sq : ‖WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n ω)‖ ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, WithLp.ofLp_toLp, Real.norm_eq_abs, hmean_eq,
        sq_abs]
      have habs := abs_iidMeanSeq_le (by norm_num [ε_M] : 0 ≤ ε_M) ω n
      exact (sq_abs (iidMeanSeq ε_M ω n)).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    have hnorm_le : ‖WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n ω)‖ ≤ 1 / 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n ω))]
    refine ⟨by change ‖WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n ω)‖ < 4; linarith,
      by dsimp [V₀]; linarith, ?_⟩
    let Y : Matrix (Fin 2) (Fin 1) ℝ := (1 - stationaryProj hStoch hPrim) * X n ω
    have hentry_le : ∀ p : Fin 2 × Fin 1, |Y p.1 p.2| ≤ 2 * ε_h := by
      rintro ⟨i, j⟩
      have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      have hproj_eq : (stationaryProj hStoch hPrim * X n ω) i 0 = iidMeanSeq ε_M ω n := by
        simp only [Matrix.mul_apply, stationaryProj_apply, hπ, Fin.sum_univ_two, h00, h10]; ring
      have hY_eq : Y i 0 = X n ω i 0 - iidMeanSeq ε_M ω n := by
        dsimp [Y]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hproj_eq]
      rw [hY_eq]
      fin_cases i
      · simp only [Fin.zero_eta]; rw [h00, add_sub_cancel_left]
        exact abs_witnessDiffSeq_le hεh_pos.le n
      · simp only [Fin.mk_one]; rw [h10]
        have hsub : iidMeanSeq ε_M ω n - witnessDiffSeq ε_h n - iidMeanSeq ε_M ω n =
            -witnessDiffSeq ε_h n := by ring
        rw [hsub, abs_neg]
        exact abs_witnessDiffSeq_le hεh_pos.le n
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin 2 × Fin 1 ↦ |Y p.1 p.2|) ≤
        2 * ε_h := Finset.sup'_le _ _ fun p _ ↦ hentry_le p
    have hH_le := (matHNorm_le_sqrt_condRatio_mul_entry hStoch hPrim Y).trans
      (mul_le_mul_of_nonneg_left hsup_le hKentry_pos.le)
    have hprod_le : K_entry * (2 * ε_h) ≤ c_cons := by
      dsimp [ε_h]
      have h1 : K_entry * (2 * (c_cons / (4 * K_entry))) = c_cons / 2 := by
        field_simp [hKentry_pos.ne']; ring
      rw [h1]; linarith
    exact hH_le.trans hprod_le
  -- 7. Instantiate `main_concentration_bound_of_blockSpan_le` and pick `n₀ ≥ N₀` with tail `< 1/2`:
  have hU_bdd : ∀ x ∈ U, V₀ x ≤ M_lvl → ‖x‖ ≤ 4 := fun x hx _ ↦ le_of_lt hx
  have ha_rm : IsRobbinsMonroStepSize harmonicStep := isRobbinsMonroStepSize_one_div_succ
  have ha_ratio : ∀ n m, n ≤ m → harmonicStep m ≤ 1 * harmonicStep n := fun n m hnm ↦ by
    rw [one_mul]; exact harmonicStep_antitone hnm
  obtain ⟨N₀, hmain⟩ := main_concentration_bound_of_blockSpan_le
    (P_prob := iidCoinMeasure) (ℱ := iidFiltration) hStoch hPrim
    harmonicStep_pos ha_rm le_rfl ha_ratio zero_le_one hLip
    (supV := 1) (R_sub := 4) (T := 1) (δ := δ) (c_cons := c_cons) (C_span := Real.exp 1)
    hLyap (by norm_num) hU_bdd hNoise one_pos hc_cons_pos (Real.exp_nonneg 1) hc_cons_le
  let C_stat := stationaryAmplification hStoch hPrim
  have hCstat_pos : 0 < C_stat :=
    lt_of_lt_of_le zero_lt_one (one_le_stationaryAmplification hStoch hPrim)
  let δ_noise := min (δ / (3 * G_exp)) (c_cons / (3 * C_stat))
  have hδ_noise_pos : 0 < δ_noise := by dsimp [δ_noise, δ]; positivity
  let δ_tilde := rescaledNoiseThreshold (Fin 1) hStoch hPrim δ_noise
  have hδ_tilde_pos : 0 < δ_tilde := rescaledNoiseThreshold_pos hStoch hPrim hδ_noise_pos
  let D := martingaleArrayExpConst 1 (Real.exp 1) T_max 1
  have hD_pos : 0 < D :=
    martingaleArrayExpConst_pos one_pos (Real.exp_pos 1) hTmax_pos one_pos
  let r_rate : ℝ :=
    if δ_tilde ≤ Real.exp 1 * T_max / 1 then D * δ_tilde ^ 2 else D * δ_tilde
  have hr_pos : 0 < r_rate := by dsimp [r_rate]; split_ifs <;> positivity
  let C_pref : ℝ := 2 * (Fintype.card (Fin 2) : ℝ) ^ 2 * (Fintype.card (Fin 1) : ℝ) * Real.exp 1
  have hCpref_nn : 0 ≤ C_pref := by dsimp [C_pref]; positivity
  obtain ⟨_, hg_tail_tend⟩ := summable_harmonic_concentration_tail hCpref_nn hr_pos
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hg_tail_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let n₀ : ℕ := max N₀ N₁
  have hn₀_0 : N₀ ≤ n₀ := le_max_left _ _
  have hn₀_1 : N₁ ≤ n₀ := le_max_right _ _
  let g_fn : ℕ → ℝ := fun k ↦
    C_pref * ((k : ℝ) + 1) *
      (if δ_tilde ≤ Real.exp 1 * T_max / 1 then
        Real.exp (-D * δ_tilde ^ 2 / harmonicStep k)
      else
        Real.exp (-D * δ_tilde / harmonicStep k))
  have hg_eq : g_fn = fun k : ℕ ↦ C_pref * ((k : ℝ) + 1) * Real.exp (-r_rate / harmonicStep k) := by
    ext k; dsimp [g_fn, r_rate]; split_ifs <;> ring_nf
  have htail_lt : ∑' m : ℕ, g_fn (n₀ + m) < 1 / 2 := by
    rw [hg_eq]; exact hN₁ n₀ hn₀_1
  have hUniv_pos : 0 < iidCoinMeasure.real Set.univ := by
    rw [probReal_univ]; exact one_pos
  have hbound := hmain n₀ hn₀_0 (blockSpan_one_div_succ_le one_pos n₀) Set.univ
    MeasurableSet.univ hUniv_pos (fun ω _ ↦ hB_dom_all n₀ ω)
  refine ⟨iidCoinMeasure, inferInstance, iidFiltration, P, hStoch, hPrim, h, U, V₀, gradV, X, M,
    Δ, n₀, 1 - ∑' m : ℕ, g_fn (n₀ + m), hQ_ne, hh_het, hM_persist, hLyap, hNoise,
    by linarith, hbound⟩

end PersistentIIDConcreteWitness

end Papers.arxiv_2210_04253
end
