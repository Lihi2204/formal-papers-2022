module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith, "The
   Existence and Uniqueness of Solutions for Kernel-Based System Identification",
   arXiv:2204.08092 (v1), https://arxiv.org/abs/2204.08092. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08092.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Bounded Step-Function Approximation on $\mathbb{R}_+$

Formalization of the bounded step-function almost-everywhere approximation in
$L^\infty(\mathbb{R}_+)$ used in Case I of Theorem 7 (`thm:Lu_bounded`) of `arXiv:2204.08092v1`,
proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2204.08092».ContStepFun`: finite step function
  $\sum_{i=1}^M a_i \mathbf{1}_{[\underline{\tau}_i, \bar{\tau}_i]}$ on $\mathbb{R}_+$ with
  $0 \le \underline{\tau}_i < \bar{\tau}_i$.
* `Papers.«arxiv-2204.08092».ContStepFun.eval`, `Papers.«arxiv-2204.08092».ContStepFun.measurable`,
  `Papers.«arxiv-2204.08092».ContStepFun.memLp_top`,
  `Papers.«arxiv-2204.08092».ContStepFun.integrable`,
  `Papers.«arxiv-2204.08092».ContStepFun.toLp`: function evaluation, measurability, $L^\infty$
  membership, $L^1$ integrability, and canonical $L^\infty(\mathbb{R}_+)$ representative.
* `Papers.«arxiv-2204.08092».exists_contStepFun_seq_ae_tendsto_of_lp_top`: for every
  $v \in L^\infty(\mathbb{R}_+)$, there exists a sequence $v^{(n)}$ of step functions with
  $\lvert v^{(n)}(s) \rvert \le \|v\|_{L^\infty(\mathbb{R}_+)}$ everywhere on $\mathbb{R}_+$ and
  $v^{(n)}(s) \to v(s)$ for Lebesgue-a.e. $s \in \mathbb{R}_+$.
* `Papers.«arxiv-2204.08092».shiftSignal`,
  `Papers.«arxiv-2204.08092».exists_contStepFun_seq_shift`: specialization to the shifted
  reflected input signal $s \mapsto u(\tau - s)$ for $u \in L^\infty(\mathbb{R})$.

## Source correspondence

* `sec_04_ConvolutionContinuity.tex` (`eqn:vn`): `ContStepFun`,
  `exists_contStepFun_seq_ae_tendsto_of_lp_top`, `exists_contStepFun_seq_shift`.
-/

public section

namespace Papers.arxiv_2204_08092

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### Finite step functions on `TimeCont` (`eqn:vn`) -/

/-- Finite step function
$S(s) = \sum_{i=1}^M a_i \mathbf{1}_{[\underline{\tau}_i, \bar{\tau}_i]}(s)$ on
$\mathbb{R}_+ = [0, \infty)$, with non-degenerate closed intervals
$0 \le \underline{\tau}_i < \bar{\tau}_i$ (`eqn:vn`). -/
structure ContStepFun where
  /-- Number of interval pieces $M$. -/
  numPieces : ℕ
  /-- Left endpoints $\underline{\tau}_i \ge 0$ of each step interval. -/
  lower : Fin numPieces → ℝ
  /-- Right endpoints $\bar{\tau}_i > \underline{\tau}_i$ of each step interval. -/
  upper : Fin numPieces → ℝ
  /-- Step coefficients $a_i \in \mathbb{R}$. -/
  coeff : Fin numPieces → ℝ
  /-- Nonnegativity $\underline{\tau}_i \ge 0$ of every left endpoint. -/
  lower_nonneg : ∀ i, 0 ≤ lower i
  /-- Strict ordering $\underline{\tau}_i < \bar{\tau}_i$ on every piece. -/
  lower_lt_upper : ∀ i, lower i < upper i

namespace ContStepFun

/-- Every right endpoint $\bar{\tau}_i$ of a `ContStepFun` is nonnegative. -/
theorem upper_nonneg (S : ContStepFun) (i : Fin S.numPieces) : 0 ≤ S.upper i :=
  (S.lower_nonneg i).trans (S.lower_lt_upper i).le

/-- Nonnegativity of `(S.lower i : EReal)`. -/
theorem lower_ereal_nonneg (S : ContStepFun) (i : Fin S.numPieces) :
    (0 : EReal) ≤ (S.lower i : EReal) :=
  EReal.coe_le_coe_iff.mpr (S.lower_nonneg i)

/-- Strict ordering `(S.lower i : EReal) < (S.upper i : EReal)`. -/
theorem lower_ereal_lt_upper (S : ContStepFun) (i : Fin S.numPieces) :
    (S.lower i : EReal) < (S.upper i : EReal) :=
  EReal.coe_lt_coe_iff.mpr (S.lower_lt_upper i)

/-- Finiteness `(S.upper i : EReal) < ⊤` of every upper endpoint. -/
theorem upper_ereal_lt_top (S : ContStepFun) (i : Fin S.numPieces) :
    (S.upper i : EReal) < ⊤ :=
  EReal.coe_lt_top _

/-- Pointwise evaluation of a `ContStepFun` on `TimeCont`. -/
noncomputable def eval (S : ContStepFun) (s : TimeCont) : ℝ :=
  ∑ i : Fin S.numPieces,
    (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator (fun _ ↦ S.coeff i) s

/-- Coercion of `ContStepFun` to `TimeCont → ℝ`. -/
noncomputable instance instCoeFun : CoeFun ContStepFun (fun _ ↦ TimeCont → ℝ) where
  coe := ContStepFun.eval

theorem eval_def (S : ContStepFun) :
    S.eval = fun s : TimeCont ↦ ∑ i : Fin S.numPieces,
      (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator (fun _ ↦ S.coeff i) s := by
  rfl

theorem eval_apply (S : ContStepFun) (s : TimeCont) :
    S.eval s = ∑ i : Fin S.numPieces,
      (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator (fun _ ↦ S.coeff i) s := by
  rfl

theorem coe_def (S : ContStepFun) :
    (S : TimeCont → ℝ) = fun s : TimeCont ↦ ∑ i : Fin S.numPieces,
      (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator (fun _ ↦ S.coeff i) s := by
  rfl

@[simp]
theorem coe_apply (S : ContStepFun) (s : TimeCont) :
    S s = ∑ i : Fin S.numPieces,
      (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator (fun _ ↦ S.coeff i) s := by
  rfl

/-- Every `ContStepFun` is measurable on `TimeCont`. -/
@[fun_prop]
theorem measurable (S : ContStepFun) : Measurable (S : TimeCont → ℝ) := by
  rw [coe_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact measurable_const.indicator (measurableSet_contInterval _ _)

/-- Every `ContStepFun` is strongly measurable on `TimeCont`. -/
theorem stronglyMeasurable (S : ContStepFun) : StronglyMeasurable (S : TimeCont → ℝ) :=
  S.measurable.stronglyMeasurable

/-- Global pointwise bound $|S(s)| \le \sum_i |a_i|$ on `TimeCont`. -/
theorem abs_le_sum (S : ContStepFun) (s : TimeCont) :
    |S s| ≤ ∑ i : Fin S.numPieces, |S.coeff i| := by
  rw [coe_apply]
  calc |∑ i : Fin S.numPieces,
        (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
          (fun _ ↦ S.coeff i) s|
      ≤ ∑ i : Fin S.numPieces,
          |(contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
            (fun _ ↦ S.coeff i) s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin S.numPieces, |S.coeff i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hs : s ∈ contInterval (S.lower i : EReal) (S.upper i : EReal)
        · simp [indicator_of_mem hs]
        · simp [indicator_of_notMem hs]

/-- Every `ContStepFun` belongs to $L^\infty(\mathbb{R}_+)$. -/
theorem memLp_top (S : ContStepFun) : MemLp (S : TimeCont → ℝ) ⊤ timeContMeasure := by
  refine memLp_top_of_bound S.measurable.aestronglyMeasurable
    (∑ i : Fin S.numPieces, |S.coeff i|) ?_
  exact Filter.Eventually.of_forall fun s ↦ by
    simpa only [Real.norm_eq_abs] using S.abs_le_sum s

/-- Canonical element of `Lp ℝ ⊤ timeContMeasure` associated with a `ContStepFun`. -/
noncomputable def toLp (S : ContStepFun) : Lp ℝ ⊤ timeContMeasure :=
  S.memLp_top.toLp S

theorem coeFn_toLp (S : ContStepFun) : (S.toLp : TimeCont → ℝ) =ᵐ[timeContMeasure] S :=
  MemLp.coeFn_toLp S.memLp_top

/-- Any everywhere bound $|S(s)| \le B$ with $0 \le B$ yields
$\|S\|_{L^\infty(\mathbb{R}_+)} \le B$. -/
theorem norm_toLp_le (S : ContStepFun) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ s : TimeCont, |S s| ≤ B) : ‖S.toLp‖ ≤ B := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal hB ?_
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [S.coeFn_toLp] with s hs
  rw [hs, Real.norm_eq_abs]
  exact hS s

/-- Every `ContStepFun` is integrable on `TimeCont` with respect to `timeContMeasure`. -/
theorem integrable (S : ContStepFun) : Integrable (S : TimeCont → ℝ) timeContMeasure := by
  rw [coe_def]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  let f : ℝ → ℝ := (Set.Icc (S.lower i) (S.upper i)).indicator (fun _ ↦ S.coeff i)
  have hf_int : Integrable f (volume : Measure ℝ) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hcomp :
      (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator (fun _ ↦ S.coeff i) =
        fun s : TimeCont ↦ f s.1 := by
    ext s
    simp only [f, contInterval_coe_coe (S.lower_nonneg i) (S.upper_nonneg i)]
    by_cases hs : s.1 ∈ Set.Icc (S.lower i) (S.upper i)
    · have hs' : s ∈ Set.Icc (⟨S.lower i, S.lower_nonneg i⟩ : TimeCont)
          ⟨S.upper i, S.upper_nonneg i⟩ := hs
      rw [indicator_of_mem hs, indicator_of_mem hs']
    · have hs' : s ∉ Set.Icc (⟨S.lower i, S.lower_nonneg i⟩ : TimeCont)
          ⟨S.upper i, S.upper_nonneg i⟩ := hs
      rw [indicator_of_notMem hs, indicator_of_notMem hs']
  rw [hcomp]
  exact (integrable_timeCont_iff f).mpr hf_int.integrableOn

end ContStepFun

/-! ### Clamping and uniform step-function approximation helpers -/

/-- Clamping a real value to `[-B, B]`. -/
private def clampReal (B y : ℝ) : ℝ :=
  max (-B) (min B y)

private theorem abs_clampReal_le {B y : ℝ} (hB : 0 ≤ B) : |clampReal B y| ≤ B := by
  rw [clampReal]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clampReal_eq_self {B y : ℝ} (hy : |y| ≤ B) : clampReal B y = y := by
  have hy_bounds := abs_le.mp hy
  rw [clampReal, min_eq_right hy_bounds.2, max_eq_right hy_bounds.1]

private theorem abs_clampReal_sub_le {B x y : ℝ} (hx : |x| ≤ B) :
    |clampReal B y - x| ≤ |y - x| := by
  have hx_bounds := abs_le.mp hx
  rw [clampReal]
  rcases le_total y B with hyB | hBy
  · rw [min_eq_right hyB]
    rcases le_total y (-B) with hynegB | hnegBy
    · rw [max_eq_left hynegB]
      rw [abs_of_nonpos (sub_nonpos.mpr hx_bounds.1),
        abs_of_nonpos (sub_nonpos.mpr (hynegB.trans hx_bounds.1))]
      linarith
    · rw [max_eq_right hnegBy]
  · rw [min_eq_left hBy]
    have hnegB_le_B : -B ≤ B := by linarith
    rw [max_eq_right hnegB_le_B]
    rw [abs_of_nonneg (sub_nonneg.mpr hx_bounds.2),
      abs_of_nonneg (sub_nonneg.mpr (hx_bounds.2.trans hBy))]
    linarith

private theorem continuous_clampReal (B : ℝ) : Continuous (clampReal B) := by
  change Continuous fun y ↦ max (-B) (min B y)
  exact continuous_const.max (continuous_const.min continuous_id)

/-- Given a continuous function `h` on `ℝ` bounded by `B ≥ 0` and an index `k : ℕ`, construct
a `ContStepFun` `S` on `[0, k + 1]` supported on pairwise disjoint closed intervals of length
`Δ - η` such that `|S s| ≤ B` everywhere and `S` is `L¹`-close to `f` whenever `f` is
supported on `[0, k + 1]` and `L¹`-close to `h`. -/
private theorem exists_contStepFun_approx_step
    {B : ℝ} (hB : 0 ≤ B) {k : ℕ} {f h : ℝ → ℝ}
    (hf_supp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) ((k : ℝ) + 1) → f x = 0)
    (hh_cont : Continuous h) (hh_bound : ∀ x : ℝ, |h x| ≤ B)
    (hh_lintegral : ∫⁻ x : ℝ, ‖f x - h x‖ₑ ∂volume ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) :
    ∃ S : ContStepFun,
      (∀ s : TimeCont, |S s| ≤ B) ∧
        ∫⁻ s : TimeCont, ‖S s - f s.1‖ₑ ∂timeContMeasure ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
  let L : ℝ := (k : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  have huc : UniformContinuousOn h (Set.Icc 0 L) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hh_cont.continuousOn
  let epsU : ℝ := (2⁻¹ : ℝ) ^ (k + 2) / L
  have hepsU_pos : 0 < epsU := by positivity
  obtain ⟨delta, hdelta_pos, hdelta⟩ := Metric.uniformContinuousOn_iff.mp huc epsU hepsU_pos
  let M : ℕ := Nat.floor (L / delta) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hL_lt_Mdelta : L / delta < (M : ℝ) := by
    simpa [M] using Nat.lt_floor_add_one (L / delta)
  let Δ : ℝ := L / (M : ℝ)
  have hΔ_pos : 0 < Δ := div_pos hL_pos hM_real_pos
  have hΔ_lt_delta : Δ < delta := by
    rw [div_lt_iff₀ hM_real_pos]
    calc L = (L / delta) * delta := (div_mul_cancel₀ L hdelta_pos.ne').symm
      _ < (M : ℝ) * delta := mul_lt_mul_of_pos_right hL_lt_Mdelta hdelta_pos
      _ = delta * (M : ℝ) := mul_comm _ _
  have hMΔ : (M : ℝ) * Δ = L := mul_div_cancel₀ L hM_real_pos.ne'
  let η : ℝ := min (Δ / 2) ((2⁻¹ : ℝ) ^ (k + 2) / (2 * (M : ℝ) * (B + 1)))
  have hB1_pos : 0 < B + 1 := by linarith
  have hη_pos : 0 < η := lt_min (half_pos hΔ_pos) (by positivity)
  have hη_lt_Δ : η < Δ := (min_le_left _ _).trans_lt (half_lt_self hΔ_pos)
  have hη_mul_bound : 2 * B * ((M : ℝ) * η) ≤ (2⁻¹ : ℝ) ^ (k + 2) := by
    have hη_le : η ≤ (2⁻¹ : ℝ) ^ (k + 2) / (2 * (M : ℝ) * (B + 1)) := min_le_right _ _
    have hcoef_nonneg : 0 ≤ 2 * B * (M : ℝ) := by positivity
    calc 2 * B * ((M : ℝ) * η)
        = (2 * B * (M : ℝ)) * η := by ring
      _ ≤ (2 * B * (M : ℝ)) * ((2⁻¹ : ℝ) ^ (k + 2) / (2 * (M : ℝ) * (B + 1))) :=
          mul_le_mul_of_nonneg_left hη_le hcoef_nonneg
      _ = (2⁻¹ : ℝ) ^ (k + 2) * (B / (B + 1)) := by
          field_simp [hM_real_pos.ne', hB1_pos.ne']
      _ ≤ (2⁻¹ : ℝ) ^ (k + 2) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (div_le_one hB1_pos).mpr (by linarith)
      _ = (2⁻¹ : ℝ) ^ (k + 2) := mul_one _
  let S : ContStepFun :=
    { numPieces := M
      lower := fun i ↦ (i.1 : ℝ) * Δ
      upper := fun i ↦ (i.1 : ℝ) * Δ + (Δ - η)
      coeff := fun i ↦ h ((i.1 : ℝ) * Δ)
      lower_nonneg := fun i ↦ mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le
      lower_lt_upper := fun i ↦ lt_add_of_pos_right _ (sub_pos.mpr hη_lt_Δ) }
  have hdisj : ∀ {i j : Fin M} {s : TimeCont},
      s ∈ contInterval (S.lower i : EReal) (S.upper i : EReal) →
      s ∈ contInterval (S.lower j : EReal) (S.upper j : EReal) → i = j := by
    intro i j s hsi hsj
    by_contra hij
    have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
    rcases hlt_or with hij_lt | hji_lt
    · have hij_cast : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij_lt
      have hsi_hi : s.1 ≤ S.upper i := EReal.coe_le_coe_iff.mp (mem_contInterval_iff.mp hsi).2
      have hsj_lo : S.lower j ≤ s.1 := EReal.coe_le_coe_iff.mp (mem_contInterval_iff.mp hsj).1
      have hcontra : S.upper i < S.lower j := by
        change (i.1 : ℝ) * Δ + (Δ - η) < (j.1 : ℝ) * Δ
        have hstep : ((i.1 : ℝ) + 1) * Δ ≤ (j.1 : ℝ) * Δ :=
          mul_le_mul_of_nonneg_right hij_cast hΔ_pos.le
        linarith
      linarith
    · have hji_cast : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hji_lt
      have hsj_hi : s.1 ≤ S.upper j := EReal.coe_le_coe_iff.mp (mem_contInterval_iff.mp hsj).2
      have hsi_lo : S.lower i ≤ s.1 := EReal.coe_le_coe_iff.mp (mem_contInterval_iff.mp hsi).1
      have hcontra : S.upper j < S.lower i := by
        change (j.1 : ℝ) * Δ + (Δ - η) < (i.1 : ℝ) * Δ
        have hstep : ((j.1 : ℝ) + 1) * Δ ≤ (i.1 : ℝ) * Δ :=
          mul_le_mul_of_nonneg_right hji_cast hΔ_pos.le
        linarith
      linarith
  have hS_eval_mem : ∀ {i : Fin M} {s : TimeCont},
      s ∈ contInterval (S.lower i : EReal) (S.upper i : EReal) → S s = S.coeff i := by
    intro i s hsi
    rw [ContStepFun.coe_apply]
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hsi _
    · intro j _ hji
      have hsj : s ∉ contInterval (S.lower j : EReal) (S.upper j : EReal) := fun hsj ↦
        hji (hdisj hsj hsi)
      exact indicator_of_notMem hsj _
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hS_bound : ∀ s : TimeCont, |S s| ≤ B := by
    intro s
    by_cases hex : ∃ i : Fin M, s ∈ contInterval (S.lower i : EReal) (S.upper i : EReal)
    · obtain ⟨i, hsi⟩ := hex
      rw [hS_eval_mem hsi]
      exact hh_bound _
    · push Not at hex
      rw [ContStepFun.coe_apply]
      have hzero : (∑ i : Fin M, (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
          (fun _ ↦ S.coeff i) s) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hex i) _
      rw [hzero, abs_zero]
      exact hB
  have hS_upper_lt_L : ∀ i : Fin M, S.upper i < L := by
    intro i
    change (i.1 : ℝ) * Δ + (Δ - η) < L
    have hi1 : (i.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i.isLt
    have hmul : ((i.1 : ℝ) + 1) * Δ ≤ (M : ℝ) * Δ :=
      mul_le_mul_of_nonneg_right hi1 hΔ_pos.le
    linarith
  have hS_lower_mem : ∀ i : Fin M, S.lower i ∈ Set.Icc 0 L := by
    intro i
    refine ⟨S.lower_nonneg i, ?_⟩
    exact (S.lower_lt_upper i).le.trans (hS_upper_lt_L i).le
  let G : Set ℝ := ⋃ i : Fin M, Set.Ioc (((i.1 : ℝ) + 1) * Δ - η) (((i.1 : ℝ) + 1) * Δ)
  have hG_meas : MeasurableSet G :=
    MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc
  have hpt : ∀ s : TimeCont, ‖S s - f s.1‖ₑ ≤
      (Set.Icc (0 : ℝ) L).indicator (fun _ ↦ ENNReal.ofReal epsU) s.1 +
        G.indicator (fun _ ↦ ENNReal.ofReal (2 * B)) s.1 +
        ‖f s.1 - h s.1‖ₑ := by
    intro s
    by_cases hsIcc : s.1 ∈ Set.Icc (0 : ℝ) L
    · by_cases hsG : s.1 ∈ G
      · have hdiff : |S s - h s.1| ≤ 2 * B := by
          calc |S s - h s.1|
              ≤ |S s| + |h s.1| := abs_sub _ _
            _ ≤ B + B := add_le_add (hS_bound s) (hh_bound s.1)
            _ = 2 * B := by ring
        calc ‖S s - f s.1‖ₑ
            ≤ ‖S s - h s.1‖ₑ + ‖h s.1 - f s.1‖ₑ := by
              simpa [sub_eq_add_neg, add_assoc] using
                eNorm_add_le (S s - h s.1) (h s.1 - f s.1)
          _ ≤ ENNReal.ofReal (2 * B) + ‖f s.1 - h s.1‖ₑ := by
              rw [eNorm_sub_rev (h s.1) (f s.1)]
              gcongr
              rw [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal hdiff
          _ = 0 + G.indicator (fun _ ↦ ENNReal.ofReal (2 * B)) s.1 + ‖f s.1 - h s.1‖ₑ := by
              rw [indicator_of_mem hsG, zero_add]
          _ ≤ (Set.Icc (0 : ℝ) L).indicator (fun _ ↦ ENNReal.ofReal epsU) s.1 +
                G.indicator (fun _ ↦ ENNReal.ofReal (2 * B)) s.1 + ‖f s.1 - h s.1‖ₑ := by
              gcongr
              exact zero_le
      · have hs_lt_L : s.1 < L := by
          rcases lt_or_eq_of_le hsIcc.2 with hs_lt | hs_eq
          · exact hs_lt
          · exfalso
            apply hsG
            refine mem_iUnion.mpr ⟨⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩, ?_⟩
            have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
              have h1 : 1 ≤ M := hM_pos
              rw [Nat.cast_sub h1, Nat.cast_one]
              ring
            rw [hM1, hMΔ, hs_eq]
            exact ⟨sub_lt_self L hη_pos, le_rfl⟩
        let i_nat : ℕ := Nat.floor (s.1 / Δ)
        have hi_lt : i_nat < M := by
          rw [Nat.floor_lt (div_nonneg hsIcc.1 hΔ_pos.le)]
          rw [div_lt_iff₀ hΔ_pos, hMΔ]
          exact hs_lt_L
        let i : Fin M := ⟨i_nat, hi_lt⟩
        have hi_le : S.lower i ≤ s.1 := by
          change (i_nat : ℝ) * Δ ≤ s.1
          have := Nat.floor_le (div_nonneg hsIcc.1 hΔ_pos.le)
          exact (le_div_iff₀ hΔ_pos).mp this
        have hs_lt_next : s.1 < ((i.1 : ℝ) + 1) * Δ := by
          have := Nat.lt_floor_add_one (s.1 / Δ)
          exact (div_lt_iff₀ hΔ_pos).mp this
        have hs_not_gap : s.1 ∉ Set.Ioc (((i.1 : ℝ) + 1) * Δ - η) (((i.1 : ℝ) + 1) * Δ) :=
          fun hg ↦ hsG (mem_iUnion.mpr ⟨i, hg⟩)
        have hs_le_upper : s.1 ≤ S.upper i := by
          change s.1 ≤ (i.1 : ℝ) * Δ + (Δ - η)
          by_contra hgt
          push Not at hgt
          apply hs_not_gap
          refine ⟨by linarith, hs_lt_next.le⟩
        have hsi : s ∈ contInterval (S.lower i : EReal) (S.upper i : EReal) :=
          mem_contInterval_iff.mpr ⟨EReal.coe_le_coe_iff.mpr hi_le,
            EReal.coe_le_coe_iff.mpr hs_le_upper⟩
        have hS_eq : S s = h (S.lower i) := hS_eval_mem hsi
        have hdist : dist (S.lower i) s.1 < delta := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi_le)]
          have hgap : s.1 - (i.1 : ℝ) * Δ < Δ := by linarith
          exact hgap.trans hΔ_lt_delta
        have hdiff : |S s - h s.1| ≤ epsU := by
          rw [hS_eq]
          have hlt := hdelta (S.lower i) (hS_lower_mem i) s.1 hsIcc hdist
          rw [Real.dist_eq] at hlt
          exact hlt.le
        calc ‖S s - f s.1‖ₑ
            ≤ ‖S s - h s.1‖ₑ + ‖h s.1 - f s.1‖ₑ := by
              simpa [sub_eq_add_neg, add_assoc] using
                eNorm_add_le (S s - h s.1) (h s.1 - f s.1)
          _ ≤ ENNReal.ofReal epsU + ‖f s.1 - h s.1‖ₑ := by
              rw [eNorm_sub_rev (h s.1) (f s.1)]
              gcongr
              rw [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal hdiff
          _ = (Set.Icc (0 : ℝ) L).indicator (fun _ ↦ ENNReal.ofReal epsU) s.1 + 0 +
                ‖f s.1 - h s.1‖ₑ := by
              rw [indicator_of_mem hsIcc, add_zero]
          _ ≤ (Set.Icc (0 : ℝ) L).indicator (fun _ ↦ ENNReal.ofReal epsU) s.1 +
                G.indicator (fun _ ↦ ENNReal.ofReal (2 * B)) s.1 + ‖f s.1 - h s.1‖ₑ := by
              gcongr
              exact zero_le
    · have hs_gt_L : L < s.1 := by
        by_contra hle
        push Not at hle
        exact hsIcc ⟨s.2, hle⟩
      have hS_zero : S s = 0 := by
        rw [ContStepFun.coe_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        refine indicator_of_notMem (fun hmem ↦ ?_) _
        have hle := EReal.coe_le_coe_iff.mp (mem_contInterval_iff.mp hmem).2
        linarith [hS_upper_lt_L i]
      have hf_zero : f s.1 = 0 := hf_supp s.1 hsIcc
      rw [hS_zero, hf_zero, sub_zero, eNorm_zero]
      exact zero_le
  refine ⟨S, hS_bound, ?_⟩
  let Φ : ℝ → ℝ≥0∞ := fun x ↦
    (Set.Icc (0 : ℝ) L).indicator (fun _ ↦ ENNReal.ofReal epsU) x +
      G.indicator (fun _ ↦ ENNReal.ofReal (2 * B)) x +
      ‖f x - h x‖ₑ
  have hΦ_le : ∫⁻ s : TimeCont, ‖S s - f s.1‖ₑ ∂timeContMeasure ≤
      ∫⁻ x : ℝ, Φ x ∂volume := by
    calc ∫⁻ s : TimeCont, ‖S s - f s.1‖ₑ ∂timeContMeasure
        ≤ ∫⁻ s : TimeCont, Φ s.1 ∂timeContMeasure := lintegral_mono hpt
      _ = ∫⁻ x : ℝ, Φ x ∂(timeContMeasure.map Subtype.val) :=
          (measurableEmbedding_timeCont_coe.lintegral_map Φ).symm
      _ = ∫⁻ x in Set.Ici (0 : ℝ), Φ x ∂volume := by
          rw [map_coe_timeContMeasure]
      _ ≤ ∫⁻ x : ℝ, Φ x ∂volume := setLIntegral_le_lintegral _ _
  have hIcc_ind_meas :
      Measurable ((Set.Icc (0 : ℝ) L).indicator (fun _ ↦ ENNReal.ofReal epsU)) :=
    measurable_const.indicator measurableSet_Icc
  have hG_ind_meas : Measurable (G.indicator (fun _ ↦ ENNReal.ofReal (2 * B))) :=
    measurable_const.indicator hG_meas
  have hhalf : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hterm1 : ∫⁻ x : ℝ, (Set.Icc (0 : ℝ) L).indicator (fun _ ↦ ENNReal.ofReal epsU) x ∂volume =
      (2⁻¹ : ℝ≥0∞) ^ (k + 2) := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul hepsU_pos.le]
    have heq : epsU * L = (2⁻¹ : ℝ) ^ (k + 2) := div_mul_cancel₀ _ hL_pos.ne'
    rw [heq, ENNReal.ofReal_pow (by positivity), hhalf]
  have hG_vol : volume G ≤ ENNReal.ofReal ((M : ℝ) * η) := by
    calc volume G
        ≤ ∑' i : Fin M, volume (Set.Ioc (((i.1 : ℝ) + 1) * Δ - η) (((i.1 : ℝ) + 1) * Δ)) :=
          measure_iUnion_le _
      _ = ∑ i : Fin M, ENNReal.ofReal η := by
          rw [tsum_fintype]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.volume_Ioc]
          ring_nf
      _ = (M : ℝ≥0∞) * ENNReal.ofReal η := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((M : ℝ) * η) := by
          rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
  have hterm2 : ∫⁻ x : ℝ, G.indicator (fun _ ↦ ENNReal.ofReal (2 * B)) x ∂volume ≤
      (2⁻¹ : ℝ≥0∞) ^ (k + 2) := by
    rw [lintegral_indicator hG_meas, setLIntegral_const]
    calc ENNReal.ofReal (2 * B) * volume G
        ≤ ENNReal.ofReal (2 * B) * ENNReal.ofReal ((M : ℝ) * η) := by gcongr
      _ = ENNReal.ofReal (2 * B * ((M : ℝ) * η)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 2)) := ENNReal.ofReal_le_ofReal hη_mul_bound
      _ = (2⁻¹ : ℝ≥0∞) ^ (k + 2) := by rw [ENNReal.ofReal_pow (by positivity), hhalf]
  have hΦ_split : ∫⁻ x : ℝ, Φ x ∂volume =
      (∫⁻ x : ℝ, (Set.Icc (0 : ℝ) L).indicator (fun _ ↦ ENNReal.ofReal epsU) x ∂volume) +
        (∫⁻ x : ℝ, G.indicator (fun _ ↦ ENNReal.ofReal (2 * B)) x ∂volume) +
        (∫⁻ x : ℝ, ‖f x - h x‖ₑ ∂volume) := by
    have hadd1 : ∫⁻ x : ℝ, Φ x ∂volume =
        (∫⁻ x : ℝ, (Set.Icc (0 : ℝ) L).indicator (fun _ ↦ ENNReal.ofReal epsU) x +
            G.indicator (fun _ ↦ ENNReal.ofReal (2 * B)) x ∂volume) +
          (∫⁻ x : ℝ, ‖f x - h x‖ₑ ∂volume) :=
      lintegral_add_left (hIcc_ind_meas.add hG_ind_meas) _
    rw [hadd1, lintegral_add_left hIcc_ind_meas]
  have hpow_half :
      (2⁻¹ : ℝ≥0∞) ^ (k + 2) + (2⁻¹ : ℝ≥0∞) ^ (k + 2) + (2⁻¹ : ℝ≥0∞) ^ (k + 1) =
        (2⁻¹ : ℝ≥0∞) ^ k := by
    have h2 : (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
    have hstep1 : (2⁻¹ : ℝ≥0∞) ^ (k + 2) + (2⁻¹ : ℝ≥0∞) ^ (k + 2) = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      calc (2⁻¹ : ℝ≥0∞) ^ (k + 2) + (2⁻¹ : ℝ≥0∞) ^ (k + 2)
          = 2 * ((2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1)) := by
            rw [← two_mul, pow_succ']
        _ = (2 * (2⁻¹ : ℝ≥0∞)) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by rw [mul_assoc]
        _ = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by rw [h2, one_mul]
    have hstep2 : (2⁻¹ : ℝ≥0∞) ^ (k + 1) + (2⁻¹ : ℝ≥0∞) ^ (k + 1) = (2⁻¹ : ℝ≥0∞) ^ k := by
      calc (2⁻¹ : ℝ≥0∞) ^ (k + 1) + (2⁻¹ : ℝ≥0∞) ^ (k + 1)
          = 2 * ((2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k) := by
            rw [← two_mul, pow_succ']
        _ = (2 * (2⁻¹ : ℝ≥0∞)) * (2⁻¹ : ℝ≥0∞) ^ k := by rw [mul_assoc]
        _ = (2⁻¹ : ℝ≥0∞) ^ k := by rw [h2, one_mul]
    rw [hstep1, hstep2]
  calc ∫⁻ s : TimeCont, ‖S s - f s.1‖ₑ ∂timeContMeasure
      ≤ ∫⁻ x : ℝ, Φ x ∂volume := hΦ_le
    _ = (∫⁻ x : ℝ, (Set.Icc (0 : ℝ) L).indicator (fun _ ↦ ENNReal.ofReal epsU) x ∂volume) +
          (∫⁻ x : ℝ, G.indicator (fun _ ↦ ENNReal.ofReal (2 * B)) x ∂volume) +
          (∫⁻ x : ℝ, ‖f x - h x‖ₑ ∂volume) := hΦ_split
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 2) + (2⁻¹ : ℝ≥0∞) ^ (k + 2) + (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
        add_le_add (add_le_add hterm1.le hterm2) hh_lintegral
    _ = (2⁻¹ : ℝ≥0∞) ^ k := hpow_half

/-! ### Main step-function approximation theorems (`sec_04_ConvolutionContinuity.tex`, `eqn:vn`) -/

/-- **Bounded step-function almost-everywhere approximation in $L^\infty(\mathbb{R}_+)$**:
for any $v \in L^\infty(\mathbb{R}_+)$, there exists a sequence $(v^{(n)})_{n \in \mathbb{N}}$ of
finite step functions on $\mathbb{R}_+$ (`ContStepFun`) such that
$\lvert v^{(n)}(s) \rvert \le \|v\|_{L^\infty(\mathbb{R}_+)}$ for every $n \in \mathbb{N}$ and
every $s \in \mathbb{R}_+$, and $\lim_{n \to \infty} v^{(n)}(s) = v(s)$ for
`timeContMeasure`-almost every $s \in \mathbb{R}_+$. -/
theorem exists_contStepFun_seq_ae_tendsto_of_lp_top (v : Lp ℝ ⊤ timeContMeasure) :
    ∃ vn : ℕ → ContStepFun,
      (∀ (n : ℕ) (s : TimeCont), |vn n s| ≤ ‖v‖) ∧
        ∀ᵐ s : TimeCont ∂timeContMeasure,
          Tendsto (fun n : ℕ ↦ vn n s) atTop (𝓝 (v s)) := by
  let B : ℝ := ‖v‖
  have hB : 0 ≤ B := norm_nonneg v
  let w₀ : ℝ → ℝ :=
    Function.extend Subtype.val (fun s : TimeCont ↦ clampReal B (v s)) (fun _ ↦ 0)
  have hw₀_meas : Measurable w₀ :=
    measurableEmbedding_timeCont_coe.measurable_extend
      ((continuous_clampReal B).measurable.comp (Lp.stronglyMeasurable v).measurable)
      measurable_const
  have hw₀_bound : ∀ x : ℝ, |w₀ x| ≤ B := by
    intro x
    by_cases hx : 0 ≤ x
    · have hxeq : w₀ x = clampReal B (v ⟨x, hx⟩) :=
        Subtype.val_injective.extend_apply (fun s : TimeCont ↦ clampReal B (v s)) (fun _ ↦ 0)
          ⟨x, hx⟩
      rw [hxeq]
      exact abs_clampReal_le hB
    · have hnot : ¬ ∃ s : TimeCont, s.1 = x := fun ⟨s, hs⟩ ↦ hx (hs ▸ s.2)
      dsimp only [w₀]
      rw [Function.extend_apply' _ _ _ hnot, abs_zero]
      exact hB
  have hw₀_ae : ∀ᵐ s : TimeCont ∂timeContMeasure, w₀ s.1 = v s := by
    filter_upwards [ae_norm_le_lp_top v] with s hs
    have hseq : w₀ s.1 = clampReal B (v s) :=
      Subtype.val_injective.extend_apply (fun t : TimeCont ↦ clampReal B (v t)) (fun _ ↦ 0) s
    rw [hseq]
    rw [Real.norm_eq_abs] at hs
    exact clampReal_eq_self hs
  let f : ℕ → ℝ → ℝ := fun k ↦ (Set.Icc (0 : ℝ) ((k : ℝ) + 1)).indicator w₀
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦ hw₀_meas.indicator measurableSet_Icc
  have hf_bound : ∀ (k : ℕ) (x : ℝ), |f k x| ≤ B := by
    intro k x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) ((k : ℝ) + 1)
    · simp only [f, indicator_of_mem hx]
      exact hw₀_bound x
    · simp only [f, indicator_of_notMem hx, abs_zero]
      exact hB
  have hf_supp : ∀ (k : ℕ) (x : ℝ), x ∉ Set.Icc (0 : ℝ) ((k : ℝ) + 1) → f k x = 0 :=
    fun k x hx ↦ indicator_of_notMem hx _
  have hf_int : ∀ k : ℕ, Integrable (f k) (volume : Measure ℝ) := by
    intro k
    have hconst : IntegrableOn (fun _ : ℝ ↦ B) (Set.Icc (0 : ℝ) ((k : ℝ) + 1)) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hbound_on : IntegrableOn w₀ (Set.Icc (0 : ℝ) ((k : ℝ) + 1)) volume := by
      refine hconst.mono' hw₀_meas.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using hw₀_bound x
    exact hbound_on.integrable_indicator measurableSet_Icc
  have hex_k : ∀ k : ℕ, ∃ S : ContStepFun,
      (∀ s : TimeCont, |S s| ≤ B) ∧
        ∫⁻ s : TimeCont, ‖S s - f k s.1‖ₑ ∂timeContMeasure ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have hε : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (by simp)
    obtain ⟨g, _, hg_lint, hg_cont, _⟩ :=
      (hf_int k).exists_hasCompactSupport_lintegral_sub_le hε
    let h : ℝ → ℝ := fun x ↦ clampReal B (g x)
    have hh_cont : Continuous h := (continuous_clampReal B).comp hg_cont
    have hh_bound : ∀ x : ℝ, |h x| ≤ B := fun x ↦ abs_clampReal_le hB
    have hh_lint : ∫⁻ x : ℝ, ‖f k x - h x‖ₑ ∂volume ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      refine (lintegral_mono fun x ↦ ?_).trans hg_lint
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_sub_comm (f k x) (h x), abs_sub_comm (f k x) (g x)]
      exact abs_clampReal_sub_le (hf_bound k x)
    exact exists_contStepFun_approx_step hB (hf_supp k) hh_cont hh_bound hh_lint
  choose vn hvn_bound hvn_lint using hex_k
  have hmeas_term : ∀ k : ℕ, Measurable (fun s : TimeCont ↦ ‖vn k s - f k s.1‖ₑ) := fun k ↦
    ((vn k).measurable.sub ((hf_meas k).comp measurable_subtype_coe)).eNorm
  have htsum_lt_top :
      ∫⁻ s : TimeCont, (∑' k : ℕ, ‖vn k s - f k s.1‖ₑ) ∂timeContMeasure < ⊤ := by
    calc ∫⁻ s : TimeCont, (∑' k : ℕ, ‖vn k s - f k s.1‖ₑ) ∂timeContMeasure
        = ∑' k : ℕ, ∫⁻ s : TimeCont, ‖vn k s - f k s.1‖ₑ ∂timeContMeasure :=
          lintegral_tsum fun k ↦ (hmeas_term k).aemeasurable
      _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k :=
          tsum_le_tsum hvn_lint
      _ = 2 := ENNReal.tsum_geometric_two
      _ < ⊤ := by simp
  have hae_sum_lt_top :
      ∀ᵐ s : TimeCont ∂timeContMeasure, ∑' k : ℕ, ‖vn k s - f k s.1‖ₑ < ⊤ :=
    ae_lt_top (Measurable.tsum hmeas_term) htsum_lt_top.ne
  refine ⟨vn, hvn_bound, ?_⟩
  filter_upwards [hae_sum_lt_top, hw₀_ae] with s hs_sum hs_eq
  have htend0 : Tendsto (fun k : ℕ ↦ ‖vn k s - f k s.1‖ₑ) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs_sum.ne
  obtain ⟨K, hK⟩ := exists_nat_ge s.1
  have hev : (fun k : ℕ ↦ edist (vn k s) (v s)) =ᶠ[atTop]
      fun k : ℕ ↦ ‖vn k s - f k s.1‖ₑ := by
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    dsimp only
    have hsk : s.1 ≤ (k : ℝ) + 1 := hK.trans (le_trans (Nat.cast_le.mpr hk) (by linarith))
    have hmem : s.1 ∈ Set.Icc (0 : ℝ) ((k : ℝ) + 1) := ⟨s.2, hsk⟩
    have hfk : f k s.1 = v s := by
      simp only [f, indicator_of_mem hmem, hs_eq]
    rw [hfk, eDist_eq_eNorm_sub]
  exact tendsto_iff_edist_tendsto_0.mpr (htend0.congr' hev.symm)

private theorem memLp_top_shiftSignal (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) :
    MemLp (fun s : TimeCont ↦ u (tau - s.1)) ⊤ timeContMeasure := by
  refine memLp_top_of_bound
    ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_timeCont tau))
    ‖u‖ ?_
  filter_upwards [ae_abs_lp_top_sub_le u tau] with s hs
  simpa only [Real.norm_eq_abs] using hs

/-- For $u \in L^\infty(\mathbb{R})$ and $\tau \in \mathbb{R}$, the shifted reflected signal
$s \mapsto u(\tau - s)$ packaged as an element of $L^\infty(\mathbb{R}_+)$. -/
noncomputable def shiftSignal (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) :
    Lp ℝ ⊤ timeContMeasure :=
  (memLp_top_shiftSignal u tau).toLp (fun s : TimeCont ↦ u (tau - s.1))

theorem shiftSignal_ae_eq (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) :
    (shiftSignal u tau : TimeCont → ℝ) =ᵐ[timeContMeasure]
      fun s : TimeCont ↦ u (tau - s.1) :=
  MemLp.coeFn_toLp _

/-- Norm bound $\|v\|_{L^\infty(\mathbb{R}_+)} \le \|u\|_{L^\infty(\mathbb{R})}$ for the
shifted reflected signal $v_s = u_{\tau - s}$. -/
theorem norm_shiftSignal_le (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) :
    ‖shiftSignal u tau‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg u) ?_
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [shiftSignal_ae_eq u tau, ae_abs_lp_top_sub_le u tau] with s hs_eq hs_le
  rw [hs_eq, Real.norm_eq_abs]
  exact hs_le

/-- **Shifted-signal step-function approximation (`sec_04_ConvolutionContinuity.tex`, Case I)**:
for any $u \in L^\infty(\mathbb{R})$ and $\tau \in \mathbb{R}$, there exists a sequence
$(v^{(n)})_{n \in \mathbb{N}}$ of `ContStepFun`s such that
$\lvert v^{(n)}(s) \rvert \le \|u\|_{L^\infty(\mathbb{R})}$ everywhere on $\mathbb{R}_+$ and
$v^{(n)}(s) \to u(\tau - s)$ for `timeContMeasure`-almost every $s \in \mathbb{R}_+$. -/
theorem exists_contStepFun_seq_shift (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) :
    ∃ vn : ℕ → ContStepFun,
      (∀ (n : ℕ) (s : TimeCont), |vn n s| ≤ ‖u‖) ∧
        ∀ᵐ s : TimeCont ∂timeContMeasure,
          Tendsto (fun n : ℕ ↦ vn n s) atTop (𝓝 (u (tau - s.1))) := by
  obtain ⟨vn, hbound, htend⟩ := exists_contStepFun_seq_ae_tendsto_of_lp_top (shiftSignal u tau)
  refine ⟨vn, fun n s ↦ (hbound n s).trans (norm_shiftSignal_le u tau), ?_⟩
  filter_upwards [htend, shiftSignal_ae_eq u tau] with s hs_tend hs_eq
  rwa [← hs_eq]

end Papers.arxiv_2204_08092
