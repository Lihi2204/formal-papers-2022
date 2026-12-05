module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charly Andral, Randal Douc, Hugo Marival,
   Christian P. Robert, "The importance Markov chain", arXiv:2207.08271,
   https://arxiv.org/abs/2207.08271, DOI: https://doi.org/10.1016/j.spa.2024.104316. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08271.GeometricErgodicity.Basic

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Geometric Ergodicity of the Extended Importance Markov Chain

Formalization of the drift condition (`(H_dft)`), return-time exponential moments, small-set
minorization hypothesis (`(H_sml)`), geometric ergodicity of the extended Importance Markov Chain,
and the Metropolis–Hastings specialization in Section 5.2 and Appendix A.4.2 of Charly Andral,
Randal Douc, Hugo Marival, and Christian P. Robert, *The Importance Markov Chain*
(`arxiv2_main.tex`, lines 895–982 and 1684–1839):
1. Foster–Lyapunov drift condition `HasImcDrift` (`(H_dft)`), Markovianity of `imcAcceptKernel` and
   `imcKernel`, and uniform exponential return-time moment bounds for `imcKernel Q R₀` to
   `imcAcceptSet R₀ η ×ˢ {0}` for all `η ∈ (0, η₀]`.
2. Small-set minorization condition `HasImcSmallSets` (`(H_sml)`) and geometric ergodicity of
   `imcKernel Q R₀` (`existsUnique_invariant_tsum_tvDist_imcKernel`,
   `summable_and_tsum_tvDist_imcKernel`).
3. Application to Metropolis–Hastings chains via `mhAcceptedKernel`, `mhTiltedMeasure`, and
   `mhGeomRepKernel` (`existsUnique_invariant_tsum_tvDist_mhGeomRepKernel`), together with
   `[Nontrivial]` positive and negative witnesses on `Bool`.

## Main declarations

* `Papers.«arxiv-2207.08271».HasImcDrift`, `Papers.«arxiv-2207.08271».one_le_b_inf_of_hasImcDrift`,
  `Papers.«arxiv-2207.08271».lintegral_le_b_inf_of_hasImcDrift`,
  `Papers.«arxiv-2207.08271».isMarkovKernel_imcAcceptKernel_of_hasImcDrift`,
  `Papers.«arxiv-2207.08271».isMarkovKernel_imcKernel_of_hasImcDrift`.
* `Papers.«arxiv-2207.08271».exists_returnExpMoment_imcKernel_le_of_le`,
  `Papers.«arxiv-2207.08271».exists_returnExpMoment_imcKernel_le`.
* `Papers.«arxiv-2207.08271».HasImcSmallSets`,
  `Papers.«arxiv-2207.08271».existsUnique_invariant_tsum_tvDist_imcKernel`,
  `Papers.«arxiv-2207.08271».summable_and_tsum_tvDist_imcKernel`.
* `Papers.«arxiv-2207.08271».existsUnique_invariant_tsum_tvDist_mhGeomRepKernel`,
  `Papers.«arxiv-2207.08271».exists_nontrivial_geometricErgodic_imcKernel_bool`,
  `Papers.«arxiv-2207.08271».exists_not_hasImcDrift_bool`,
  `Papers.«arxiv-2207.08271».exists_not_hasImcSmallSets_bool`.

## Source correspondence

* `arxiv2_main.tex`:
  * `\label{hyp:drift}`, `\label{eq:boundQV}`, and lines 912–931: `HasImcDrift`,
    `one_le_b_inf_of_hasImcDrift`, `lintegral_le_b_inf_of_hasImcDrift`,
    `isMarkovKernel_imcAcceptKernel_of_hasImcDrift`, `isMarkovKernel_imcKernel_of_hasImcDrift`.
  * `\label{lem:ergo}`, `\label{appendix:proof:lem:geom:ergo}`:
    `exists_returnExpMoment_imcKernel_le_of_le`, `exists_returnExpMoment_imcKernel_le`.
  * `\label{hyp:small}`, `\label{thm:ergo}`, `\label{eqn:th4}`, and lines 960–982:
    `HasImcSmallSets`, `existsUnique_invariant_tsum_tvDist_imcKernel`,
    `summable_and_tsum_tvDist_imcKernel`, `existsUnique_invariant_tsum_tvDist_mhGeomRepKernel`.

## Formalization notes

In `arxiv2_main.tex` (Appendix A.4.2, line 1821), the proof asserts
`\sup_x \int \beta_0^{n+1} R(x, dn) \le D_0 < \infty` for all `x ∈ X`, overlooking the denominator
`\rho_{\tilde R}(x)` in `R(x, dn)` when `\rho_{\tilde R}(x) \to 0`; moreover, line 966 invokes
`\sup_{x \in C_\eta} V(x) < \infty` whereas `\label{hyp:drift}` only bounds `V` on
`C_{\eta_0} \subseteq C_\eta`. Keeping `\rho_{\tilde R}(x') \psi(x')` unsplit in the excursion
recursion proves `exists_returnExpMoment_imcKernel_le_of_le` for every `η ∈ (0, η₀]` (including
`η = η₀`, where `V` is bounded on `imcAcceptSet R₀ η₀`) with zero added hypotheses.
-/

public section

open Filter Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

open ProbabilityTheory

namespace Papers.arxiv_2207_08271

/-! ### 1. Drift (`HasImcDrift`), Return Moments, Small Sets (`HasImcSmallSets`), and Ergodicity -/

section DriftAndErgodicity

variable {X : Type*} [MeasurableSpace X]

/-- Foster–Lyapunov drift condition for the instrumental kernel `Q` relative to the acceptance
level set `imcAcceptSet R₀ η₀` (`η₀ ∈ (0, 1)`, `lam ∈ (0, 1)`, `V ≥ 1`). -/
def HasImcDrift (Q : Kernel X X) (R₀ : Kernel X ℕ) (η₀ lam : ℝ) (V : X → ℝ) : Prop :=
  0 < η₀ ∧ η₀ < 1 ∧ 0 < lam ∧ lam < 1 ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧
    (∀ x ∉ imcAcceptSet R₀ η₀,
      ∫⁻ y, ENNReal.ofReal (V y) ∂(Q x) ≤ ENNReal.ofReal (lam * V x)) ∧
    ∃ M_V : ℝ, (∀ x ∈ imcAcceptSet R₀ η₀, V x ≤ M_V) ∧
      ∃ b_inf : ℝ, ∀ x ∈ imcAcceptSet R₀ η₀,
        ∫⁻ y, ENNReal.ofReal (V y) ∂(Q x) ≤ ENNReal.ofReal (b_inf * V x)

/-- Definitional unfolding of `HasImcDrift`. -/
theorem hasImcDrift_def (Q : Kernel X X) (R₀ : Kernel X ℕ) (η₀ lam : ℝ) (V : X → ℝ) :
    HasImcDrift Q R₀ η₀ lam V =
      (0 < η₀ ∧ η₀ < 1 ∧ 0 < lam ∧ lam < 1 ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧
        (∀ x ∉ imcAcceptSet R₀ η₀,
          ∫⁻ y, ENNReal.ofReal (V y) ∂(Q x) ≤ ENNReal.ofReal (lam * V x)) ∧
        ∃ M_V : ℝ, (∀ x ∈ imcAcceptSet R₀ η₀, V x ≤ M_V) ∧
          ∃ b_inf : ℝ, ∀ x ∈ imcAcceptSet R₀ η₀,
            ∫⁻ y, ENNReal.ofReal (V y) ∂(Q x) ≤ ENNReal.ofReal (b_inf * V x)) := by rfl

@[simp, grind =]
theorem hasImcDrift_iff {Q : Kernel X X} {R₀ : Kernel X ℕ} {η₀ lam : ℝ} {V : X → ℝ} :
    HasImcDrift Q R₀ η₀ lam V ↔
      0 < η₀ ∧ η₀ < 1 ∧ 0 < lam ∧ lam < 1 ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧
        (∀ x ∉ imcAcceptSet R₀ η₀,
          ∫⁻ y, ENNReal.ofReal (V y) ∂(Q x) ≤ ENNReal.ofReal (lam * V x)) ∧
        ∃ M_V : ℝ, (∀ x ∈ imcAcceptSet R₀ η₀, V x ≤ M_V) ∧
          ∃ b_inf : ℝ, ∀ x ∈ imcAcceptSet R₀ η₀,
            ∫⁻ y, ENNReal.ofReal (V y) ∂(Q x) ≤ ENNReal.ofReal (b_inf * V x) := Iff.rfl

/-- On any state `x ∈ imcAcceptSet R₀ η₀` for a Markov kernel `Q`, the bound
`∫⁻ y, ENNReal.ofReal (V y) ∂(Q x) ≤ ENNReal.ofReal (b_inf * V x)` with `V ≥ 1` forces
`1 ≤ b_inf * V x` and `0 < b_inf`. -/
theorem one_le_b_inf_of_hasImcDrift {Q : Kernel X X} [IsMarkovKernel Q] {V : X → ℝ}
    (hV1 : ∀ y, 1 ≤ V y) {b_inf : ℝ} {x : X}
    (hbound : ∫⁻ y, ENNReal.ofReal (V y) ∂(Q x) ≤ ENNReal.ofReal (b_inf * V x)) :
    1 ≤ b_inf * V x ∧ 0 < b_inf := by
  have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ y, ENNReal.ofReal (V y) ∂(Q x) := by
    have hconst : (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂(Q x) := by simp
    rw [hconst]
    exact lintegral_mono fun y ↦ ENNReal.one_le_ofReal.mpr (hV1 y)
  have hprod : 1 ≤ b_inf * V x := ENNReal.one_le_ofReal.mp (h1.trans hbound)
  have hVx : 0 < V x := zero_lt_one.trans_le (hV1 x)
  exact ⟨hprod, by by_contra hb; push Not at hb; nlinarith⟩

/-- Global one-step `V`-bound `∫⁻ y, ENNReal.ofReal (V y) ∂(Q x) ≤ ENNReal.ofReal (b_star * V x)`
with `1 ≤ b_star` for every `x : X` under `HasImcDrift`. -/
theorem lintegral_le_b_inf_of_hasImcDrift {Q : Kernel X X} {R₀ : Kernel X ℕ} {η₀ lam : ℝ}
    {V : X → ℝ} (hdrift : HasImcDrift Q R₀ η₀ lam V) :
    ∃ b_star ≥ (1 : ℝ), ∀ x : X,
      ∫⁻ y, ENNReal.ofReal (V y) ∂(Q x) ≤ ENNReal.ofReal (b_star * V x) := by
  obtain ⟨_, _, _, hlam1, _, hV1, hout, _, _, b_inf, hin⟩ := hdrift
  refine ⟨max 1 b_inf, le_max_left 1 b_inf, fun x ↦ ?_⟩
  have hVx : 0 ≤ V x := zero_le_one.trans (hV1 x)
  by_cases hx : x ∈ imcAcceptSet R₀ η₀
  · exact (hin x hx).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right 1 b_inf) hVx))
  · exact (hout x hx).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hlam1.le.trans (le_max_left 1 b_inf)) hVx))

private noncomputable def iterSqrt (b : ℝ) : ℕ → ℝ
  | 0 => b
  | j + 1 => Real.sqrt (iterSqrt b j)

private lemma iterSqrt_nonneg {b : ℝ} (hb : 0 ≤ b) : ∀ j : ℕ, 0 ≤ iterSqrt b j
  | 0 => hb
  | j + 1 => Real.sqrt_nonneg (iterSqrt b j)

private lemma iterSqrt_pos {b : ℝ} (hb : 0 < b) : ∀ j : ℕ, 0 < iterSqrt b j
  | 0 => hb
  | j + 1 => Real.sqrt_pos.mpr (iterSqrt_pos hb j)

private lemma one_le_iterSqrt {b : ℝ} (hb : 1 ≤ b) : ∀ j : ℕ, 1 ≤ iterSqrt b j
  | 0 => hb
  | j + 1 => by rw [iterSqrt, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_iterSqrt hb j)

private lemma one_lt_iterSqrt {b : ℝ} (hb : 1 < b) : ∀ j : ℕ, 1 < iterSqrt b j
  | 0 => hb
  | j + 1 => by
    rw [iterSqrt, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (one_lt_iterSqrt hb j)

private lemma iterSqrt_lt_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) : ∀ j : ℕ, iterSqrt b j < 1
  | 0 => hb1
  | j + 1 => by
    rw [iterSqrt, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (iterSqrt_nonneg hb0 j) (iterSqrt_lt_one hb0 hb1 j)

private lemma iterSqrt_le_self {b : ℝ} (hb : 1 ≤ b) : ∀ j : ℕ, iterSqrt b j ≤ b
  | 0 => le_rfl
  | j + 1 => by
    have hu := one_le_iterSqrt hb j
    exact (by nlinarith [Real.mul_self_sqrt (zero_le_one.trans hu),
      Real.sqrt_nonneg (iterSqrt b j)] : Real.sqrt (iterSqrt b j) ≤ iterSqrt b j).trans
      (iterSqrt_le_self hb j)

private lemma iterSqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ j : ℕ, iterSqrt (a * b) j = iterSqrt a j * iterSqrt b j
  | 0 => rfl
  | j + 1 => by
    rw [iterSqrt, iterSqrt, iterSqrt, iterSqrt_mul ha hb j,
      Real.sqrt_mul (iterSqrt_nonneg ha j) (iterSqrt b j)]

private lemma iterSqrt_pow {b : ℝ} (hb : 0 ≤ b) (n j : ℕ) :
    iterSqrt (b ^ n) j = (iterSqrt b j) ^ n := by
  induction n with
  | zero =>
    simp [show ∀ m, iterSqrt 1 m = 1 from fun m ↦ by
      induction m with | zero => rfl | succ m ihm => simp [iterSqrt, ihm]]
  | succ n ihn => rw [pow_succ, iterSqrt_mul (pow_nonneg hb n) hb j, ihn, pow_succ]

private lemma measurable_iterSqrt {Y : Type*} [MeasurableSpace Y] {f : Y → ℝ}
    (hf : Measurable f) : ∀ j : ℕ, Measurable fun y ↦ iterSqrt (f y) j
  | 0 => hf
  | j + 1 => Real.continuous_sqrt.measurable.comp (measurable_iterSqrt hf j)

private lemma iterSqrt_sub_one_le {b : ℝ} (hb : 1 ≤ b) :
    ∀ j : ℕ, iterSqrt b j - 1 ≤ (b - 1) / (2 : ℝ) ^ j
  | 0 => by simp [iterSqrt]
  | j + 1 => by
    have hu := one_le_iterSqrt hb j
    have hs1 : 1 ≤ Real.sqrt (iterSqrt b j) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu
    have hprod : (Real.sqrt (iterSqrt b j) - 1) * (Real.sqrt (iterSqrt b j) + 1) =
        iterSqrt b j - 1 := by nlinarith [Real.mul_self_sqrt (zero_le_one.trans hu)]
    have hstep : Real.sqrt (iterSqrt b j) - 1 ≤ (iterSqrt b j - 1) / 2 := by nlinarith
    rw [iterSqrt, pow_succ, ← div_div]
    linarith [div_le_div_of_nonneg_right (iterSqrt_sub_one_le hb j) (zero_le_two : (0 : ℝ) ≤ 2)]

private lemma exists_mul_iterSqrt_lt_one {c b : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hb : 1 ≤ b) :
    ∃ j : ℕ, c * iterSqrt b j < 1 := by
  have htend : Tendsto (fun j : ℕ ↦ (b - 1) * ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (b - 1)
  obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr hc1))).exists
  have hdiv : (b - 1) / (2 : ℝ) ^ j = (b - 1) * ((1 / 2 : ℝ) ^ j) := by
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hsub := (iterSqrt_sub_one_le hb j).trans_lt (hdiv ▸ hj)
  have hge1 := one_le_iterSqrt hb j
  exact ⟨j, by nlinarith⟩

private lemma lintegral_ofReal_iterSqrt_le {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] {g : Y → ℝ} (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    {B : ℝ} (hB : 0 < B) (hint : ∫⁻ y, ENNReal.ofReal (g y) ∂μ ≤ ENNReal.ofReal B) :
    ∀ j : ℕ, ∫⁻ y, ENNReal.ofReal (iterSqrt (g y) j) ∂μ ≤ ENNReal.ofReal (iterSqrt B j)
  | 0 => hint
  | j + 1 => by
    have ih := lintegral_ofReal_iterSqrt_le μ hg hg0 hB hint j
    set u : ℝ := iterSqrt B j
    have hu : 0 < u := iterSqrt_pos hB j
    set s : ℝ := Real.sqrt u
    have hs : 0 < s := Real.sqrt_pos.mpr hu
    have hs2 : s * s = u := Real.mul_self_sqrt hu.le
    have hpt : ∀ y : Y, ENNReal.ofReal (iterSqrt (g y) (j + 1)) ≤
        ENNReal.ofReal (1 / (2 * s)) * ENNReal.ofReal (iterSqrt (g y) j) +
          ENNReal.ofReal (s / 2) := fun y ↦ by
      have hy0 := iterSqrt_nonneg (hg0 y) j
      have hsq : Real.sqrt (iterSqrt (g y) j) * (2 * s) ≤ iterSqrt (g y) j + s * s := by
        nlinarith [sq_nonneg (Real.sqrt (iterSqrt (g y) j) - s), Real.mul_self_sqrt hy0]
      have hlin : Real.sqrt (iterSqrt (g y) j) ≤ 1 / (2 * s) * iterSqrt (g y) j + s / 2 := by
        have h1 : (iterSqrt (g y) j + s * s) / (2 * s) =
            1 / (2 * s) * iterSqrt (g y) j + s / 2 := by field_simp [hs.ne']
        exact h1 ▸ (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * s)).mpr hsq
      rw [iterSqrt, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hlin
    have hm_j : Measurable fun y ↦ ENNReal.ofReal (iterSqrt (g y) j) :=
      ENNReal.measurable_ofReal.comp (measurable_iterSqrt hg j)
    calc ∫⁻ y, ENNReal.ofReal (iterSqrt (g y) (j + 1)) ∂μ
      _ ≤ ∫⁻ y, (ENNReal.ofReal (1 / (2 * s)) * ENNReal.ofReal (iterSqrt (g y) j) +
            ENNReal.ofReal (s / 2)) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (1 / (2 * s)) * (∫⁻ y, ENNReal.ofReal (iterSqrt (g y) j) ∂μ) +
            ENNReal.ofReal (s / 2) := by
          rw [lintegral_add_left (hm_j.const_mul _), lintegral_const_mul _ hm_j,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (1 / (2 * s)) * ENNReal.ofReal u + ENNReal.ofReal (s / 2) := by gcongr
      _ = ENNReal.ofReal (iterSqrt B (j + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), iterSqrt]
          congr 1; field_simp [hs.ne']; nlinarith

private noncomputable def driftStepProb (R₀ : Kernel X ℕ) (η₀ : ℝ) : X → ℝ :=
  (imcAcceptSet R₀ η₀).indicator fun _ ↦ η₀

private lemma measurable_driftStepProb (R₀ : Kernel X ℕ) (η₀ : ℝ) :
    Measurable (driftStepProb R₀ η₀) :=
  measurable_const.indicator (measurableSet_imcAcceptSet R₀ η₀)

private lemma driftStepProb_mem_Icc (R₀ : Kernel X ℕ) {η₀ : ℝ} (h0 : 0 < η₀) (h1 : η₀ < 1)
    (y : X) : driftStepProb R₀ η₀ y ∈ Icc 0 1 := by
  by_cases hy : y ∈ imcAcceptSet R₀ η₀ <;> simp [driftStepProb, hy, h0.le, h1.le]

private lemma driftStepProb_le_repAcceptProb (R₀ : Kernel X ℕ) {η₀ : ℝ}
    (y : X) : driftStepProb R₀ η₀ y ≤ repAcceptProb R₀ y := by
  by_cases hy : y ∈ imcAcceptSet R₀ η₀
  · simp only [driftStepProb, indicator_of_mem hy]; exact mem_imcAcceptSet_iff.mp hy
  · simp only [driftStepProb, indicator_of_notMem hy]; exact repAcceptProb_nonneg R₀ y

private lemma exists_reject_threshold_decay {Q : Kernel X X} [IsMarkovKernel Q]
    {R₀ : Kernel X ℕ} {η₀ lam : ℝ} {V : X → ℝ} (hdrift : HasImcDrift Q R₀ η₀ lam V) :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∃ C₀ > (0 : ℝ), ∀ (m : ℕ) (x : X),
      (rejectionRejectKernel Q (driftStepProb R₀ η₀) ^ (m + 1)) x Set.univ ≤
        ENNReal.ofReal (C₀ * r₀ ^ m * V x) := by
  obtain ⟨b_star, hb1, hb_all⟩ := lintegral_le_b_inf_of_hasImcDrift hdrift
  obtain ⟨hη0, hη1, hlam0, hlam1, hV, hV1, hout, -⟩ := hdrift
  obtain ⟨j, hj⟩ := exists_mul_iterSqrt_lt_one (sub_nonneg.mpr hη1.le) (sub_lt_self 1 hη0) hb1
  set r₀ : ℝ := max (iterSqrt lam j) ((1 - η₀) * iterSqrt b_star j)
  have hr₀_pos : 0 < r₀ := (iterSqrt_pos hlam0 j).trans_le (le_max_left _ _)
  have hr₀_lt1 : r₀ < 1 := max_lt (iterSqrt_lt_one hlam0.le hlam1 j) hj
  set Vj : X → ℝ := fun x ↦ iterSqrt (V x) j
  have hVj_pos : ∀ x, 0 ≤ V x := fun x ↦ zero_le_one.trans (hV1 x)
  have hVj_ge1 : ∀ x, 1 ≤ Vj x := fun x ↦ one_le_iterSqrt (hV1 x) j
  have hVj_le : ∀ x, Vj x ≤ V x := fun x ↦ iterSqrt_le_self (hV1 x) j
  have hm_Vj : Measurable fun x ↦ ENNReal.ofReal (Vj x) :=
    ENNReal.measurable_ofReal.comp (measurable_iterSqrt hV j)
  let ρ₀ := driftStepProb R₀ η₀
  have hm_ρ₀ := measurable_driftStepProb R₀ η₀
  have hIcc_ρ₀ := driftStepProb_mem_Icc R₀ hη0 hη1
  let Q₀ := rejectionRejectKernel Q ρ₀
  set C₀ : ℝ := iterSqrt b_star j
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le (one_le_iterSqrt hb1 j)
  have hQ_all : ∀ x : X, ∫⁻ z, ENNReal.ofReal (Vj z) ∂(Q x) ≤ ENNReal.ofReal (C₀ * Vj x) :=
    fun x ↦ by
      have h1 := lintegral_ofReal_iterSqrt_le (Q x) hV hVj_pos
        (mul_pos (zero_lt_one.trans_le hb1) (zero_lt_one.trans_le (hV1 x))) (hb_all x) j
      rwa [iterSqrt_mul (zero_le_one.trans hb1) (hVj_pos x) j] at h1
  have hQ_src : ∀ x : X, ENNReal.ofReal (1 - ρ₀ x) * ∫⁻ z, ENNReal.ofReal (Vj z) ∂(Q x) ≤
      ENNReal.ofReal (r₀ * Vj x) := fun x ↦ by
    by_cases hx : x ∈ imcAcceptSet R₀ η₀
    · rw [show 1 - ρ₀ x = 1 - η₀ by simp [ρ₀, driftStepProb, hx]]
      refine (mul_le_mul_of_nonneg_left (hQ_all x) bot_le).trans ?_
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hη1.le), ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (hVj_ge1 x)))
    · rw [show 1 - ρ₀ x = 1 by simp [ρ₀, driftStepProb, hx], ENNReal.ofReal_one, one_mul]
      have h1 := lintegral_ofReal_iterSqrt_le (Q x) hV hVj_pos
        (mul_pos hlam0 (zero_lt_one.trans_le (hV1 x))) (hout x hx) j
      rw [iterSqrt_mul hlam0.le (hVj_pos x) j] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (hVj_ge1 x))))
  let Im : ℕ → X → ℝ≥0∞ := fun m x ↦ ∫⁻ z, ENNReal.ofReal (Vj z) ∂((Q₀ ^ m) x)
  have hm_Im : ∀ m, Measurable (Im m) := fun m ↦
    (Measure.measurable_lintegral hm_Vj).comp (Q₀ ^ m).measurable
  have hm_1ρ₀ : Measurable fun y ↦ ENNReal.ofReal (1 - ρ₀ y) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hm_ρ₀)
  have hIm_zero : ∀ y : X, Im 0 y = ENNReal.ofReal (Vj y) := fun y ↦ by
    dsimp only [Im]; rw [pow_zero, Kernel.one_def, Kernel.id_apply, lintegral_dirac' y hm_Vj]
  have hIm_step : ∀ (m : ℕ) (x : X),
      Im (m + 1) x = ∫⁻ y, ENNReal.ofReal (1 - ρ₀ y) * Im m y ∂(Q x) := fun m x ↦ by
    dsimp only [Im]
    rw [Kernel.pow_add Q₀ m 1, pow_one, Kernel.lintegral_comp _ _ x hm_Vj,
      rejectionRejectKernel_apply_of_mem_Icc Q hm_ρ₀ hIcc_ρ₀ x]
    exact lintegral_withDensity_eq_lintegral_mul (Q x) hm_1ρ₀ (hm_Im m)
  have hIm1_le : ∀ x : X, Im 1 x ≤ ∫⁻ y, ENNReal.ofReal (Vj y) ∂(Q x) := fun x ↦ by
    rw [hIm_step 0 x]
    refine lintegral_mono fun y ↦ ?_
    rw [hIm_zero y]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (by linarith [(hIcc_ρ₀ y).1]))
  have hsrc_ind : ∀ (m : ℕ) (x : X),
      ENNReal.ofReal (1 - ρ₀ x) * Im (m + 1) x ≤ ENNReal.ofReal (r₀ ^ (m + 1) * Vj x) := by
    intro m; induction m with
    | zero =>
      intro x; rw [pow_one]
      exact (by gcongr; exact hIm1_le x :
        ENNReal.ofReal (1 - ρ₀ x) * Im 1 x ≤ _).trans (hQ_src x)
    | succ m ihm =>
      intro x
      have hle : Im (m + 2) x ≤ ENNReal.ofReal (r₀ ^ (m + 1)) *
          ∫⁻ y, ENNReal.ofReal (Vj y) ∂(Q x) := by
        rw [hIm_step (m + 1) x, ← lintegral_const_mul _ hm_Vj]
        exact lintegral_mono fun y ↦
          (ihm y).trans_eq (ENNReal.ofReal_mul (pow_nonneg hr₀_pos.le (m + 1)))
      calc ENNReal.ofReal (1 - ρ₀ x) * Im (m + 2) x
        _ ≤ ENNReal.ofReal (1 - ρ₀ x) *
              (ENNReal.ofReal (r₀ ^ (m + 1)) * ∫⁻ y, ENNReal.ofReal (Vj y) ∂(Q x)) := by gcongr
        _ = ENNReal.ofReal (r₀ ^ (m + 1)) *
              (ENNReal.ofReal (1 - ρ₀ x) * ∫⁻ y, ENNReal.ofReal (Vj y) ∂(Q x)) := by ring
        _ ≤ ENNReal.ofReal (r₀ ^ (m + 1)) * ENNReal.ofReal (r₀ * Vj x) := by
            gcongr; exact hQ_src x
        _ = ENNReal.ofReal (r₀ ^ (m + 2) * Vj x) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hr₀_pos.le (m + 1)), pow_succ]; ring_nf
  refine ⟨r₀, ⟨hr₀_pos, hr₀_lt1⟩, C₀, hC₀_pos, fun m x ↦ ?_⟩
  have hIm_bound : Im (m + 1) x ≤ ENNReal.ofReal (C₀ * r₀ ^ m * Vj x) := by
    rcases m with _ | m
    · rw [pow_zero, mul_one]; exact (hIm1_le x).trans (hQ_all x)
    · calc Im (m + 2) x
        _ ≤ ∫⁻ y, ENNReal.ofReal (r₀ ^ (m + 1) * Vj y) ∂(Q x) := by
            rw [hIm_step (m + 1) x]; exact lintegral_mono fun y ↦ hsrc_ind m y
        _ = ENNReal.ofReal (r₀ ^ (m + 1)) * ∫⁻ y, ENNReal.ofReal (Vj y) ∂(Q x) := by
            simp_rw [ENNReal.ofReal_mul (pow_nonneg hr₀_pos.le (m + 1))]
            exact lintegral_const_mul _ hm_Vj
        _ ≤ ENNReal.ofReal (r₀ ^ (m + 1)) * ENNReal.ofReal (C₀ * Vj x) := by
            gcongr; exact hQ_all x
        _ = ENNReal.ofReal (C₀ * r₀ ^ (m + 1) * Vj x) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hr₀_pos.le (m + 1))]; ring_nf
  have huniv_le : (Q₀ ^ (m + 1)) x Set.univ ≤ Im (m + 1) x := by
    rw [show (Q₀ ^ (m + 1)) x Set.univ = ∫⁻ _, (1 : ℝ≥0∞) ∂((Q₀ ^ (m + 1)) x) by simp]
    exact lintegral_mono fun z ↦ ENNReal.one_le_ofReal.mpr (hVj_ge1 z)
  exact huniv_le.trans (hIm_bound.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hVj_le x) (mul_nonneg hC₀_pos.le (pow_nonneg hr₀_pos.le m)))))

/-- Under `HasImcDrift`, the accepted transition sub-kernel `imcAcceptKernel Q R₀` is automatically
a Markov kernel (`∀ x, imcAcceptKernel Q R₀ x Set.univ = 1`). -/
theorem isMarkovKernel_imcAcceptKernel_of_hasImcDrift {Q : Kernel X X} [IsMarkovKernel Q]
    {R₀ : Kernel X ℕ} [IsSubMarkovKernel R₀] {η₀ lam : ℝ} {V : X → ℝ}
    (hdrift : HasImcDrift Q R₀ η₀ lam V) :
    IsMarkovKernel (imcAcceptKernel Q R₀) := by
  obtain ⟨r₀, ⟨hr0, hr1⟩, C₀, _, hdecay⟩ := exists_reject_threshold_decay hdrift
  obtain ⟨hη0, hη1, -⟩ := hdrift
  rw [imcAcceptKernel_def]
  refine isMarkovKernel_rejectionSubKernel Q (measurable_repAcceptProb R₀)
    (repAcceptProb_mem_Icc R₀) fun x ↦ ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  have hle : ∀ m : ℕ, (∫⁻ ω, ∏ i ∈ Finset.Icc 1 (m + 1),
        ENNReal.ofReal (1 - repAcceptProb R₀ (ω i)) ∂markovChainLaw (Measure.dirac x) Q) ≤
      ENNReal.ofReal (C₀ * r₀ ^ m * V x) := fun m ↦ by
    have hpow := lintegral_rejectionRejectKernel_pow Q (measurable_driftStepProb R₀ η₀)
      (driftStepProb_mem_Icc R₀ hη0 hη1) (m + 1) measurable_one x
    simp only [Pi.one_apply, one_mul, lintegral_one] at hpow
    refine (lintegral_mono fun ω ↦ Finset.prod_le_prod fun i _ ↦
      ENNReal.ofReal_le_ofReal (sub_le_sub_left (driftStepProb_le_repAcceptProb R₀ (ω i)) 1)
      ).trans (hpow.symm.le.trans (hdecay m x))
  have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (C₀ * r₀ ^ m * V x)) atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦ ENNReal.ofReal (C₀ * r₀ ^ m * V x)) =
        fun m : ℕ ↦ ENNReal.ofReal (C₀ * V x * r₀ ^ m) := funext fun m ↦ by ring_nf
    rw [heq, ← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal <| by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (C₀ * V x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun _ ↦ bot_le) hle

/-- Under `HasImcDrift`, the extended kernel `imcKernel Q R₀` is automatically a Markov kernel. -/
theorem isMarkovKernel_imcKernel_of_hasImcDrift {Q : Kernel X X} [IsMarkovKernel Q]
    {R₀ : Kernel X ℕ} [IsSubMarkovKernel R₀] {η₀ lam : ℝ} {V : X → ℝ}
    (hdrift : HasImcDrift Q R₀ η₀ lam V) :
    IsMarkovKernel (imcKernel Q R₀) :=
  (isMarkovKernel_imcKernel_iff Q R₀).mpr (isMarkovKernel_imcAcceptKernel_of_hasImcDrift hdrift)

private noncomputable def truncExpWeight (b : ℝ≥0∞) (N : ℕ) (t : WithTop ℕ) : ℝ≥0∞ :=
  t.recTopCoe (b ^ N) fun k ↦ b ^ min k N

private lemma returnExpMoment_le_of_bellman {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    [IsMarkovKernel κ] {B : Set S} (hB : MeasurableSet B) {β : ℝ} (hβ : 1 < β)
    {U : S → ℝ≥0∞} (hU1 : ∀ p, 1 ≤ U p)
    (hbell : ∀ p, ENNReal.ofReal β *
      ∫⁻ q, (Bᶜ.indicator U q + B.indicator 1 q) ∂(κ p) ≤ U p) (p₀ : S) :
    returnExpMoment κ B β p₀ ≤ U p₀ := by
  set b : ℝ≥0∞ := ENNReal.ofReal β
  have hb1 : 1 ≤ b := ENNReal.one_le_ofReal.mpr hβ.le
  let Rt : ℕ → S → ℝ≥0∞ := fun N p ↦
    ∫⁻ ω, truncExpWeight b N (firstReturnTime B ω) ∂markovChainLaw (Measure.dirac p) κ
  have hm_tr : ∀ N, Measurable (truncExpWeight b N) := fun _ ↦ measurable_of_countable _
  have hRt_le : ∀ (N : ℕ) (p : S), Rt N p ≤ U p := by
    intro N; induction N with
    | zero =>
      intro p
      have h0 : ∀ t, truncExpWeight b 0 t = 1 := fun t ↦ by
        cases t using WithTop.recTopCoe with
        | top => simp [truncExpWeight]
        | coe k => change b ^ min k 0 = 1; simp
      dsimp only [Rt]; simp_rw [h0]; simp [hU1 p]
    | succ N ih =>
      intro p
      have hpt : ∀ ω : ℕ → S, truncExpWeight b (N + 1) (firstReturnTime B ω) =
          b * truncExpWeight b N (firstEntryTime B (shift S ω)) := fun ω ↦ by
        rw [firstReturnTime_eq_one_add_firstEntryTime_shift]
        cases firstEntryTime B (shift S ω) using WithTop.recTopCoe with
        | top => exact pow_succ' b N
        | coe m =>
          change truncExpWeight b (N + 1) (WithTop.some (1 + m)) =
            b * truncExpWeight b N (WithTop.some m)
          dsimp only [truncExpWeight, WithTop.recTopCoe_coe]
          rw [show min (1 + m) (N + 1) = 1 + min m N by omega, pow_add, pow_one]
      have hm_ent : Measurable fun w : ℕ → S ↦ truncExpWeight b N (firstEntryTime B w) :=
        (hm_tr N).comp (measurable_firstEntryTime hB)
      have hstep : Rt (N + 1) p = b * ∫⁻ q,
          (∫⁻ w, truncExpWeight b N (firstEntryTime B w) ∂markovChainLaw (Measure.dirac q) κ)
            ∂(κ p) := by
        dsimp only [Rt]; simp_rw [hpt]
        rw [lintegral_const_mul b
          (f := fun ω : ℕ → S ↦ truncExpWeight b N (firstEntryTime B (shift S ω)))
          (hm_ent.comp measurable_shift)]
        congr 1
        have hmap := Measure.markovChainLaw_map_shift_iterate (Measure.dirac p) κ 1
        rw [Function.iterate_one, pow_one, Measure.dirac_bind κ.measurable] at hmap
        rw [← MeasureTheory.lintegral_map hm_ent measurable_shift, hmap,
          Measure.markovChainLaw_eq_comp,
          Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable hm_ent.aemeasurable]
        exact lintegral_congr fun q ↦ by rw [Kernel.markovChainKernel_apply]
      rw [hstep]
      have hae0 : ∀ {q : S} {A : Set S}, MeasurableSet A → q ∈ A →
          ∀ᵐ w ∂markovChainLaw (Measure.dirac q) κ, w 0 ∈ A := fun {q A} hA hq ↦
        ae_iff.mpr <| by
          change (markovChainLaw (Measure.dirac q) κ) ((fun w : ℕ → S ↦ w 0) ⁻¹' Aᶜ) = 0
          rw [← Measure.map_apply (measurable_pi_apply 0) hA.compl,
            markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hA.compl]
          simp [hq]
      have hq_le : ∀ q : S,
          (∫⁻ w, truncExpWeight b N (firstEntryTime B w) ∂markovChainLaw (Measure.dirac q) κ) ≤
            Bᶜ.indicator U q + B.indicator 1 q := fun q ↦ by
        by_cases hq : q ∈ B
        · have hae : ∀ᵐ w ∂markovChainLaw (Measure.dirac q) κ,
              truncExpWeight b N (firstEntryTime B w) = 1 := by
            filter_upwards [hae0 hB hq] with w hw
            rw [firstEntryTime_eq_zero_of_mem hw]
            change b ^ min 0 N = 1; simp
          rw [lintegral_congr_ae hae]; simp [hq]
        · have hae : ∀ᵐ w ∂markovChainLaw (Measure.dirac q) κ,
              truncExpWeight b N (firstEntryTime B w) =
                truncExpWeight b N (firstReturnTime B w) := by
            filter_upwards [hae0 hB.compl hq] with w hw
            rw [firstEntryTime_eq_firstReturnTime_of_notMem hw]
          rw [lintegral_congr_ae hae, indicator_of_mem (mem_compl hq), indicator_of_notMem hq,
            add_zero]
          exact ih q
      exact (mul_le_mul_of_nonneg_left (lintegral_mono hq_le) bot_le).trans (hbell p)
  have hiSup_pt : ∀ t : WithTop ℕ,
      (⨆ N : ℕ, truncExpWeight b N t) = t.recTopCoe ⊤ (fun k ↦ b ^ k) := fun t ↦ by
    cases t using WithTop.recTopCoe with
    | top =>
      refine iSup_eq_top.mpr fun y hy ↦ ?_
      set N : ℕ := ⌊max 0 y.toReal / (β - 1)⌋₊ + 1
      have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
      have hlt1 : max 0 y.toReal < (N : ℝ) * (β - 1) := by
        have := (div_lt_iff₀ hβ1).mp (Nat.lt_floor_add_one (max 0 y.toReal / (β - 1)))
        simpa [N] using this
      have hlt2 : y.toReal < β ^ N := by
        linarith [le_max_right 0 y.toReal,
          one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ β) N]
      refine ⟨N, ?_⟩
      dsimp only [truncExpWeight, WithTop.recTopCoe_top]
      rw [← ENNReal.ofReal_toReal hy.ne, ← ENNReal.ofReal_pow (zero_le_one.trans hβ.le) N]
      exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos (zero_lt_one.trans hβ) N)).mpr hlt2
    | coe k =>
      dsimp only [truncExpWeight, WithTop.recTopCoe_coe]
      exact le_antisymm (iSup_le fun N ↦ pow_le_pow_right' hb1 (min_le_left k N))
        (le_iSup_of_le k (by simp))
  have hmono : Monotone fun N ω ↦ truncExpWeight b N (firstReturnTime B ω) := fun N₁ N₂ hle ω ↦ by
    change truncExpWeight b N₁ (firstReturnTime B ω) ≤ truncExpWeight b N₂ (firstReturnTime B ω)
    cases firstReturnTime B ω using WithTop.recTopCoe with
    | top => exact pow_le_pow_right' hb1 hle
    | coe k => exact pow_le_pow_right' hb1 (min_le_min_left k hle)
  have hret := lintegral_returnExpMoment_eq κ (Measure.dirac p₀) hB β
  rw [lintegral_dirac' p₀ (measurable_returnExpMoment κ hB β)] at hret
  rw [← hret, lintegral_congr fun ω ↦ (hiSup_pt (firstReturnTime B ω)).symm,
    lintegral_iSup (f := fun N ω ↦ truncExpWeight b N (firstReturnTime B ω))
      (fun N ↦ (hm_tr N).comp (measurable_firstReturnTime hB)) hmono]
  exact iSup_le fun N ↦ hRt_le N p₀

/-- Exponential return-moment bound for `imcKernel Q R₀` to `imcAcceptSet R₀ η ×ˢ {0}` for every
threshold `η ∈ (0, η₀]` under `IsMarkovKernel R₀`, `HasUniformExpRepMoment R₀`, and
`HasImcDrift Q R₀ η₀ lam V`. -/
theorem exists_returnExpMoment_imcKernel_le_of_le {Q : Kernel X X} [IsMarkovKernel Q]
    {R₀ : Kernel X ℕ} [IsMarkovKernel R₀] (hmom : HasUniformExpRepMoment R₀)
    {η₀ lam : ℝ} {V : X → ℝ} (hdrift : HasImcDrift Q R₀ η₀ lam V) {η : ℝ}
    (hη0 : 0 < η) (hη_le : η ≤ η₀) :
    ∃ (_ : IsMarkovKernel (imcKernel Q R₀)), ∃ β_r > (1 : ℝ), ∃ β_star > (0 : ℝ),
      ∀ (x : X) (n : ℕ),
        returnExpMoment (imcKernel Q R₀) (imcAcceptSet R₀ η ×ˢ {0}) β_r (x, n) ≤
          ENNReal.ofReal (β_star * β_r ^ n * V x) := by
  have : IsMarkovKernel (imcAcceptKernel Q R₀) :=
    isMarkovKernel_imcAcceptKernel_of_hasImcDrift hdrift
  have : IsMarkovKernel (imcKernel Q R₀) := isMarkovKernel_imcKernel_of_hasImcDrift hdrift
  obtain ⟨r₀, ⟨hr0, hr1⟩, C₀, hC0, hdecay⟩ := exists_reject_threshold_decay hdrift
  obtain ⟨hη₀_pos, hη₀_lt1, _, _, hV, hV1, -⟩ := hdrift
  obtain ⟨β₀, hβ₀, M, hM_lt, hM_all⟩ := hasUniformExpRepMoment_iff.mp hmom
  set M₀ : ℝ := max M.toReal 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right _ _
  obtain ⟨k, hk⟩ := exists_mul_iterSqrt_lt_one hr0.le hr1 hM₀_ge1
  set β_r : ℝ := iterSqrt β₀ k
  set M_r : ℝ := iterSqrt M₀ k
  have hβ_r_gt1 : 1 < β_r := one_lt_iterSqrt hβ₀ k
  have hβ_r_pos : 0 < β_r := zero_lt_one.trans hβ_r_gt1
  have hM_r_ge1 : 1 ≤ M_r := one_le_iterSqrt hM₀_ge1 k
  have hMr_lt1 : M_r * r₀ < 1 := by linarith
  have hR₀_mom : ∀ y : X, ∫⁻ m : ℕ, ENNReal.ofReal (β_r ^ m) ∂(R₀ y) ≤ ENNReal.ofReal M_r :=
    fun y ↦ by
      have hle_M₀ : ∫⁻ m : ℕ, ENNReal.ofReal (β₀ ^ m) ∂(R₀ y) ≤ ENNReal.ofReal M₀ :=
        (hM_all y).trans ((ENNReal.le_ofReal_iff_toReal_le hM_lt.ne
          (zero_le_one.trans hM₀_ge1)).mpr (le_max_left _ _))
      have h1 := lintegral_ofReal_iterSqrt_le (R₀ y) (measurable_of_countable _)
        (fun m ↦ pow_nonneg (zero_lt_one.trans hβ₀).le m) (zero_lt_one.trans_le hM₀_ge1) hle_M₀ k
      simpa only [iterSqrt_pow (zero_lt_one.trans hβ₀).le _ k] using h1
  let C := imcAcceptSet R₀ η
  have hC : MeasurableSet C := measurableSet_imcAcceptSet R₀ η
  let B : Set (X × ℕ) := C ×ˢ {0}
  have hB : MeasurableSet B := hC.prod (measurableSet_singleton 0)
  let R := remRepKernel R₀
  let ρ := repAcceptProb R₀
  let Qa := rejectionAcceptKernel Q ρ
  let Qr := rejectionRejectKernel Q ρ
  let S := imcAcceptKernel Q R₀
  let P := imcKernel Q R₀
  let ψ : X → ℝ≥0∞ := fun y ↦ ∑' n' : ℕ, ENNReal.ofReal (β_r ^ (n' + 1)) * R y {n'}
  have hm_ψ : Measurable ψ := Measurable.tsum fun n' ↦
    (R.measurable_coe (measurableSet_singleton n')).const_mul _
  have hψ_id : ∀ y : X, ENNReal.ofReal (ρ y) * ψ y + ENNReal.ofReal (1 - ρ y) ≤
      ENNReal.ofReal M_r := fun y ↦ by
    have heq : ENNReal.ofReal (ρ y) * ψ y + ENNReal.ofReal (1 - ρ y) =
        ∫⁻ m : ℕ, ENNReal.ofReal (β_r ^ m) ∂(R₀ y) := by
      rw [lintegral_countable' (fun m : ℕ ↦ ENNReal.ofReal (β_r ^ m)),
        tsum_eq_zero_add' CompleteLattice.summable, pow_zero, ENNReal.ofReal_one, one_mul,
        ← ofReal_one_sub_repAcceptProb R₀ y, add_comm, ← ENNReal.tsum_mul_left]
      congr 1; refine tsum_congr fun n' ↦ ?_
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (ρ y)), mul_assoc,
        ofReal_repAcceptProb_mul_remRepKernel_singleton]
    exact heq.trans_le (hR₀_mom y)
  set c_a : ℝ := max 1 (η⁻¹ * M_r)
  have hc_a_ge1 : 1 ≤ c_a := le_max_left _ _
  have hψ_C : ∀ y ∈ C, ψ y ≤ ENNReal.ofReal c_a := fun y hy ↦ by
    have h1 : ENNReal.ofReal η * ψ y ≤ ENNReal.ofReal M_r :=
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mem_imcAcceptSet_iff.mp hy))
        bot_le).trans (le_self_add.trans (hψ_id y))
    have h2 : ψ y ≤ ENNReal.ofReal (η⁻¹ * M_r) := by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hη0.le), ENNReal.ofReal_inv_of_pos hη0]
      calc ψ y = (ENNReal.ofReal η)⁻¹ * (ENNReal.ofReal η * ψ y) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hη0).ne'
              ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal η)⁻¹ * ENNReal.ofReal M_r := by gcongr
    exact h2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  let dL : X → ℝ≥0∞ := fun y ↦
    Cᶜ.indicator (fun z ↦ ENNReal.ofReal (ρ z) * ψ z) y + ENNReal.ofReal (1 - ρ y)
  have hm_ρ : Measurable ρ := measurable_repAcceptProb R₀
  have hIcc_ρ := repAcceptProb_mem_Icc R₀
  have hm_dL : Measurable dL :=
    (((ENNReal.measurable_ofReal.comp hm_ρ).mul hm_ψ).indicator hC.compl).add
      (ENNReal.measurable_ofReal.comp (measurable_const.sub hm_ρ))
  have hdL_le : ∀ y : X,
      dL y ≤ ENNReal.ofReal M_r * ENNReal.ofReal (1 - driftStepProb R₀ η₀ y) := fun y ↦ by
    by_cases hy : y ∈ C
    · have hnotC : y ∉ Cᶜ := fun hc ↦ hc hy
      dsimp only [dL]
      rw [indicator_of_notMem hnotC, zero_add]
      calc ENNReal.ofReal (1 - ρ y)
        _ ≤ 1 * ENNReal.ofReal (1 - driftStepProb R₀ η₀ y) := by
            rw [one_mul]
            exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (driftStepProb_le_repAcceptProb R₀ y) 1)
        _ ≤ ENNReal.ofReal M_r * ENNReal.ofReal (1 - driftStepProb R₀ η₀ y) := by
            gcongr; exact ENNReal.one_le_ofReal.mpr hM_r_ge1
    · have hy₀ : y ∉ imcAcceptSet R₀ η₀ := fun h0 ↦ hy (antitone_imcAcceptSet R₀ hη_le h0)
      simp only [dL, indicator_of_mem (mem_compl hy), driftStepProb, indicator_of_notMem hy₀,
        sub_zero, ENNReal.ofReal_one, mul_one]
      exact hψ_id y
  let w : ℕ → X → ℝ≥0∞ := Nat.rec (fun _ ↦ 1) fun _ ws x ↦ ∫⁻ y, dL y * ws y ∂(Q x)
  have hm_w : ∀ s, Measurable (w s) := fun s ↦ by
    induction s with
    | zero => exact measurable_const
    | succ s ih => exact (Measure.measurable_lintegral (hm_dL.mul ih)).comp Q.measurable
  let Q₀ := rejectionRejectKernel Q (driftStepProb R₀ η₀)
  have hw_le_Q₀ : ∀ (s : ℕ) (x : X),
      w s x ≤ (ENNReal.ofReal M_r) ^ s * (Q₀ ^ s) x Set.univ := by
    intro s; induction s with
    | zero => intro x; simp [w, Kernel.one_def]
    | succ s ih =>
      intro x
      have hQ₀_step : (Q₀ ^ (s + 1)) x Set.univ =
          ∫⁻ y, ENNReal.ofReal (1 - driftStepProb R₀ η₀ y) * (Q₀ ^ s) y Set.univ ∂(Q x) := by
        rw [Kernel.pow_add Q₀ s 1, pow_one, Kernel.comp_apply' _ _ x .univ,
          rejectionRejectKernel_apply_of_mem_Icc Q (measurable_driftStepProb R₀ η₀)
            (driftStepProb_mem_Icc R₀ hη₀_pos hη₀_lt1) x]
        exact lintegral_withDensity_eq_lintegral_mul (Q x)
          (ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_driftStepProb R₀ η₀)))
          ((Q₀ ^ s).measurable_coe .univ)
      dsimp only [w]
      calc ∫⁻ y, dL y * w s y ∂(Q x)
        _ ≤ ∫⁻ y, (ENNReal.ofReal M_r * ENNReal.ofReal (1 - driftStepProb R₀ η₀ y)) *
              ((ENNReal.ofReal M_r) ^ s * (Q₀ ^ s) y Set.univ) ∂(Q x) :=
            lintegral_mono fun y ↦ mul_le_mul (hdL_le y) (ih y) bot_le bot_le
        _ = (ENNReal.ofReal M_r) ^ (s + 1) *
              ∫⁻ y, ENNReal.ofReal (1 - driftStepProb R₀ η₀ y) * (Q₀ ^ s) y Set.univ ∂(Q x) := by
            rw [← lintegral_const_mul _ (f := fun y ↦
              ENNReal.ofReal (1 - driftStepProb R₀ η₀ y) * (Q₀ ^ s) y Set.univ)
              ((ENNReal.measurable_ofReal.comp
                (measurable_const.sub (measurable_driftStepProb R₀ η₀))).mul
                ((Q₀ ^ s).measurable_coe .univ))]
            exact lintegral_congr fun y ↦ by rw [pow_succ']; ring
        _ = (ENNReal.ofReal M_r) ^ (s + 1) * (Q₀ ^ (s + 1)) x Set.univ := by rw [hQ₀_step]
  let W : X → ℝ≥0∞ := fun x ↦ ∑' s : ℕ, w s x
  have hm_W : Measurable W := Measurable.tsum hm_w
  have h1_le_W : ∀ x, 1 ≤ W x := fun x ↦ le_tsum (fun s ↦ w s x) 0
  set c_W : ℝ := 1 + M_r * C₀ / (1 - M_r * r₀)
  have hc_W_pos : 0 < c_W := by
    have : 0 < 1 - M_r * r₀ := sub_pos.mpr hMr_lt1
    positivity
  have hW_bound : ∀ x : X, W x ≤ ENNReal.ofReal (c_W * V x) := fun x ↦ by
    have hVx : 0 ≤ V x := zero_le_one.trans (hV1 x)
    dsimp only [W]
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have htail : (∑' m : ℕ, w (m + 1) x) ≤
        ENNReal.ofReal (M_r * C₀ / (1 - M_r * r₀) * V x) := by
      have hterm : ∀ m : ℕ, w (m + 1) x ≤
          ENNReal.ofReal (M_r * C₀ * V x * (M_r * r₀) ^ m) := fun m ↦ by
        refine (hw_le_Q₀ (m + 1) x).trans
          ((mul_le_mul_of_nonneg_left (hdecay m x) bot_le).trans_eq ?_)
        rw [← ENNReal.ofReal_pow (zero_le_one.trans hM_r_ge1) (m + 1),
          ← ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hM_r_ge1) (m + 1))]
        congr 1; rw [pow_succ', mul_pow]; ring
      have hmr0 : 0 ≤ M_r * r₀ := mul_nonneg (zero_le_one.trans hM_r_ge1) hr0.le
      have hsumm : Summable fun m : ℕ ↦ M_r * C₀ * V x * (M_r * r₀) ^ m :=
        (summable_geometric_of_lt_one hmr0 hMr_lt1).mul_left _
      calc ∑' m : ℕ, w (m + 1) x
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (M_r * C₀ * V x * (M_r * r₀) ^ m) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' m : ℕ, M_r * C₀ * V x * (M_r * r₀) ^ m) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsumm).symm
        _ = ENNReal.ofReal (M_r * C₀ / (1 - M_r * r₀) * V x) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hmr0 hMr_lt1]
            congr 1; ring
    have h0_le : w 0 x ≤ ENNReal.ofReal (1 * V x) := by
      dsimp only [w]; rw [one_mul]; exact ENNReal.one_le_ofReal.mpr (hV1 x)
    calc w 0 x + ∑' m : ℕ, w (m + 1) x
      _ ≤ ENNReal.ofReal (1 * V x) + ENNReal.ofReal (M_r * C₀ / (1 - M_r * r₀) * V x) :=
          add_le_add h0_le htail
      _ = ENNReal.ofReal (c_W * V x) := by
          have : 0 < 1 - M_r * r₀ := sub_pos.mpr hMr_lt1
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [c_W]; ring
  have hm_fW : Measurable (Cᶜ.indicator (fun y ↦ ψ y * W y)) :=
    (hm_ψ.mul hm_W).indicator hC.compl
  have hW_eq : ∀ x : X,
      W x = 1 + ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂(Qa x) + ∫⁻ y, W y ∂(Qr x) := fun x ↦ by
    have hw0 : w 0 x = 1 := rfl
    have hw_succ : ∀ s : ℕ, w (s + 1) x = ∫⁻ y, dL y * w s y ∂(Q x) := fun _ ↦ rfl
    have h1 : W x = 1 + ∫⁻ y, dL y * W y ∂(Q x) := by
      dsimp only [W]
      conv_lhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
      rw [hw0]; simp_rw [hw_succ]
      congr 1
      rw [← lintegral_tsum (f := fun s y ↦ dL y * w s y)
        fun s ↦ (hm_dL.mul (hm_w s)).aemeasurable]
      exact lintegral_congr fun y ↦ ENNReal.tsum_mul_left
    have hQa_eq : ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂(Qa x) =
        ∫⁻ y, Cᶜ.indicator (fun z ↦ ENNReal.ofReal (ρ z) * ψ z) y * W y ∂(Q x) := by
      rw [rejectionAcceptKernel_apply_of_le_one Q hm_ρ (fun z ↦ (hIcc_ρ z).2) x,
        lintegral_withDensity_eq_lintegral_mul (Q x)
          (f := fun y ↦ ENNReal.ofReal (ρ y)) (ENNReal.measurable_ofReal.comp hm_ρ) hm_fW]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ C <;> simp [hy, mul_assoc]
    have hQr_eq : ∫⁻ y, W y ∂(Qr x) = ∫⁻ y, ENNReal.ofReal (1 - ρ y) * W y ∂(Q x) := by
      rw [rejectionRejectKernel_apply_of_mem_Icc Q hm_ρ hIcc_ρ x,
        lintegral_withDensity_eq_lintegral_mul (Q x)
          (f := fun y ↦ ENNReal.ofReal (1 - ρ y))
          (ENNReal.measurable_ofReal.comp (measurable_const.sub hm_ρ)) hm_W]
      rfl
    rw [h1, hQa_eq, hQr_eq, add_assoc, ← lintegral_add_left
      (f := fun y ↦ Cᶜ.indicator (fun z ↦ ENNReal.ofReal (ρ z) * ψ z) y * W y)
      ((((ENNReal.measurable_ofReal.comp hm_ρ).mul hm_ψ).indicator hC.compl).mul hm_W)]
    congr 1; exact lintegral_congr fun y ↦ add_mul _ _ _
  have hS_W_le : ∀ x : X, 1 + ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂(S x) ≤ W x := fun x ↦ by
    have hiter : ∀ (J : ℕ) (x : X),
        1 + ∑ ℓ ∈ Finset.range J,
          ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂((Qa ∘ₖ (Qr ^ ℓ)) x) ≤ W x := by
      intro J; induction J with
      | zero => intro x; simp [h1_le_W x]
      | succ J ih =>
        intro x
        have hQr_int : ∫⁻ z,
              (1 + ∑ ℓ ∈ Finset.range J,
                ∫⁻ y, Cᶜ.indicator (fun u ↦ ψ u * W u) y ∂((Qa ∘ₖ (Qr ^ ℓ)) z)) ∂(Qr x) ≤
            ∫⁻ z, W z ∂(Qr x) := lintegral_mono ih
        have hsum_m : ∀ ℓ, Measurable fun z ↦
            ∫⁻ y, Cᶜ.indicator (fun u ↦ ψ u * W u) y ∂((Qa ∘ₖ (Qr ^ ℓ)) z) :=
          fun ℓ ↦ (Measure.measurable_lintegral hm_fW).comp (Qa ∘ₖ (Qr ^ ℓ)).measurable
        have hexp : ∑ ℓ ∈ Finset.range J,
              ∫⁻ y, Cᶜ.indicator (fun u ↦ ψ u * W u) y ∂((Qa ∘ₖ (Qr ^ (ℓ + 1))) x) ≤
            ∫⁻ z, W z ∂(Qr x) := by
          have hl_range : ∀ K : ℕ, ∫⁻ z, (∑ ℓ ∈ Finset.range K,
                ∫⁻ y, Cᶜ.indicator (fun u ↦ ψ u * W u) y ∂((Qa ∘ₖ (Qr ^ ℓ)) z)) ∂(Qr x) =
              ∑ ℓ ∈ Finset.range K,
                ∫⁻ z, (∫⁻ y, Cᶜ.indicator (fun u ↦ ψ u * W u) y ∂((Qa ∘ₖ (Qr ^ ℓ)) z)) ∂(Qr x) := by
            intro K; induction K with
            | zero => simp
            | succ K ihK =>
              simp_rw [Finset.sum_range_succ]
              rw [lintegral_add_right _ (hsum_m K), ihK]
          have hrw : Qr x Set.univ + ∑ ℓ ∈ Finset.range J,
                ∫⁻ y, Cᶜ.indicator (fun u ↦ ψ u * W u) y ∂((Qa ∘ₖ (Qr ^ (ℓ + 1))) x) =
              ∫⁻ z, (1 + ∑ ℓ ∈ Finset.range J,
                ∫⁻ y, Cᶜ.indicator (fun u ↦ ψ u * W u) y ∂((Qa ∘ₖ (Qr ^ ℓ)) z)) ∂(Qr x) := by
            rw [lintegral_add_left (f := fun _ : X ↦ (1 : ℝ≥0∞)) measurable_const,
              lintegral_const, one_mul, hl_range J]
            congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            rw [Kernel.pow_add Qr ℓ 1, pow_one, ← Kernel.comp_assoc,
              Kernel.lintegral_comp _ _ x hm_fW]
          exact le_add_self.trans (hrw.trans_le hQr_int)
        rw [Finset.sum_range_succ', pow_zero, Kernel.one_def, Kernel.comp_id, hW_eq x]
        calc 1 + ((∑ k ∈ Finset.range J,
              ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂((Qa ∘ₖ (Qr ^ (k + 1))) x)) +
              ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂(Qa x))
          _ = 1 + ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂(Qa x) +
                ∑ k ∈ Finset.range J,
                  ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂((Qa ∘ₖ (Qr ^ (k + 1))) x) := by ring
          _ ≤ 1 + ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂(Qa x) + ∫⁻ y, W y ∂(Qr x) := by
              gcongr
    have hsum_S : ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂(S x) =
        ∑' ℓ : ℕ, ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂((Qa ∘ₖ (Qr ^ ℓ)) x) := by
      change ∫⁻ y, _ ∂(imcAcceptKernel Q R₀ x) = _
      rw [imcAcceptKernel_def, rejectionSubKernel_def, Kernel.sum_apply, lintegral_sum_measure]
    rw [hsum_S, ENNReal.tsum_eq_iSup_nat]
    have h1_ne : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
    refine (ENNReal.add_iSup _).le.trans ?_
    exact iSup_le fun J ↦ hiter J x
  let gC : X → ℝ≥0∞ := fun y ↦ Cᶜ.indicator (fun z ↦ ENNReal.ofReal c_a * W z) y + C.indicator 1 y
  have hm_gC : Measurable gC := ((hm_W.const_mul _).indicator hC.compl).add
    (measurable_one.indicator hC)
  let U : X × ℕ → ℝ≥0∞ := fun p ↦
    if p.2 = 0 then ENNReal.ofReal c_a * W p.1 else (ENNReal.ofReal β_r) ^ p.2 * gC p.1
  have hm_U : Measurable U := Measurable.ite
    (measurable_snd (measurableSet_singleton 0))
    ((hm_W.comp measurable_fst).const_mul _)
    ((((measurable_of_countable fun n : ℕ ↦ (ENNReal.ofReal β_r) ^ n).comp measurable_snd)).mul
      (hm_gC.comp measurable_fst))
  have h1_le_caW : ∀ x, 1 ≤ ENNReal.ofReal c_a * W x := fun x ↦ by
    calc (1 : ℝ≥0∞) = 1 * 1 := (mul_one 1).symm
      _ ≤ ENNReal.ofReal c_a * W x := mul_le_mul (ENNReal.one_le_ofReal.mpr hc_a_ge1)
          (h1_le_W x) bot_le bot_le
  have h1_le_gC : ∀ y, 1 ≤ gC y := fun y ↦ by
    by_cases hy : y ∈ C <;> simp [gC, hy, h1_le_caW y]
  have hgC_le : ∀ y, gC y ≤ ENNReal.ofReal c_a * W y := fun y ↦ by
    by_cases hy : y ∈ C <;> simp [gC, hy, h1_le_caW y]
  have hU1 : ∀ p, 1 ≤ U p := fun ⟨x, n⟩ ↦ by
    rcases n with _ | n
    · exact h1_le_caW x
    · dsimp only [U]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      calc (1 : ℝ≥0∞) = 1 * 1 := (mul_one 1).symm
        _ ≤ (ENNReal.ofReal β_r) ^ (n + 1) * gC x := mul_le_mul
            (one_le_pow₀ (ENNReal.one_le_ofReal.mpr hβ_r_gt1.le)) (h1_le_gC x) bot_le bot_le
  have hBind_eq : ∀ (y : X) (n' : ℕ),
      Bᶜ.indicator U (y, n') + B.indicator 1 (y, n') = (ENNReal.ofReal β_r) ^ n' * gC y :=
    fun y n' ↦ by
      rcases n' with _ | n'
      · by_cases hy : y ∈ C <;> simp [B, U, gC, hy]
      · have hnotB : (y, n' + 1) ∉ B := fun h ↦ Nat.succ_ne_zero n' (mem_singleton_iff.mp h.2)
        simp [hnotB, U]
  have hbell : ∀ p : X × ℕ,
      ENNReal.ofReal β_r * ∫⁻ q, (Bᶜ.indicator U q + B.indicator 1 q) ∂(P p) ≤ U p := by
    rintro ⟨x, n⟩
    have hm_ind : Measurable fun q ↦ Bᶜ.indicator U q + B.indicator 1 q :=
      (hm_U.indicator hB.compl).add (measurable_one.indicator hB)
    rcases n with _ | n
    · dsimp only [U]; simp only [↓reduceIte]
      rw [lintegral_imcKernel_zero Q R₀ hm_ind x, ← ENNReal.tsum_mul_left]
      have hterm : ∀ n' : ℕ, ENNReal.ofReal β_r *
            ∫⁻ y, R y {n'} * (Bᶜ.indicator U (y, n') + B.indicator 1 (y, n')) ∂(S x) =
          ∫⁻ y, (ENNReal.ofReal (β_r ^ (n' + 1)) * R y {n'}) * gC y ∂(S x) := fun n' ↦ by
        rw [← lintegral_const_mul _
          (f := fun y : X ↦ R y {n'} * (Bᶜ.indicator U (y, n') + B.indicator 1 (y, n')))
          ((R.measurable_coe (measurableSet_singleton n')).mul
            (hm_ind.comp (measurable_id.prodMk measurable_const)))]
        refine lintegral_congr fun y ↦ ?_
        rw [hBind_eq y n', ENNReal.ofReal_pow hβ_r_pos.le (n' + 1), pow_succ']
        ring
      rw [tsum_congr hterm]
      rw [← lintegral_tsum (f := fun n' y ↦ (ENNReal.ofReal (β_r ^ (n' + 1)) * R y {n'}) * gC y)
        fun n' ↦ (((R.measurable_coe (measurableSet_singleton n')).const_mul _).mul
          hm_gC).aemeasurable]
      have hpt_le : ∀ y : X, (∑' n' : ℕ, (ENNReal.ofReal (β_r ^ (n' + 1)) * R y {n'}) * gC y) ≤
          ENNReal.ofReal c_a * C.indicator 1 y +
            ENNReal.ofReal c_a * Cᶜ.indicator (fun z ↦ ψ z * W z) y := fun y ↦ by
        rw [ENNReal.tsum_mul_right]
        change ψ y * gC y ≤ _
        by_cases hy : y ∈ C
        · have hnotC : y ∉ Cᶜ := fun hc ↦ hc hy
          dsimp only [gC]
          rw [indicator_of_notMem hnotC, indicator_of_mem hy, zero_add, Pi.one_apply, mul_one,
            indicator_of_notMem hnotC, mul_zero, add_zero, mul_one]
          exact hψ_C y hy
        · dsimp only [gC]
          rw [indicator_of_mem (mem_compl hy), indicator_of_notMem hy, add_zero,
            indicator_of_mem (mem_compl hy), mul_zero, zero_add]
          exact le_of_eq (by ring)
      calc ∫⁻ y, (∑' n' : ℕ, ENNReal.ofReal (β_r ^ (n' + 1)) * R y {n'} * gC y) ∂(S x)
        _ ≤ ∫⁻ y, (ENNReal.ofReal c_a * C.indicator 1 y +
              ENNReal.ofReal c_a * Cᶜ.indicator (fun z ↦ ψ z * W z) y) ∂(S x) :=
            lintegral_mono hpt_le
        _ = ENNReal.ofReal c_a * S x C +
              ENNReal.ofReal c_a * ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂(S x) := by
            rw [lintegral_add_left ((measurable_one.indicator hC).const_mul _),
              lintegral_const_mul _ (measurable_one.indicator hC), lintegral_indicator_one hC,
              lintegral_const_mul _ hm_fW]
        _ ≤ ENNReal.ofReal c_a * 1 +
              ENNReal.ofReal c_a * ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂(S x) := by
            gcongr; exact prob_le_one
        _ = ENNReal.ofReal c_a * (1 + ∫⁻ y, Cᶜ.indicator (fun z ↦ ψ z * W z) y ∂(S x)) := by ring
        _ ≤ ENNReal.ofReal c_a * W x := by gcongr; exact hS_W_le x
    · dsimp only [P, U]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [imcKernel_succ, lintegral_dirac' (x, n) hm_ind, hBind_eq x n, pow_succ']
      exact le_of_eq (mul_assoc _ _ _).symm
  set β_star : ℝ := c_a * c_W
  have hβ_star_pos : 0 < β_star := mul_pos (zero_lt_one.trans_le hc_a_ge1) hc_W_pos
  refine ⟨‹_›, β_r, hβ_r_gt1, β_star, hβ_star_pos, fun x n ↦ ?_⟩
  refine (returnExpMoment_le_of_bellman P hB hβ_r_gt1 hU1 hbell (x, n)).trans ?_
  have hU_le : U (x, n) ≤ (ENNReal.ofReal β_r) ^ n * (ENNReal.ofReal c_a * W x) := by
    rcases n with _ | n
    · simp [U]
    · dsimp only [U]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      gcongr; exact hgC_le x
  refine hU_le.trans ?_
  calc (ENNReal.ofReal β_r) ^ n * (ENNReal.ofReal c_a * W x)
    _ ≤ (ENNReal.ofReal β_r) ^ n * (ENNReal.ofReal c_a * ENNReal.ofReal (c_W * V x)) := by
        gcongr; exact hW_bound x
    _ = ENNReal.ofReal (β_star * β_r ^ n * V x) := by
        rw [← ENNReal.ofReal_pow hβ_r_pos.le n,
          ← ENNReal.ofReal_mul (zero_le_one.trans hc_a_ge1),
          ← ENNReal.ofReal_mul (pow_nonneg hβ_r_pos.le n)]
        congr 1; dsimp only [β_star]; ring

/-- Exponential return-moment existence theorem (`η ∈ (0, η₀)`) for `imcKernel Q R₀`: under
`IsMarkovKernel R₀`, `HasUniformExpRepMoment R₀`, and `HasImcDrift Q R₀ η₀ lam V`, there exist
`η ∈ Ioo 0 η₀`, `β_r > 1`, and `β_star > 0` bounding
`returnExpMoment (imcKernel Q R₀) (imcAcceptSet R₀ η ×ˢ {0}) β_r (x, n)` by
`ENNReal.ofReal (β_star * β_r ^ n * V x)`. -/
theorem exists_returnExpMoment_imcKernel_le {Q : Kernel X X} [IsMarkovKernel Q]
    {R₀ : Kernel X ℕ} [IsMarkovKernel R₀] (hmom : HasUniformExpRepMoment R₀)
    {η₀ lam : ℝ} {V : X → ℝ} (hdrift : HasImcDrift Q R₀ η₀ lam V) :
    ∃ (_ : IsMarkovKernel (imcKernel Q R₀)), ∃ η ∈ Ioo 0 η₀,
      ∃ β_r > (1 : ℝ), ∃ β_star > (0 : ℝ), ∀ (x : X) (n : ℕ),
        returnExpMoment (imcKernel Q R₀) (imcAcceptSet R₀ η ×ˢ {0}) β_r (x, n) ≤
          ENNReal.ofReal (β_star * β_r ^ n * V x) := by
  have hη₀ : 0 < η₀ := hdrift.1
  obtain ⟨hM, hrest⟩ :=
    exists_returnExpMoment_imcKernel_le_of_le hmom hdrift (half_pos hη₀) (half_lt_self hη₀).le
  exact ⟨hM, η₀ / 2, ⟨half_pos hη₀, half_lt_self hη₀⟩, hrest⟩

/-- Small-set minorization condition (`(H_sml)`) for `(Q, R₀)` across acceptance level sets
`imcAcceptSet R₀ η` for all `η ∈ (0, 1)`. -/
def HasImcSmallSets (Q : Kernel X X) (R₀ : Kernel X ℕ) : Prop :=
  ∀ η ∈ Ioo (0 : ℝ) 1, ∃ (ν : Measure X) (ε : ℝ),
    0 < ε ∧ IsSmallSetDoeblinMinorized Q (imcAcceptSet R₀ η) ε ν ∧
      0 < ν (imcAcceptSet R₀ η ∩ {x : X | 0 < R₀ x {1}})

/-- Definitional unfolding of `HasImcSmallSets`. -/
theorem hasImcSmallSets_def (Q : Kernel X X) (R₀ : Kernel X ℕ) :
    HasImcSmallSets Q R₀ =
      (∀ η ∈ Ioo (0 : ℝ) 1, ∃ (ν : Measure X) (ε : ℝ),
        0 < ε ∧ IsSmallSetDoeblinMinorized Q (imcAcceptSet R₀ η) ε ν ∧
          0 < ν (imcAcceptSet R₀ η ∩ {x : X | 0 < R₀ x {1}})) := by rfl

@[simp, grind =]
theorem hasImcSmallSets_iff {Q : Kernel X X} {R₀ : Kernel X ℕ} :
    HasImcSmallSets Q R₀ ↔
      ∀ η ∈ Ioo (0 : ℝ) 1, ∃ (ν : Measure X) (ε : ℝ),
        0 < ε ∧ IsSmallSetDoeblinMinorized Q (imcAcceptSet R₀ η) ε ν ∧
          0 < ν (imcAcceptSet R₀ η ∩ {x : X | 0 < R₀ x {1}}) := Iff.rfl

/-- **Geometric ergodicity of the extended Importance Markov Chain**: under `(H1)`, `(H2)`, `(H3)`
(`HasUniformExpRepMoment`), `(H_sml)` (`HasImcSmallSets`), and `(H_dft)` (`HasImcDrift`),
`imcInvariantMeasure π₀ R₀ κ` is the unique invariant probability measure of `imcKernel Q R₀`, and
there exist `δ > 1`, `β_r > 1`, and `ζ > 0` such that for every initial probability measure
`ξ : Measure (X × ℕ)`, the `δ ^ (k + 1)`-weighted total-variation series is bounded by
`ENNReal.ofReal ζ * ∫⁻ p, ENNReal.ofReal (β_r ^ p.2 * V p.1) ∂ξ`. -/
theorem existsUnique_invariant_tsum_tvDist_imcKernel {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {Q : Kernel X X} [IsMarkovKernel Q]
    (hQ : Q.Invariant π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    (hmom : HasUniformExpRepMoment R₀) (hsml : HasImcSmallSets Q R₀)
    {η₀ lam : ℝ} {V : X → ℝ} (hdrift : HasImcDrift Q R₀ η₀ lam V) :
    IsMarkovKernel (imcKernel Q R₀) ∧
      IsProbabilityMeasure (imcInvariantMeasure π₀ R₀ κ) ∧
      (imcKernel Q R₀).Invariant (imcInvariantMeasure π₀ R₀ κ) ∧
      (∀ μ : Measure (X × ℕ), IsProbabilityMeasure μ → (imcKernel Q R₀).Invariant μ →
        μ = imcInvariantMeasure π₀ R₀ κ) ∧
      ∃ δ > (1 : ℝ), ∃ β_r > (1 : ℝ), ∃ ζ > (0 : ℝ),
        ∀ (ξ : Measure (X × ℕ)) [IsProbabilityMeasure ξ],
          ∑' k : ℕ, ENNReal.ofReal
              (δ ^ (k + 1) * tvDist (ξ.bind (imcKernel Q R₀ ^ (k + 1)))
                (imcInvariantMeasure π₀ R₀ κ)) ≤
            ENNReal.ofReal ζ * ∫⁻ p, ENNReal.ofReal (β_r ^ p.2 * V p.1) ∂ξ := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  set π_ext := imcInvariantMeasure π₀ R₀ κ
  have hπ_prob : IsProbabilityMeasure π_ext :=
    isProbabilityMeasure_imcInvariantMeasure habs hκ hϱ hunb
  have hπ_inv : (imcKernel Q R₀).Invariant π_ext := invariant_imcKernel_imcInvariantMeasure hQ κ
  obtain ⟨hmark, β_r, hβ_r, β_star, hβ_star, hret⟩ :=
    exists_returnExpMoment_imcKernel_le_of_le hmom hdrift hdrift.1 le_rfl
  obtain ⟨hη₀_pos, hη₀_lt1, _, _, hV, _, _, M_V, hMV, -⟩ := hdrift
  obtain ⟨ν, ε, hε, hmin, hν_inter⟩ := hsml η₀ ⟨hη₀_pos, hη₀_lt1⟩
  have : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
  have hpos_int : 0 < ∫ x, repAcceptProb R₀ x ∂ν :=
    integral_repAcceptProb_pos_of_measure_imcAcceptSet_pos hη₀_pos
      (hν_inter.trans_le (measure_mono inter_subset_left))
  obtain ⟨_, hε', hmin', hν'_pos_imp⟩ :=
    isSmallSetDoeblinMinorized_and_pos_imcNormSmallMeasure hε hmin hpos_int
  have hν'_pos := hν'_pos_imp hν_inter
  have hB : MeasurableSet (imcAcceptSet R₀ η₀ ×ˢ ({0} : Set ℕ)) :=
    (measurableSet_imcAcceptSet R₀ η₀).prod (measurableSet_singleton 0)
  set M_C : ℝ := max 0 (β_star * M_V)
  have hret_C : ∀ p ∈ imcAcceptSet R₀ η₀ ×ˢ ({0} : Set ℕ),
      returnExpMoment (imcKernel Q R₀) (imcAcceptSet R₀ η₀ ×ˢ {0}) β_r p ≤ ENNReal.ofReal M_C := by
    rintro ⟨x, n⟩ ⟨hx, hn⟩
    obtain rfl : n = 0 := mem_singleton_iff.mp hn
    refine (hret x 0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_left (hMV x hx) hβ_star.le).trans (le_max_right _ _)
  have hret_fin : ∀ p : X × ℕ,
      returnExpMoment (imcKernel Q R₀) (imcAcceptSet R₀ η₀ ×ˢ {0}) β_r p < ⊤ :=
    fun ⟨x, n⟩ ↦ (hret x n).trans_lt ENNReal.ofReal_lt_top
  have huniq := existsUnique_invariant_of_returnExpMoment_smallSet hB hε' hmin' hν'_pos hβ_r
    (le_max_left _ _) hret_C hret_fin
  obtain ⟨δ, hδ, ζ₀, hζ₀, htsum⟩ := tsum_tvDist_le_of_returnExpMoment_smallSet hB hε' hmin'
    hν'_pos hβ_r (le_max_left _ _) hret_C hret_fin hπ_inv
  refine ⟨hmark, hπ_prob, hπ_inv, fun μ h1 h2 ↦ huniq.unique ⟨h1, h2⟩ ⟨hπ_prob, hπ_inv⟩,
    δ, hδ, β_r, hβ_r, ζ₀ * β_star, mul_pos hζ₀ hβ_star, fun ξ _ ↦ ?_⟩
  have hm_powV : Measurable fun p : X × ℕ ↦ ENNReal.ofReal (β_r ^ p.2 * V p.1) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_of_countable fun n : ℕ ↦ β_r ^ n).comp measurable_snd).mul
        (hV.comp measurable_fst))
  calc ∑' k : ℕ, ENNReal.ofReal (δ ^ (k + 1) * tvDist (ξ.bind (imcKernel Q R₀ ^ (k + 1))) π_ext)
    _ ≤ ENNReal.ofReal ζ₀ * ∫⁻ p, returnExpMoment (imcKernel Q R₀)
          (imcAcceptSet R₀ η₀ ×ˢ {0}) β_r p ∂ξ := htsum ξ
    _ ≤ ENNReal.ofReal ζ₀ * ∫⁻ p, ENNReal.ofReal (β_star * (β_r ^ p.2 * V p.1)) ∂ξ := by
        gcongr with p
        simpa only [mul_assoc] using hret p.1 p.2
    _ = ENNReal.ofReal (ζ₀ * β_star) * ∫⁻ p, ENNReal.ofReal (β_r ^ p.2 * V p.1) ∂ξ := by
        simp_rw [ENNReal.ofReal_mul hβ_star.le]
        rw [lintegral_const_mul _ hm_powV, ← mul_assoc, ENNReal.ofReal_mul hζ₀.le]

/-- Real-valued `Summable` and `tsum` corollary of `existsUnique_invariant_tsum_tvDist_imcKernel`
whenever `∫⁻ p, ENNReal.ofReal (β_r ^ p.2 * V p.1) ∂ξ < ⊤`. -/
theorem summable_and_tsum_tvDist_imcKernel {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {Q : Kernel X X} [IsMarkovKernel Q]
    (hQ : Q.Invariant π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    (hmom : HasUniformExpRepMoment R₀) (hsml : HasImcSmallSets Q R₀)
    {η₀ lam : ℝ} {V : X → ℝ} (hdrift : HasImcDrift Q R₀ η₀ lam V) :
    ∃ δ > (1 : ℝ), ∃ β_r > (1 : ℝ), ∃ ζ > (0 : ℝ),
      ∀ (ξ : Measure (X × ℕ)) [IsProbabilityMeasure ξ],
        ∫⁻ p, ENNReal.ofReal (β_r ^ p.2 * V p.1) ∂ξ < ⊤ →
          Summable (fun k : ℕ ↦ δ ^ (k + 1) *
            tvDist (ξ.bind (imcKernel Q R₀ ^ (k + 1))) (imcInvariantMeasure π₀ R₀ κ)) ∧
          (∑' k : ℕ, δ ^ (k + 1) *
            tvDist (ξ.bind (imcKernel Q R₀ ^ (k + 1))) (imcInvariantMeasure π₀ R₀ κ)) ≤
              ζ * (∫⁻ p, ENNReal.ofReal (β_r ^ p.2 * V p.1) ∂ξ).toReal := by
  obtain ⟨_, _, _, _, δ, hδ, β_r, hβ_r, ζ, hζ, hbound⟩ :=
    existsUnique_invariant_tsum_tvDist_imcKernel habs hQ hκ hϱ hunb hmom hsml hdrift
  have hδ0 : 0 ≤ δ := (zero_lt_one.trans hδ).le
  refine ⟨δ, hδ, β_r, hβ_r, ζ, hζ, fun ξ _ hI ↦ ?_⟩
  have hsum := hbound ξ
  have hrhs_ne : ENNReal.ofReal ζ * ∫⁻ p, ENNReal.ofReal (β_r ^ p.2 * V p.1) ∂ξ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI.ne
  have hne := ne_top_of_le_ne_top hrhs_ne hsum
  have ha0 : ∀ k : ℕ, 0 ≤ δ ^ (k + 1) *
      tvDist (ξ.bind (imcKernel Q R₀ ^ (k + 1))) (imcInvariantMeasure π₀ R₀ κ) :=
    fun k ↦ mul_nonneg (pow_nonneg hδ0 _) tvDist_nonneg
  have hsumm : Summable fun k : ℕ ↦ δ ^ (k + 1) *
      tvDist (ξ.bind (imcKernel Q R₀ ^ (k + 1))) (imcInvariantMeasure π₀ R₀ κ) :=
    (ENNReal.summable_toReal hne).congr fun k ↦ ENNReal.toReal_ofReal (ha0 k)
  refine ⟨hsumm, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg ha0 hsumm] at hsum
  have htr := ENNReal.toReal_mono hrhs_ne hsum
  rwa [ENNReal.toReal_ofReal (tsum_nonneg ha0), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hζ.le] at htr

end DriftAndErgodicity

/-! ### 2. Application to Metropolis–Hastings (`mhGeomRepKernel`) and `[Nontrivial]` Witnesses -/

section MetropolisHastingsAndWitnesses

/-- **Geometric ergodicity of the Metropolis–Hastings extended Importance Markov Chain**: when the
integrated acceptance probability `mhIntegratedAcceptProb A α` is bounded away from zero by
`a₀ > 0`, `(mhAcceptedKernel A α, mhGeomRepKernel (mhIntegratedAcceptProb A α))` satisfies `(H1)`,
`(H2)`, and `(H3)` automatically, so `HasImcSmallSets` and `HasImcDrift` yield uniqueness of
`imcInvariantMeasure (mhTiltedMeasure π A α) (mhGeomRepKernel (mhIntegratedAcceptProb A α))
(∫ x, mhIntegratedAcceptProb A α x ∂π)⁻¹` and geometric total-variation convergence. -/
theorem existsUnique_invariant_tsum_tvDist_mhGeomRepKernel {X : Type*} [MeasurableSpace X]
    {π : Measure X} [IsProbabilityMeasure π] (A : Kernel X X) [IsMarkovKernel A]
    {α : X → X → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) (hle : ∀ x y, α x y ≤ 1)
    (hflux : (π.compProd (A.withDensity α)).map Prod.swap = π.compProd (A.withDensity α))
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hlo : ∀ x, a₀ ≤ mhIntegratedAcceptProb A α x)
    (hsml : HasImcSmallSets (mhAcceptedKernel A α)
      (mhGeomRepKernel (mhIntegratedAcceptProb A α)))
    {η₀ lam : ℝ} {V : X → ℝ}
    (hdrift : HasImcDrift (mhAcceptedKernel A α)
      (mhGeomRepKernel (mhIntegratedAcceptProb A α)) η₀ lam V) :
    let p := mhIntegratedAcceptProb A α
    let m := mhTiltedMeasure π A α
    let κ := (∫ x, p x ∂π)⁻¹
    let P := imcKernel (mhAcceptedKernel A α) (mhGeomRepKernel p)
    IsMarkovKernel P ∧
      IsProbabilityMeasure (imcInvariantMeasure m (mhGeomRepKernel p) κ) ∧
      P.Invariant (imcInvariantMeasure m (mhGeomRepKernel p) κ) ∧
      (∀ μ : Measure (X × ℕ), IsProbabilityMeasure μ → P.Invariant μ →
        μ = imcInvariantMeasure m (mhGeomRepKernel p) κ) ∧
      ∃ δ > (1 : ℝ), ∃ β_r > (1 : ℝ), ∃ ζ > (0 : ℝ),
        ∀ (ξ : Measure (X × ℕ)) [IsProbabilityMeasure ξ],
          ∑' k : ℕ, ENNReal.ofReal
              (δ ^ (k + 1) * tvDist (ξ.bind (P ^ (k + 1)))
                (imcInvariantMeasure m (mhGeomRepKernel p) κ)) ≤
            ENNReal.ofReal ζ * ∫⁻ q, ENNReal.ofReal (β_r ^ q.2 * V q.1) ∂ξ := by
  intro p m κ P
  have hp_meas : Measurable p := measurable_mhIntegratedAcceptProb A hα
  have hpos_pt : ∀ x, 0 < p x := fun x ↦ ha₀.trans_le (hlo x)
  have hp_bdd : ∀ x, a₀ ≤ p x ∧ p x ≤ 1 :=
    fun x ↦ ⟨hlo x, mhIntegratedAcceptProb_le_one A hle x⟩
  have hint_p : Integrable p π :=
    (integrable_const (1 : ℝ)).mono' hp_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos_pt x).le]; exact (hp_bdd x).2)
  have hpos_int : 0 < ∫ x, p x ∂π := by
    have h1 : a₀ = ∫ _, a₀ ∂π := by simp
    exact ha₀.trans_le (h1.trans_le (integral_mono (integrable_const a₀) hint_p hlo))
  have : IsProbabilityMeasure m := isProbabilityMeasure_mhTiltedMeasure A hα hle hpos_int
  have habs : π ≪ m := Measure.AbsolutelyContinuous.mk fun s hs hms ↦ by
    dsimp only [m] at hms
    rw [mhTiltedMeasure_def, normalizedDensityMeasure_def, smul_apply, withDensity_apply _ hs,
      smul_eq_mul, mul_eq_zero] at hms
    have hinv_ne : (∫⁻ x, ENNReal.ofReal (p x) ∂π)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ne_top_of_le_ne_top (by simp)
        (lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (hp_bdd x).2))
    have hs0 : ∫⁻ x in s, ENNReal.ofReal (p x) ∂π = 0 := hms.resolve_left hinv_ne
    have hle0 : ENNReal.ofReal a₀ * π s ≤ 0 :=
      (setLIntegral_const s (ENNReal.ofReal a₀)).symm.le.trans
        ((setLIntegral_mono' hs fun x _ ↦ ENNReal.ofReal_le_ofReal (hlo x)).trans hs0.le)
    exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle0)).resolve_left
      (ENNReal.ofReal_pos.mpr ha₀).ne'
  have hQ : (mhAcceptedKernel A α).Invariant m :=
    invariant_mhAcceptedKernel_mhTiltedMeasure A hα hle hflux hpos_pt
  have hκ : 0 < κ := inv_pos.mpr hpos_int
  have hϱ : (fun x ↦ (p x)⁻¹) =ᵐ[m] imcWeight π m κ :=
    (imcWeight_mhTiltedMeasure_ae_eq A hα hle hpos_pt).symm
  have hunb : IsUnbiasedRepKernel (mhGeomRepKernel p) (fun x ↦ (p x)⁻¹) :=
    isUnbiasedRepKernel_mhGeomRepKernel hp_meas (fun x ↦ ⟨hpos_pt x, (hp_bdd x).2⟩)
  have hmom : HasUniformExpRepMoment (mhGeomRepKernel p) :=
    hasUniformExpRepMoment_mhGeomRepKernel hp_meas ha₀ hp_bdd
  exact existsUnique_invariant_tsum_tvDist_imcKernel habs hQ hκ hϱ hunb hmom hsml hdrift

/-- Concrete `[Nontrivial]` positive witness on `Bool` simultaneously satisfying `(H1)`, `(H2)`,
`HasUniformExpRepMoment`, `IsAccessibleSet`, `HasImcSmallSets`, `HasImcDrift`, and geometric
ergodicity of `imcKernel Q R₀`. -/
theorem exists_nontrivial_geometricErgodic_imcKernel_bool :
    ∃ (π π₀ : Measure Bool) (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q)
      (R₀ : Kernel Bool ℕ) (V : Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure π ∧ IsProbabilityMeasure π₀ ∧ π ≪ π₀ ∧
      Q.Invariant π₀ ∧ IsUnbiasedRepKernel R₀ (fun _ ↦ 1) ∧
      HasUniformExpRepMoment R₀ ∧
      IsAccessibleSet (imcKernel Q R₀) (imcAcceptSet R₀ (1 / 2) ×ˢ {0}) ∧
      HasImcSmallSets Q R₀ ∧ HasImcDrift Q R₀ (1 / 2) (1 / 2) V ∧
      ∃ δ > (1 : ℝ), ∃ β_r > (1 : ℝ), ∃ ζ > (0 : ℝ),
        ∀ (ξ : Measure (Bool × ℕ)) [IsProbabilityMeasure ξ],
          ∑' k : ℕ, ENNReal.ofReal
              (δ ^ (k + 1) * tvDist (ξ.bind (imcKernel Q R₀ ^ (k + 1)))
                (imcInvariantMeasure π₀ R₀ 1)) ≤
            ENNReal.ofReal ζ * ∫⁻ p, ENNReal.ofReal (β_r ^ p.2 * V p.1) ∂ξ := by
  let π₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hπ₀_prob : IsProbabilityMeasure π₀ := ⟨by simp [π₀, ENNReal.inv_two_add_inv_two]⟩
  let Q : Kernel Bool Bool := Kernel.const Bool π₀
  have hQ_inv : Q.Invariant π₀ := by
    ext s hs; rw [Measure.bind_apply hs Q.aemeasurable]
    simp only [Q, Kernel.const_apply, lintegral_const, measure_univ, mul_one]
  let R₀ : Kernel Bool ℕ := Kernel.const Bool (Measure.dirac 1)
  have hunb : IsUnbiasedRepKernel R₀ (fun _ ↦ 1) := by
    rw [isUnbiasedRepKernel_iff]
    exact ⟨inferInstance, fun _ ↦ zero_le_one, fun _ ↦ by simp [R₀]⟩
  have hmom : HasUniformExpRepMoment R₀ :=
    hasUniformExpRepMoment_iff.mpr ⟨2, one_lt_two, ENNReal.ofReal 2, ENNReal.ofReal_lt_top,
      fun _ ↦ by simp [R₀]⟩
  have hρ1 : ∀ b : Bool, repAcceptProb R₀ b = 1 := fun b ↦ by
    rw [repAcceptProb_eq_one_sub_zero R₀ b]; simp [R₀]
  have hC_univ : ∀ η : ℝ, η ≤ 1 → imcAcceptSet R₀ η = Set.univ := fun η hη ↦ by
    ext b; simp only [mem_univ, iff_true, mem_imcAcceptSet_iff, hρ1 b]; exact hη
  have haccQ : IsAccessibleSet Q (imcAcceptSet R₀ (1 / 2)) := isAccessibleSet_iff.mpr fun _ ↦ ⟨1, by
    rw [pow_one, hC_univ _ (by norm_num)]; dsimp only [Q]
    rw [Kernel.const_apply, measure_univ]; exact zero_lt_one⟩
  have haccP : IsAccessibleSet (imcKernel Q R₀) (imcAcceptSet R₀ (1 / 2) ×ˢ {0}) :=
    isAccessibleSet_imcKernel_prod_zero (measurableSet_imcAcceptSet R₀ _) (by norm_num)
      (fun _ hx ↦ mem_imcAcceptSet_iff.mp hx) haccQ
  have hsml : HasImcSmallSets Q R₀ := fun η hη ↦ by
    refine ⟨π₀, 1, zero_lt_one, isSmallSetDoeblinMinorized_iff.mpr
      ⟨zero_le_one, hπ₀_prob, fun _ _ s _ ↦ by simp [Q]⟩, ?_⟩
    rw [hC_univ η hη.2.le, show {x : Bool | 0 < R₀ x {1}} = Set.univ by ext b; simp [R₀],
      univ_inter, measure_univ]
    exact zero_lt_one
  have hdrift : HasImcDrift Q R₀ (1 / 2) (1 / 2) (fun _ ↦ 1) := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, measurable_const,
      fun _ ↦ le_rfl, fun x hx ↦ ?_, 1, fun _ _ ↦ le_rfl, 1, fun _ _ ↦ ?_⟩
    · exfalso; exact hx (by rw [hC_univ _ (by norm_num)]; trivial)
    · simp only [ENNReal.ofReal_one, lintegral_const, measure_univ, one_mul, le_rfl]
  have hϱ : (fun _ : Bool ↦ (1 : ℝ)) =ᵐ[π₀] imcWeight π₀ π₀ 1 := by
    filter_upwards [Measure.rnDeriv_self π₀] with b hb
    simp [imcWeight_apply, hb]
  obtain ⟨_, _, _, _, hext⟩ := existsUnique_invariant_tsum_tvDist_imcKernel
    Measure.AbsolutelyContinuous.rfl hQ_inv zero_lt_one hϱ hunb hmom hsml hdrift
  exact ⟨π₀, π₀, Q, inferInstance, R₀, fun _ ↦ 1, inferInstance, hπ₀_prob, hπ₀_prob,
    Measure.AbsolutelyContinuous.rfl, hQ_inv, hunb, hmom, haccP, hsml, hdrift, hext⟩

/-- Concrete `[Nontrivial]` negative witness on `Bool` refuting `HasImcDrift`. -/
theorem exists_not_hasImcDrift_bool :
    ∃ (Q : Kernel Bool Bool) (R₀ : Kernel Bool ℕ) (V : Bool → ℝ),
      Nontrivial Bool ∧ IsMarkovKernel Q ∧ IsMarkovKernel R₀ ∧ (∀ b, 1 ≤ V b) ∧
        ¬ HasImcDrift Q R₀ (1 / 2) (1 / 2) V := by
  let Q : Kernel Bool Bool := Kernel.const Bool (Measure.dirac true)
  let R₀ : Kernel Bool ℕ := Kernel.const Bool (Measure.dirac 0)
  refine ⟨Q, R₀, fun _ ↦ 1, inferInstance, inferInstance, inferInstance, fun _ ↦ le_rfl,
    fun hdrift ↦ ?_⟩
  have hnot : true ∉ imcAcceptSet R₀ (1 / 2) := by
    rw [mem_imcAcceptSet_iff, repAcceptProb_eq_one_sub_zero R₀ true]
    simp [R₀]
  have hout := hdrift.2.2.2.2.2.2.1 true hnot
  simp [Q] at hout

/-- Concrete `[Nontrivial]` negative witness on `Bool` refuting `HasImcSmallSets`. -/
theorem exists_not_hasImcSmallSets_bool :
    ∃ (Q : Kernel Bool Bool) (R₀ : Kernel Bool ℕ),
      Nontrivial Bool ∧ IsMarkovKernel Q ∧ IsMarkovKernel R₀ ∧ ¬ HasImcSmallSets Q R₀ := by
  let Q : Kernel Bool Bool := Kernel.const Bool (Measure.dirac true)
  let R₀ : Kernel Bool ℕ := Kernel.const Bool (Measure.dirac 2)
  refine ⟨Q, R₀, inferInstance, inferInstance, inferInstance, fun hsml ↦ ?_⟩
  obtain ⟨ν, _, _, _, hpos⟩ := hsml (1 / 2) ⟨by norm_num, by norm_num⟩
  have hempty : {x : Bool | 0 < R₀ x {1}} = ∅ := by ext b; simp [R₀]
  rw [hempty, inter_empty, measure_empty] at hpos
  exact lt_irrefl 0 hpos

end MetropolisHastingsAndWitnesses

end Papers.arxiv_2207_08271
