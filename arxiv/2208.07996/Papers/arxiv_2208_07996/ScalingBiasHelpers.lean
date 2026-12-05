module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ScalingFluctuations
public import Papers.arxiv_2208_07996.EmpiricalMoments
public import Papers.arxiv_2208_07996.ScalingTaylor

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary Inequalities and Norm-Moment Helpers for Scaling Bias

This module formalizes elementary polynomial, Cauchy–Schwarz, Jensen, and continuity helpers,
together with empirical and single-resample bootstrap centered norm moments (`empNormMom` and
`bsNormMom`) and their foundational moment and integrability estimates, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2208_07996.pow_le_one_add_pow_of_le`,
  `Papers.arxiv_2208_07996.one_add_pow_mul_one_add_pow_le`,
  `Papers.arxiv_2208_07996.le_sqrt_mul_sqrt_of_quad`,
  `Papers.arxiv_2208_07996.abs_integral_mul_le_sqrt`:
  polynomial domination and integral Cauchy–Schwarz inequalities.
- `Papers.arxiv_2208_07996.rpow_five_halves`, `Papers.arxiv_2208_07996.sqrt_cube`:
  fractional-power scaling identities for asymptotic rates.
- `Papers.arxiv_2208_07996.scaleBias_continuous_finset_sum_fn`,
  `Papers.arxiv_2208_07996.continuous_expectedScaleC`,
  `Papers.arxiv_2208_07996.continuous_scaleDelta2`:
  continuity of finite sums, conditional scaling bias, and bootstrap fluctuation terms.
- `Papers.arxiv_2208_07996.empNormMom`, `Papers.arxiv_2208_07996.bsNormMom`:
  empirical and single-resample bootstrap centered norm moments of order $r$.
- `Papers.arxiv_2208_07996.integral_sampleAvg_sub_xStar_even_le`,
  `Papers.arxiv_2208_07996.integral_empNormMom_four_le`:
  even sample-average moment decay and fourth-order empirical norm-moment bounds.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_cbar2}` (§7.2.5) and `\label{eqn:est_cbar_Fdiff}` (§7.2.7):
  supporting inequalities, empirical norm moments, and bootstrap norm-moment helpers.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Elementary Inequalities, Cauchy–Schwarz, Symmetry, and Continuity -/

/-- Continuity of a finite pointwise sum of continuous real-valued functions. -/
lemma scaleBias_continuous_finset_sum_fn {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by fun_prop

/-- Sum of two integrable real-valued functions is integrable. -/
lemma scaleBias_integrable_add_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x ↦ f x + g x) ν := hf.add hg

/-- Monotonicity of `C / n ^ k ≤ C / n ^ p` when `1 ≤ n` and `p ≤ k`. -/
lemma div_pow_le_div_rpow {C : ℝ} (hC : 0 ≤ C) {n k : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ≤ (k : ℝ)) : C / (n : ℝ) ^ k ≤ C / (n : ℝ) ^ p := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [← Real.rpow_natCast]
  exact div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hn_pos p)
    (Real.rpow_le_rpow_of_exponent_le hn1 hp)

/-- Monotonicity of `C / n ^ k ≤ C / n ^ m` when `1 ≤ n` and `m ≤ k`. -/
lemma div_pow_le_div_pow {C : ℝ} (hC : 0 ≤ C) {n k m : ℕ} (hn : 1 ≤ n) (hmk : m ≤ k) :
    C / (n : ℝ) ^ k ≤ C / (n : ℝ) ^ m :=
  div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) hmk)

/-- Power bound `(a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k)` for nonnegative reals. -/
lemma scaleBias_add_pow_le_two_pow_mul_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by
  have h1 : (a + b) ^ k ≤ (2 * max a b) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith [le_max_left a b, le_max_right a b]) k
  have h2 : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with hle | hle
    · rw [max_eq_right hle]; linarith [pow_nonneg ha k]
    · rw [max_eq_left hle]; linarith [pow_nonneg hb k]
  rw [mul_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Power interpolation `t ^ r ≤ t ^ a + t ^ b` for `0 ≤ t` and `a ≤ r ≤ b`. -/
lemma scaleBias_pow_le_pow_add_pow {t : ℝ} (ht : 0 ≤ t) {a r b : ℕ} (ha : a ≤ r) (hb : r ≤ b) :
    t ^ r ≤ t ^ a + t ^ b := by
  rcases le_total t 1 with h1 | h1
  · exact (pow_le_pow_of_le_one ht h1 ha).trans (le_add_of_nonneg_right (pow_nonneg ht b))
  · exact (pow_le_pow_right₀ h1 hb).trans (le_add_of_nonneg_left (pow_nonneg ht a))

/-- Bound `u ^ j ≤ 1 + u ^ m` for `0 ≤ u` and `j ≤ m`. -/
lemma pow_le_one_add_pow_of_le {u : ℝ} (hu : 0 ≤ u) {j m : ℕ} (hjm : j ≤ m) :
    u ^ j ≤ 1 + u ^ m := by
  simpa only [pow_zero] using scaleBias_pow_le_pow_add_pow hu (Nat.zero_le j) hjm

/-- Bound `(1 + u ^ p) * (1 + u ^ q) ≤ 4 * (1 + u ^ (p + q))` for `0 ≤ u`. -/
lemma one_add_pow_mul_one_add_pow_le {u : ℝ} (hu : 0 ≤ u) (p q : ℕ) :
    (1 + u ^ p) * (1 + u ^ q) ≤ 4 * (1 + u ^ (p + q)) := by
  have hp : u ^ p ≤ 1 + u ^ (p + q) := pow_le_one_add_pow_of_le hu (Nat.le_add_right p q)
  have hq : u ^ q ≤ 1 + u ^ (p + q) := pow_le_one_add_pow_of_le hu (Nat.le_add_left q p)
  have hid : (1 + u ^ p) * (1 + u ^ q) = 1 + u ^ p + u ^ q + u ^ (p + q) := by
    rw [pow_add]; ring
  linarith [pow_nonneg hu (p + q)]

/-- Jensen inequality for uniform finite averages of nonnegative real powers. -/
lemma scaleBias_uniform_avg_pow_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → ℝ) (hu : ∀ i : ι, 0 ≤ u i) (m : ℕ) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, u i) ^ m ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (u i) ^ m := by
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw1 : ∑ _i ∈ (Finset.univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
  have hconv := (convexOn_pow m (𝕜 := ℝ)).map_sum_le (fun _ _ ↦ by positivity) hw1
    fun i _ ↦ Set.mem_Ici.mpr (hu i)
  simpa only [smul_eq_mul, ← Finset.mul_sum] using hconv

/-- Quadratic nonnegativity implies `W ≤ √U * √V`. -/
lemma le_sqrt_mul_sqrt_of_quad {U V W : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hq : ∀ t : ℝ, 0 ≤ U + 2 * t * W + t ^ 2 * V) :
    W ≤ Real.sqrt U * Real.sqrt V := by
  have hsq : W ^ 2 ≤ U * V := by
    by_cases hV0 : V = 0
    · have hW0 : W = 0 := by
        by_contra hne
        have h := hq (-(U + 1) / (2 * W))
        rw [hV0, mul_zero, add_zero] at h
        have hs : U + 2 * (-(U + 1) / (2 * W)) * W = -1 := by
          field_simp [mul_ne_zero two_ne_zero hne]; ring
        linarith
      rw [hW0, hV0]; norm_num
    · have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
      have h := mul_nonneg (hq (-W / V)) hVpos.le
      have hs : (U + 2 * (-W / V) * W + (-W / V) ^ 2 * V) * V = U * V - W ^ 2 := by
        field_simp [hV0]; ring
      linarith
  rw [← Real.sqrt_sq hW, ← Real.sqrt_mul hU]
  exact Real.sqrt_le_sqrt hsq

/-- Product of two square-integrable functions is integrable. -/
lemma integrable_mul_of_integrable_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U V : α → ℝ} (hU : AEStronglyMeasurable U ν) (hV : AEStronglyMeasurable V ν)
    (hU2 : Integrable (fun x ↦ (U x) ^ 2) ν) (hV2 : Integrable (fun x ↦ (V x) ^ 2) ν) :
    Integrable (fun x ↦ U x * V x) ν := by
  refine (scaleBias_integrable_add_fn hU2 hV2).mono' (hU.mul hV)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|U x| - |V x|), sq_abs (U x), sq_abs (V x)]

/-- Cauchy–Schwarz inequality for integrals of square-integrable functions. -/
lemma abs_integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U V : α → ℝ} (hU : AEStronglyMeasurable U ν) (hV : AEStronglyMeasurable V ν)
    (hU2 : Integrable (fun x ↦ (U x) ^ 2) ν) (hV2 : Integrable (fun x ↦ (V x) ^ 2) ν) :
    |∫ x, U x * V x ∂ν| ≤ Real.sqrt (∫ x, (U x) ^ 2 ∂ν) * Real.sqrt (∫ x, (V x) ^ 2 ∂ν) := by
  have hUV : Integrable (fun x ↦ |U x * V x|) ν :=
    (integrable_mul_of_integrable_sq hU hV hU2 hV2).norm
  refine abs_integral_le_integral_abs.trans
    (le_sqrt_mul_sqrt_of_quad (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _) fun t ↦ ?_)
  have h0 : 0 ≤ ∫ x, (|U x| + t * |V x|) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x ↦ (|U x| + t * |V x|) ^ 2) =
      fun x ↦ ((U x) ^ 2 + 2 * t * |U x * V x|) + t ^ 2 * (V x) ^ 2 := by
    funext x; rw [abs_mul]; linear_combination sq_abs (U x) + t ^ 2 * sq_abs (V x)
  rwa [hexp, integral_add (scaleBias_integrable_add_fn hU2 (hUV.const_mul _)) (hV2.const_mul _),
    integral_add hU2 (hUV.const_mul _), integral_const_mul, integral_const_mul] at h0

/-- Symmetry of the auxiliary scaling matrix `scalingMatrixA F x`. -/
lemma scalingMatrixA_symm {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    scalingMatrixA F x a b = scalingMatrixA F x b a := by
  rw [scalingMatrixA_apply, scalingMatrixA_apply, hessianMatrix_symm hF x a b]; ring

private lemma bootstrapSingleExpect_F_sq_ne_zero {d n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hpos : HasPositiveLowerBound F)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) ≠ 0 := by
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  exact ((sq_pos_of_pos hB).trans_le (bootstrapSingleExpect_F_sq_ge hn hB hFB x)).ne'

/-- Continuity of `expectedScaleC F` when `1 ≤ n`, `F` is continuous, and `F` has a positive
lower bound. -/
lemma continuous_expectedScaleC {d n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) (hpos : HasPositiveLowerBound F) :
    Continuous (expectedScaleC (n := n) F) := by
  have hFbar := hF.comp (continuous_sampleAvg (d := d) (n := n))
  have hE1 := continuous_bootstrapSingleExpect
    fun k₀ : Fin n → Fin n ↦ hF.comp (continuous_bootstrapMean k₀)
  have hE2 := continuous_bootstrapSingleExpect
    fun k₀ : Fin n → Fin n ↦ (hF.comp (continuous_bootstrapMean k₀)).pow 2
  have hfun : expectedScaleC (n := n) F = fun x ↦
      ((F (sampleAvg x) *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) /
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) - 1) *
      F (sampleAvg x) := funext fun x ↦ by rw [expectedScaleC_def, expectedScaleS_def]
  rw [hfun]
  exact (((hFbar.mul hE1).div hE2 (bootstrapSingleExpect_F_sq_ne_zero hn hpos)).sub
    continuous_const).mul hFbar

/-- Continuity of `fun x ↦ scaleDelta2 F x k` when `1 ≤ n`, `1 ≤ K`, `F` is continuous, and
`F` has a positive lower bound. -/
lemma continuous_scaleDelta2 {d n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) (hpos : HasPositiveLowerBound F)
    (k : Fin K → Fin n → Fin n) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ scaleDelta2 F x k) := by
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  have hFbar := hF.comp (continuous_sampleAvg (d := d) (n := n))
  have hE1 := continuous_bootstrapSingleExpect
    fun k₀ : Fin n → Fin n ↦ hF.comp (continuous_bootstrapMean k₀)
  have hE2 := continuous_bootstrapSingleExpect
    fun k₀ : Fin n → Fin n ↦ (hF.comp (continuous_bootstrapMean k₀)).pow 2
  simp_rw [scaleDelta2_def]
  exact (((((hFbar.pow 2).mul
    (((continuous_scalingS1 hF k).mul hE2).sub ((continuous_scalingS2 hF k).mul hE1))).mul
      (continuous_scalingS2 hF k)).neg).div
    ((hE2.add (continuous_scalingS2 hF k)).mul (hE2.pow 2)) fun x ↦ mul_ne_zero
      (((sq_pos_of_pos hB).trans_le
        (bootstrapSingleExpect_F_sq_add_scalingS2_ge hK hB hFB x k)).ne')
      (pow_ne_zero 2 (bootstrapSingleExpect_F_sq_ne_zero hn hpos x)))

/-- Jensen inequality `(bootstrapMultiExpect g) ^ 2 ≤ bootstrapMultiExpect (fun k ↦ (g k) ^ 2)`. -/
lemma sq_bootstrapMultiExpect_le {n K : ℕ} (g : (Fin K → Fin n → Fin n) → ℝ) :
    (bootstrapMultiExpect g) ^ 2 ≤ bootstrapMultiExpect (fun k ↦ (g k) ^ 2) := by
  let μg := bootstrapMultiExpect g
  have hpt : (fun k : Fin K → Fin n → Fin n ↦ (g k) ^ 2) =
      fun k ↦ ((g k - μg) ^ 2 + 2 * μg * (g k - μg)) + μg ^ 2 := by funext k; ring
  have heq : bootstrapMultiExpect (fun k ↦ (g k) ^ 2) =
      bootstrapMultiExpect (fun k ↦ (g k - μg) ^ 2) + μg ^ 2 := by
    rw [hpt, bootstrapMultiExpect_add, bootstrapMultiExpect_add,
      bootstrapMultiExpect_const_mul, bootstrapMultiExpect_sub, bootstrapMultiExpect_const,
      sub_self, mul_zero, add_zero, bootstrapMultiExpect_const]
  have h0 : 0 ≤ bootstrapMultiExpect (fun k ↦ (g k - μg) ^ 2) := by
    rw [bootstrapMultiExpect_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Triangle inequality `|bootstrapSingleExpect ϕ| ≤ bootstrapSingleExpect (fun k₀ ↦ |ϕ k₀|)`. -/
lemma abs_bootstrapSingleExpect_le {n : ℕ} (ϕ : (Fin n → Fin n) → ℝ) :
    |bootstrapSingleExpect ϕ| ≤ bootstrapSingleExpect (fun k₀ ↦ |ϕ k₀|) := by
  rw [bootstrapSingleExpect_def, bootstrapSingleExpect_def, abs_mul,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- Identity `n ^ 2 * √n = n ^ ((5 : ℝ) / 2)` for positive `n : ℝ`. -/
lemma rpow_five_halves {n : ℝ} (hn : 0 < n) :
    n ^ 2 * Real.sqrt n = n ^ ((5 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast n 2, ← Real.rpow_add hn]; norm_num

/-- Identity `√(n ^ 3) = n * √n` for nonnegative `n : ℝ`. -/
lemma sqrt_cube {n : ℝ} (hn : 0 ≤ n) : Real.sqrt (n ^ 3) = n * Real.sqrt n := by
  rw [show n ^ 3 = n ^ 2 * n by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn]

/-! ### Section 2: Sample-Average, Empirical, and Bootstrap Norm-Moment Bounds -/

/-- Empirical $r$-th centered norm moment
$n^{-1} \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|^r$. -/
noncomputable def empNormMom {d n : ℕ} (r : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ r

/-- Defining formula for `empNormMom`. -/
lemma empNormMom_def {d n : ℕ} (r : ℕ) :
    empNormMom (d := d) (n := n) r = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ r :=
  by rfl

/-- Pointwise evaluation of `empNormMom`. -/
@[simp, grind =]
theorem empNormMom_apply {d n : ℕ} (r : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    empNormMom r x = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ r :=
  by rfl

/-- Nonnegativity of `empNormMom r x`. -/
lemma empNormMom_nonneg {d n r : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empNormMom r x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) r)

/-- Continuity of the empirical centered norm moment `empNormMom r`. -/
lemma continuous_empNormMom {d n r : ℕ} :
    Continuous (empNormMom (d := d) (n := n) r) := by
  rw [empNormMom_def]
  exact continuous_const.mul (scaleBias_continuous_finset_sum_fn Finset.univ fun i _ ↦
    ((continuous_apply i).sub continuous_sampleAvg).norm.pow r)

/-- Single-resample bootstrap $s$-th centered norm moment
$\mathbb{E}_{\tilde{\mathbf{x}}}[\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|^s]$. -/
noncomputable def bsNormMom {d n : ℕ} (s : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  bootstrapSingleExpect
    (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ s)

/-- Defining formula for `bsNormMom`. -/
lemma bsNormMom_def {d n : ℕ} (s : ℕ) :
    bsNormMom (d := d) (n := n) s = fun x ↦ bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ s) :=
  by rfl

/-- Pointwise evaluation of `bsNormMom`. -/
@[simp, grind =]
theorem bsNormMom_apply {d n : ℕ} (s : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bsNormMom s x = bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ s) :=
  by rfl

/-- Nonnegativity of `bsNormMom s x`. -/
lemma bsNormMom_nonneg {d n : ℕ} (s : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ bsNormMom s x := by
  rw [bsNormMom_apply, bootstrapSingleExpect_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) s)

/-- Continuity of the single-resample bootstrap centered norm moment `bsNormMom s`. -/
lemma continuous_bsNormMom {d n s : ℕ} :
    Continuous (bsNormMom (d := d) (n := n) s) := by
  rw [bsNormMom_def]
  exact continuous_bootstrapSingleExpect fun k₀ ↦
    ((continuous_bootstrapMean k₀).sub continuous_sampleAvg).norm.pow s

/-- Second-moment inequality `(bsNormMom s x) ^ 2 ≤ bsNormMom (2 * s) x`. -/
lemma bsNormMom_sq_le {d n : ℕ} (s : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (bsNormMom s x) ^ 2 ≤ bsNormMom (2 * s) x := by
  have : Nonempty (Fin n → Fin n) := ⟨id⟩
  have h := scaleBias_uniform_avg_pow_le
    (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ s)
    (fun _ ↦ pow_nonneg (norm_nonneg _) s) 2
  simp only [bsNormMom_apply, bootstrapSingleExpect_def, ← pow_mul, mul_comm s 2] at h ⊢
  exact h

/-- Interpolation bound `bsNormMom a x ≤ bsNormMom 4 x + bsNormMom 32 x` for `4 ≤ a ≤ 32`. -/
lemma bsNormMom_le_four_add_thirtytwo {d n a : ℕ} (ha4 : 4 ≤ a) (ha32 : a ≤ 32)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bsNormMom a x ≤ bsNormMom 4 x + bsNormMom 32 x := by
  simp only [bsNormMom_apply]
  rw [← bootstrapSingleExpect_add]
  exact bootstrapSingleExpect_mono fun k₀ ↦
    scaleBias_pow_le_pow_add_pow (norm_nonneg _) ha4 ha32

/-- Integrability of `‖sampleAvg x - xStar μ‖ ^ k` under `HasFiniteMomentsAllOrders μ`. -/
lemma integrable_sampleAvg_sub_xStar_pow {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) (k : ℕ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖sampleAvg x - xStar μ‖ ^ k)
      (sampleLaw μ n) :=
  integrable_norm_sampleAvg_sub_xStar_pow (hμ.integrable_norm_sub_xStar_pow k) le_rfl

/-- Even-moment bound $\mathbb{E}[\|\bar{\mathbf{x}} - \mathbf{x}^*\|^{2k}] \le C n^{-k}$. -/
lemma integral_sampleAvg_sub_xStar_even_le {d k : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x, ‖sampleAvg x - xStar μ‖ ^ (2 * k) ∂sampleLaw μ n ≤ C / (n : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, zero_le_one, fun n _ ↦ by simp [probReal_univ]⟩
  · obtain ⟨C, hC0, hC⟩ := moments_bound_allOrders (k := 2 * k) (by omega) μ hμ
    refine ⟨C, hC0, fun n hn ↦ ?_⟩
    have h := (hC n hn ⟨0, hn⟩).2.2
    have hrpow : (n : ℝ) ^ (((2 * k : ℕ) : ℝ) / 2) = (n : ℝ) ^ k := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]
    rwa [hrpow] at h

/-- Fourth-moment bound for `empNormMom r x` under `HasFiniteMomentsAllOrders`. -/
lemma integral_empNormMom_four_le {d r : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (empNormMom r x) ^ 4)
        (sampleLaw μ n) ∧
      ∫ x, (empNormMom r x) ^ 4 ∂sampleLaw μ n ≤ C := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, zero_le_one, fun n hn ↦ ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpt : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (empNormMom 0 x) ^ 4) =
        fun _ ↦ 1 := funext fun x ↦ by simp [empNormMom_apply, hn0]
    rw [hpt]
    exact ⟨integrable_const _, by simp [probReal_univ]⟩
  · obtain ⟨C, hC0, hC⟩ := moments_bound_allOrders (k := 4 * r) (by omega) μ hμ
    refine ⟨C, hC0, fun n hn ↦ ?_⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hint_emp : Integrable
        (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ empNormMom (4 * r) x) (sampleLaw μ n) := by
      rw [empNormMom_def]
      exact (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_norm_eval_sub_sampleAvg_pow (hμ.integrable_norm_sub_xStar_pow (4 * r)) i
          le_rfl).const_mul _
    have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        (empNormMom r x) ^ 4 ≤ empNormMom (4 * r) x := fun x ↦ by
      have h := scaleBias_uniform_avg_pow_le (fun i : Fin n ↦ ‖x i - sampleAvg x‖ ^ r)
        (fun _ ↦ pow_nonneg (norm_nonneg _) r) 4
      simp only [empNormMom_apply, Fintype.card_fin, ← pow_mul, mul_comm r 4] at h ⊢
      exact h
    have hint_lhs : Integrable
        (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (empNormMom r x) ^ 4) (sampleLaw μ n) := by
      refine hint_emp.mono' (continuous_empNormMom.pow 4).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (empNormMom_nonneg x) 4)]
      exact hpt x
    refine ⟨hint_lhs, (integral_mono hint_lhs hint_emp hpt).trans ?_⟩
    simp only [empNormMom_apply]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_norm_eval_sub_sampleAvg_pow (hμ.integrable_norm_sub_xStar_pow (4 * r)) i le_rfl]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ‖x i - sampleAvg x‖ ^ (4 * r) ∂sampleLaw μ n
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hC n hn i).2.1) (by positivity)
      _ = C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn0]

end Papers.arxiv_2208_07996
