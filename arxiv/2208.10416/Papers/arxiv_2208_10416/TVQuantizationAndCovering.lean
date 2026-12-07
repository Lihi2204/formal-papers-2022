module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jianbin Yang,
   "Approximation Theory of Wavelet Frame Based Image Restoration", arXiv:2208.10416v1,
   https://arxiv.org/abs/2208.10416, DOI: https://doi.org/10.1016/j.acha.2024.101712. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_10416.Defs
public import Papers.arxiv_2208_10416.BSplineFrame
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ENatENNReal

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Quantized Total Variation Rounding, Covering Numbers, and Discrete Error Bounds

Quantized total-variation-nonincreasing rounding, integer $\ell_1$-ball lattice point bounds,
logarithmic $\ell_\infty$ covering number bounds for the wavelet frame hypothesis space, and
high-probability discrete restoration error bounds (together with the noise-free dyadic
specialization) for Jian-Feng Cai, Jae Kyu Choi, and Jianbin Yang,
*Approximation Theory of Wavelet Frame Based Image Restoration* (`arXiv:2208.10416v1`), proved
under standard Lean axioms.

## Main declarations

* `quantGridSet`, `exists_quantized_tv_le`, `intL1Ball`, `finite_intL1Ball`,
  `ncard_intL1Ball_le_pow`, `ncard_intL1Ball_le`, `ncard_intL1Ball_le_pred`: quantized scalar
  grid, TV-nonincreasing rounding, and integer $\ell_1$-ball lattice point bounds.
* `coveringNum_subset_relaxedHypothesisSpace_le_ncard`,
  `coveringNum_subset_relaxedHypothesisSpace_le_pow`,
  `coveringNum_relaxedHypothesisSpace_le`: covering number reductions to quantized integer counts.
* `theorem4Const`, `theorem4Const_eq_paper_of_one_le`, `theorem4_counterexample_small_constants`,
  `theorem4_covering_bound`, `theorem4_covering_bound_paper_const`: logarithmic $\ell_\infty$
  covering number bound for the B-spline wavelet frame hypothesis space and counterexample witness.
* `theorem2Const`, `theorem2Const_eq_paper_of_one_le`, `theorem2MinExponent`,
  `dyadic_rate_factor_eq`: explicit prefactor and exponent constants for discrete restoration.

## Source correspondence

* `FrameApproximation_ArXiv.tex` (`arXiv:2208.10416v1`): Section 2.2 (`Theorem 2.3`,
  `Theorem 2.4`) and Section 3.3.

## Formalization Notes

* In `Theorem 2.3`, the unguarded prefactor $C_a$ becomes arbitrarily small as $C_{\mathbf{f}} \to
  0^+$ while $\ln \mathcal{N}(\mathscr{M}, r) \ge \ln 2$ under all standing hypotheses
  (`theorem4_counterexample_small_constants`). `theorem4Const` guards $M$ and
  $C_{\mathbf{W}} C_{\mathbf{f}}$ with $\max\{\cdot, 1\}$; `theorem2Const` guards
  $C_{\mathbf{W}} C_{\mathbf{f}}$ with $\max\{\cdot, 1\}$ and keeps $M^2$ unmodified, with
  $0 < M < 1$ handled via `theorem2MinExponent`. Meanwhile `theorem2_discrete_error_exact` and
  `theorem2_discrete_error_noiseFree_dyadic_exact` in `DiscreteRestoration.lean` prove the exact
  unmodified `Theorem 2.4` and `Eq. (2.25)` statements for all $M > 0, C_{\mathbf{f}} \ge 0$ by
  absorbing small constants into the existential constant $a \ge 1$. See
  `README.md#formalization-notes`.
-/

public section

open Finset MeasureTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2208_10416

/-! ### 1. Quantized Total-Variation-Nonincreasing Rounding -/

/-- Quantized scalar range $\mathscr{R} = \{z \cdot (r / 2) : z \in \mathbb{Z},\,
|z| \le \lceil 2 M / r \rceil\}$. -/
def quantGridSet (M r : ℝ) : Set ℝ :=
  {x | ∃ z : ℤ, |z| ≤ ⌈2 * M / r⌉ ∧ x = (z : ℝ) * (r / 2)}

theorem quantGridSet_def (M r : ℝ) :
    quantGridSet M r = {x | ∃ z : ℤ, |z| ≤ ⌈2 * M / r⌉ ∧ x = (z : ℝ) * (r / 2)} := by rfl

@[simp, grind =]
theorem mem_quantGridSet_iff {M r x : ℝ} :
    x ∈ quantGridSet M r ↔ ∃ z : ℤ, |z| ≤ ⌈2 * M / r⌉ ∧ x = (z : ℝ) * (r / 2) := by rfl

private lemma discreteTV_const_mul {N : ℕ} (c : ℝ) (h : 0 ≤ c) (u : Grid N → ℝ) :
    discreteTV (fun k ↦ c * u k) = c * discreteTV u := by
  rw [discreteTV_def, discreteTV_def, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> rw [Finset.mul_sum] <;>
    refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> split_ifs
  · rw [← mul_sub, abs_mul, abs_of_nonneg h]
  · simp
  · rw [← mul_sub, abs_mul, abs_of_nonneg h]
  · simp

private lemma floor_add_monotone (a : ℝ) : Monotone (fun t : ℝ ↦ (⌊a + t⌋ : ℝ)) :=
  fun _ _ ht ↦ Int.cast_le.mpr (Int.floor_mono (by linarith))

private lemma integral_floor_add (a : ℝ) : ∫ t in (0 : ℝ)..1, (⌊a + t⌋ : ℝ) = a := by
  set θ : ℝ := (⌊a⌋ : ℝ) + 1 - a
  have hθ0 : 0 ≤ θ := by linarith [Int.lt_floor_add_one a]
  have hθ1 : θ ≤ 1 := by linarith [Int.floor_le a]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((floor_add_monotone a).intervalIntegrable (a := 0) (b := θ))
    ((floor_add_monotone a).intervalIntegrable (a := θ) (b := 1))]
  have hpart1 : ∫ t in (0 : ℝ)..θ, (⌊a + t⌋ : ℝ) = θ * (⌊a⌋ : ℝ) := by
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 θ → (⌊a + t⌋ : ℝ) = (⌊a⌋ : ℝ) := by
      rw [Set.uIoc_of_le hθ0]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton θ)] with t ht hmem
      exact congrArg Int.cast (Int.floor_eq_iff.mpr ⟨by linarith [hmem.1, Int.floor_le a],
        by linarith [lt_of_le_of_ne hmem.2 ht]⟩)
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]; simp [smul_eq_mul]
  have hpart2 : ∫ t in θ..1, (⌊a + t⌋ : ℝ) = (1 - θ) * ((⌊a⌋ : ℝ) + 1) := by
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc θ 1 → (⌊a + t⌋ : ℝ) = (⌊a⌋ : ℝ) + 1 := by
      rw [Set.uIoc_of_le hθ1]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton 1)] with t ht hmem
      have hfloor : ⌊a + t⌋ = ⌊a⌋ + 1 := Int.floor_eq_iff.mpr (by
        push_cast; exact ⟨by linarith [hmem.1],
          by linarith [lt_of_le_of_ne hmem.2 ht, Int.lt_floor_add_one a]⟩)
      simpa using congrArg (Int.cast : ℤ → ℝ) hfloor
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]; simp [smul_eq_mul]
  rw [hpart1, hpart2]; dsimp [θ]; ring

private lemma abs_floor_sub_eq_max_min (x y t : ℝ) :
    |(⌊x + t⌋ : ℝ) - (⌊y + t⌋ : ℝ)| = (⌊max x y + t⌋ : ℝ) - (⌊min x y + t⌋ : ℝ) := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, min_eq_left hxy, abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr (Int.floor_mono (by linarith))))
  · rw [max_eq_left hyx, min_eq_right hyx]
    exact abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr (Int.floor_mono (by linarith))))

private lemma intervalIntegrable_abs_floor_sub (x y : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ |(⌊x + t⌋ : ℝ) - (⌊y + t⌋ : ℝ)|) volume 0 1 := by
  rw [funext (abs_floor_sub_eq_max_min x y)]
  exact (floor_add_monotone (max x y)).intervalIntegrable.sub
    (floor_add_monotone (min x y)).intervalIntegrable

private lemma integral_abs_floor_sub (x y : ℝ) :
    ∫ t in (0 : ℝ)..1, |(⌊x + t⌋ : ℝ) - (⌊y + t⌋ : ℝ)| = |x - y| := by
  rw [funext (abs_floor_sub_eq_max_min x y),
    intervalIntegral.integral_sub (floor_add_monotone (max x y)).intervalIntegrable
      (floor_add_monotone (min x y)).intervalIntegrable,
    integral_floor_add, integral_floor_add]
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, min_eq_left hxy, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  · rw [max_eq_left hyx, min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]

private lemma intervalIntegrable_and_integral_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hint_s, hval_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hint_a : IntervalIntegrable (f a) volume 0 1 := hf a (Finset.mem_insert_self a s)
    have hsum_eq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t :=
      funext fun _ ↦ Finset.sum_insert ha
    exact ⟨hsum_eq ▸ hint_a.add hint_s, by
      rw [hsum_eq, intervalIntegral.integral_add hint_a hint_s, hval_s, Finset.sum_insert ha]⟩

private lemma intervalIntegrable_and_integral_discreteTV_floor {N : ℕ} (v : Grid N → ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ discreteTV (fun k ↦ (⌊v k + t⌋ : ℝ))) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, discreteTV (fun k ↦ (⌊v k + t⌋ : ℝ))) = discreteTV v := by
  have h1 := intervalIntegrable_and_integral_sum (Finset.range (N - 1))
    (fun i t ↦ ∑ j : Fin N, if h1 : i + 1 < N then
      |(⌊v (⟨i + 1, h1⟩, j) + t⌋ : ℝ) - (⌊v (⟨i, by omega⟩, j) + t⌋ : ℝ)| else 0)
    fun i _ ↦ (intervalIntegrable_and_integral_sum Finset.univ _ fun _ _ ↦ by
      split_ifs <;> first | exact intervalIntegrable_abs_floor_sub _ _ |
        exact intervalIntegrable_const).1
  have h2 := intervalIntegrable_and_integral_sum (Finset.univ : Finset (Fin N))
    (fun i t ↦ ∑ j ∈ Finset.range (N - 1), if h2 : j + 1 < N then
      |(⌊v (i, ⟨j + 1, h2⟩) + t⌋ : ℝ) - (⌊v (i, ⟨j, by omega⟩) + t⌋ : ℝ)| else 0)
    fun i _ ↦ (intervalIntegrable_and_integral_sum (Finset.range (N - 1)) _ fun _ _ ↦ by
      split_ifs <;> first | exact intervalIntegrable_abs_floor_sub _ _ |
        exact intervalIntegrable_const).1
  have heq : (fun t : ℝ ↦ discreteTV (fun k ↦ (⌊v k + t⌋ : ℝ))) = fun t ↦
      (∑ i ∈ Finset.range (N - 1), ∑ j ∈ Finset.univ, if h1 : i + 1 < N then
        |(⌊v (⟨i + 1, h1⟩, j) + t⌋ : ℝ) - (⌊v (⟨i, by omega⟩, j) + t⌋ : ℝ)| else 0) +
      (∑ i ∈ Finset.univ, ∑ j ∈ Finset.range (N - 1), if h2 : j + 1 < N then
        |(⌊v (i, ⟨j + 1, h2⟩) + t⌋ : ℝ) - (⌊v (i, ⟨j, by omega⟩) + t⌋ : ℝ)| else 0) :=
    funext fun _ ↦ discreteTV_def _
  refine ⟨heq ▸ h1.1.add h2.1, ?_⟩
  rw [heq, intervalIntegral.integral_add h1.1 h2.1, h1.2, h2.2, discreteTV_def]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [(intervalIntegrable_and_integral_sum Finset.univ _ fun _ _ ↦ by
      split_ifs <;> first | exact intervalIntegrable_abs_floor_sub _ _ |
        exact intervalIntegrable_const).2]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs <;> first | exact integral_abs_floor_sub _ _ | simp
  · rw [(intervalIntegrable_and_integral_sum (Finset.range (N - 1)) _ fun _ _ ↦ by
      split_ifs <;> first | exact intervalIntegrable_abs_floor_sub _ _ |
        exact intervalIntegrable_const).2]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs <;> first | exact integral_abs_floor_sub _ _ | simp

private lemma exists_mem_Ioo_discreteTV_floor_le {N : ℕ} (v : Grid N → ℝ) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, discreteTV (fun k ↦ (⌊v k + t₀⌋ : ℝ)) ≤ discreteTV v := by
  by_contra! hgt
  obtain ⟨hint_tv, hval_tv⟩ := intervalIntegrable_and_integral_discreteTV_floor v
  set g : ℝ → ℝ := fun t ↦ discreteTV (fun k ↦ (⌊v k + t⌋ : ℝ)) - discreteTV v
  have hg_int : IntegrableOn g (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hint_tv.sub intervalIntegrable_const)
  have hint_zero : ∫ t in Set.Ioc (0 : ℝ) 1, g t = 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub hint_tv intervalIntegrable_const,
      hval_tv, intervalIntegral.integral_const]; simp
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] g := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 1)),
      ae_restrict_mem measurableSet_Ioc] with t ht1 htIoc
    exact sub_nonneg.mpr (le_of_lt (hgt t ⟨htIoc.1, lt_of_le_of_ne htIoc.2 ht1⟩))
  have hae_all : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 → g t = 0 :=
    (ae_restrict_iff' measurableSet_Ioc).mp
      ((integral_eq_zero_iff_of_nonneg_ae hnonneg hg_int).mp hint_zero)
  have hne : ((Set.Ioo (0 : ℝ) 1) ∩ {t | t ∈ Set.Ioc (0 : ℝ) 1 → g t = 0}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ 0) (measure_mono_null
      (show Set.Ioo 0 1 ⊆ {t | t ∈ Set.Ioc 0 1 → g t = 0}ᶜ from
        fun t ht hm ↦ Set.eq_empty_iff_forall_notMem.mp hemp t ⟨ht, hm⟩)
      (mem_ae_iff.mp hae_all))
  rcases hne with ⟨t₀, ht₀, hzero⟩
  linarith [sub_pos.mpr (hgt t₀ ht₀), hzero ⟨ht₀.1, ht₀.2.le⟩]

/-- Quantized total-variation-nonincreasing rounding: for every $r > 0$, $M \ge 0$, and
$\mathbf{u}$ on `Grid N` with $\|\mathbf{u}\|_{\ell_\infty} \le M$, there exists
$\mathbf{q} \in \mathscr{R}^{\boldsymbol{\Omega}}$ satisfying
$\|\mathbf{u} - \mathbf{q}\|_{\ell_\infty} \le r / 2$ and
$\|\nabla \mathbf{q}\|_1 \le \|\nabla \mathbf{u}\|_1$. -/
theorem exists_quantized_tv_le {N : ℕ} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    {u : Grid N → ℝ} (hu : gridLinfNorm u ≤ M) :
    ∃ q : Grid N → ℝ,
      (∀ k : Grid N, q k ∈ quantGridSet M r) ∧
        gridLinfNorm (u - q) ≤ r / 2 ∧
          discreteTV q ≤ discreteTV u := by
  have hr2 : 0 < r / 2 := half_pos hr
  have h2Mr_nn : 0 ≤ 2 * M / r := div_nonneg (mul_nonneg zero_le_two hM) hr.le
  set v : Grid N → ℝ := fun k ↦ u k / (r / 2)
  obtain ⟨t₀, ht₀, htv_le⟩ := exists_mem_Ioo_discreteTV_floor_le v
  refine ⟨fun k ↦ (⌊v k + t₀⌋ : ℝ) * (r / 2), ?_, ?_, ?_⟩
  · intro k
    rw [mem_quantGridSet_iff]
    refine ⟨⌊v k + t₀⌋, ?_, rfl⟩
    have huk : |u k| ≤ M := (abs_apply_le_gridLinfNorm u k).trans hu
    have hvk : |v k| ≤ 2 * M / r := by
      rw [show v k = 2 * u k / r by dsimp [v]; ring, abs_div, abs_mul, abs_of_pos zero_lt_two,
        abs_of_pos hr]
      exact div_le_div_of_nonneg_right (by linarith) hr.le
    set K : ℤ := ⌈2 * M / r⌉
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := h2Mr_nn.trans (Int.le_ceil _)
    rcases abs_le.mp (hvk.trans (Int.le_ceil _)) with ⟨hv_lb, hv_ub⟩
    refine abs_le.mpr ⟨Int.le_floor.mpr (by push_cast; linarith [ht₀.1, hK_nn]), ?_⟩
    have hlt : ⌊v k + t₀⌋ < K + 1 := Int.floor_lt.mpr (by push_cast; linarith [ht₀.2])
    omega
  · rw [gridLinfNorm_le_iff hr2.le]
    intro k
    have hsub : (u - fun k' ↦ (⌊v k' + t₀⌋ : ℝ) * (r / 2)) k =
        (v k - (⌊v k + t₀⌋ : ℝ)) * (r / 2) := by simp only [Pi.sub_apply, v]; field_simp
    rw [hsub, abs_mul, abs_of_pos hr2]
    have hfl1 : (⌊v k + t₀⌋ : ℝ) ≤ v k + t₀ := Int.floor_le _
    have hfl2 : v k + t₀ < (⌊v k + t₀⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have habs1 : |v k - (⌊v k + t₀⌋ : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
    nlinarith
  · have hq_eq : (fun k ↦ (⌊v k + t₀⌋ : ℝ) * (r / 2)) = fun k ↦ (r / 2) * (⌊v k + t₀⌋ : ℝ) :=
      funext fun _ ↦ by ring
    have hu_eq : u = fun k ↦ (r / 2) * v k := funext fun k ↦ by dsimp [v]; field_simp
    rw [hq_eq, discreteTV_const_mul (r / 2) hr2.le]
    conv_rhs => rw [hu_eq, discreteTV_const_mul (r / 2) hr2.le]
    exact mul_le_mul_of_nonneg_left htv_le hr2.le

/-! ### 2. Integer $\ell_1$-Ball Lattice Bounds and Covering Number Reduction -/

/-- Discrete integer $\ell_1$-ball $\{x \in \mathbb{Z}^R : \sum_{i=1}^R |x_i| \le K\}$. -/
def intL1Ball (R K : ℕ) : Set (Fin R → ℤ) :=
  {x | ∑ i : Fin R, |x i| ≤ (K : ℤ)}

theorem intL1Ball_def (R K : ℕ) :
    intL1Ball R K = {x | ∑ i : Fin R, |x i| ≤ (K : ℤ)} := by rfl

@[simp, grind =]
theorem mem_intL1Ball_iff {R K : ℕ} {x : Fin R → ℤ} :
    x ∈ intL1Ball R K ↔ ∑ i : Fin R, |x i| ≤ (K : ℤ) := by rfl

private def intL1Step {R : ℕ} (p : (Fin R → ℤ) × Option (Fin R × Bool)) : Fin R → ℤ :=
  match p.2 with
  | none => p.1
  | some (i, true) => Function.update p.1 i (p.1 i + 1)
  | some (i, false) => Function.update p.1 i (p.1 i - 1)

private lemma intL1Ball_zero_eq (R : ℕ) : intL1Ball R 0 = {0} := by
  ext x
  simp only [mem_intL1Ball_iff, Nat.cast_zero, Set.mem_singleton_iff]
  refine ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun j _ ↦ abs_nonneg (x j)).mp
      (le_antisymm h (Finset.sum_nonneg fun j _ ↦ abs_nonneg (x j))) i (Finset.mem_univ i)),
    by rintro rfl; simp⟩

private lemma intL1Ball_succ_subset_image (R K : ℕ) :
    intL1Ball R (K + 1) ⊆ intL1Step '' (intL1Ball R K ×ˢ Set.univ) := by
  intro y hy
  rw [mem_intL1Ball_iff] at hy
  by_cases hzero : ∀ i : Fin R, y i = 0
  · exact ⟨(y, none), ⟨by rw [mem_intL1Ball_iff]; simp [hzero], trivial⟩, rfl⟩
  · push Not at hzero
    obtain ⟨i, hi⟩ := hzero
    set b : Bool := decide (0 < y i)
    set x : Fin R → ℤ := Function.update y i (if 0 < y i then y i - 1 else y i + 1)
    refine ⟨(x, some (i, b)), ⟨?_, trivial⟩, funext fun j ↦ ?_⟩
    · rw [mem_intL1Ball_iff]; dsimp only
      have hx_eq : ∑ j ∈ Finset.univ.erase i, |x j| = ∑ j ∈ Finset.univ.erase i, |y j| :=
        Finset.sum_congr rfl fun j hj ↦ by simp [x, Finset.ne_of_mem_erase hj]
      have hxi : |x i| + 1 = |y i| := by
        simp only [x, Function.update_self]
        split_ifs with hp
        · rw [abs_of_nonneg (by omega), abs_of_pos hp]; omega
        · rw [abs_of_nonpos (by omega), abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hi)]; omega
      have hsum : ∑ j : Fin R, |x j| + 1 = ∑ j : Fin R, |y j| := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; linarith
      push_cast at hy; linarith
    · by_cases hp : 0 < y i <;> by_cases hji : j = i <;> simp [intL1Step, b, x, hp, hji]

/-- Finiteness of the discrete integer $\ell_1$-ball `intL1Ball R K`. -/
theorem finite_intL1Ball (R K : ℕ) : (intL1Ball R K).Finite := by
  induction K with
  | zero => rw [intL1Ball_zero_eq]; exact Set.finite_singleton 0
  | succ K ih =>
    exact ((ih.prod Set.finite_univ).image intL1Step).subset (intL1Ball_succ_subset_image R K)

/-- Sharp coordinate-step lattice count $|B_{\ell_1}^R(K)| \le (2 R + 1)^K$. -/
theorem ncard_intL1Ball_le_pow (R K : ℕ) :
    (intL1Ball R K).ncard ≤ (2 * R + 1) ^ K := by
  induction K with
  | zero => rw [intL1Ball_zero_eq, Set.ncard_singleton, pow_zero]
  | succ K ih =>
    have hfin_prod : (intL1Ball R K ×ˢ (Set.univ : Set (Option (Fin R × Bool)))).Finite :=
      (finite_intL1Ball R K).prod Set.finite_univ
    have hcard_opt : (Set.univ : Set (Option (Fin R × Bool))).ncard = 2 * R + 1 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp [mul_comm]
    calc (intL1Ball R (K + 1)).ncard
      _ ≤ (intL1Step '' (intL1Ball R K ×ˢ Set.univ)).ncard :=
          Set.ncard_le_ncard (intL1Ball_succ_subset_image R K) (hfin_prod.image intL1Step)
      _ ≤ (intL1Ball R K).ncard * (2 * R + 1) := by
          simpa [Set.ncard_prod, hcard_opt] using Set.ncard_image_le hfin_prod
      _ ≤ (2 * R + 1) ^ (K + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

/-- Universal integer $\ell_1$-ball lattice count bound
$|B_{\ell_1}^R(K)| \le 2 \, (2 (R + K))^K$. -/
theorem ncard_intL1Ball_le (R K : ℕ) :
    (intL1Ball R K).ncard ≤ 2 * (2 * (R + K)) ^ K := by
  rcases K with _ | K
  · exact (ncard_intL1Ball_le_pow R 0).trans (by norm_num)
  · exact (ncard_intL1Ball_le_pow R (K + 1)).trans
      ((Nat.pow_le_pow_left (by omega) (K + 1)).trans (Nat.le_mul_of_pos_left _ (by omega)))

/-- Integer $\ell_1$-ball lattice count bound $|B_{\ell_1}^R(K)| \le 2 \, (2 (R + K - 1))^K$ for
positive dimension $1 \le R$. -/
theorem ncard_intL1Ball_le_pred {R : ℕ} (hR : 1 ≤ R) (K : ℕ) :
    (intL1Ball R K).ncard ≤ 2 * (2 * (R + K - 1)) ^ K := by
  rcases K with _ | _ | K
  · exact (ncard_intL1Ball_le_pow R 0).trans (by norm_num)
  · calc (intL1Ball R 1).ncard ≤ 2 * R + 1 := by simpa using ncard_intL1Ball_le_pow R 1
      _ ≤ 2 * (2 * (R + 1 - 1)) ^ 1 := by simp only [Nat.add_sub_cancel, pow_one]; omega
  · exact (ncard_intL1Ball_le_pow R (K + 2)).trans
      ((Nat.pow_le_pow_left (by omega) (K + 2)).trans (Nat.le_mul_of_pos_left _ (by omega)))

private def edgeEquiv (N : ℕ) :
    (Fin (N - 1) × Fin N) ⊕ (Fin N × Fin (N - 1)) ≃ Fin (2 * ((N - 1) * N)) :=
  ((Equiv.refl (Fin (N - 1) × Fin N)).sumCongr (Equiv.prodComm (Fin N) (Fin (N - 1)))).trans
    ((finProdFinEquiv.sumCongr finProdFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by ring))))

private def intGradRaw {N : ℕ} (z : Grid N → ℤ) :
    (Fin (N - 1) × Fin N) ⊕ (Fin N × Fin (N - 1)) → ℤ
  | Sum.inl (i, j) => z (⟨i.1 + 1, by omega⟩, j) - z (⟨i.1, by omega⟩, j)
  | Sum.inr (i, j) => z (i, ⟨j.1 + 1, by omega⟩) - z (i, ⟨j.1, by omega⟩)

private def intGradVec {N : ℕ} (z : Grid N → ℤ) : Fin (2 * ((N - 1) * N)) → ℤ :=
  fun e ↦ intGradRaw z ((edgeEquiv N).symm e)

private lemma sum_fin_eq_sum_range_dite {m : ℕ} (g : (i : ℕ) → i < m → ℝ) :
    (∑ x : Fin m, g x.1 x.2) = ∑ i ∈ Finset.range m, if h : i < m then g i h else 0 :=
  Finset.sum_bij (fun (x : Fin m) _ ↦ x.1) (fun x _ ↦ Finset.mem_range.mpr x.2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ by simp [x.2])

private lemma sum_abs_intGradVec {N : ℕ} (z : Grid N → ℤ) :
    ((∑ e : Fin (2 * ((N - 1) * N)), |intGradVec z e| : ℤ) : ℝ) =
      discreteTV (fun k ↦ (z k : ℝ)) := by
  have hsum : ∑ e : Fin (2 * ((N - 1) * N)), |intGradVec z e| =
      ∑ x : (Fin (N - 1) × Fin N) ⊕ (Fin N × Fin (N - 1)), |intGradRaw z x| := by
    simpa [intGradVec] using (Equiv.sum_comp (edgeEquiv N).symm fun x ↦ |intGradRaw z x|)
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, discreteTV_def]
  push_cast
  congr 1
  · trans ∑ x : Fin (N - 1), ∑ j : Fin N,
        |(z (⟨x.1 + 1, by omega⟩, j) : ℝ) - (z (⟨x.1, by omega⟩, j) : ℝ)|
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [intGradRaw]
    · rw [sum_fin_eq_sum_range_dite fun i hi ↦ ∑ j : Fin N,
          |(z (⟨i + 1, by omega⟩, j) : ℝ) - (z (⟨i, by omega⟩, j) : ℝ)|]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : i < N - 1 := Finset.mem_range.mp hi
      have hi2 : i + 1 < N := by omega
      simp [hi1, hi2]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ y : Fin (N - 1), |(z (i, ⟨y.1 + 1, by omega⟩) : ℝ) - (z (i, ⟨y.1, by omega⟩) : ℝ)|
    · exact Finset.sum_congr rfl fun _ _ ↦ by simp [intGradRaw]
    · rw [sum_fin_eq_sum_range_dite fun j hj ↦
          |(z (i, ⟨j + 1, by omega⟩) : ℝ) - (z (i, ⟨j, by omega⟩) : ℝ)|]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j < N - 1 := Finset.mem_range.mp hj
      have hj2 : j + 1 < N := by omega
      simp [hj1, hj2]

private lemma encode_intGrid_injective {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (fun z : Grid N → ℤ ↦ (z (⟨0, hN⟩, ⟨0, hN⟩), intGradVec z)) := by
  intro z₁ z₂ h
  rcases Prod.mk.inj h with ⟨h00, hgrad⟩
  have hraw : intGradRaw z₁ = intGradRaw z₂ :=
    funext fun x ↦ by simpa [intGradVec] using congrFun hgrad (edgeEquiv N x)
  have hcol0 : ∀ a : ℕ, (ha : a < N) → z₁ (⟨a, ha⟩, ⟨0, hN⟩) = z₂ (⟨a, ha⟩, ⟨0, hN⟩) := by
    intro a; induction a with
    | zero => intro _; exact h00
    | succ a ih =>
      intro ha
      have hedge := congrFun hraw (Sum.inl (⟨a, by omega⟩, ⟨0, hN⟩))
      simp only [intGradRaw] at hedge; linarith [ih (by omega)]
  have hrow : ∀ (i : Fin N) (b : ℕ) (hb : b < N), z₁ (i, ⟨b, hb⟩) = z₂ (i, ⟨b, hb⟩) := by
    intro i b; induction b with
    | zero => intro _; exact hcol0 i.1 i.2
    | succ b ih =>
      intro hb
      have hedge := congrFun hraw (Sum.inr (i, ⟨b, by omega⟩))
      simp only [intGradRaw] at hedge; linarith [ih (by omega)]
  ext ⟨i, j⟩; exact hrow i j.1 j.2

private def quantIntLattice (N κ K : ℕ) : Set (Grid N → ℤ) :=
  {z | (∀ k : Grid N, |z k| ≤ (κ : ℤ)) ∧ intGradVec z ∈ intL1Ball (2 * ((N - 1) * N)) K}

private lemma finite_abs_le_int (κ : ℕ) :
    ({z : ℤ | |z| ≤ (κ : ℤ)}).Finite ∧ ({z : ℤ | |z| ≤ (κ : ℤ)}).ncard ≤ 2 * κ + 1 := by
  set f : Fin (2 * κ + 1) → ℤ := fun i ↦ (i.1 : ℤ) - (κ : ℤ)
  have hsub : {z : ℤ | |z| ≤ (κ : ℤ)} ⊆ f '' Set.univ := fun z hz ↦ by
    rcases abs_le.mp (Set.mem_ofPred.mp hz) with ⟨hlb, hub⟩
    exact ⟨⟨(z + (κ : ℤ)).toNat, by omega⟩, trivial, by dsimp [f]; omega⟩
  refine ⟨(Set.finite_univ.image f).subset hsub, ?_⟩
  calc ({z : ℤ | |z| ≤ (κ : ℤ)}).ncard
    _ ≤ (Set.univ : Set (Fin (2 * κ + 1))).ncard :=
        (Set.ncard_le_ncard hsub (Set.finite_univ.image f)).trans
          (Set.ncard_image_le Set.finite_univ)
    _ = 2 * κ + 1 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp

private lemma finite_and_ncard_quantIntLattice {N : ℕ} (hN : 1 ≤ N) (κ K : ℕ) :
    (quantIntLattice N κ K).Finite ∧
      (quantIntLattice N κ K).ncard ≤
        (2 * κ + 1) * (intL1Ball (2 * ((N - 1) * N)) K).ncard := by
  set enc : (Grid N → ℤ) → ℤ × (Fin (2 * ((N - 1) * N)) → ℤ) :=
    fun z ↦ (z (⟨0, hN⟩, ⟨0, hN⟩), intGradVec z)
  have hinj : Function.Injective enc := encode_intGrid_injective hN
  set T : Set (ℤ × (Fin (2 * ((N - 1) * N)) → ℤ)) :=
    {z : ℤ | |z| ≤ (κ : ℤ)} ×ˢ intL1Ball (2 * ((N - 1) * N)) K
  obtain ⟨hfin_box, hcard_box⟩ := finite_abs_le_int κ
  have hfin_T : T.Finite := hfin_box.prod (finite_intL1Ball _ K)
  have hsub : enc '' quantIntLattice N κ K ⊆ T := by rintro _ ⟨z, hz, rfl⟩; exact ⟨hz.1 _, hz.2⟩
  refine ⟨(hfin_T.subset hsub).of_finite_image hinj.injOn, ?_⟩
  calc (quantIntLattice N κ K).ncard
    _ ≤ T.ncard :=
        (Set.ncard_image_of_injective _ hinj).symm.trans_le (Set.ncard_le_ncard hsub hfin_T)
    _ ≤ (2 * κ + 1) * (intL1Ball (2 * ((N - 1) * N)) K).ncard := by
        rw [Set.ncard_prod]; exact Nat.mul_le_mul_right _ hcard_box

private lemma int_ceil_eq_nat_ceil {x : ℝ} (hx : 0 ≤ x) : ⌈x⌉ = (⌈x⌉₊ : ℤ) := by
  apply le_antisymm (Int.ceil_le.mpr (Nat.le_ceil x))
  have hnn : 0 ≤ ⌈x⌉ := Int.ceil_nonneg hx
  have hle : ⌈x⌉₊ ≤ ⌈x⌉.toNat :=
    Nat.ceil_le.mpr ((Int.le_ceil x).trans_eq (by exact_mod_cast (Int.toNat_of_nonneg hnn).symm))
  omega

/-- Covering number bound for any subset $S \subseteq \widetilde{\mathscr{M}}$ in terms of the
integer $\ell_1$-ball lattice count. -/
theorem coveringNum_subset_relaxedHypothesisSpace_le_ncard {N : ℕ} (hN : 1 ≤ N)
    {tvBound M r : ℝ} (htv : 0 ≤ tvBound) (hM : 0 ≤ M) (hr : 0 < r)
    {S : Set (Grid N → ℝ)} (hS : S ⊆ RelaxedHypothesisSpace tvBound M) :
    coveringNum S r ≤
      (((2 * ⌈2 * M / r⌉₊ + 1) *
        (intL1Ball (2 * ((N - 1) * N)) ⌈2 * tvBound / r⌉₊).ncard : ℕ) : ℕ∞) := by
  classical
  set κ : ℕ := ⌈2 * M / r⌉₊; set K : ℕ := ⌈2 * tvBound / r⌉₊
  have hr2 : 0 < r / 2 := half_pos hr
  set ZUsed : Set (Grid N → ℤ) :=
    {z ∈ quantIntLattice N κ K | ∃ u ∈ S, gridLinfNorm (u - fun k ↦ (z k : ℝ) * (r / 2)) ≤ r / 2}
  obtain ⟨hfin_lat, hcard_lat⟩ := finite_and_ncard_quantIntLattice hN κ K
  have hsub_lat : ZUsed ⊆ quantIntLattice N κ K := fun _ hz ↦ hz.1
  have hfin_used : ZUsed.Finite := hfin_lat.subset hsub_lat
  set pick : ZUsed → Grid N → ℝ := fun z ↦ z.2.2.choose
  set C : Set (Grid N → ℝ) := pick '' Set.univ
  have hC_sub : C ⊆ S := by rintro _ ⟨z, -, rfl⟩; exact z.2.2.choose_spec.1
  have hC_cover : Metric.IsCover (Real.toNNReal r) S C := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]; intro u hu
    obtain ⟨hu_tv, hu_inf⟩ := mem_relaxedHypothesisSpace_iff.mp (hS hu)
    obtain ⟨q, hq_mem, huq_dist, hq_tv⟩ := exists_quantized_tv_le hr hM hu_inf
    set z : Grid N → ℤ := fun k ↦ (hq_mem k).choose
    have hq_def : q = fun k ↦ (z k : ℝ) * (r / 2) := funext fun k ↦ (hq_mem k).choose_spec.2
    have hz_bound : ∀ k : Grid N, |z k| ≤ (κ : ℤ) := fun k ↦
      int_ceil_eq_nat_ceil (div_nonneg (mul_nonneg zero_le_two hM) hr.le) ▸ (hq_mem k).choose_spec.1
    have hq_eq : q = fun k ↦ (r / 2) * (z k : ℝ) := hq_def.trans (funext fun _ ↦ by ring)
    have hz_tv : intGradVec z ∈ intL1Ball (2 * ((N - 1) * N)) K := by
      rw [mem_intL1Ball_iff]
      have hK_ceil : ⌈2 * tvBound / r⌉ = (K : ℤ) :=
        int_ceil_eq_nat_ceil (div_nonneg (mul_nonneg zero_le_two htv) hr.le)
      have hmul : (r / 2) * discreteTV (fun k ↦ (z k : ℝ)) ≤ tvBound := by
        rw [← discreteTV_const_mul (r / 2) hr2.le, ← hq_eq]; exact hq_tv.trans hu_tv
      have hreal_tv : discreteTV (fun k ↦ (z k : ℝ)) ≤ ((K : ℤ) : ℝ) :=
        hK_ceil ▸ (((le_div_iff₀' hr2).mpr hmul).trans_eq (by ring)).trans (Int.le_ceil _)
      exact_mod_cast (sum_abs_intGradVec z).trans_le hreal_tv
    have hz_used : z ∈ ZUsed := ⟨⟨hz_bound, hz_tv⟩, u, hu, hq_def ▸ huq_dist⟩
    refine Set.mem_iUnion₂.mpr ⟨pick ⟨z, hz_used⟩, ⟨⟨z, hz_used⟩, trivial, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal r hr.le, dist_eq_norm]
    have h1 : ‖u - (fun k ↦ (z k : ℝ) * (r / 2))‖ ≤ r / 2 := by
      rw [← gridLinfNorm_def, ← hq_def]; exact huq_dist
    have h2 : ‖pick ⟨z, hz_used⟩ - (fun k ↦ (z k : ℝ) * (r / 2))‖ ≤ r / 2 := by
      rw [← gridLinfNorm_def]; exact (⟨z, hz_used⟩ : ZUsed).2.2.choose_spec.2
    rw [show u - pick ⟨z, hz_used⟩ = (u - fun k ↦ (z k : ℝ) * (r / 2)) -
      (pick ⟨z, hz_used⟩ - fun k ↦ (z k : ℝ) * (r / 2)) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [coveringNum_def]
  have : Finite ZUsed := hfin_used.to_subtype
  have hfin_C : C.Finite := Set.finite_univ.image pick
  calc Metric.coveringNumber (Real.toNNReal r) S
    _ ≤ (C.ncard : ℕ∞) :=
        (hC_cover.coveringNumber_le_encard hC_sub).trans_eq hfin_C.cast_ncard_eq.symm
    _ ≤ (ZUsed.ncard : ℕ∞) := by
        exact_mod_cast (Set.ncard_image_le Set.finite_univ).trans
          (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
    _ ≤ ((quantIntLattice N κ K).ncard : ℕ∞) := by
        exact_mod_cast Set.ncard_le_ncard hsub_lat hfin_lat
    _ ≤ (((2 * κ + 1) * (intL1Ball (2 * ((N - 1) * N)) K).ncard : ℕ) : ℕ∞) := by
        exact_mod_cast hcard_lat

/-- Sharp power covering bound for any subset $S \subseteq \widetilde{\mathscr{M}}$:
$\mathcal{N}(S, r) \le (2 \lceil 2M/r \rceil + 1)
(4 N^2)^{\lceil 2 \cdot \mathrm{tvBound} / r \rceil}$. -/
theorem coveringNum_subset_relaxedHypothesisSpace_le_pow {N : ℕ} (hN : 1 ≤ N)
    {tvBound M r : ℝ} (htv : 0 ≤ tvBound) (hM : 0 ≤ M) (hr : 0 < r)
    {S : Set (Grid N → ℝ)} (hS : S ⊆ RelaxedHypothesisSpace tvBound M) :
    coveringNum S r ≤
      (((2 * ⌈2 * M / r⌉₊ + 1) * (4 * N ^ 2) ^ ⌈2 * tvBound / r⌉₊ : ℕ) : ℕ∞) := by
  refine (coveringNum_subset_relaxedHypothesisSpace_le_ncard hN htv hM hr hS).trans ?_
  have hbase : 2 * (2 * ((N - 1) * N)) + 1 ≤ 4 * N ^ 2 := by
    cases N with
    | zero => omega
    | succ n => simp only [Nat.add_sub_cancel]; nlinarith
  exact_mod_cast Nat.mul_le_mul_left _
    ((ncard_intL1Ball_le_pow _ _).trans (Nat.pow_le_pow_left hbase _))

/-- Covering number reduction for `RelaxedHypothesisSpace`:
$\mathcal{N}(\widetilde{\mathscr{M}}, r) \le (4 \lceil 2M/r \rceil + 2)
[2 (2 N^2 + \lceil 2 \cdot \mathrm{tvBound} / r \rceil)]^{\lceil 2 \cdot \mathrm{tvBound} / r
\rceil}$. -/
theorem coveringNum_relaxedHypothesisSpace_le {N : ℕ} (hN : 1 ≤ N)
    {tvBound M r : ℝ} (htv : 0 ≤ tvBound) (hM : 0 ≤ M) (hr : 0 < r) :
    coveringNum (RelaxedHypothesisSpace (N := N) tvBound M) r ≤
      (((4 * ⌈2 * M / r⌉₊ + 2) *
        (2 * (2 * N ^ 2 + ⌈2 * tvBound / r⌉₊)) ^ ⌈2 * tvBound / r⌉₊ : ℕ) : ℕ∞) := by
  refine (coveringNum_subset_relaxedHypothesisSpace_le_ncard hN htv hM hr Set.Subset.rfl).trans ?_
  set κ : ℕ := ⌈2 * M / r⌉₊; set K : ℕ := ⌈2 * tvBound / r⌉₊
  have hR_le : 2 * ((N - 1) * N) ≤ 2 * N ^ 2 := by
    simpa [sq] using Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right N (Nat.sub_le N 1))
  have hball : (intL1Ball (2 * ((N - 1) * N)) K).ncard ≤ 2 * (2 * (2 * N ^ 2 + K)) ^ K :=
    (ncard_intL1Ball_le _ K).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) K))
  exact_mod_cast (Nat.mul_le_mul_left (2 * κ + 1) hball).trans_eq (by ring)

/-! ### 3. Wavelet Relaxation and Logarithmic Covering Number Bound -/

/-- Explicit prefactor $C_a$ for the logarithmic $\ell_\infty$ covering number bound, guarded on
small $M$ and $C_{\mathbf{W}} C_{\mathbf{f}}$ via $\max\{M, 1\}$ and
$\max\{C_{\mathbf{W}} C_{\mathbf{f}}, 1\}$. -/
def theorem4Const (a β CW Cf M : ℝ) : ℝ :=
  20 * max M 1 * (4 * a + max (1 - β) 1) * max (CW * Cf) 1 * (1 + max (CW * Cf) 1)

theorem theorem4Const_def (a β CW Cf M : ℝ) :
    theorem4Const a β CW Cf M =
      20 * max M 1 * (4 * a + max (1 - β) 1) *
        max (CW * Cf) 1 * (1 + max (CW * Cf) 1) := by rfl

/-- When $1 \le M$ and $1 \le C_{\mathbf{W}} C_{\mathbf{f}}$, `theorem4Const` simplifies to
$20 M (4a + \max\{1 - \beta, 1\}) C_{\mathbf{W}} C_{\mathbf{f}}
(1 + C_{\mathbf{W}} C_{\mathbf{f}})$. -/
theorem theorem4Const_eq_paper_of_one_le {a β CW Cf M : ℝ}
    (hM : 1 ≤ M) (hCWf : 1 ≤ CW * Cf) :
    theorem4Const a β CW Cf M =
      20 * M * (4 * a + max (1 - β) 1) * CW * Cf * (1 + CW * Cf) := by
  rw [theorem4Const_def, max_eq_left hM, max_eq_left hCWf]; ring

/-- Under `AssumptionA2`, the unweighted wavelet $\ell_1$-norm is bounded above by
$|\boldsymbol{\Omega}|^{\max\{-\beta, 0\} / 2}
\|\boldsymbol{\lambda} \cdot \mathbf{W}\mathbf{u}\|_1$. -/
theorem waveletL1Norm_le_of_assumptionA2 {r N : ℕ} (hN : 1 ≤ N)
    {a : BandIdx r → Filter2D} {L : ℕ} {β : ℝ}
    {lam : ℕ → BandIdx r → Grid N → ℝ} {Υ : ℕ → BandIdx r → Grid N → ℕ}
    (hA2 : AssumptionA2 L β lam Υ) (u : Grid N → ℝ) :
    waveletL1Norm a L u ≤
      (N ^ 2 : ℝ) ^ (max (-β) 0 / 2) * weightedWaveletL1Norm a L lam u := by
  rw [waveletL1Norm_def, weightedWaveletL1Norm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  obtain ⟨hlam, hΥ⟩ := (assumptionA2_iff L β lam Υ).mp hA2 l hl α (Finset.mem_filter.mp hα).2 k
  have hN2_pos : (0 : ℝ) < (N ^ 2 : ℝ) := by positivity
  have hexp : -(β * (Υ l α k : ℝ)) ≤ max (-β) 0 / 2 * Real.logb 2 (N ^ 2 : ℝ) := by
    calc -(β * (Υ l α k : ℝ))
      _ ≤ max (-β) 0 * (Υ l α k : ℝ) :=
          (by ring : -(β * (Υ l α k : ℝ)) = (-β) * (Υ l α k : ℝ)).trans_le
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      _ ≤ max (-β) 0 / 2 * Real.logb 2 (N ^ 2 : ℝ) :=
          (mul_le_mul_of_nonneg_left hΥ (le_max_right _ _)).trans_eq (by ring)
  have hpow2 : (2 : ℝ) ^ (-(β * (Υ l α k : ℝ))) ≤ (N ^ 2 : ℝ) ^ (max (-β) 0 / 2) :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq
      (by rw [mul_comm, Real.rpow_mul zero_le_two,
        Real.rpow_logb zero_lt_two (by norm_num) hN2_pos])
  have hbound : 1 ≤ (N ^ 2 : ℝ) ^ (max (-β) 0 / 2) * lam l α k := by
    rw [hlam]
    calc (1 : ℝ) = (2 : ℝ) ^ (-(β * (Υ l α k : ℝ))) * (2 : ℝ) ^ (β * (Υ l α k : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
      _ ≤ (N ^ 2 : ℝ) ^ (max (-β) 0 / 2) * (2 : ℝ) ^ (β * (Υ l α k : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg zero_le_two _)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hbound (abs_nonneg _)

/-- Inclusion of the weighted wavelet $\ell_1$-sublevel box into the total-variation-bounded
relaxed hypothesis space `RelaxedHypothesisSpace`. -/
theorem subset_relaxedHypothesisSpace_of_tv_le {r N : ℕ} (hN : 1 ≤ N)
    {a : BandIdx r → Filter2D} {L : ℕ} {β CW Cf M : ℝ}
    {lam : ℕ → BandIdx r → Grid N → ℝ} {Υ : ℕ → BandIdx r → Grid N → ℕ}
    {f : Grid N → ℝ} (hM : 0 ≤ M) (hCW : 0 ≤ CW)
    (hTV : ∀ u : Grid N → ℝ, discreteTV u ≤ CW * waveletL1Norm a L u)
    (hA2 : AssumptionA2 L β lam Υ)
    (hf : weightedWaveletL1Norm a L lam f ≤ Cf * (N : ℝ)) :
    {u : Grid N → ℝ |
      weightedWaveletL1Norm a L lam u ≤ weightedWaveletL1Norm a L lam f ∧
        ∀ k : Grid N, u k ∈ Set.Icc 0 M} ⊆
      RelaxedHypothesisSpace (CW * Cf * (N ^ 2 : ℝ) ^ (max (1 - β) 1 / 2)) M := by
  rintro u ⟨hu_wav, hu_box⟩
  rw [mem_relaxedHypothesisSpace_iff]
  refine ⟨?_, gridLinfNorm_le_of_mem_box hM hu_box⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2_pos : (0 : ℝ) < (N ^ 2 : ℝ) := by positivity
  have hCfN : Cf * (N : ℝ) = Cf * (N ^ 2 : ℝ) ^ (1 / 2 : ℝ) := by
    congr 1; rw [show (N ^ 2 : ℝ) = (N : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hexp_eq : max (-β) 0 / 2 + 1 / 2 = max (1 - β) 1 / 2 := by
    rcases le_total (-β) 0 with hβ | hβ
    · rw [max_eq_right hβ, max_eq_right (by linarith : 1 - β ≤ 1)]; ring
    · rw [max_eq_left hβ, max_eq_left (by linarith : 1 ≤ 1 - β)]; ring
  calc discreteTV u
    _ ≤ CW * ((N ^ 2 : ℝ) ^ (max (-β) 0 / 2) * (Cf * (N : ℝ))) :=
        (hTV u).trans ((mul_le_mul_of_nonneg_left (waveletL1Norm_le_of_assumptionA2 hN hA2 u)
          hCW).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hu_wav.trans hf) (Real.rpow_nonneg hN2_pos.le _)) hCW))
    _ = CW * Cf * (N ^ 2 : ℝ) ^ (max (1 - β) 1 / 2) := by
        rw [hCfN, ← hexp_eq, Real.rpow_add hN2_pos]; ring

/-- Logarithmic $\ell_\infty$ covering number bound for any subset $S \subseteq
\widetilde{\mathscr{M}}$ at any positive radius $r > 0$. -/
theorem log_coveringNum_subset_relaxedHypothesisSpace_le {N : ℕ} (hN : 2 ≤ N)
    {a β CW Cf M r : ℝ} (ha : 1 ≤ a) (hM : 0 < M) (hr : 0 < r)
    (hCW : 1 ≤ CW) (hCf : 0 ≤ Cf)
    {S : Set (Grid N → ℝ)}
    (hS : S ⊆ RelaxedHypothesisSpace (CW * Cf * (N ^ 2 : ℝ) ^ (max (1 - β) 1 / 2)) M) :
    Real.log ((coveringNum S r : ℝ≥0∞).toReal) ≤
      theorem4Const a β CW Cf M * (N ^ 2 : ℝ) ^ (max (1 - β) 1 / 2) / r *
        Real.logb 2 (N ^ 2 : ℝ) := by
  set b : ℝ := max (1 - β) 1; set M₁ : ℝ := max M 1
  set D : ℝ := max (CW * Cf) 1; set Ω : ℝ := (N ^ 2 : ℝ)
  have hb1 : 1 ≤ b := le_max_right _ _; have hM₁ : 1 ≤ M₁ := le_max_right _ _
  have hD1 : 1 ≤ D := le_max_right _ _
  have hΩ4 : (4 : ℝ) ≤ Ω := by dsimp [Ω]; exact_mod_cast (show 4 ≤ N ^ 2 by nlinarith)
  have hΩb_ge2 : (2 : ℝ) ≤ Ω ^ (b / 2) := by
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ Ω ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hΩ4 (by positivity)
      _ ≤ Ω ^ (b / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlogb_ge2 : 2 ≤ Real.logb 2 Ω :=
    (Real.logb_rpow zero_lt_two (by norm_num)).symm.trans_le
      (Real.logb_le_logb_of_le one_lt_two (by positivity) (by norm_num; exact hΩ4))
  have hrhs_nonneg : 0 ≤ theorem4Const a β CW Cf M * Ω ^ (b / 2) / r * Real.logb 2 Ω := by
    rw [theorem4Const_def]
    have : 0 ≤ 4 * a + b := by linarith
    have : 0 ≤ Ω ^ (b / 2) := by linarith
    have : 0 ≤ Real.logb 2 Ω := by linarith
    positivity
  by_cases hS_emp : S = ∅
  · subst hS_emp; simp [coveringNum_def, hrhs_nonneg]
  · obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hS_emp
    by_cases hr_big : 2 * M ≤ r
    · have hediam : Metric.ediam S ≤ Real.toNNReal r := by
        refine Metric.ediam_le_of_forall_dist_le fun u hu v hv ↦ ?_
        have huM : ‖u‖ ≤ M := by
          rw [← gridLinfNorm_def]; exact (mem_relaxedHypothesisSpace_iff.mp (hS hu)).2
        have hvM : ‖v‖ ≤ M := by
          rw [← gridLinfNorm_def]; exact (mem_relaxedHypothesisSpace_iff.mp (hS hv)).2
        simpa [Real.coe_toNNReal r hr.le, dist_eq_norm] using
          (norm_sub_le u v).trans (by linarith)
      have hle1 : coveringNum S r ≤ 1 := by
        rw [coveringNum_def]; exact Metric.coveringNumber_le_one_of_ediam_le hediam
      have hpos : 0 < coveringNum S r := by
        rw [coveringNum_def, Metric.coveringNumber_pos_iff]; exact ⟨u₀, hu₀⟩
      rw [le_antisymm hle1 (Order.one_le_iff_pos.mpr hpos)]; simpa using hrhs_nonneg
    · push Not at hr_big
      set tvBound : ℝ := CW * Cf * Ω ^ (b / 2)
      have htv_nn : 0 ≤ tvBound := by
        (have : 0 ≤ CW := by linarith); (have : 0 ≤ Ω ^ (b / 2) := by linarith); positivity
      have hcov_nat := coveringNum_subset_relaxedHypothesisSpace_le_pow
        (by omega : 1 ≤ N) htv_nn hM.le hr hS
      set B_nat : ℕ := (2 * ⌈2 * M / r⌉₊ + 1) * (4 * N ^ 2) ^ ⌈2 * tvBound / r⌉₊
      have hcov_enn : (coveringNum S r : ℝ≥0∞) ≤ (B_nat : ℝ≥0∞) :=
        (ENat.toENNReal_le.mpr hcov_nat).trans_eq (ENat.toENNReal_coe B_nat)
      have hpos_cov : 0 < coveringNum S r := by
        rw [coveringNum_def, Metric.coveringNumber_pos_iff]; exact ⟨u₀, hu₀⟩
      have htoReal_pos : 0 < (coveringNum S r : ℝ≥0∞).toReal :=
        ENNReal.toReal_pos (ne_of_gt (by exact_mod_cast hpos_cov))
          (ne_of_lt (lt_of_le_of_lt hcov_enn (ENNReal.natCast_lt_top B_nat)))
      have htoReal_le : (coveringNum S r : ℝ≥0∞).toReal ≤ (B_nat : ℝ) :=
        (ENNReal.toReal_mono (ENNReal.natCast_ne_top B_nat) hcov_enn).trans_eq
          (ENNReal.toReal_natCast B_nat)
      have hlog_split : Real.log ((coveringNum S r : ℝ≥0∞).toReal) ≤
          Real.log (2 * (⌈2 * M / r⌉₊ : ℝ) + 1) +
            (⌈2 * tvBound / r⌉₊ : ℝ) * Real.log (4 * Ω) := by
        have hpos1 : (0 : ℝ) < 2 * (⌈2 * M / r⌉₊ : ℝ) + 1 := by positivity
        have hpos2 : (0 : ℝ) < (4 * Ω) ^ ⌈2 * tvBound / r⌉₊ := by positivity
        calc Real.log ((coveringNum S r : ℝ≥0∞).toReal)
          _ ≤ Real.log (B_nat : ℝ) := Real.log_le_log htoReal_pos htoReal_le
          _ = Real.log ((2 * (⌈2 * M / r⌉₊ : ℝ) + 1) * (4 * Ω) ^ ⌈2 * tvBound / r⌉₊) := by
              congr 1; dsimp [B_nat, Ω]; push_cast; ring
          _ = Real.log (2 * (⌈2 * M / r⌉₊ : ℝ) + 1) +
                (⌈2 * tvBound / r⌉₊ : ℝ) * Real.log (4 * Ω) := by
              rw [Real.log_mul hpos1.ne' hpos2.ne', Real.log_pow]
      have hr_lt_2M₁ : r < 2 * M₁ :=
        hr_big.trans_le (mul_le_mul_of_nonneg_left (le_max_left M 1) zero_le_two)
      have hκ_ub : 2 * (⌈2 * M / r⌉₊ : ℝ) + 1 ≤ 10 * M₁ / r := by
        rw [le_div_iff₀ hr]
        have hceil := mul_lt_mul_of_pos_right
          (Nat.ceil_lt_add_one (div_nonneg (by positivity : 0 ≤ 2 * M) hr.le)) hr
        rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at hceil
        linarith [le_max_left M 1]
      have hterm1 : Real.log (2 * (⌈2 * M / r⌉₊ : ℝ) + 1) ≤ 10 * M₁ / r :=
        ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)).trans hκ_ub
      have hK_ub : (⌈2 * tvBound / r⌉₊ : ℝ) ≤ 4 * M₁ * D * Ω ^ (b / 2) / r := by
        rw [le_div_iff₀ hr]
        have hceil := mul_lt_mul_of_pos_right
          (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg zero_le_two htv_nn) hr.le)) hr
        rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at hceil
        have htvD : tvBound ≤ D * Ω ^ (b / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left (CW * Cf) 1) (by linarith)
        have hDΩ_ge1 : 1 ≤ D * Ω ^ (b / 2) := by nlinarith
        nlinarith
      have hlog4Ω : Real.log (4 * Ω) ≤ 2 * Real.logb 2 Ω := by
        have hlog2_le1 : Real.log 2 ≤ 1 :=
          (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
        have hlogb_def : Real.log Ω = Real.log 2 * Real.logb 2 Ω := by
          rw [Real.logb, mul_div_cancel₀ _ (ne_of_gt (Real.log_pos one_lt_two))]
        calc Real.log (4 * Ω)
          _ ≤ Real.log (Ω ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
          _ = 2 * Real.log 2 * Real.logb 2 Ω := by rw [Real.log_pow, hlogb_def]; ring
          _ ≤ 2 * 1 * Real.logb 2 Ω := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          _ = 2 * Real.logb 2 Ω := by ring
      have hterm2 : (⌈2 * tvBound / r⌉₊ : ℝ) * Real.log (4 * Ω) ≤
          8 * M₁ * D * Ω ^ (b / 2) / r * Real.logb 2 Ω :=
        (mul_le_mul hK_ub hlog4Ω (Real.log_nonneg (by linarith)) (by positivity)).trans_eq
          (by ring)
      have hterm1_scale : 10 * M₁ / r ≤ 5 * M₁ * D * Ω ^ (b / 2) / r * Real.logb 2 Ω := by
        have hprod1 : (4 : ℝ) ≤ Ω ^ (b / 2) * Real.logb 2 Ω := by nlinarith
        have h4 : (2 : ℝ) ≤ D * (Ω ^ (b / 2) * Real.logb 2 Ω) := by nlinarith
        exact (by ring : 10 * M₁ / r = (5 * M₁ / r) * 2).trans_le
          ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring))
      have hcoef : 13 * M₁ * D ≤ theorem4Const a β CW Cf M := by
        rw [theorem4Const_def]
        have hab1D : 10 ≤ (4 * a + b) * (1 + D) := by nlinarith
        exact (by nlinarith [show 0 ≤ M₁ * D by positivity] :
          13 * M₁ * D ≤ 20 * (M₁ * D) * 10).trans
          ((mul_le_mul_of_nonneg_left hab1D (by positivity)).trans_eq (by ring))
      calc Real.log ((coveringNum S r : ℝ≥0∞).toReal)
        _ ≤ 5 * M₁ * D * Ω ^ (b / 2) / r * Real.logb 2 Ω +
              8 * M₁ * D * Ω ^ (b / 2) / r * Real.logb 2 Ω :=
            hlog_split.trans (add_le_add (hterm1.trans hterm1_scale) hterm2)
        _ = (13 * M₁ * D) * (Ω ^ (b / 2) / r * Real.logb 2 Ω) := by ring
        _ ≤ theorem4Const a β CW Cf M * Ω ^ (b / 2) / r * Real.logb 2 Ω :=
            (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans_eq (by ring)

/-! ### 4. Critical Quadratic Threshold and Discrete Restoration Constants -/

/-- Explicit prefactor $\widetilde{c}$ for the high-probability discrete restoration error bound,
guarded on small $C_{\mathbf{W}} C_{\mathbf{f}}$ via $\max\{C_{\mathbf{W}} C_{\mathbf{f}}, 1\}$. -/
noncomputable def theorem2Const (a β CW Cf M σMin CInf : ℝ) : ℝ :=
  (64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
    (4 + 3 * Real.sqrt (5 * (4 * a + max (1 - β) 1) *
      max (CW * Cf) 1 * (1 + max (CW * Cf) 1)))

theorem theorem2Const_def (a β CW Cf M σMin CInf : ℝ) :
    theorem2Const a β CW Cf M σMin CInf =
      (64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
        (4 + 3 * Real.sqrt (5 * (4 * a + max (1 - β) 1) *
          max (CW * Cf) 1 * (1 + max (CW * Cf) 1))) := by rfl

/-- When $1 \le C_{\mathbf{W}} C_{\mathbf{f}}$, `theorem2Const` simplifies to
$\frac{64 C_\infty^2 M^2}{3 \sigma_{\min}^2}
\bigl(4 + 3 \sqrt{5(4a + \max\{1 - \beta, 1\}) C_{\mathbf{W}} C_{\mathbf{f}}
(1 + C_{\mathbf{W}} C_{\mathbf{f}})}\bigr)$. -/
theorem theorem2Const_eq_paper_of_one_le {a β CW Cf M σMin CInf : ℝ}
    (hCWf : 1 ≤ CW * Cf) :
    theorem2Const a β CW Cf M σMin CInf =
      (64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
        (4 + 3 * Real.sqrt (5 * (4 * a + max (1 - β) 1) * CW * Cf * (1 + CW * Cf))) := by
  rw [theorem2Const_def, max_eq_left hCWf]; ring_nf

/-- Admissible exponent threshold $a(M) = \max\{1, 2 M^{-1} - 1\} \ge 1$, depending only on $M$
(and equal to $1$ whenever $1 \le M$). -/
noncomputable def theorem2MinExponent (M : ℝ) : ℝ :=
  max 1 (2 * M⁻¹ - 1)

theorem theorem2MinExponent_def (M : ℝ) :
    theorem2MinExponent M = max 1 (2 * M⁻¹ - 1) := by rfl

/-- The admissible exponent threshold `theorem2MinExponent M` is always at least $1$. -/
theorem one_le_theorem2MinExponent (M : ℝ) : 1 ≤ theorem2MinExponent M :=
  le_max_left 1 _

/-- For $1 \le M$, the admissible exponent threshold `theorem2MinExponent M` equals $1$. -/
theorem theorem2MinExponent_eq_one_of_one_le {M : ℝ} (hM : 1 ≤ M) :
    theorem2MinExponent M = 1 := by
  rw [theorem2MinExponent_def, max_eq_left_iff]; linarith [inv_le_one_of_one_le₀ hM]

/-- Critical threshold $\varepsilon^*$ balancing the covering-number log-factor against the
Bernstein exponential tail at failure probability $|\boldsymbol{\Omega}|^{-1}$. -/
noncomputable def epsilonStar (N m : ℕ) (a β CW Cf M σMin CInf : ℝ) : ℝ :=
  (128 * CInf ^ 2 * M ^ 2 / (3 * (m : ℝ) * σMin ^ 2)) *
    (Real.log (N ^ 2 : ℝ) + Real.sqrt (Real.log (N ^ 2 : ℝ) ^ 2 +
      (45 / 4 : ℝ) * (m : ℝ) * (4 * a + max (1 - β) 1) *
        max (CW * Cf) 1 * (1 + max (CW * Cf) 1) *
        (N ^ 2 : ℝ) ^ (max (1 - β) 1 / 2) * Real.logb 2 (N ^ 2 : ℝ)))

private lemma epsilonStar_pos_and_rate_eq {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m)
    {a β CW Cf M σMin CInf : ℝ} (ha : 1 ≤ a) (hM : 0 < M) (hσ : 0 < σMin) (hCInf : 0 < CInf) :
    let b := max (1 - β) 1; let D := max (CW * Cf) 1; let Ω := (N ^ 2 : ℝ)
    let ε := epsilonStar N m a β CW Cf M σMin CInf
    0 < ε ∧ Real.exp (240 * CInf ^ 2 * M ^ 2 * (4 * a + b) * D * (1 + D) * Ω ^ (b / 2) *
      Real.logb 2 Ω / (σMin ^ 2 * ε) - 3 * (m : ℝ) * σMin ^ 2 * ε / (256 * CInf ^ 2 * M ^ 2)) =
      Ω⁻¹ := by
  intro b D Ω ε
  have hΩ4 : (4 : ℝ) ≤ Ω := by dsimp [Ω]; exact_mod_cast (show 4 ≤ N ^ 2 by nlinarith)
  have hΩ_pos : 0 < Ω := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hb1 : 1 ≤ b := le_max_right _ _
  have hD1 : 1 ≤ D := le_max_right _ _
  have hlogΩ_pos : 0 < Real.log Ω := Real.log_pos (by linarith)
  have hlogb_pos : 0 ≤ Real.logb 2 Ω := Real.logb_nonneg one_lt_two (by linarith)
  set P : ℝ := 240 * CInf ^ 2 * M ^ 2 * (4 * a + b) * D * (1 + D) *
    Ω ^ (b / 2) * Real.logb 2 Ω / σMin ^ 2
  set Q : ℝ := 3 * (m : ℝ) * σMin ^ 2 / (256 * CInf ^ 2 * M ^ 2)
  have hQ_pos : 0 < Q := by positivity
  have hP_nn : 0 ≤ P := by dsimp [P]; (have : 0 ≤ 4 * a + b := by linarith); positivity
  have h4PQ : 4 * P * Q = (45 / 4 : ℝ) * (m : ℝ) * (4 * a + b) * D * (1 + D) *
      Ω ^ (b / 2) * Real.logb 2 Ω := by dsimp [P, Q]; field_simp; ring
  have hpref_eq : 128 * CInf ^ 2 * M ^ 2 / (3 * (m : ℝ) * σMin ^ 2) = (2 * Q)⁻¹ := by
    dsimp [Q]; field_simp; ring
  set rad : ℝ := Real.sqrt (Real.log Ω ^ 2 + 4 * P * Q)
  have hε_eq : ε = (Real.log Ω + rad) / (2 * Q) := by
    change (128 * CInf ^ 2 * M ^ 2 / (3 * (m : ℝ) * σMin ^ 2)) *
      (Real.log Ω + Real.sqrt (Real.log Ω ^ 2 +
        (45 / 4 : ℝ) * (m : ℝ) * (4 * a + b) * D * (1 + D) * Ω ^ (b / 2) * Real.logb 2 Ω)) =
      (Real.log Ω + rad) / (2 * Q)
    rw [hpref_eq, ← h4PQ]; dsimp [rad]; ring
  have hrad_nn : 0 ≤ Real.log Ω ^ 2 + 4 * P * Q := by positivity
  have hε_pos : 0 < ε := by
    rw [hε_eq]; have := Real.sqrt_nonneg (Real.log Ω ^ 2 + 4 * P * Q)
    exact div_pos (by linarith) (by positivity)
  refine ⟨hε_pos, ?_⟩
  have hquad : Q * ε ^ 2 - Real.log Ω * ε - P = 0 := by
    have hsq : rad ^ 2 = Real.log Ω ^ 2 + 4 * P * Q := Real.sq_sqrt hrad_nn
    have hQ_ne : Q ≠ 0 := hQ_pos.ne'
    calc Q * ε ^ 2 - Real.log Ω * ε - P
      _ = (rad ^ 2 - Real.log Ω ^ 2 - 4 * P * Q) / (4 * Q) := by rw [hε_eq]; field_simp; ring
      _ = 0 := by rw [hsq]; ring
  have hexp_arg : 240 * CInf ^ 2 * M ^ 2 * (4 * a + b) * D * (1 + D) * Ω ^ (b / 2) *
        Real.logb 2 Ω / (σMin ^ 2 * ε) -
      3 * (m : ℝ) * σMin ^ 2 * ε / (256 * CInf ^ 2 * M ^ 2) = -Real.log Ω := by
    rw [show 240 * CInf ^ 2 * M ^ 2 * (4 * a + b) * D * (1 + D) * Ω ^ (b / 2) *
          Real.logb 2 Ω / (σMin ^ 2 * ε) = P / ε by dsimp [P]; ring,
        show 3 * (m : ℝ) * σMin ^ 2 * ε / (256 * CInf ^ 2 * M ^ 2) = Q * ε by dsimp [Q]; ring]
    have hε_ne : ε ≠ 0 := hε_pos.ne'
    apply eq_of_sub_eq_zero; field_simp; linarith
  rw [hexp_arg, ← Real.log_inv, Real.exp_log (inv_pos.mpr hΩ_pos)]

/-- The critical threshold $\varepsilon^*$ satisfies the algebraic asymptotic upper bound in terms
of `theorem2Const`. -/
theorem epsilonStar_le_theorem2_bound {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m)
    {a β CW Cf M σMin CInf : ℝ} (ha : 1 ≤ a) (hM : 0 < M) (hσ : 0 < σMin) (hCInf : 0 < CInf) :
    epsilonStar N m a β CW Cf M σMin CInf ≤
      theorem2Const a β CW Cf M σMin CInf * ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
        (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) * (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ) := by
  set b : ℝ := max (1 - β) 1; set D : ℝ := max (CW * Cf) 1; set Ω : ℝ := (N ^ 2 : ℝ)
  set S : ℝ := 5 * (4 * a + b) * D * (1 + D)
  have hΩ4 : (4 : ℝ) ≤ Ω := by dsimp [Ω]; exact_mod_cast (show 4 ≤ N ^ 2 by nlinarith)
  have hΩ_pos : 0 < Ω := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hb1 : 1 ≤ b := le_max_right _ _
  have hD1 : 1 ≤ D := le_max_right _ _
  have hS_nn : 0 ≤ S := by dsimp [S]; (have : 0 ≤ 4 * a + b := by linarith); positivity
  have hlogb_ge2 : 2 ≤ Real.logb 2 Ω := by
    have h4 : (2 : ℝ) ^ (2 : ℝ) ≤ Ω := by norm_num; exact hΩ4
    exact (Real.logb_rpow zero_lt_two (by norm_num)).symm.trans_le
      (Real.logb_le_logb_of_le one_lt_two (by positivity) h4)
  have hlogΩ_pos : 0 < Real.log Ω := Real.log_pos (by linarith)
  have hsqrt_add : Real.sqrt (Real.log Ω ^ 2 +
        (45 / 4 : ℝ) * (m : ℝ) * (4 * a + b) * D * (1 + D) * Ω ^ (b / 2) * Real.logb 2 Ω) ≤
      Real.log Ω + (3 / 2 : ℝ) * Real.sqrt S * (m : ℝ) ^ (1 / 2 : ℝ) *
        Ω ^ (b / 4) * (Real.logb 2 Ω) ^ (1 / 2 : ℝ) := by
    set Y : ℝ := (45 / 4 : ℝ) * (m : ℝ) * (4 * a + b) * D * (1 + D) * Ω ^ (b / 2) * Real.logb 2 Ω
    set R2 : ℝ := (3 / 2 : ℝ) * Real.sqrt S * (m : ℝ) ^ (1 / 2 : ℝ) *
      Ω ^ (b / 4) * (Real.logb 2 Ω) ^ (1 / 2 : ℝ)
    have hY_eq : Y = R2 ^ 2 := by
      have hsqS : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_nn
      have hsqm : ((m : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (m : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      have hsqΩ : (Ω ^ (b / 4)) ^ 2 = Ω ^ (b / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΩ_pos.le]; congr 1; ring
      have hsqL : ((Real.logb 2 Ω) ^ (1 / 2 : ℝ)) ^ 2 = Real.logb 2 Ω := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      calc Y = (9 / 4 : ℝ) * S * (m : ℝ) * Ω ^ (b / 2) * Real.logb 2 Ω := by dsimp [Y, S]; ring
        _ = (3 / 2 : ℝ) ^ 2 * Real.sqrt S ^ 2 * ((m : ℝ) ^ (1 / 2 : ℝ)) ^ 2 *
              (Ω ^ (b / 4)) ^ 2 * ((Real.logb 2 Ω) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [hsqS, hsqm, hsqΩ, hsqL]; ring
        _ = R2 ^ 2 := by dsimp [R2]; ring
    have hR2_nn : 0 ≤ R2 := by positivity
    rw [hY_eq]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg hlogΩ_pos.le hR2_nn]⟩
  have hstep1 : epsilonStar N m a β CW Cf M σMin CInf ≤
      (64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
        (4 * (Real.log Ω / (m : ℝ)) + 3 * Real.sqrt S * ((m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ)) *
          Ω ^ (b / 4) * (Real.logb 2 Ω) ^ (1 / 2 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hsqrt_add _) (by positivity)).trans_eq
      (by field_simp; ring)
  have hrho_factor : ((m : ℝ) / Ω) ^ (-(1 / 2 : ℝ)) * Ω ^ (-min (1 + β) 1 / 4) =
      (m : ℝ) ^ (-(1 / 2 : ℝ)) * Ω ^ (b / 4) := by
    have hb_exp : 1 / 2 + (-min (1 + β) 1 / 4) = b / 4 := by
      dsimp [b]; rcases le_total (1 - β) 1 with h1 | h1
      · rw [max_eq_right h1, min_eq_right (by linarith : 1 ≤ 1 + β)]; ring
      · rw [max_eq_left h1, min_eq_left (by linarith : 1 + β ≤ 1)]; ring
    rw [Real.div_rpow hm_pos.le hΩ_pos.le, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hΩ_pos.le,
      neg_neg, ← Real.rpow_add hΩ_pos, hb_exp]
  have hm_div : (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    simpa [Real.rpow_one] using (Real.rpow_sub hm_pos (1 / 2) 1).symm.trans (by norm_num)
  have hlog_pow : (Real.logb 2 Ω) ^ (1 / 2 : ℝ) ≤ (Real.logb 2 Ω) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpart1 : Real.log Ω / (m : ℝ) ≤
      (m : ℝ) ^ (-(1 / 2 : ℝ)) * Ω ^ (b / 4) * (Real.logb 2 Ω) ^ (3 / 2 : ℝ) := by
    have hlog2_le1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have hlogΩ_le : Real.log Ω ≤ (Real.logb 2 Ω) ^ (3 / 2 : ℝ) := by
      have hlogb_def : Real.log Ω = Real.log 2 * Real.logb 2 Ω := by
        rw [Real.logb, mul_div_cancel₀ _ (ne_of_gt (Real.log_pos one_lt_two))]
      have h1_le_32 : Real.logb 2 Ω ≤ (Real.logb 2 Ω) ^ (3 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (Real.logb 2 Ω)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith [mul_le_mul_of_nonneg_right hlog2_le1 (by linarith : 0 ≤ Real.logb 2 Ω)]
    have hm_inv_le : (m : ℝ)⁻¹ ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * Ω ^ (b / 4) := by
      have hm_rpow : (m : ℝ)⁻¹ ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      have hΩ_ge1 : 1 ≤ Ω ^ (b / 4) := Real.one_le_rpow (by linarith) (by linarith)
      exact (by linarith : (m : ℝ)⁻¹ ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * 1).trans
        (mul_le_mul_of_nonneg_left hΩ_ge1 (by positivity))
    exact (by ring : Real.log Ω / (m : ℝ) = (m : ℝ)⁻¹ * Real.log Ω).trans_le
      (mul_le_mul hm_inv_le hlogΩ_le hlogΩ_pos.le (by positivity))
  have hpart2 : ((m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ)) * Ω ^ (b / 4) * (Real.logb 2 Ω) ^ (1 / 2 : ℝ) ≤
      (m : ℝ) ^ (-(1 / 2 : ℝ)) * Ω ^ (b / 4) * (Real.logb 2 Ω) ^ (3 / 2 : ℝ) := by
    rw [hm_div]; exact mul_le_mul_of_nonneg_left hlog_pow (by positivity)
  calc epsilonStar N m a β CW Cf M σMin CInf
    _ ≤ (64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
          (4 * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * Ω ^ (b / 4) * (Real.logb 2 Ω) ^ (3 / 2 : ℝ)) +
            3 * Real.sqrt S * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * Ω ^ (b / 4) *
              (Real.logb 2 Ω) ^ (3 / 2 : ℝ))) := by
        refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine add_le_add (mul_le_mul_of_nonneg_left hpart1 (by norm_num)) ?_
        exact (by ring : 3 * Real.sqrt S * ((m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ)) * Ω ^ (b / 4) *
          (Real.logb 2 Ω) ^ (1 / 2 : ℝ) = 3 * Real.sqrt S *
            (((m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ)) * Ω ^ (b / 4) *
              (Real.logb 2 Ω) ^ (1 / 2 : ℝ))).trans_le
          (mul_le_mul_of_nonneg_left hpart2 (by positivity))
    _ = theorem2Const a β CW Cf M σMin CInf * ((m : ℝ) / Ω) ^ (-(1 / 2 : ℝ)) *
          Ω ^ (-min (1 + β) 1 / 4) * (Real.logb 2 Ω) ^ (3 / 2 : ℝ) := by
        rw [← hrho_factor, theorem2Const_def]; dsimp [S, b, D]; ring

/-! ### 5. Constant-Image Vanishing and Discrete Covering Tail Bridges -/

private lemma modEq_sub_grid_iff {N : ℕ} (hN : 1 ≤ N) (a : ℤ) (j : Fin N) (m : ℤ) :
    m ≡ a - (j.1 : ℤ) [ZMOD (N : ℤ)] ↔
      j = ⟨((a - m) % (N : ℤ)).toNat, by
        have h0 := Int.emod_nonneg (a - m) (by omega : (N : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos (a - m) (by omega : (0 : ℤ) < (N : ℤ))
        omega⟩ := by
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have h0 := Int.emod_nonneg (a - m) hN0
  have hj_mod : (j.1 : ℤ) % (N : ℤ) = (j.1 : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.2)
  have hsymm : m ≡ a - (j.1 : ℤ) [ZMOD (N : ℤ)] ↔ (j.1 : ℤ) ≡ a - m [ZMOD (N : ℤ)] := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd,
      show (a - (j.1 : ℤ)) - m = (a - m) - (j.1 : ℤ) by ring]
  rw [hsymm, Int.ModEq, hj_mod, Fin.ext_iff]
  exact ⟨fun h ↦ by simpa using congrArg Int.toNat h, fun h ↦ by rw [h, Int.toNat_of_nonneg h0]⟩

private lemma sum_periodize2D_grid {N : ℕ} (hN : 1 ≤ N) (b : Filter2D) (k : Grid N) :
    ∑ n : Grid N, periodize2D N b ((k.1 : ℤ) - (n.1 : ℤ), (k.2 : ℤ) - (n.2 : ℤ)) =
      ∑ m ∈ b.support, b m := by
  simp_rw [periodize2D_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have hNpos : (0 : ℤ) < (N : ℤ) := by omega
  let n₀ : Grid N :=
    (⟨(((k.1 : ℤ) - m.1) % (N : ℤ)).toNat, by
        have := Int.emod_nonneg ((k.1 : ℤ) - m.1) hN0
        have := Int.emod_lt_of_pos ((k.1 : ℤ) - m.1) hNpos; omega⟩,
     ⟨(((k.2 : ℤ) - m.2) % (N : ℤ)).toNat, by
        have := Int.emod_nonneg ((k.2 : ℤ) - m.2) hN0
        have := Int.emod_lt_of_pos ((k.2 : ℤ) - m.2) hNpos; omega⟩)
  rw [Finset.sum_eq_single n₀]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd
      ⟨(modEq_sub_grid_iff hN (k.1 : ℤ) n₀.1 m.1).mpr rfl,
       (modEq_sub_grid_iff hN (k.2 : ℤ) n₀.2 m.2).mpr rfl⟩ h
  · intro n _ hn
    exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd
      (Prod.ext ((modEq_sub_grid_iff hN _ _ _).mp h1) ((modEq_sub_grid_iff hN _ _ _).mp h2)) hn
  · intro hmem; exact absurd (Finset.mem_univ n₀) hmem

private lemma weightedWaveletL1Norm_const_eq_zero {r N : ℕ} (hN : 1 ≤ N)
    {a : BandIdx r → Filter2D}
    (ha : ∀ α : BandIdx r, α ≠ (0, 0) → fourierSeries2D (a α) 0 0 = 0)
    (L : ℕ) (lam : ℕ → BandIdx r → Grid N → ℝ) (c : ℝ) :
    weightedWaveletL1Norm a L lam (fun _ : Grid N ↦ c) = 0 := by
  have hrefl : ∀ (l : ℕ) (α : BandIdx r), α ≠ (0, 0) →
      fourierSeries2D (reflect2D (multilevelFilter a l α)) 0 0 = 0 := by
    intro l α hα
    rw [fourierSeries2D_reflect2D]
    suffices fourierSeries2D (multilevelFilter a l α) 0 0 = 0 by simp [this]
    cases l with
    | zero => simpa [multilevelFilter_zero] using ha α hα
    | succ l =>
      rw [multilevelFilter_succ, fourierSeries2D_conv2D, fourierSeries2D_upsample2D]
      simp [ha α hα]
  have hw0 : ∀ (l : ℕ) (α : BandIdx r), α ≠ (0, 0) → ∀ k : Grid N,
      waveletAnalysis a l α (fun _ : Grid N ↦ c) k = 0 := by
    intro l α hα k
    set b : Filter2D := reflect2D (multilevelFilter a l α)
    have hc0 : ((∑ m ∈ b.support, b m : ℝ) : ℂ) = fourierSeries2D b 0 0 := by
      rw [fourierSeries2D_def]; simp
    rw [waveletAnalysis_def, pconv_def, ← Finset.sum_mul, sum_periodize2D_grid hN b k,
      Complex.ofReal_eq_zero.mp (hc0.trans (hrefl l α hα)), zero_mul]
  rw [weightedWaveletL1Norm_def]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
    Finset.sum_eq_zero fun α hα ↦ ?_
  rw [hw0 l α (Finset.mem_filter.mp hα).2 k, abs_zero, mul_zero]

private lemma fourierSeries2D_bsplineMask2D_ne_zero_zero (r : ℕ) {α : BandIdx r}
    (hα : α ≠ (0, 0)) : fourierSeries2D (bsplineMask2D r α) 0 0 = 0 := by
  rw [bsplineMask2D_def, fourierSeries2D_tensorFilter]
  by_cases h1 : α.1.val = 0
  · have h2 : α.2.val ≠ 0 := fun h2 ↦ hα (Prod.ext (Fin.ext h1) (Fin.ext h2))
    rw [fourierSeries1D_bsplineMask1D_ne_zero r h2 0]; simp [zero_pow h2]
  · rw [fourierSeries1D_bsplineMask1D_ne_zero r h1 0]; simp [zero_pow h1]

private lemma pos_log_coveringNum_of_mem_dist {N : ℕ} {S : Set (Grid N → ℝ)}
    {u₀ u₁ : Grid N → ℝ} {r : ℝ} (hr : 0 < r) (hne_top : coveringNum S r ≠ ⊤)
    (hu₀ : u₀ ∈ S) (hu₁ : u₁ ∈ S) (hdist : 2 * r < ‖u₁ - u₀‖) :
    Real.log 2 ≤ Real.log ((coveringNum S r : ℝ≥0∞).toReal) := by
  rw [coveringNum_def] at hne_top ⊢
  obtain ⟨C, _, _, hcov, henc⟩ := Metric.exists_set_encard_eq_coveringNumber hne_top
  rw [Metric.isCover_iff_subset_iUnion_closedBall] at hcov
  obtain ⟨c₀, hc₀C, hc₀d⟩ := Set.mem_iUnion₂.mp (hcov hu₀)
  obtain ⟨c₁, hc₁C, hc₁d⟩ := Set.mem_iUnion₂.mp (hcov hu₁)
  have hrd : (Real.toNNReal r : ℝ) = r := Real.coe_toNNReal r hr.le
  rw [Metric.mem_closedBall, hrd, dist_eq_norm] at hc₀d hc₁d
  have hc_ne : c₀ ≠ c₁ := fun heq ↦ by
    subst heq
    have hle : ‖u₁ - u₀‖ ≤ 2 * r := by
      rw [show u₁ - u₀ = (u₁ - c₀) - (u₀ - c₀) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    linarith
  have hpair_sub : ({c₀, c₁} : Set (Grid N → ℝ)) ⊆ C := by
    intro x hx; rcases hx with rfl | rfl <;> assumption
  have h2_le : (2 : ℕ∞) ≤ Metric.coveringNumber (Real.toNNReal r) S :=
    (Set.encard_pair hc_ne).symm.trans_le ((Set.encard_mono hpair_sub).trans_eq henc)
  have h2_enn : (2 : ℝ≥0∞) ≤ (Metric.coveringNumber (Real.toNNReal r) S : ℝ≥0∞) := by
    exact_mod_cast h2_le
  have hne_top' : (Metric.coveringNumber (Real.toNNReal r) S : ℝ≥0∞) ≠ ⊤ := by
    rwa [ne_eq, ENat.toENNReal_eq_top]
  have h2_real : (2 : ℝ) ≤ (Metric.coveringNumber (Real.toNNReal r) S : ℝ≥0∞).toReal := by
    simpa using ENNReal.toReal_mono hne_top' h2_enn
  exact Real.log_le_log zero_lt_two h2_real

/-- Explicit small-constant witness satisfying all standing hypotheses (`A1`, `A2`,
$\emptyset \ne \boldsymbol{\Lambda} \subsetneq \boldsymbol{\Omega}$, $0 < M$, $0 < C_{\mathbf{f}}$,
$0 < \eta$, exact zero-mean and variance-$\eta^2$ noise) for which the unguarded prefactor
$20 M (4a + \max\{1 - \beta, 1\}) C_{\mathbf{W}} C_{\mathbf{f}}
(1 + C_{\mathbf{W}} C_{\mathbf{f}})$ produces an upper bound strictly smaller than
$\ln \mathcal{N}(\mathscr{M}, r) \ge \ln 2$. -/
theorem theorem4_counterexample_small_constants :
    ∃ (N r_ord L : ℕ) (a β r M Cf η σMin CInf : ℝ)
      (A : Matrix (Grid N) (Grid N) ℝ) (Λ : Finset (Grid N))
      (f g : Grid N → ℝ) (lam : ℕ → BandIdx r_ord → Grid N → ℝ)
      (Υ : ℕ → BandIdx r_ord → Grid N → ℕ),
      2 ≤ N ∧ 1 ≤ r_ord ∧ 1 ≤ L ∧ -1 ≤ β ∧ β ≤ 1 ∧ 1 ≤ a ∧
      (N ^ 2 : ℝ) ^ (-a) ≤ r ∧ 0 < M ∧ 0 < Cf ∧ 0 < η ∧
      Λ.Nonempty ∧ Λ.card < N ^ 2 ∧
      AssumptionA1 A σMin CInf ∧ AssumptionA2 L β lam Υ ∧
      (∑ k ∈ Λ, (g k - A.mulVec f k)) = 0 ∧
      (∑ k ∈ Λ, (g k - A.mulVec f k) ^ 2) / (Λ.card : ℝ) = η ^ 2 ∧
      f ∈ FeasibleSet A Λ g M η ∧
      weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ≤ Cf * (N : ℝ) ∧
      20 * M * (4 * a + max (1 - β) 1) * bsplineTVConst r_ord * Cf *
          (1 + bsplineTVConst r_ord * Cf) * (N ^ 2 : ℝ) ^ (max (1 - β) 1 / 2) / r *
          Real.logb 2 (N ^ 2 : ℝ) <
        Real.log ((coveringNum
          (HypothesisSpace (bsplineMask2D r_ord) L lam A Λ f g M η) r : ℝ≥0∞).toReal) := by
  have hA2_0 : AssumptionA2 (r := 1) (N := 2) 1 0 (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 0) := by
    rw [assumptionA2_iff]
    intro _ _ _ _ _
    refine ⟨by norm_num, ?_⟩
    rw [Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (by norm_num))
  have hw_const : ∀ c : ℝ,
      weightedWaveletL1Norm (bsplineMask2D 1) 1 (fun _ _ _ ↦ 1) (fun _ : Grid 2 ↦ c) = 0 :=
    fun c ↦ weightedWaveletL1Norm_const_eq_zero (by omega)
      (fun _ hα ↦ fourierSeries2D_bsplineMask2D_ne_zero_zero 1 hα) 1 _ c
  let k0 : Grid 2 := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let k1 : Grid 2 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  have hk01 : k0 ≠ k1 := by decide
  let d : Grid 2 → ℝ := fun k ↦ if k = k1 then 2 else 1
  let A : Matrix (Grid 2) (Grid 2) ℝ := Matrix.diagonal d
  let Λ : Finset (Grid 2) := {k0, k1}
  let g : Grid 2 → ℝ := fun k ↦ if k = k0 then -2 else if k = k1 then 2 else 0
  have hCW1 : 1 ≤ bsplineTVConst 1 := one_le_bsplineTVConst (by omega)
  have hCW_pos : 0 < bsplineTVConst 1 := lt_of_lt_of_le zero_lt_one hCW1
  let Cf : ℝ := Real.log 2 / (12800 * bsplineTVConst 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hCf_pos : 0 < Cf := div_pos hlog2_pos (by positivity)
  have hA_inj : Function.Injective A.toEuclideanLin := by
    intro x y hxy
    ext k
    have hk := congrArg (fun v : EuclideanSpace ℝ (Grid 2) ↦ v k) hxy
    simp only [Matrix.toLpLin_apply, A, Matrix.mulVec_diagonal] at hk
    have hdk : d k ≠ 0 := by dsimp only [d]; split_ifs <;> norm_num
    exact mul_left_cancel₀ hdk hk
  have hσ_pos : 0 < matMinSingularValue A := by
    rw [matMinSingularValue_def, Matrix.minSingularValue_pos_iff]
    exact ⟨⟨k0⟩, hA_inj⟩
  have hA1 : AssumptionA1 A (matMinSingularValue A) (matLinfOpNorm A) :=
    (assumptionA1_iff A _ _).mpr ⟨hσ_pos, le_rfl, le_rfl⟩
  have hΛ_card : Λ.card = 2 := Finset.card_pair hk01
  have hmean : (∑ k ∈ Λ, (g k - A.mulVec 0 k)) = 0 := by
    rw [Matrix.mulVec_zero, Finset.sum_pair hk01]
    simp [g, hk01.symm]
  have hvar : (∑ k ∈ Λ, (g k - A.mulVec 0 k) ^ 2) / (Λ.card : ℝ) = (2 : ℝ) ^ 2 := by
    rw [Matrix.mulVec_zero, Finset.sum_pair hk01, hΛ_card]
    simp [g, hk01.symm]
  have hf_feas : (0 : Grid 2 → ℝ) ∈ FeasibleSet A Λ g 2 2 := by
    rw [mem_feasibleSet_iff]
    refine ⟨fun _ ↦ ⟨le_rfl, by norm_num⟩, ?_⟩
    have hsq : (∑ k ∈ Λ, (A.mulVec 0 k - g k) ^ 2) = ∑ k ∈ Λ, (g k - A.mulVec 0 k) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsq, hvar]
  refine ⟨2, 1, 1, 1, 0, 1 / 4, 2, Cf, 2, matMinSingularValue A, matLinfOpNorm A,
    A, Λ, 0, g, fun _ _ _ ↦ 1, fun _ _ _ ↦ 0,
    by omega, by omega, by omega, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hCf_pos, by norm_num,
    ⟨k0, Finset.mem_insert_self k0 _⟩, by rw [hΛ_card]; omega,
    hA1, hA2_0, hmean, hvar, hf_feas,
    by rw [show (0 : Grid 2 → ℝ) = fun _ ↦ 0 from rfl, hw_const 0]; positivity, ?_⟩
  set S : Set (Grid 2 → ℝ) :=
    HypothesisSpace (bsplineMask2D 1) 1 (fun _ _ _ ↦ 1) A Λ 0 g 2 2
  have hS_sub : S ⊆ RelaxedHypothesisSpace 0 2 := fun u hu ↦ by
    rw [mem_hypothesisSpace_iff, mem_feasibleSet_iff] at hu
    rw [mem_relaxedHypothesisSpace_iff]
    have hw0 : weightedWaveletL1Norm (bsplineMask2D 1) 1 (fun _ _ _ ↦ 1) (0 : Grid 2 → ℝ) = 0 :=
      hw_const 0
    have htv0 : discreteTV u ≤ 0 :=
      (lemma1_discreteTV_le_waveletL1Norm (by omega) (by omega) u).trans
        ((mul_le_mul_of_nonneg_left (waveletL1Norm_le_of_assumptionA2 (by omega) hA2_0 u)
          hCW_pos.le).trans ((mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hu.1.trans_eq hw0) (by positivity)) hCW_pos.le).trans_eq
            (by ring)))
    exact ⟨htv0, gridLinfNorm_le_of_mem_box (by norm_num) hu.2.1⟩
  have hcov_le := coveringNum_subset_relaxedHypothesisSpace_le_pow
    (by omega : 1 ≤ 2) (le_refl 0) (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 4) hS_sub
  have hne_top : coveringNum S (1 / 4) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hcov_le (ENat.natCast_lt_top _))
  have hu0 : (0 : Grid 2 → ℝ) ∈ S := by
    rw [mem_hypothesisSpace_iff]; exact ⟨le_rfl, hf_feas⟩
  set u₁ : Grid 2 → ℝ := fun _ ↦ 4 / 5
  have hu1 : u₁ ∈ S := by
    rw [mem_hypothesisSpace_iff, mem_feasibleSet_iff]
    refine ⟨by rw [hw_const (4 / 5), show (0 : Grid 2 → ℝ) = fun _ ↦ 0 from rfl, hw_const 0],
      fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [Finset.sum_pair hk01, hΛ_card]
    simp only [A, Matrix.mulVec_diagonal, d, g, u₁, hk01, hk01.symm, ↓reduceIte]
    norm_num
  have hdist : 2 * (1 / 4 : ℝ) < ‖u₁ - 0‖ := by
    have hk₀ := abs_apply_le_gridLinfNorm (u₁ - 0) k0
    rw [gridLinfNorm_def] at hk₀
    have hval : |(u₁ - 0) k0| = 4 / 5 := by simp [u₁]; norm_num
    linarith
  have hlog_ge : Real.log 2 ≤ Real.log ((coveringNum S (1 / 4) : ℝ≥0∞).toReal) :=
    pos_log_coveringNum_of_mem_dist (by norm_num) hne_top hu0 hu1 hdist
  have hpow4 : (((2 : ℕ) ^ 2 : ℝ) ^ (max (1 - (0 : ℝ)) 1 / 2)) = 2 := by
    rw [show max (1 - (0 : ℝ)) 1 / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
      show ((2 : ℕ) ^ 2 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlogb4 : Real.logb 2 ((2 : ℕ) ^ 2 : ℝ) = 2 := by
    rw [show ((2 : ℕ) ^ 2 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow zero_lt_two (by norm_num)]
  have hCWf : bsplineTVConst 1 * Cf = Real.log 2 / 12800 := by
    dsimp only [Cf]; field_simp [hCW_pos.ne']
  have hlhs : 20 * (2 : ℝ) * (4 * 1 + max (1 - (0 : ℝ)) 1) * bsplineTVConst 1 * Cf *
      (1 + bsplineTVConst 1 * Cf) * ((2 : ℕ) ^ 2 : ℝ) ^ (max (1 - (0 : ℝ)) 1 / 2) /
      (1 / 4 : ℝ) * Real.logb 2 ((2 : ℕ) ^ 2 : ℝ) =
      (Real.log 2 / 4) * (1 + Real.log 2 / 12800) := by
    rw [hpow4, hlogb4, show max (1 - (0 : ℝ)) 1 = (1 : ℝ) by norm_num]
    have : bsplineTVConst 1 * Cf = Real.log 2 / 12800 := hCWf
    calc 20 * (2 : ℝ) * (4 * 1 + 1) * bsplineTVConst 1 * Cf *
          (1 + bsplineTVConst 1 * Cf) * 2 / (1 / 4 : ℝ) * 2
        = 3200 * (bsplineTVConst 1 * Cf) * (1 + bsplineTVConst 1 * Cf) := by ring
      _ = 3200 * (Real.log 2 / 12800) * (1 + Real.log 2 / 12800) := by rw [this]
      _ = (Real.log 2 / 4) * (1 + Real.log 2 / 12800) := by ring
  rw [hlhs]
  have hlt : (Real.log 2 / 4) * (1 + Real.log 2 / 12800) < Real.log 2 := by nlinarith
  exact lt_of_lt_of_le hlt hlog_ge

/-- Logarithmic $\ell_\infty$ covering number bound for the tensor-product B-spline wavelet frame
hypothesis space $\mathscr{M}$ at any radius $r \ge |\boldsymbol{\Omega}|^{-a}$ ($a \ge 1$). -/
theorem theorem4_covering_bound {r_ord N L : ℕ} (hN : 2 ≤ N) (hr_ord : 1 ≤ r_ord)
    (hL : 1 ≤ L) {a β r M Cf η : ℝ} (ha : 1 ≤ a) (hr : (N ^ 2 : ℝ) ^ (-a) ≤ r)
    (hM : 0 < M) (hCf : 0 ≤ Cf)
    {A : Matrix (Grid N) (Grid N) ℝ} {Λ : Finset (Grid N)}
    {f g : Grid N → ℝ} {lam : ℕ → BandIdx r_ord → Grid N → ℝ}
    {Υ : ℕ → BandIdx r_ord → Grid N → ℕ}
    (hA2 : AssumptionA2 L β lam Υ)
    (hf : weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ≤ Cf * (N : ℝ)) :
    Real.log ((coveringNum
        (HypothesisSpace (bsplineMask2D r_ord) L lam A Λ f g M η) r : ℝ≥0∞).toReal) ≤
      theorem4Const a β (bsplineTVConst r_ord) Cf M *
        (N ^ 2 : ℝ) ^ (max (1 - β) 1 / 2) / r * Real.logb 2 (N ^ 2 : ℝ) := by
  have hr_pos : 0 < r := (Real.rpow_pos_of_pos (by positivity) (-a)).trans_le hr
  have hsub1 : HypothesisSpace (bsplineMask2D r_ord) L lam A Λ f g M η ⊆
      {u | weightedWaveletL1Norm (bsplineMask2D r_ord) L lam u ≤
        weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ∧ ∀ k, u k ∈ Set.Icc 0 M} :=
    fun u hu ↦ by rw [mem_hypothesisSpace_iff, mem_feasibleSet_iff] at hu; exact ⟨hu.1, hu.2.1⟩
  have hCW : 1 ≤ bsplineTVConst r_ord := one_le_bsplineTVConst hr_ord
  exact log_coveringNum_subset_relaxedHypothesisSpace_le hN ha hM hr_pos hCW hCf
    (hsub1.trans (subset_relaxedHypothesisSpace_of_tv_le (by omega) hM.le (by linarith)
      (lemma1_discreteTV_le_waveletL1Norm hr_ord hL) hA2 hf))

/-- Exact paper-constant specialization of `theorem4_covering_bound` when $1 \le M$ and
$1 \le C_{\mathbf{W}} C_{\mathbf{f}}$. -/
theorem theorem4_covering_bound_paper_const {r_ord N L : ℕ} (hN : 2 ≤ N) (hr_ord : 1 ≤ r_ord)
    (hL : 1 ≤ L) {a β r M Cf η : ℝ} (ha : 1 ≤ a) (hr : (N ^ 2 : ℝ) ^ (-a) ≤ r)
    (hM : 1 ≤ M) (hCWf : 1 ≤ bsplineTVConst r_ord * Cf)
    {A : Matrix (Grid N) (Grid N) ℝ} {Λ : Finset (Grid N)}
    {f g : Grid N → ℝ} {lam : ℕ → BandIdx r_ord → Grid N → ℝ}
    {Υ : ℕ → BandIdx r_ord → Grid N → ℕ}
    (hA2 : AssumptionA2 L β lam Υ)
    (hf : weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ≤ Cf * (N : ℝ)) :
    Real.log ((coveringNum
        (HypothesisSpace (bsplineMask2D r_ord) L lam A Λ f g M η) r : ℝ≥0∞).toReal) ≤
      20 * M * (4 * a + max (1 - β) 1) * bsplineTVConst r_ord * Cf *
        (1 + bsplineTVConst r_ord * Cf) *
        (N ^ 2 : ℝ) ^ (max (1 - β) 1 / 2) / r * Real.logb 2 (N ^ 2 : ℝ) := by
  have hCW : 0 < bsplineTVConst r_ord := lt_of_lt_of_le zero_lt_one (one_le_bsplineTVConst hr_ord)
  have hCf : 0 ≤ Cf := by nlinarith
  have hM_pos : 0 < M := by linarith
  have hraw := theorem4_covering_bound (A := A) (Λ := Λ) (g := g) (η := η) hN hr_ord hL ha hr
    hM_pos hCf hA2 hf
  rwa [theorem4Const_eq_paper_of_one_le hM hCWf] at hraw

private lemma mul_max_one_four_add_le_sq_mul {M a β : ℝ} (hM : 0 < M) (hβ : -1 ≤ β)
    (ha : theorem2MinExponent M ≤ a) :
    M * max M 1 * (4 + max (1 - β) 1) ≤ M ^ 2 * (4 * a + max (1 - β) 1) := by
  set b : ℝ := max (1 - β) 1
  have hb1 : 1 ≤ b := le_max_right _ _
  have hb2 : b ≤ 2 := max_le (by linarith) (by norm_num)
  have ha1 : 1 ≤ a := (one_le_theorem2MinExponent M).trans ha
  rcases le_total 1 M with h1M | hM1
  · rw [max_eq_left h1M]; nlinarith
  · rw [max_eq_right hM1]
    have hMa : 2 - M ≤ M * a := by
      have := mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans ha) hM.le
      rwa [mul_sub, mul_one, ← mul_assoc, mul_comm M 2, mul_assoc,
        mul_inv_cancel₀ hM.ne', mul_one] at this
    have hlin : 4 + b ≤ M * (4 * a + b) := by
      nlinarith [mul_nonneg (show 0 ≤ 4 - b by linarith) (show 0 ≤ 1 - M by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hlin hM.le]

private lemma pos_of_assumptionA1 {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Grid N) (Grid N) ℝ} {σMin CInf : ℝ} (hA1 : AssumptionA1 A σMin CInf) :
    0 < σMin ∧ 0 < CInf := by
  classical
  obtain ⟨hσ, hσ_le, hCInf_ge⟩ := (assumptionA1_iff A σMin CInf).mp hA1
  refine ⟨hσ, ?_⟩
  let k₀ : Grid N := (⟨0, hN⟩, ⟨0, hN⟩)
  let u₀ : Grid N → ℝ := fun k ↦ if k = k₀ then 1 else 0
  have hu₀_l2 : gridL2NormSq u₀ = 1 := by
    rw [gridL2NormSq_def, Finset.sum_eq_single k₀]
    · simp [u₀]
    · intro k _ hk; simp [u₀, hk]
    · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
  have hAu₀_pos : 0 < gridL2NormSq (A.mulVec u₀) := by
    have h := sq_matMinSingularValue_mul_gridL2NormSq_le A u₀
    rw [hu₀_l2, mul_one] at h
    exact lt_of_lt_of_le (sq_pos_of_pos (hσ.trans_le hσ_le)) h
  have hAu₀_linf : 0 < gridLinfNorm (A.mulVec u₀) := by
    by_contra hle
    have h0 := le_antisymm (not_lt.mp hle) (gridLinfNorm_nonneg _)
    have hall : ∀ k : Grid N, A.mulVec u₀ k = 0 := fun k ↦
      abs_nonpos_iff.mp (by simpa [h0] using abs_apply_le_gridLinfNorm (A.mulVec u₀) k)
    rw [gridL2NormSq_def] at hAu₀_pos; simp [hall] at hAu₀_pos
  have hu₀_linf : gridLinfNorm u₀ ≤ 1 := by
    rw [gridLinfNorm_le_iff zero_le_one]; intro k; by_cases hk : k = k₀ <;> simp [u₀, hk]
  nlinarith [gridLinfNorm_mulVec_le A u₀, matLinfOpNorm_nonneg A]

/-- Covering-number times exponential Bernstein tail bound at a radius calibrated to yield total
failure probability at most $|\boldsymbol{\Omega}|^{-1}$ together with the asymptotic rate bound. -/
theorem exists_coveringNum_mul_exp_le_inv_grid {r_ord N m L : ℕ}
    (hN : 2 ≤ N) (hm : 1 ≤ m) (hr_ord : 1 ≤ r_ord) (hL : 1 ≤ L)
    {a β Cf M σMin CInf : ℝ} (ha : theorem2MinExponent M ≤ a)
    (hβ : -1 ≤ β) (hM : 0 < M) (hCf : 0 ≤ Cf)
    {A : Matrix (Grid N) (Grid N) ℝ} (hA1 : AssumptionA1 A σMin CInf)
    {lam : ℕ → BandIdx r_ord → Grid N → ℝ} {Υ : ℕ → BandIdx r_ord → Grid N → ℕ}
    (hA2 : AssumptionA2 L β lam Υ) {f : Grid N → ℝ}
    (hf_box : ∀ k : Grid N, f k ∈ Set.Icc 0 M)
    (hf_wav : weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ≤ Cf * (N : ℝ))
    {S : Set (Grid N → ℝ)}
    (hS_eq : S = {u | weightedWaveletL1Norm (bsplineMask2D r_ord) L lam u ≤
      weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ∧ ∀ k : Grid N, u k ∈ Set.Icc 0 M}) :
    ∃ ε : ℝ, 0 < ε ∧
      ((coveringNum S (σMin ^ 2 * ε / (12 * CInf ^ 2 * M)) : ℝ≥0∞)).toReal *
          Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2)) ≤
        (N ^ 2 : ℝ)⁻¹ ∧
      ε ≤ theorem2Const a β (bsplineTVConst r_ord) Cf M σMin CInf *
          ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
        (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) * (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ) := by
  obtain ⟨hσ, hCInf⟩ := pos_of_assumptionA1 (by omega) hA1
  have ha1 : 1 ≤ a := (one_le_theorem2MinExponent M).trans ha
  have hCW : 1 ≤ bsplineTVConst r_ord := one_le_bsplineTVConst hr_ord
  obtain ⟨hε_pos, hrate⟩ := epsilonStar_pos_and_rate_eq hN hm ha1 hM hσ hCInf
    (CW := bsplineTVConst r_ord) (Cf := Cf) (β := β)
  set ε : ℝ := epsilonStar N m a β (bsplineTVConst r_ord) Cf M σMin CInf
  refine ⟨ε, hε_pos, ?_, epsilonStar_le_theorem2_bound hN hm ha1 hM hσ hCInf⟩
  set r₁ : ℝ := σMin ^ 2 * ε / (12 * CInf ^ 2 * M)
  have hr₁_pos : 0 < r₁ := by positivity
  have hS_sub := hS_eq.trans_subset (subset_relaxedHypothesisSpace_of_tv_le (by omega : 1 ≤ N)
    hM.le (by linarith : 0 ≤ bsplineTVConst r_ord)
    (lemma1_discreteTV_le_waveletL1Norm hr_ord hL) hA2 hf_wav)
  have hf_mem : f ∈ S := hS_eq ▸ ⟨le_rfl, hf_box⟩
  set b : ℝ := max (1 - β) 1
  set D : ℝ := max (bsplineTVConst r_ord * Cf) 1; set Ω : ℝ := (N ^ 2 : ℝ)
  have htv_nn : 0 ≤ bsplineTVConst r_ord * Cf * Ω ^ (b / 2) := by
    (have : 0 ≤ bsplineTVConst r_ord := by linarith); positivity
  have hcov_nat := coveringNum_subset_relaxedHypothesisSpace_le_pow
    (by omega : 1 ≤ N) htv_nn hM.le hr₁_pos hS_sub
  set B_nat : ℕ := (2 * ⌈2 * M / r₁⌉₊ + 1) *
    (4 * N ^ 2) ^ ⌈2 * (bsplineTVConst r_ord * Cf * Ω ^ (b / 2)) / r₁⌉₊
  have hcov_enn : (coveringNum S r₁ : ℝ≥0∞) ≤ (B_nat : ℝ≥0∞) :=
    (ENat.toENNReal_le.mpr hcov_nat).trans_eq (ENat.toENNReal_coe B_nat)
  have hpos_cov : 0 < coveringNum S r₁ := by
    rw [coveringNum_def, Metric.coveringNumber_pos_iff]; exact ⟨f, hf_mem⟩
  have htoReal_pos : 0 < (coveringNum S r₁ : ℝ≥0∞).toReal :=
    ENNReal.toReal_pos (ne_of_gt (by exact_mod_cast hpos_cov))
      (ne_of_lt (lt_of_le_of_lt hcov_enn (ENNReal.natCast_lt_top B_nat)))
  have hlog_le := log_coveringNum_subset_relaxedHypothesisSpace_le hN le_rfl hM hr₁_pos
    hCW hCf hS_sub
  have hM_bridge := mul_max_one_four_add_le_sq_mul hM hβ ha
  have hlog_le2 : Real.log ((coveringNum S r₁ : ℝ≥0∞).toReal) ≤
      240 * CInf ^ 2 * M ^ 2 * (4 * a + b) * D * (1 + D) * Ω ^ (b / 2) *
        Real.logb 2 Ω / (σMin ^ 2 * ε) := by
    refine hlog_le.trans ?_; rw [theorem4Const_def]; dsimp [r₁, b, D, Ω]
    have hfac_nn : 0 ≤ 240 * CInf ^ 2 * D * (1 + D) * Ω ^ (b / 2) * Real.logb 2 Ω /
        (σMin ^ 2 * ε) := by
      have hlogb_nn : 0 ≤ Real.logb 2 Ω :=
        Real.logb_nonneg one_lt_two (by dsimp [Ω]; exact_mod_cast (show 1 ≤ N ^ 2 by nlinarith))
      have : 1 ≤ D := le_max_right _ _; positivity
    exact (by field_simp; ring :
      20 * max M 1 * (4 * 1 + b) * D * (1 + D) * Ω ^ (b / 2) /
        (σMin ^ 2 * ε / (12 * CInf ^ 2 * M)) * Real.logb 2 Ω =
      (M * max M 1 * (4 + b)) *
        (240 * CInf ^ 2 * D * (1 + D) * Ω ^ (b / 2) * Real.logb 2 Ω / (σMin ^ 2 * ε))).trans_le
      ((mul_le_mul_of_nonneg_right hM_bridge hfac_nn).trans_eq (by ring))
  calc (coveringNum S r₁ : ℝ≥0∞).toReal *
        Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2))
    _ = Real.exp (Real.log ((coveringNum S r₁ : ℝ≥0∞).toReal) -
          3 * (m : ℝ) * σMin ^ 2 * ε / (256 * CInf ^ 2 * M ^ 2)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log htoReal_pos, neg_div]
    _ ≤ Real.exp (240 * CInf ^ 2 * M ^ 2 * (4 * a + b) * D * (1 + D) * Ω ^ (b / 2) *
          Real.logb 2 Ω / (σMin ^ 2 * ε) -
          3 * (m : ℝ) * σMin ^ 2 * ε / (256 * CInf ^ 2 * M ^ 2)) :=
        Real.exp_le_exp.mpr (sub_le_sub_right hlog_le2 _)
    _ = Ω⁻¹ := hrate

/-- Rescaling comparison $2\sqrt{2}\, \widetilde{c}(a) \le \widetilde{c}(32 a)$ absorbing the
dyadic logarithm conversion factor into the parameter $a \ge 1$. -/
theorem two_sqrt_two_mul_theorem2Const_le {a β CW Cf M σMin CInf : ℝ}
    (ha : 1 ≤ a) (hβ : -1 ≤ β) :
    2 * Real.sqrt 2 * theorem2Const a β CW Cf M σMin CInf ≤
      theorem2Const (32 * a) β CW Cf M σMin CInf := by
  set b : ℝ := max (1 - β) 1; set D : ℝ := max (CW * Cf) 1
  set S₁ : ℝ := 5 * (4 * a + b) * D * (1 + D); set S₂ : ℝ := 5 * (4 * (32 * a) + b) * D * (1 + D)
  have hb1 : 1 ≤ b := le_max_right _ _; have hb2 : b ≤ 2 := max_le (by linarith) (by norm_num)
  have hD1 : 1 ≤ D := le_max_right _ _; have h5 : 5 ≤ 4 * a + b := by linarith
  have h2D : 2 ≤ D * (1 + D) := by nlinarith
  have hS₁_ge50 : 50 ≤ S₁ := by dsimp [S₁]; nlinarith
  have h16 : 16 * S₁ ≤ S₂ :=
    (by dsimp [S₁]; ring : 16 * S₁ = (16 * (4 * a + b)) * (5 * D * (1 + D))).trans_le
      ((mul_le_mul_of_nonneg_right (by linarith : 16 * (4 * a + b) ≤ 4 * (32 * a) + b)
        (by positivity)).trans_eq (by dsimp [S₂]; ring))
  have hsqrt4 : 4 * Real.sqrt S₁ ≤ Real.sqrt S₂ :=
    (Real.le_sqrt (by positivity) (by linarith)).mpr
      (by rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith)
  have h2sqrt2_le3 : 2 * Real.sqrt 2 ≤ 3 := by
    linarith [show Real.sqrt 2 ≤ 3 / 2 from Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩]
  have h8_le_3sqrt : 8 ≤ 3 * Real.sqrt S₁ := by
    linarith [show 8 / 3 ≤ Real.sqrt S₁ from
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)]
  have hbrack : 2 * Real.sqrt 2 * (4 + 3 * Real.sqrt S₁) ≤ 4 + 3 * Real.sqrt S₂ := by
    have := mul_le_mul_of_nonneg_right h2sqrt2_le3 (show 0 ≤ 4 + 3 * Real.sqrt S₁ by positivity)
    linarith
  rw [theorem2Const_def, theorem2Const_def]
  change 2 * Real.sqrt 2 * ((64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) * (4 + 3 * Real.sqrt S₁)) ≤
    (64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) * (4 + 3 * Real.sqrt S₂)
  exact (by ring : 2 * Real.sqrt 2 * ((64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
      (4 + 3 * Real.sqrt S₁)) = (64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
      (2 * Real.sqrt 2 * (4 + 3 * Real.sqrt S₁))).trans_le
    (mul_le_mul_of_nonneg_left hbrack (by positivity))

/-- Dyadic grid rate identity simplifying the factor
$\rho^{-1/2} |\boldsymbol{\Omega}|^{-\min\{1 + \beta, 1\} / 4} (\log_2 |\boldsymbol{\Omega}|)^{3/2}$
for $|\boldsymbol{\Omega}| = (2^J)^2 = 2^{2J}$. -/
theorem dyadic_rate_factor_eq (J m : ℕ) (β : ℝ) :
    ((m : ℝ) / (((2 : ℝ) ^ J) ^ 2)) ^ (-(1 / 2 : ℝ)) *
      (((2 : ℝ) ^ J) ^ 2) ^ (-min (1 + β) 1 / 4) *
      (Real.logb 2 (((2 : ℝ) ^ J) ^ 2)) ^ (3 / 2 : ℝ) =
    (2 * Real.sqrt 2) * ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
      (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) := by
  have hpow_sq : ((2 : ℝ) ^ J) ^ 2 = (2 : ℝ) ^ (2 * J) := by rw [← pow_mul, mul_comm]
  have hlogb : Real.logb 2 ((2 : ℝ) ^ (2 * J)) = 2 * (J : ℝ) := by
    rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)]; push_cast; rfl
  have hlog_pow : (2 * (J : ℝ)) ^ (3 / 2 : ℝ) = (2 * Real.sqrt 2) * (J : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg J),
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hexp_min : (2 * (J : ℝ)) * (-min (1 + β) 1 / 4) =
      -(J : ℝ) * min ((1 + β) / 2) (1 / 2) := by
    rcases le_total (1 + β) 1 with h | h
    · rw [min_eq_left h, min_eq_left (by linarith : (1 + β) / 2 ≤ 1 / 2)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith : 1 / 2 ≤ (1 + β) / 2)]; ring
  have hrpow2 : ((2 : ℝ) ^ (2 * J)) ^ (-min (1 + β) 1 / 4) =
      (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; push_cast; rw [hexp_min]
  rw [hpow_sq, hlogb, hlog_pow, hrpow2]; ring

end Papers.arxiv_2208_10416
