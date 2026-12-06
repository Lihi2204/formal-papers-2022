module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04549.RandAlg
public import PaperLib.Combinatorics.Discrepancy.GaussianSlab

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Stability of the Eldan--Singh Gaussian Linear Program

This module formalizes Section 3 and Proposition 2.3 of `arXiv:2206.04549v1`, showing that
near-optimal solutions to the Eldan--Singh Gaussian linear program over the Spencer discrepancy
body have linearly many coordinates near $\pm 1$, using standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2206_04549.lpMax`, `Papers.arxiv_2206_04549.optProgram`: LP supremum and
  normalized expectation $\mathrm{OPT}_A(C)$.
- `Papers.arxiv_2206_04549.optProgram_le_sqrt_two_div_pi`,
  `Papers.arxiv_2206_04549.card_spencerSignSet_ge_of_maxEntryNorm_le_one`,
  `Papers.arxiv_2206_04549.gaussianPi_lipschitz_concentration`: basic upper, supersaturation,
  and Gaussian concentration bounds.
- `Papers.arxiv_2206_04549.optProgram_ge_sub_delta`,
  `Papers.arxiv_2206_04549.prob_optProgram_submultiplicative`,
  `Papers.arxiv_2206_04549.gaussProgram_spec`: large-$C$ lower bound, averaged increment bound
  in $C$ (restricted to $\delta \in (0, 1]$; $\delta = 0$ fails when $A \ne 0$ and $n$ is large),
  and logarithmic stability of near-optimal LP points.

## Source correspondence

`arXiv:2206.04549v1` (`main.tex`), Sections 2--3: Equation (3.1) (`eq:lin-prog`), Lemmas 3.1--3.4,
Corollary 3.5 (`\delta \in (0, 1]`), and Proposition 2.3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Linear Program Optimum and Euclidean Lipschitz Continuity -/

section LinearProgramValue

/-- Maximum inner product $\sup_{y \in \Gamma_{A, C}} \langle g, y \rangle$ over the Spencer
discrepancy body. -/
noncomputable def lpMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (g : Fin n → ℝ) : ℝ :=
  sSup ((fun y ↦ dotProd g y) '' Discrepancy.spencerBody A C)

/-- Definitional formula for `lpMax`. -/
lemma lpMax_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (g : Fin n → ℝ) :
    lpMax A C g = sSup ((fun y ↦ dotProd g y) '' Discrepancy.spencerBody A C) := by rfl

private lemma abs_dotProd_le_sum_abs_of_mem_spencerBody {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {C : ℝ} {y : Fin n → ℝ}
    (hy : y ∈ Discrepancy.spencerBody A C) (g : Fin n → ℝ) :
    |dotProd g y| ≤ ∑ j : Fin n, |g j| := by
  rw [Discrepancy.mem_spencerBody_iff] at hy
  exact ((Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)).trans
    ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy.1 j) (abs_nonneg _)).trans_eq
      (by simp))

/-- The image of `Discrepancy.spencerBody A C` under `y ↦ dotProd g y` is bounded above. -/
lemma bddAbove_image_dotProd_spencerBody {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ)
    (g : Fin n → ℝ) : BddAbove ((fun y ↦ dotProd g y) '' Discrepancy.spencerBody A C) :=
  ⟨∑ j : Fin n, |g j|, by
    rintro _ ⟨y, hy, rfl⟩
    exact (le_abs_self _).trans (abs_dotProd_le_sum_abs_of_mem_spencerBody hy g)⟩

/-- Any point $y \in \Gamma_{A, C}$ bounds `lpMax A C g` from below by $\langle g, y \rangle$. -/
lemma le_lpMax_of_mem {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C : ℝ} {g y : Fin n → ℝ}
    (hy : y ∈ Discrepancy.spencerBody A C) : dotProd g y ≤ lpMax A C g :=
  le_csSup (bddAbove_image_dotProd_spencerBody A C g) (Set.mem_image_of_mem _ hy)

/-- For $C \ge 0$, `lpMax A C g` is nonnegative. -/
lemma lpMax_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (g : Fin n → ℝ) : 0 ≤ lpMax A C g := by
  simpa using le_lpMax_of_mem (g := g) (Discrepancy.zero_mem_spencerBody A hC)

/-- Upper bound on `lpMax A C g` from a uniform upper bound on `Discrepancy.spencerBody A C`. -/
lemma lpMax_le_of_forall {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C B : ℝ}
    (hne : (Discrepancy.spencerBody A C).Nonempty) (g : Fin n → ℝ)
    (hB : ∀ y ∈ Discrepancy.spencerBody A C, dotProd g y ≤ B) : lpMax A C g ≤ B :=
  csSup_le (hne.image fun y ↦ dotProd g y) (by rintro _ ⟨y, hy, rfl⟩; exact hB y hy)

/-- Trivial coordinatewise $\ell_1$ bound `lpMax A C g ≤ ∑ j, |g j|` for $C \ge 0$. -/
lemma lpMax_le_sum_abs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (g : Fin n → ℝ) : lpMax A C g ≤ ∑ j : Fin n, |g j| :=
  lpMax_le_of_forall ⟨0, Discrepancy.zero_mem_spencerBody A hC⟩ g fun _ hy ↦
    (le_abs_self _).trans (abs_dotProd_le_sum_abs_of_mem_spencerBody hy g)

/-- Monotonicity of `lpMax` in the scale parameter $C \ge 0$. -/
lemma lpMax_mono_C {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC : C₁ ≤ C₂) (g : Fin n → ℝ) : lpMax A C₁ g ≤ lpMax A C₂ g :=
  lpMax_le_of_forall ⟨0, Discrepancy.zero_mem_spencerBody A hC₁⟩ g fun _ hy ↦
    le_lpMax_of_mem (Discrepancy.spencerBody_mono A hC hy)

private lemma continuous_dotProd_left {n : ℕ} (g : Fin n → ℝ) :
    Continuous fun y : Fin n → ℝ ↦ dotProd g y := by
  change Continuous fun y : Fin n → ℝ ↦ ∑ j : Fin n, g j * y j; fun_prop

/-- Compactness attainment: for $C \ge 0$, some $y \in \Gamma_{A, C}$ attains `lpMax A C g`. -/
theorem exists_mem_spencerBody_dotProd_eq_lpMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (g : Fin n → ℝ) :
    ∃ y ∈ Discrepancy.spencerBody A C, dotProd g y = lpMax A C g := by
  obtain ⟨y, hy, hmax⟩ := (Discrepancy.isCompact_spencerBody A C).exists_isMaxOn
    ⟨0, Discrepancy.zero_mem_spencerBody A hC⟩ (continuous_dotProd_left g).continuousOn
  exact ⟨y, hy, le_antisymm (le_lpMax_of_mem hy)
    (lpMax_le_of_forall ⟨0, Discrepancy.zero_mem_spencerBody A hC⟩ g fun _ hz ↦ hmax hz)⟩

private lemma vecL2Norm_le_sqrt_of_mem_spencerBody {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {C : ℝ} {y : Fin n → ℝ}
    (hy : y ∈ Discrepancy.spencerBody A C) : vecL2Norm y ≤ √(n : ℝ) := by
  rw [Discrepancy.mem_spencerBody_iff] at hy
  exact (vecL2Norm_le_sqrt_mul_vecLinfNorm y).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) ((vecLinfNorm_le_iff y zero_le_one).mpr hy.1))

/-- Difference bound `|lpMax A C g₁ - lpMax A C g₂| ≤ √n * ‖g₁ - g₂‖₂` for $C \ge 0$. -/
theorem abs_lpMax_sub_le_sqrt_mul_vecL2Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (g₁ g₂ : Fin n → ℝ) :
    |lpMax A C g₁ - lpMax A C g₂| ≤ √(n : ℝ) * vecL2Norm (g₁ - g₂) := by
  have hone : ∀ u v : Fin n → ℝ,
      lpMax A C u - lpMax A C v ≤ √(n : ℝ) * vecL2Norm (u - v) := fun u v ↦ by
    obtain ⟨y, hy, hy_eq⟩ := exists_mem_spencerBody_dotProd_eq_lpMax A hC u; rw [← hy_eq]
    have h1 : dotProd u y - lpMax A C v ≤ dotProd (u - v) y := by
      simpa [dotProd_apply, sub_mul, Finset.sum_sub_distrib] using
        sub_le_sub_left (le_lpMax_of_mem (g := v) hy) (dotProd u y)
    rw [mul_comm]
    exact h1.trans (((le_abs_self _).trans (abs_dotProd_le_vecL2Norm _ _)).trans
      (mul_le_mul_of_nonneg_left (vecL2Norm_le_sqrt_of_mem_spencerBody hy) (vecL2Norm_nonneg _)))
  have hneg : vecL2Norm (g₂ - g₁) = vecL2Norm (g₁ - g₂) := by
    simp [vecL2Norm_apply, vecL2NormSq_apply, sub_sq_comm]
  exact abs_sub_le_iff.mpr ⟨hone g₁ g₂, hneg ▸ hone g₂ g₁⟩

private lemma dist_euclideanSpace_eq_vecL2Norm {n : ℕ} (g₁ g₂ : EuclideanSpace ℝ (Fin n)) :
    dist g₁ g₂ = vecL2Norm (g₁.ofLp - g₂.ofLp) := by
  rw [EuclideanSpace.dist_eq, vecL2Norm_apply, vecL2NormSq_apply]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.dist_eq, sq_abs]; rfl

/-- `g ↦ lpMax A C g` is `√n`-Lipschitz with respect to the Euclidean $\ell_2$ metric. -/
theorem lipschitzWith_lpMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    LipschitzWith (Real.toNNReal (√(n : ℝ)))
      (fun g : EuclideanSpace ℝ (Fin n) ↦ lpMax A C g.ofLp) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro g₁ g₂
  rw [Real.dist_eq, dist_euclideanSpace_eq_vecL2Norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact abs_lpMax_sub_le_sqrt_mul_vecL2Norm A hC g₁.ofLp g₂.ofLp

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_abs_eval_gaussianPiFin (n : ℕ) (j : Fin n) :
    Integrable (fun g : Fin n → ℝ ↦ |g j|) (Discrepancy.gaussianPiFin n) :=
  (Discrepancy.measurePreserving_eval_gaussianPi j).integrable_comp_of_integrable
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl |>.norm)

private lemma integrable_sum_abs_gaussianPiFin (n : ℕ) :
    Integrable (fun g : Fin n → ℝ ↦ ∑ j : Fin n, |g j|) (Discrepancy.gaussianPiFin n) :=
  integrable_finset_sum_aux _ fun j _ ↦ integrable_abs_eval_gaussianPiFin n j

/-- For $C \ge 0$, `lpMax A C` is integrable under the standard Gaussian product measure. -/
theorem integrable_lpMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    Integrable (lpMax A C) (Discrepancy.gaussianPiFin n) :=
  (integrable_sum_abs_gaussianPiFin n).mono'
    ((lipschitzWith_lpMax A hC).continuous.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).aestronglyMeasurable
    (.of_forall fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (lpMax_nonneg A hC g)]; exact lpMax_le_sum_abs A hC g)

/-- Normalized expected linear program value
$\mathrm{OPT}_A(C) = \mathbb{E}[\max_{y \in \Gamma_{A,C}} \langle g, y \rangle] / \sqrt{n}$. -/
noncomputable def optProgram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) : ℝ :=
  (∫ g, lpMax A C g ∂Discrepancy.gaussianPiFin n) / √(n : ℝ)

/-- Definitional formula for `optProgram`. -/
lemma optProgram_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) :
    optProgram A C = (∫ g, lpMax A C g ∂Discrepancy.gaussianPiFin n) / √(n : ℝ) := by rfl

/-- For $C \ge 0$, `optProgram A C` is nonnegative. -/
lemma optProgram_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ optProgram A C :=
  div_nonneg (integral_nonneg fun g ↦ lpMax_nonneg A hC g) (Real.sqrt_nonneg _)

/-- Monotonicity of `optProgram` in the scale parameter $C \ge 0$. -/
lemma optProgram_mono_C {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC : C₁ ≤ C₂) : optProgram A C₁ ≤ optProgram A C₂ :=
  div_le_div_of_nonneg_right
    (integral_mono (integrable_lpMax A hC₁) (integrable_lpMax A (hC₁.trans hC))
      fun g ↦ lpMax_mono_C A hC₁ hC g) (Real.sqrt_nonneg _)

end LinearProgramValue

/-! ### Section 2: Trivial Upper Bound, Supersaturation Bridge, and Gaussian Concentration -/

section BasicBounds

/-- Expected $\ell_1$ norm of a standard Gaussian: $\mathbb{E}[\sum_j |g_j|] = n \sqrt{2/\pi}$. -/
theorem integral_sum_abs_gaussianPiFin (n : ℕ) :
    ∫ g : Fin n → ℝ, (∑ j : Fin n, |g j|) ∂Discrepancy.gaussianPiFin n =
      (n : ℝ) * √(2 / Real.pi) := by
  rw [integral_finset_sum_aux _ fun j _ ↦ integrable_abs_eval_gaussianPiFin n j]
  have hcoord : ∀ j : Fin n,
      ∫ g : Fin n → ℝ, |g j| ∂Discrepancy.gaussianPiFin n = √(2 / Real.pi) := fun j ↦ by
    have hmp := Discrepancy.measurePreserving_eval_gaussianPi (ι := Fin n) j
    have hcomp := (MeasureTheory.integral_map (μ := Discrepancy.gaussianPiFin n)
      hmp.measurable.aemeasurable continuous_abs.aestronglyMeasurable).symm
    change ∫ g : Fin n → ℝ, |Function.eval j g| ∂Discrepancy.gaussianPiFin n = _
    rw [hcomp, hmp.map_eq, TauCeti.Probability.integral_abs_gaussianReal 1]; norm_num
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Half-normal upper bound $\mathrm{OPT}_A(C) \le \sqrt{2n/\pi}$ for all $C > 0$. -/
theorem optProgram_le_sqrt_two_div_pi {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (_hA : maxEntryNorm A ≤ 1) {C : ℝ} (hC : 0 < C) :
    optProgram A C ≤ √(2 * (n : ℝ) / Real.pi) := by
  rw [optProgram_def]
  have hint : ∫ g, lpMax A C g ∂Discrepancy.gaussianPiFin n ≤ (n : ℝ) * √(2 / Real.pi) :=
    (integral_mono (integrable_lpMax A hC.le) (integrable_sum_abs_gaussianPiFin n)
      fun g ↦ lpMax_le_sum_abs A hC.le g).trans_eq (integral_sum_abs_gaussianPiFin n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine (div_le_div_of_nonneg_right hint (Real.sqrt_nonneg _)).trans_eq ?_
    rw [mul_div_right_comm, Real.div_sqrt, ← Real.sqrt_mul (Nat.cast_nonneg n)]; congr 1; ring

/-- Supersaturation sign-vector lower bound: for `maxEntryNorm A ≤ 1` and $C > 0$,
$|\Gamma_{A, C} \cap \{\pm 1\}^n| \ge (2 - \delta_C)^n$. -/
theorem card_spencerSignSet_ge_of_maxEntryNorm_le_one {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1) {C : ℝ} (hC : 0 < C) :
    (2 - Discrepancy.spencerSupersatDelta C) ^ n ≤ ((Discrepancy.spencerSignSet A C).card : ℝ) :=
  Discrepancy.card_spencerSignSet_ge A (fun i j ↦ (abs_apply_le_maxEntryNorm A i j).trans hA) hC

/-- Two-sided Gaussian Lipschitz concentration on `Discrepancy.gaussianPiFin n`. -/
theorem gaussianPi_lipschitz_concentration {n : ℕ} {K : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    (hf : LipschitzWith K (fun x : EuclideanSpace ℝ (Fin n) ↦ f x.ofLp)) {t : ℝ} (ht : 0 ≤ t) :
    (Discrepancy.gaussianPiFin n).real
        {g | t ≤ |f g - ∫ y, f y ∂Discrepancy.gaussianPiFin n|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) :=
  ProbabilityTheory.measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith hf ht

/-- One-sided Gaussian Lipschitz concentration on `Discrepancy.gaussianPiFin n`. -/
theorem gaussianPi_lipschitz_one_sided_concentration {n : ℕ} {K : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    (hf : LipschitzWith K (fun x : EuclideanSpace ℝ (Fin n) ↦ f x.ofLp)) {t : ℝ} (ht : 0 ≤ t) :
    (Discrepancy.gaussianPiFin n).real
        {g | t ≤ f g - ∫ y, f y ∂Discrepancy.gaussianPiFin n} ≤
      Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) :=
  ProbabilityTheory.measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith hf ht

end BasicBounds

/-! ### Section 3: Asymptotic Sharpness for Large Scale Parameter -/

section LargeScaleSharpness

private noncomputable def bitOfReal (x : ℝ) : Bool := decide (0 ≤ x)

private lemma measurable_bitOfReal : Measurable bitOfReal := by
  classical
  intro s _; rw [show bitOfReal ⁻¹' s =
      (if true ∈ s then Ici (0 : ℝ) else ∅) ∪ (if false ∈ s then Iio (0 : ℝ) else ∅) by
    ext x; by_cases hx : 0 ≤ x <;> simp [bitOfReal, hx, not_le.mp]]
  exact (by split_ifs <;> simp [measurableSet_Ici] : MeasurableSet _).union
    (by split_ifs <;> simp [measurableSet_Iio])

private lemma gaussianPiFin_real_bitOfReal_mem_finset (n : ℕ) (S : Finset (Fin n → Bool)) :
    (Discrepancy.gaussianPiFin n).real {g | (fun j ↦ bitOfReal (g j)) ∈ S} =
      (S.card : ℝ) / (2 : ℝ) ^ n := by
  have hbit : ∀ b : Bool, ((gaussianReal 0 1).map bitOfReal) {b} = 1 / 2 := fun b ↦ by
    rw [Measure.map_apply measurable_bitOfReal (measurableSet_singleton b)]
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hint : ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 1 x = 1 / 2 := by
      rw [show (fun x : ℝ ↦ gaussianPDFReal 0 1 x) = fun x ↦ (√(2 * Real.pi))⁻¹ *
          Real.exp (-(1 / 2) * x ^ 2) from funext fun x ↦ by
            rw [TauCeti.Probability.gaussianPDFReal_zero_one]; congr 2; ring,
        integral_const_mul, integral_gaussian_Ioi (1 / 2), show Real.pi / (1 / 2 : ℝ) =
          2 * Real.pi by ring, inv_mul_eq_div, div_div_cancel_left₀ (by positivity)]; norm_num
    have htrue : gaussianReal 0 1 (bitOfReal ⁻¹' {true}) = 1 / 2 := by
      rw [show bitOfReal ⁻¹' {true} = Ici (0 : ℝ) by ext x; simp [bitOfReal],
        ← Ioi_ae_eq_Ici.measure_eq, gaussianReal_apply_eq_integral 0 one_ne_zero (Ioi 0),
        hint, ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
    cases b
    · rw [show bitOfReal ⁻¹' {false} = (bitOfReal ⁻¹' {true})ᶜ by
          ext x; cases bitOfReal x <;> simp,
        prob_compl_eq_one_sub (measurable_bitOfReal (measurableSet_singleton true)), htrue]
      norm_num
    · exact htrue
  let φ : (Fin n → ℝ) → (Fin n → Bool) := fun g j ↦ bitOfReal (g j)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun j ↦ measurable_bitOfReal.comp (measurable_pi_apply j)
  have hmap : (Discrepancy.gaussianPiFin n).map φ =
      Measure.pi (fun _ : Fin n ↦ (gaussianReal 0 1).map bitOfReal) := by
    change (Discrepancy.gaussianPi (Fin n)).map (fun g j ↦ bitOfReal (g j)) = _
    rw [Discrepancy.gaussianPi_def]
    exact Measure.pi_map_pi fun _ ↦ measurable_bitOfReal.aemeasurable
  have hsingle : ∀ b₀ : Fin n → Bool,
      ((Discrepancy.gaussianPiFin n).map φ) {b₀} = ((2 : ℝ≥0∞) ^ n)⁻¹ := fun b₀ ↦ by
    rw [hmap, show ({b₀} : Set (Fin n → Bool)) = Set.univ.pi (fun j ↦ {b₀ j}) by
      ext b; simp [funext_iff], Measure.pi_pi]; simp [hbit, ENNReal.inv_pow]
  have hfin : ((Discrepancy.gaussianPiFin n).map φ) (S : Set (Fin n → Bool)) =
      (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    rw [show (S : Set (Fin n → Bool)) = ⋃ b₀ ∈ S, ({b₀} : Set (Fin n → Bool)) by ext b; simp,
      measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]; simp [hsingle]
  rw [measureReal_def, show {g | φ g ∈ S} = φ ⁻¹' (S : Set (Fin n → Bool)) from rfl,
    ← Measure.map_apply hφ_meas S.measurableSet, hfin, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv]

private lemma dotProd_signVecOfBool_bitOfReal (n : ℕ) (g : Fin n → ℝ) :
    dotProd g (Discrepancy.signVecOfBool fun j ↦ bitOfReal (g j)) = ∑ j : Fin n, |g j| := by
  rw [dotProd_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Discrepancy.signVecOfBool_apply]; by_cases hj : 0 ≤ g j
  · simp [bitOfReal, hj, abs_of_nonneg hj]
  · simp [bitOfReal, hj, abs_of_neg (not_le.mp hj)]

/-- Explicit asymptotic deficit $\delta'_C > 0$ with $\lim_{C \to \infty} \delta'_C = 0$ in the
large-$C$ lower bound for `optProgram`. -/
noncomputable def spencerOptDeficit (C : ℝ) : ℝ :=
  if 1100 ≤ C then √(8 * Discrepancy.spencerSupersatDelta C) else 2

/-- Definitional formula for `spencerOptDeficit`. -/
lemma spencerOptDeficit_def (C : ℝ) :
    spencerOptDeficit C =
      if 1100 ≤ C then √(8 * Discrepancy.spencerSupersatDelta C) else 2 := by rfl

/-- Positivity of `spencerOptDeficit` for $C > 0$. -/
lemma spencerOptDeficit_pos {C : ℝ} (hC : 0 < C) : 0 < spencerOptDeficit C := by
  rw [spencerOptDeficit_def]; split_ifs
  · exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (Discrepancy.spencerSupersatDelta_pos hC))
  · norm_num

/-- Asymptotic vanishing $\lim_{C \to \infty} \mathrm{spencerOptDeficit}(C) = 0$. -/
theorem tendsto_spencerOptDeficit : Filter.Tendsto spencerOptDeficit Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun C : ℝ ↦ √(8 * Discrepancy.spencerSupersatDelta C))
      Filter.atTop (nhds 0) := by
    rw [← show √(8 * (0 : ℝ)) = 0 by simp]
    exact (Real.continuous_sqrt.tendsto _).comp
      (Filter.Tendsto.const_mul 8 Discrepancy.tendsto_spencerSupersatDelta)
  exact hlim.congr' ((Filter.eventually_ge_atTop (1100 : ℝ)).mono fun C hC ↦ by
    simp [spencerOptDeficit_def, hC])

private lemma spencerOptDeficit_le_sqrt_eight_div {C : ℝ} (hC : 1100 ≤ C) :
    spencerOptDeficit C ≤ √(8 / C) := by
  have hinv : Discrepancy.spencerSupersatDelta C ≤ 1 / C := by
    rw [Discrepancy.spencerSupersatDelta_def, ite_eq_left_iff.mpr fun h ↦ absurd hC h]
    refine max_le ?_ le_rfl; set E : ℝ := (2 / 3 * C) ^ 2 / 4 - 2
    rw [show (2 : ℝ) ^ (2 - (2 / 3 * C) ^ 2 / 4) = ((2 : ℝ) ^ E)⁻¹ by
      rw [show 2 - (2 / 3 * C) ^ 2 / 4 = -E by dsimp [E]; ring, Real.rpow_neg zero_le_two],
      ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two E) (by linarith), one_mul]
    have hexp4 : (36 : ℝ) ≤ Real.exp 4 :=
      ((by norm_num : (36 : ℝ) ≤ (5 / 2 : ℝ) ^ 4).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] :
          (5 / 2 : ℝ) ≤ Real.exp 1) 4)).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    have h1 : 36 * C ≤ (2 : ℝ) ^ (2 * C) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      exact ((mul_le_mul hexp4 (by linarith [Real.add_one_le_exp C] : C ≤ Real.exp C)
        (by positivity) (Real.exp_pos 4).le).trans_eq (by rw [← Real.exp_add, add_comm])).trans
        (Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9]))
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by dsimp [E]; nlinarith))
  rw [spencerOptDeficit_def, ite_eq_left_iff.mpr fun h ↦ absurd hC h,
    show 8 / C = 8 * (1 / C) by ring]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hinv (by norm_num))

/-- Large-$C$ sharpness bound: $\mathrm{OPT}_A(C) \ge \sqrt{2n/\pi} - \delta'_C \sqrt{n}$. -/
theorem optProgram_ge_sub_delta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : maxEntryNorm A ≤ 1) {C : ℝ} (hC : 0 < C) :
    √(2 * (n : ℝ) / Real.pi) - spencerOptDeficit C * √(n : ℝ) ≤ optProgram A C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [optProgram_def]
  · by_cases h1100 : 1100 ≤ C
    · have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      set δ : ℝ := Discrepancy.spencerSupersatDelta C
      let f : (Fin n → ℝ) → ℝ := fun g ↦ (lpMax A C g - ∑ j : Fin n, |g j|) / √(n : ℝ)
      have hlip : LipschitzWith 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ f x.ofLp) := by
        rw [lipschitzWith_iff_dist_le_mul]; intro g₁ g₂
        rw [Real.dist_eq, dist_euclideanSpace_eq_vecL2Norm, NNReal.coe_ofNat]
        dsimp [f]; rw [← sub_div, abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
        have htri : |(lpMax A C g₁.ofLp - ∑ j, |g₁.ofLp j|) -
            (lpMax A C g₂.ofLp - ∑ j, |g₂.ofLp j|)| ≤
            |lpMax A C g₁.ofLp - lpMax A C g₂.ofLp| +
              |((∑ j, |g₁.ofLp j|) - ∑ j, |g₂.ofLp j|)| := by
          convert abs_sub (lpMax A C g₁.ofLp - lpMax A C g₂.ofLp)
            ((∑ j, |g₁.ofLp j|) - ∑ j, |g₂.ofLp j|) using 2; ring
        have hb1 := abs_lpMax_sub_le_sqrt_mul_vecL2Norm A hC.le g₁.ofLp g₂.ofLp
        have hb2 : |((∑ j : Fin n, |g₁.ofLp j|) - ∑ j : Fin n, |g₂.ofLp j|)| ≤
            √(n : ℝ) * vecL2Norm (g₁.ofLp - g₂.ofLp) := by
          rw [← Finset.sum_sub_distrib]
          exact (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            simpa using abs_abs_sub_abs_le (g₁.ofLp j) (g₂.ofLp j))).trans
            (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ ↦ 1)
              (fun j ↦ |(g₁.ofLp - g₂.ofLp) j|))).trans_eq
            (by simp [vecL2Norm_apply, vecL2NormSq_apply, sq_abs])
        change _ ≤ 2 * vecL2Norm (g₁.ofLp - g₂.ofLp) * √(n : ℝ); linarith
      have hmean : ∫ g, f g ∂Discrepancy.gaussianPiFin n =
          optProgram A C - √(2 * (n : ℝ) / Real.pi) := by
        dsimp [f]; rw [integral_div,
          integral_sub (integrable_lpMax A hC.le) (integrable_sum_abs_gaussianPiFin n),
          sub_div, optProgram_def, integral_sum_abs_gaussianPiFin n]
        congr 1; rw [mul_div_right_comm, Real.div_sqrt, ← Real.sqrt_mul (Nat.cast_nonneg n)]
        congr 1; ring
      let t : ℝ := -(∫ g, f g ∂Discrepancy.gaussianPiFin n)
      have ht_nn : 0 ≤ t := neg_nonneg.mpr
        (hmean ▸ sub_nonpos.mpr (optProgram_le_sqrt_two_div_pi A hA hC))
      have hsub_event : {g | (fun j ↦ bitOfReal (g j)) ∈ Discrepancy.spencerSignSet A C} ⊆
          {g | t ≤ f g - ∫ y, f y ∂Discrepancy.gaussianPiFin n} := fun g hg ↦ by
        rw [Set.mem_ofPred_eq]; dsimp only [t, f]; rw [le_sub_iff_add_le, neg_add_cancel]
        exact div_nonneg (sub_nonneg.mpr ((dotProd_signVecOfBool_bitOfReal n g).symm.le.trans
          (le_lpMax_of_mem ((Discrepancy.signVecOfBool_mem_spencerBody_iff A C _).mpr hg))))
          hsqrt_pos.le
      have hδ_pos : 0 < δ := Discrepancy.spencerSupersatDelta_pos hC
      have hδ_lt1 : δ < 1 := Discrepancy.spencerSupersatDelta_lt_one_of_le h1100
      have hexp_le : Real.exp (-δ) ≤ 1 - δ / 2 := by
        rw [Real.exp_neg]; exact (inv_le_iff_one_le_mul₀' (Real.exp_pos δ)).mpr
          (by nlinarith [Real.add_one_le_exp δ])
      have hprob_lb : Real.exp (-δ * (n : ℝ)) ≤ (Discrepancy.gaussianPiFin n).real
          {g | t ≤ f g - ∫ y, f y ∂Discrepancy.gaussianPiFin n} := by
        calc Real.exp (-δ * (n : ℝ)) = (Real.exp (-δ)) ^ n := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ ((Discrepancy.spencerSignSet A C).card : ℝ) / (2 : ℝ) ^ n :=
              ((pow_le_pow_left₀ (Real.exp_pos _).le hexp_le n).trans_eq
                (by rw [← div_pow]; congr 1; ring)).trans (div_le_div_of_nonneg_right
                (card_spencerSignSet_ge_of_maxEntryNorm_le_one A hA hC) (by positivity))
          _ ≤ _ := (gaussianPiFin_real_bitOfReal_mem_finset n _).symm.le.trans
              (measureReal_mono hsub_event (measure_ne_top _ _))
      have harg := Real.exp_le_exp.mp
        (hprob_lb.trans (gaussianPi_lipschitz_one_sided_concentration hlip ht_nn))
      norm_num at harg
      have ht_le : t ≤ √(8 * δ) * √(n : ℝ) := by
        rw [← Real.sqrt_mul (mul_nonneg (by norm_num) hδ_pos.le), ← Real.sqrt_sq ht_nn]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [show spencerOptDeficit C = √(8 * δ) by simp [spencerOptDeficit_def, h1100, δ]]
      dsimp [t] at ht_le; rw [hmean] at ht_le; linarith
    · rw [show spencerOptDeficit C = 2 by simp [spencerOptDeficit_def, h1100]]
      have hsqrt_le : √(2 * (n : ℝ) / Real.pi) ≤ √(n : ℝ) := Real.sqrt_le_sqrt
        ((div_le_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_gt_d2, Nat.cast_nonneg (α := ℝ) n]))
      linarith [optProgram_nonneg A hC.le, Real.sqrt_nonneg (n : ℝ)]

end LargeScaleSharpness

/-! ### Section 4: Averaged Submultiplicativity in the Scale Parameter -/

section AveragedSubmultiplicative

/-- Repaired averaged derivative bound in $C$: for $0 \le \varepsilon \le c$, $\delta \in (0, 1]$,
and $C \ge C_0(\delta)$, at least a $5/6$ fraction of $C' \in [C, 2C]$ satisfies
$\mathrm{OPT}_A(C' + C\varepsilon) - \mathrm{OPT}_A(C') \le \delta \varepsilon \sqrt{n}$. -/
theorem prob_optProgram_submultiplicative :
    ∃ (c : ℝ) (C₀ : ℝ → ℝ), 0 < c ∧ (∀ δ > 0, 0 < C₀ δ) ∧ AntitoneOn C₀ (Set.Ioc 0 1) ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), maxEntryNorm A ≤ 1 →
        ∀ {ε δ C : ℝ}, 0 ≤ ε → ε ≤ c → 0 < δ → δ ≤ 1 → C₀ δ ≤ C →
          5 / 6 ≤ (MeasureTheory.volume.restrict (Set.Icc C (2 * C))).real
            {C' | optProgram A (C' + C * ε) - optProgram A C' ≤ δ * ε * √(n : ℝ)} / C := by
  refine ⟨1 / 216, fun δ ↦ 1100 + 8 * (432 / δ) ^ 2, by norm_num,
    fun δ _ ↦ by linarith [show 0 ≤ 8 * (432 / δ) ^ 2 by positivity], ?_, ?_⟩
  · intro δ₁ hδ₁ δ₂ hδ₂ hle; simp only
    linarith [pow_le_pow_left₀ (div_nonneg (by norm_num) hδ₂.1.le)
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 432) hδ₁.1 hle) 2]
  · intro m n A hA ε δ C hε0 hεc hδ0 _hδ1 hC
    have hC1100 : 1100 ≤ C := by linarith [show 0 ≤ 8 * (432 / δ) ^ 2 by positivity]
    have hC_pos : 0 < C := by linarith
    have huniv : (MeasureTheory.volume.restrict (Set.Icc C (2 * C))).real Set.univ / C = 1 := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), show 2 * C - C = C by ring, div_self hC_pos.ne']
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · rw [show {C' | optProgram A (C' + C * 0) - optProgram A C' ≤ δ * 0 * √(n : ℝ)} =
        Set.univ by ext C'; simp, huniv]; norm_num
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [show {C' | optProgram A (C' + C * ε) - optProgram A C' ≤ δ * ε * √((0 : ℕ) : ℝ)} =
          Set.univ by ext C'; simp [optProgram_def], huniv]; norm_num
      · have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        let K : ℕ := ⌊1 / (9 * ε)⌋₊; have h9ε_pos : 0 < 9 * ε := by positivity
        let x : ℕ → ℝ := fun i ↦ C + C * (i : ℝ) * (9 * ε)
        have hx0 : x 0 = C := by simp [x]
        have hx_mono : Monotone x := fun i j hij ↦ by
          dsimp [x]; nlinarith [Nat.cast_le (α := ℝ).mpr hij, mul_pos hC_pos h9ε_pos]
        have hx_nn : ∀ i, 0 ≤ x i :=
          fun i ↦ hC_pos.le.trans (hx0.symm.le.trans (hx_mono (Nat.zero_le i)))
        have hxK_le : x K ≤ 2 * C := by
          dsimp [x]; have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / (9 * ε))) hC_pos.le) h9ε_pos.le
          exact (by linarith : C + C * (K : ℝ) * (9 * ε) ≤
            C + C * (1 / (9 * ε)) * (9 * ε)).trans_eq (by field_simp [h9ε_pos.ne']; ring)
        let P : ℕ → Prop := fun i ↦ optProgram A (x (i + 1)) - optProgram A (x i) ≤ δ * ε * √(n : ℝ)
        let G : Finset ℕ := (Finset.range K).filter P
        let B : Finset ℕ := (Finset.range K).filter (fun i ↦ ¬ P i)
        have hGB_card : G.card + B.card = K := by
          have hUB : G ∪ B = Finset.range K := by
            ext i; simp only [G, B, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h ↦ h.elim And.left And.left,
              fun hi ↦ (em _).imp (fun h ↦ ⟨hi, h⟩) (fun h ↦ ⟨hi, h⟩)⟩
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
            hUB, Finset.card_range]
        have hB_bound : (B.card : ℝ) * (δ * ε * √(n : ℝ)) ≤ spencerOptDeficit C * √(n : ℝ) := by
          rw [show (B.card : ℝ) * (δ * ε * √(n : ℝ)) = ∑ _i ∈ B, (δ * ε * √(n : ℝ)) by
            rw [Finset.sum_const, nsmul_eq_mul]]
          refine (((Finset.sum_le_sum fun i hi ↦ le_of_not_ge (Finset.mem_filter.mp hi).2).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
              sub_nonneg.mpr (optProgram_mono_C A (hx_nn i) (hx_mono (Nat.le_succ i))))).trans_eq
            (by rw [Finset.sum_range_sub (fun i ↦ optProgram A (x i)) K, hx0])).trans ?_
          linarith [optProgram_le_sqrt_two_div_pi A hA
            (lt_of_lt_of_le hC_pos (hx0.symm.le.trans (hx_mono (Nat.zero_le K)))),
            optProgram_ge_sub_delta A hA hC_pos]
        have hdef_le : spencerOptDeficit C ≤ δ / 432 :=
          ((spencerOptDeficit_le_sqrt_eight_div hC1100).trans (Real.sqrt_le_sqrt
            ((div_le_iff₀ hC_pos).mpr (by
              rw [show (8 : ℝ) = (δ / 432) ^ 2 * (8 * (432 / δ) ^ 2) by field_simp [hδ0.ne']]
              exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))))).trans_eq
            (Real.sqrt_sq (by positivity))
        have h8εB : (8 * ε) * (B.card : ℝ) ≤ 1 / 54 := le_of_mul_le_mul_right (by
          nlinarith [le_of_mul_le_mul_right (by linarith) hsqrt_pos, hdef_le]) hδ0
        have h8εG : 5 / 6 ≤ (8 * ε) * (G.card : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left (Nat.sub_one_lt_floor (1 / (9 * ε))).le
            (by positivity : 0 ≤ 8 * ε)
          have h2 : (8 * ε) * (1 / (9 * ε) - 1) = 8 / 9 - 8 * ε := by field_simp [hε_pos.ne']
          have hcast : (G.card : ℝ) + (B.card : ℝ) = (K : ℝ) := by exact_mod_cast hGB_card
          nlinarith
        let I : ℕ → Set ℝ := fun i ↦ Set.Ico (x i) (x i + 8 * C * ε)
        have hstep_le : ∀ i, x i + 8 * C * ε ≤ x (i + 1) := fun i ↦ by
          dsimp [x]; push_cast; nlinarith [mul_pos hC_pos hε_pos]
        have hI_disj : PairwiseDisjoint (G : Set ℕ) I := by
          intro i hi j hj hij; wlog hlt : i < j generalizing i j
          · exact (this hj hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
          rw [Function.onFun, Set.disjoint_left]; intro C' hCi hCj
          linarith [hCi.2, hCj.1, hstep_le i, hx_mono hlt]
        let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc C (2 * C))
        have hμ_I : ∀ i ∈ G, μ.real (I i) = 8 * C * ε := fun i hi ↦ by
          have hsub : I i ⊆ Set.Icc C (2 * C) := fun C' hC' ↦
            ⟨(hx0.symm.le.trans (hx_mono (Nat.zero_le i))).trans hC'.1, hC'.2.le.trans
              ((hstep_le i).trans ((hx_mono (Finset.mem_range.mp
                (Finset.mem_filter.mp hi).1)).trans hxK_le))⟩
          rw [measureReal_def, Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub,
            Real.volume_Ico, ENNReal.toReal_ofReal (by linarith [mul_pos hC_pos hε_pos])]; ring
        have hUnion_sub : (⋃ i ∈ G, I i) ⊆
            {C' | optProgram A (C' + C * ε) - optProgram A C' ≤ δ * ε * √(n : ℝ)} := by
          intro C' hC'; rcases Set.mem_iUnion₂.mp hC' with ⟨i, hi, hCi⟩
          have hC'_le : C' + C * ε ≤ x (i + 1) := by
            have : x i + 8 * C * ε + C * ε = x (i + 1) := by dsimp [x]; push_cast; ring
            linarith [hCi.2]
          dsimp; linarith [(Finset.mem_filter.mp hi).2, optProgram_mono_C A
            (by linarith [hx_nn i, hCi.1, mul_pos hC_pos hε_pos]) hC'_le,
            optProgram_mono_C A (hx_nn i) hCi.1]
        rw [le_div_iff₀ hC_pos]
        exact (((mul_le_mul_of_nonneg_right h8εG hC_pos.le).trans_eq (by
          rw [show ∑ i ∈ G, μ.real (I i) = ((8 * ε) * (G.card : ℝ)) * C by
            rw [Finset.sum_congr rfl hμ_I, Finset.sum_const, nsmul_eq_mul]; ring])).trans_eq
          (measureReal_biUnion_finset hI_disj (fun _ _ ↦ measurableSet_Ico)).symm).trans
          (measureReal_mono hUnion_sub (measure_ne_top _ _))

end AveragedSubmultiplicative

/-! ### Section 5: Logarithmic Stability of the Gaussian Linear Program -/

section GaussianProgramStability

private lemma measureReal_compl_eq_one_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_def, prob_compl_eq_one_sub hs, ENNReal.toReal_sub_of_le prob_le_one
    ENNReal.one_ne_top, ENNReal.toReal_one, ← measureReal_def]

private lemma prob_vecL2Norm_le_two_sqrt_ge (n : ℕ) :
    1 - 2 * Real.exp (-(1 / 2 : ℝ) * (n : ℝ)) ≤
      (Discrepancy.gaussianPiFin n).real {g | vecL2Norm g ≤ 2 * √(n : ℝ)} := by
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin n), vecL2Norm z.ofLp = ‖z‖ := fun z ↦ by
    rw [EuclideanSpace.norm_eq, vecL2Norm_apply, vecL2NormSq_apply]; simp [Real.norm_eq_abs, sq_abs]
  have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ vecL2Norm x.ofLp) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_euclideanSpace_eq_vecL2Norm, hnorm x, hnorm y]
    exact (abs_norm_sub_norm_le x y).trans_eq (hnorm (x - y)).symm
  have hsq_eval : ∀ j : Fin n,
      Integrable (fun g : Fin n → ℝ ↦ (g j) ^ 2) (Discrepancy.gaussianPiFin n) := fun j ↦
    (Discrepancy.measurePreserving_eval_gaussianPi (ι := Fin n) j).integrable_comp_of_integrable
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
  have hint : Integrable (fun g : Fin n → ℝ ↦ vecL2Norm g) (Discrepancy.gaussianPiFin n) :=
    ((integrable_sum_abs_gaussianPiFin n).const_mul (√(n : ℝ))).mono'
      (hlip.continuous.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable (.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (vecL2Norm_nonneg g)]
        exact (vecL2Norm_le_sqrt_mul_vecLinfNorm g).trans (mul_le_mul_of_nonneg_left
          ((vecLinfNorm_le_iff g (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun j ↦
            Finset.single_le_sum (f := fun i ↦ |g i|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ j)) (Real.sqrt_nonneg _)))
  have hsq_eq : (fun g : Fin n → ℝ ↦ (vecL2Norm g) ^ 2) = vecL2NormSq :=
    funext fun g ↦ by rw [vecL2Norm_apply, Real.sq_sqrt (vecL2NormSq_nonneg g)]
  have hmean_sq : ∫ g : Fin n → ℝ, vecL2NormSq g ∂Discrepancy.gaussianPiFin n = (n : ℝ) := by
    simp_rw [vecL2NormSq_apply]; rw [integral_finset_sum_aux Finset.univ fun j _ ↦ hsq_eval j]
    have hcoord : ∀ j : Fin n, ∫ g : Fin n → ℝ, (g j) ^ 2 ∂Discrepancy.gaussianPiFin n = 1 :=
      fun j ↦ by
        have hmp := Discrepancy.measurePreserving_eval_gaussianPi (ι := Fin n) j
        have hcomp := (MeasureTheory.integral_map (μ := Discrepancy.gaussianPiFin n)
          hmp.measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
        change ∫ g : Fin n → ℝ, (Function.eval j g) ^ 2 ∂Discrepancy.gaussianPiFin n = _
        rw [hcomp, hmp.map_eq, TauCeti.Probability.integral_sq_gaussianReal 0 1]; simp
    simp [hcoord]
  have hmean_le : ∫ g : Fin n → ℝ, vecL2Norm g ∂Discrepancy.gaussianPiFin n ≤ √(n : ℝ) := by
    have hvar := variance_eq_sub ((memLp_two_iff_integrable_sq hint.aestronglyMeasurable).mpr
      (hsq_eq ▸ integrable_finset_sum_aux Finset.univ fun j _ ↦ hsq_eval j))
    rw [← Real.sqrt_sq (integral_nonneg fun g ↦ vecL2Norm_nonneg g)]
    exact Real.sqrt_le_sqrt (by
      dsimp only [Pi.pow_apply] at hvar
      linarith [hvar, variance_nonneg vecL2Norm (Discrepancy.gaussianPiFin n), hsq_eq ▸ hmean_sq])
  have hm : MeasurableSet {g : Fin n → ℝ | vecL2Norm g ≤ 2 * √(n : ℝ)} :=
    (isClosed_le (hlip.continuous.comp (PiLp.continuous_toLp 2 _)) continuous_const).measurableSet
  have hcompl_sub : {g : Fin n → ℝ | vecL2Norm g ≤ 2 * √(n : ℝ)}ᶜ ⊆
      {g | √(n : ℝ) ≤ |vecL2Norm g - ∫ y, vecL2Norm y ∂Discrepancy.gaussianPiFin n|} := fun g hg ↦
    (by simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le] at hg; linarith : √(n : ℝ) ≤
      vecL2Norm g - ∫ y, vecL2Norm y ∂Discrepancy.gaussianPiFin n).trans (le_abs_self _)
  have htail := gaussianPi_lipschitz_concentration hlip (Real.sqrt_nonneg n)
  rw [show -√(n : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -(1 / 2 : ℝ) * (n : ℝ) by
    rw [Real.sq_sqrt (Nat.cast_nonneg n), NNReal.coe_one]; ring] at htail
  have hle := (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans htail
  rw [measureReal_compl_eq_one_sub _ hm] at hle; linarith

private noncomputable def restrictedLpMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ)
    (S : Finset (Fin n)) (g : Fin n → ℝ) : ℝ :=
  sSup ((fun y ↦ dotProd g y) '' {y ∈ Discrepancy.spencerBody A C | ∀ j ∉ S, y j = 0})

private lemma bddAbove_image_dotProd_restricted {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (S : Finset (Fin n)) (g : Fin n → ℝ) :
    BddAbove ((fun z ↦ dotProd g z) '' {z ∈ Discrepancy.spencerBody A C | ∀ j ∉ S, z j = 0}) :=
  (bddAbove_image_dotProd_spencerBody A C g).mono (Set.image_mono fun _ hz ↦ hz.1)

private lemma restrictedLpMax_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (S : Finset (Fin n)) (g : Fin n → ℝ) : 0 ≤ restrictedLpMax A C S g := by
  simpa [restrictedLpMax] using le_csSup (bddAbove_image_dotProd_restricted A C S g)
    (Set.mem_image_of_mem _ ⟨Discrepancy.zero_mem_spencerBody A hC, fun _ _ ↦ rfl⟩)

private lemma restrictedLpMax_mono_C {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (S : Finset (Fin n)) (g : Fin n → ℝ) :
    restrictedLpMax A C₁ S g ≤ restrictedLpMax A C₂ S g :=
  csSup_le ⟨dotProd g 0, Set.mem_image_of_mem _
    ⟨Discrepancy.zero_mem_spencerBody A hC₁, fun _ _ ↦ rfl⟩⟩ (by
      rintro _ ⟨z, hz, rfl⟩; exact le_csSup (bddAbove_image_dotProd_restricted A C₂ S g)
        (Set.mem_image_of_mem _ ⟨Discrepancy.spencerBody_mono A hC hz.1, hz.2⟩))

private lemma exists_mem_restricted_dotProd_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (S : Finset (Fin n)) (g : Fin n → ℝ) :
    ∃ y ∈ Discrepancy.spencerBody A C, (∀ j ∉ S, y j = 0) ∧
      dotProd g y = restrictedLpMax A C S g := by
  let K : Set (Fin n → ℝ) := {y ∈ Discrepancy.spencerBody A C | ∀ j ∉ S, y j = 0}
  have hK_comp : IsCompact K := by
    rw [show K = Discrepancy.spencerBody A C ∩
        ⋂ j ∈ (Finset.univ \ S), {y : Fin n → ℝ | y j = 0} by ext y; simp [K]]
    exact (Discrepancy.isCompact_spencerBody A C).inter_right
      (isClosed_biInter fun j _ ↦ isClosed_eq (continuous_apply j) continuous_const)
  have h0 : (0 : Fin n → ℝ) ∈ K := ⟨Discrepancy.zero_mem_spencerBody A hC, fun _ _ ↦ rfl⟩
  obtain ⟨y, hy, hmax⟩ := hK_comp.exists_isMaxOn ⟨0, h0⟩ (continuous_dotProd_left g).continuousOn
  exact ⟨y, hy.1, hy.2, le_antisymm
    (le_csSup (bddAbove_image_dotProd_restricted A C S g) (Set.mem_image_of_mem _ hy))
    (csSup_le ⟨dotProd g 0, Set.mem_image_of_mem _ h0⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hmax hz))⟩

private lemma lipschitzWith_restrictedLpMax_div_sqrt {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) (S : Finset (Fin n)) (hn : 0 < n) :
    LipschitzWith 1
      (fun x : EuclideanSpace ℝ (Fin n) ↦ restrictedLpMax A C S x.ofLp / √(n : ℝ)) := by
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hone : ∀ u v : Fin n → ℝ,
      restrictedLpMax A C S u - restrictedLpMax A C S v ≤ vecL2Norm (u - v) * √(n : ℝ) := by
    intro u v; obtain ⟨y, hy, hyS, hy_eq⟩ := exists_mem_restricted_dotProd_eq A hC S u
    rw [← hy_eq]
    have h1 : dotProd u y - restrictedLpMax A C S v ≤ dotProd (u - v) y :=
      (sub_le_sub_left (le_csSup (bddAbove_image_dotProd_restricted A C S v)
        (Set.mem_image_of_mem _ ⟨hy, hyS⟩)) (dotProd u y)).trans_eq
        (by simp [dotProd_apply, sub_mul, Finset.sum_sub_distrib])
    exact h1.trans (((le_abs_self _).trans (abs_dotProd_le_vecL2Norm _ _)).trans
      (mul_le_mul_of_nonneg_left (vecL2Norm_le_sqrt_of_mem_spencerBody hy) (vecL2Norm_nonneg _)))
  rw [lipschitzWith_iff_dist_le_mul]; intro g₁ g₂
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_euclideanSpace_eq_vecL2Norm, ← sub_div,
    abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
  have hneg : vecL2Norm (g₂.ofLp - g₁.ofLp) = vecL2Norm (g₁.ofLp - g₂.ofLp) := by
    simp [vecL2Norm_apply, vecL2NormSq_apply, sub_sq_comm]
  exact abs_sub_le_iff.mpr ⟨hone g₁.ofLp g₂.ofLp, hneg ▸ hone g₂.ofLp g₁.ofLp⟩

private lemma orderIso_symm_orderEmbOfFin {n : ℕ} (S : Finset (Fin n)) (t : Fin S.card)
    (hm : S.orderEmbOfFin rfl t ∈ S) :
    (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl t, hm⟩ = t :=
  (S.orderIsoOfFin rfl).injective (Subtype.ext
    (by rw [OrderIso.apply_symm_apply, Finset.coe_orderIsoOfFin_apply]))

private lemma measurePreserving_colRestrict_gaussianPiFin {n : ℕ} (S : Finset (Fin n)) :
    MeasurePreserving (fun g : Fin n → ℝ ↦ fun t : Fin S.card ↦ g (S.orderEmbOfFin rfl t))
      (Discrepancy.gaussianPiFin n) (Discrepancy.gaussianPiFin S.card) := by
  have hmeas : Measurable (fun g : Fin n → ℝ ↦ fun t : Fin S.card ↦ g (S.orderEmbOfFin rfl t)) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply _
  refine ⟨hmeas, ?_⟩; symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let sExt : Fin n → Set ℝ := fun j ↦
    if hj : j ∈ S then s ((S.orderIsoOfFin rfl).symm ⟨j, hj⟩) else Set.univ
  have hpre : ((fun g : Fin n → ℝ ↦ fun t : Fin S.card ↦ g (S.orderEmbOfFin rfl t)) ⁻¹'
      Set.univ.pi s) = Set.univ.pi sExt := by
    ext g; simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, sExt]
    refine ⟨fun h j ↦ ?_, fun h t ↦ ?_⟩
    · split_ifs with hj
      · simpa [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply] using
          h ((S.orderIsoOfFin rfl).symm ⟨j, hj⟩)
      · trivial
    · have hm := S.orderEmbOfFin_mem rfl t; have ht := h (S.orderEmbOfFin rfl t)
      simp only [hm, ↓reduceDIte] at ht; rwa [orderIso_symm_orderEmbOfFin S t hm] at ht
  rw [hpre]; change Discrepancy.gaussianPi (Fin n) (Set.univ.pi sExt) = _
  rw [Discrepancy.gaussianPi_def, Measure.pi_pi, ← Finset.prod_mul_prod_compl S,
    Finset.prod_eq_one (s := Sᶜ) fun j hj ↦ by simp [sExt, Finset.mem_compl.mp hj], mul_one,
    ← Finset.prod_coe_sort S,
    ← Equiv.prod_comp (S.orderIsoOfFin rfl).toEquiv fun x : S ↦ gaussianReal 0 1 (sExt x.1)]
  refine Finset.prod_congr rfl fun t _ ↦ ?_; dsimp only [sExt, OrderIso.coe_toEquiv]
  simp only [(S.orderIsoOfFin rfl t).2, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply]

private lemma sum_ite_mem_orderIso {n : ℕ} (S : Finset (Fin n)) (u : Fin n → ℝ)
    (w : Fin S.card → ℝ) :
    ∑ j : Fin n, u j * (if hj : j ∈ S then w ((S.orderIsoOfFin rfl).symm ⟨j, hj⟩) else 0) =
      ∑ t : Fin S.card, u (S.orderEmbOfFin rfl t) * w t := by
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hj],
    ← Finset.sum_coe_sort S, ← Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [OrderIso.coe_toEquiv, Finset.coe_orderIsoOfFin_apply]
  have hm := S.orderEmbOfFin_mem rfl t
  simp only [hm, ↓reduceDIte, orderIso_symm_orderEmbOfFin S t hm]

private lemma lpMax_colRestrict_div_three_le_restrictedLpMax {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) (S : Finset (Fin n)) (g : Fin n → ℝ) :
    lpMax (colRestrict A S) (C / 3) (fun t : Fin S.card ↦ g (S.orderEmbOfFin rfl t)) ≤
      restrictedLpMax A C S g := by
  have hC3 : 0 ≤ C / 3 := div_nonneg hC (by norm_num)
  obtain ⟨w, hw, hw_eq⟩ := exists_mem_spencerBody_dotProd_eq_lpMax (colRestrict A S) hC3
    (fun t ↦ g (S.orderEmbOfFin rfl t))
  rw [← hw_eq]
  let y : Fin n → ℝ := fun j ↦
    if hj : j ∈ S then w ((S.orderIsoOfFin rfl).symm ⟨j, hj⟩) else 0
  have hy_mem : y ∈ Discrepancy.spencerBody A C := by
    rw [Discrepancy.mem_spencerBody_iff] at hw ⊢
    refine ⟨fun j ↦ by dsimp [y]; split_ifs <;> [exact hw.1 _; simp], fun i ↦ ?_⟩
    rw [show ∑ j : Fin n, A i j * y j = ∑ t : Fin S.card, colRestrict A S i t * w t by
      simpa [y, colRestrict_apply] using sum_ite_mem_orderIso S (fun j ↦ A i j) w]
    exact ((hw.2 i).trans (spencerThreshold_submatrix_le (Finset.card_le_univ S) le_rfl
      hC3)).trans_eq (by simp [Discrepancy.spencerThreshold_apply]; ring)
  rw [show dotProd (fun t : Fin S.card ↦ g (S.orderEmbOfFin rfl t)) w = dotProd g y from
    (sum_ite_mem_orderIso S g w).symm]
  exact le_csSup (bddAbove_image_dotProd_restricted A C S g)
    (Set.mem_image_of_mem _ ⟨hy_mem, fun j hj ↦ by simp [y, hj]⟩)

private lemma four_lt_log_hundred : (4 : ℝ) < Real.log 100 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr ((show Real.exp 4 = (Real.exp 1) ^ 4 by
    rw [← Real.exp_nat_mul]; norm_num).symm ▸ (pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans
    (by norm_num : _ < (3 : ℝ))) (Real.exp_pos 1).le (by decide : 4 ≠ 0)).trans (by norm_num))

private lemma log_le_sqrt_div_of_ge {x : ℝ} (hx : (2 : ℝ) ^ 24 ≤ x) : Real.log x ≤ √x / 128 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy_ge : (4096 : ℝ) ≤ √x :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4096)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hlog512 : Real.log 512 ≤ 9 := by
    rw [show (512 : ℝ) = (2 : ℝ) ^ 9 by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  have hlogy : Real.log (√x) ≤ √x / 512 + 8 := by
    rw [show √x = 512 * (√x / 512) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < √x / 512)]
  have hlogx : Real.log x = 2 * Real.log (√x) := by
    rw [show x = √x ^ 2 from (Real.sq_sqrt hx_pos.le).symm, Real.log_pow]; norm_num
  linarith

private lemma choose_le_exp_linear {n r : ℕ} (hr : (r : ℝ) ≤ (n : ℝ) / 2000) :
    (Nat.choose n r : ℝ) ≤ Real.exp ((n : ℝ) / 100) := by
  have hrn : r ≤ n := by
    exact_mod_cast (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity] : (r : ℝ) ≤ n)
  have hbinom : (Nat.choose n r : ℝ) * (1 / 200 : ℝ) ^ r ≤ Real.exp ((n : ℝ) / 200) := by
    have hsum : (Nat.choose n r : ℝ) * (1 / 200 : ℝ) ^ r ≤ (1 + (1 / 200 : ℝ)) ^ n := by
      rw [show (Nat.choose n r : ℝ) * (1 / 200 : ℝ) ^ r =
          (1 / 200 : ℝ) ^ r * (1 : ℝ) ^ (n - r) * (Nat.choose n r : ℝ) by ring,
        add_comm (1 : ℝ), add_pow]
      exact Finset.single_le_sum (f := fun m ↦ (1 / 200 : ℝ) ^ m * (1 : ℝ) ^ (n - m) *
        (Nat.choose n m : ℝ)) (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
    exact (hsum.trans (pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (1 / 200 : ℝ)] :
        (1 + (1 / 200 : ℝ)) ≤ Real.exp (1 / 200)) n)).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have h200_le : (200 : ℝ) ^ r ≤ Real.exp (6 * (r : ℝ)) := by
    have h200_exp : (200 : ℝ) ≤ Real.exp 6 :=
      ((by norm_num : (200 : ℝ) ≤ (27 / 10 : ℝ) ^ 6).trans (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9] : (27 / 10 : ℝ) ≤ Real.exp 1) 6)).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num)
    rw [show 6 * (r : ℝ) = (r : ℝ) * 6 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h200_exp r
  have hmul : (Nat.choose n r : ℝ) ≤ (200 : ℝ) ^ r * Real.exp ((n : ℝ) / 200) := by
    have h1 := mul_le_mul_of_nonneg_left hbinom (by positivity : (0 : ℝ) ≤ (200 : ℝ) ^ r)
    rw [mul_left_comm, ← mul_pow] at h1; norm_num at h1; exact h1
  exact (hmul.trans (mul_le_mul_of_nonneg_right h200_le (Real.exp_pos _).le)).trans
    (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))

private lemma exp_neg_32_le_one_div_sixty : Real.exp (-32) ≤ 1 / 60 := by
  have hpow : (2 : ℝ) ^ 32 ≤ Real.exp 32 :=
    (show (32 : ℝ) = ((32 : ℕ) : ℝ) * 1 by norm_num).symm ▸ Real.exp_nat_mul 1 32 ▸
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 32
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 32) (by norm_num)]
  linarith [show (60 : ℝ) ≤ 2 ^ 32 by norm_num]

private lemma prob_all_abs_le_half_le (n : ℕ) :
    (Discrepancy.gaussianPiFin n).real {g : Fin n → ℝ | ∀ j : Fin n, |g j| ≤ 1 / 2} ≤
      (1 / 2 : ℝ) ^ n := by
  have h1d : (gaussianReal 0 1).real (Icc (-1 / 2 : ℝ) (1 / 2)) ≤ 1 / 2 := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Icc (-1 / 2 : ℝ) (1 / 2)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        gaussianPDFReal_nonneg 0 1 x)]
    have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 1 / 2 := fun x ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hsqrt_gt : (2 : ℝ) < √(2 * Real.pi) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
        ).symm.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d2]))
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
        (by positivity)).trans (by simpa [one_div] using inv_anti₀ (by norm_num) hsqrt_gt.le)
    refine (setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (by simp)) measurableSet_Icc fun x _ ↦ hpdf_le x).trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [show {g : Fin n → ℝ | ∀ j : Fin n, |g j| ≤ 1 / 2} =
      Set.univ.pi (fun _ : Fin n ↦ Icc (-1 / 2 : ℝ) (1 / 2)) by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left, mem_Icc, abs_le]
    exact ⟨fun h j ↦ ⟨by linarith [(h j).1], (h j).2⟩, fun h j ↦ ⟨by linarith [(h j).1], (h j).2⟩⟩,
    Discrepancy.gaussianPi_real_pi]
  simpa using pow_le_pow_left₀ measureReal_nonneg h1d n

private lemma measurable_ite_pos_of_continuous_monotone {n : ℕ} {f : (Fin n → ℝ) → ℝ → ℝ}
    (hf_cont : ∀ C > 0, Continuous fun g ↦ f g C)
    (hf_mono : ∀ g {C₁ C₂ : ℝ}, 0 < C₁ → C₁ ≤ C₂ → f g C₁ ≤ f g C₂)
    (hf_right : ∀ g {C b : ℝ}, 0 < C → f g C < b → ∃ δ > 0, f g (C + δ) < b) :
    Measurable (fun p : (Fin n → ℝ) × ℝ ↦ if 0 < p.2 then f p.1 p.2 else 0) := by
  refine measurable_of_Iio fun b ↦ ?_
  have hlt_meas : MeasurableSet {p : (Fin n → ℝ) × ℝ | 0 < p.2 ∧ f p.1 p.2 < b} := by
    let S_grid : ℕ → ℕ → Set ((Fin n → ℝ) × ℝ) := fun k j ↦
      {g | f g (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) < b} ×ˢ
        Set.Ico (((j : ℕ) : ℝ) / (2 : ℝ) ^ k) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)
    rw [show {p : (Fin n → ℝ) × ℝ | 0 < p.2 ∧ f p.1 p.2 < b} =
        {p : (Fin n → ℝ) × ℝ | 0 < p.2} ∩ ⋃ (k : ℕ) (j : ℕ), S_grid k j by
      ext ⟨g, C⟩
      simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iUnion, S_grid, mem_prod, mem_Ico]
      refine ⟨fun ⟨hC, hlt⟩ ↦ ⟨hC, ?_⟩,
        fun ⟨hC, k, j, hlt, _, hj2⟩ ↦ ⟨hC, (hf_mono g hC hj2.le).trans_lt hlt⟩⟩
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := hf_right g hC hlt
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
      have hk_pow : 1 / δ < (2 : ℝ) ^ k :=
        hk.trans (by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2))
      let j : ℕ := ⌊(2 : ℝ) ^ k * C⌋₊; have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ k * C := Nat.floor_le (by positivity)
      have hlt_j1 : (2 : ℝ) ^ k * C < ((j + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have hj2_le : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ C + δ := by
        have h1 : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ C + 1 / (2 : ℝ) ^ k := by
          rw [div_le_iff₀ hpow_pos, add_mul, one_div_mul_cancel hpow_pos.ne']
          push_cast at hj_le ⊢; linarith
        have h2 : 1 / (2 : ℝ) ^ k ≤ δ := by
          rw [div_le_iff₀ hpow_pos, mul_comm, ← div_le_iff₀ hδ_pos]; exact hk_pow.le
        linarith
      exact ⟨k, j, (hf_mono g (by positivity) hj2_le).trans_lt hδ_lt,
        (div_le_iff₀ hpow_pos).mpr (by linarith), (lt_div_iff₀ hpow_pos).mpr (by linarith)⟩]
    exact (measurable_snd measurableSet_Ioi).inter (MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun j ↦ (isOpen_lt (hf_cont _ (by positivity))
        continuous_const).measurableSet.prod measurableSet_Ico)
  rw [show (fun p : (Fin n → ℝ) × ℝ ↦ if 0 < p.2 then f p.1 p.2 else 0) ⁻¹' Set.Iio b =
      {p : (Fin n → ℝ) × ℝ | 0 < p.2 ∧ f p.1 p.2 < b} ∪
      ({p : (Fin n → ℝ) × ℝ | ¬ 0 < p.2} ∩ {p | (0 : ℝ) < b}) by
    ext p; simp only [mem_preimage, mem_Iio, mem_union, Set.mem_ofPred_eq, mem_inter_iff]
    by_cases hp : 0 < p.2 <;> simp [hp]]
  exact hlt_meas.union ((measurable_snd measurableSet_Ioi).compl.inter (MeasurableSet.const _))

private lemma sSup_dotProd_right_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (K : ℝ → Set (Fin n → ℝ)) (g : Fin n → ℝ) {C b : ℝ} (hC : 0 < C)
    (hK_sub : ∀ C' > 0, K C' ⊆ Discrepancy.spencerBody A C')
    (hK_zero : ∀ C' > 0, (0 : Fin n → ℝ) ∈ K C')
    (hK_scale : ∀ {C₁ C₂ : ℝ}, 0 < C₁ → C₁ ≤ C₂ → ∀ y ∈ K C₂, (fun j ↦ (C₁ / C₂) * y j) ∈ K C₁)
    (hK_att : ∀ C' > 0, ∃ y ∈ K C', dotProd g y = sSup ((fun z ↦ dotProd g z) '' K C'))
    (hlt : sSup ((fun z ↦ dotProd g z) '' K C) < b) :
    ∃ δ > 0, sSup ((fun z ↦ dotProd g z) '' K (C + δ)) < b := by
  let B : ℝ := ∑ j : Fin n, |g j| + 1; have hB_pos : 0 < B := by positivity
  let f : ℝ → ℝ := fun C' ↦ sSup ((fun z ↦ dotProd g z) '' K C')
  let δ : ℝ := (b - f C) * C / (2 * B); have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, ?_⟩; have hCδ : 0 < C + δ := add_pos hC hδ_pos
  obtain ⟨y, hy, hy_eq⟩ := hK_att (C + δ) hCδ
  have hbdd : ∀ C' > 0, BddAbove ((fun z ↦ dotProd g z) '' K C') := fun C' hC' ↦
    (bddAbove_image_dotProd_spencerBody A C' g).mono (Set.image_mono (hK_sub C' hC'))
  have hdot_C : dotProd g (fun j ↦ (C / (C + δ)) * y j) = (C / (C + δ)) * f (C + δ) := by
    rw [show f (C + δ) = dotProd g y from hy_eq.symm, dotProd_apply, dotProd_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hle_C : (C / (C + δ)) * f (C + δ) ≤ f C := hdot_C ▸ le_csSup (hbdd C hC)
    (Set.mem_image_of_mem _ (hK_scale hC (by linarith) y hy))
  have hf_nn : 0 ≤ f (C + δ) := by
    simpa [f] using le_csSup (hbdd (C + δ) hCδ) (Set.mem_image_of_mem _ (hK_zero (C + δ) hCδ))
  have hf_le_B : f (C + δ) ≤ B := by
    have h1 : f (C + δ) ≤ ∑ j : Fin n, |g j| := csSup_le
      ⟨dotProd g 0, Set.mem_image_of_mem _ (hK_zero (C + δ) hCδ)⟩ fun _ ⟨z, hz, h⟩ ↦
        h ▸ (le_abs_self _).trans (abs_dotProd_le_sum_abs_of_mem_spencerBody (hK_sub _ hCδ hz) g)
    dsimp [B]; linarith
  have h1 : f (C + δ) - f C ≤ (δ / (C + δ)) * f (C + δ) := by
    rw [show δ / (C + δ) = 1 - C / (C + δ) by field_simp [hCδ.ne']; ring]; linarith
  have hdiff : f (C + δ) - f C ≤ (δ / C) * B := h1.trans (mul_le_mul
    (div_le_div_of_nonneg_left hδ_pos.le hC (by linarith)) hf_le_B hf_nn (by positivity))
  have hδB : (δ / C) * B = (b - f C) / 2 := by dsimp [δ]; field_simp [hC.ne', hB_pos.ne']
  linarith

private lemma lpMax_right_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (g : Fin n → ℝ) {C b : ℝ} (hC : 0 < C) (hlt : lpMax A C g < b) :
    ∃ δ > 0, lpMax A (C + δ) g < b :=
  sSup_dotProd_right_lt A (Discrepancy.spencerBody A) g hC (fun _ _ ↦ le_rfl)
    (fun _ hC' ↦ Discrepancy.zero_mem_spencerBody A hC'.le)
    (fun {C₁ C₂} hC₁ hle y hy ↦ by
      have hC₂ : 0 < C₂ := lt_of_lt_of_le hC₁ hle
      convert spencerBody_smul_mem hy (div_nonneg hC₁.le hC₂.le)
        ((div_le_one hC₂).mpr hle) using 2; field_simp [hC₂.ne'])
    (fun _ hC' ↦ exists_mem_spencerBody_dotProd_eq_lpMax A hC'.le g) hlt

private lemma restrictedLpMax_right_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) (g : Fin n → ℝ) {C b : ℝ} (hC : 0 < C)
    (hlt : restrictedLpMax A C S g < b) : ∃ δ > 0, restrictedLpMax A (C + δ) S g < b :=
  sSup_dotProd_right_lt A (fun C' ↦ {y ∈ Discrepancy.spencerBody A C' | ∀ j ∉ S, y j = 0}) g hC
    (fun _ _ _ hy ↦ hy.1) (fun _ hC' ↦ ⟨Discrepancy.zero_mem_spencerBody A hC'.le, fun _ _ ↦ rfl⟩)
    (fun {C₁ C₂} hC₁ hle y hy ↦ ⟨by
      have hC₂ : 0 < C₂ := lt_of_lt_of_le hC₁ hle
      convert spencerBody_smul_mem hy.1 (div_nonneg hC₁.le hC₂.le)
        ((div_le_one hC₂).mpr hle) using 2
      field_simp [hC₂.ne'], fun j hj ↦ by dsimp; rw [hy.2 j hj, mul_zero]⟩)
    (fun _ hC' ↦ by
      obtain ⟨y, hy, hyS, hy_eq⟩ := exists_mem_restricted_dotProd_eq A hC'.le S g
      exact ⟨y, ⟨hy, hyS⟩, hy_eq⟩) hlt

private noncomputable def unifIccMeasure (C : ℝ) : Measure ℝ :=
  ENNReal.ofReal C⁻¹ • MeasureTheory.volume.restrict (Set.Icc C (2 * C))

private lemma unifIccMeasure_univ {C : ℝ} (hC : 0 < C) : unifIccMeasure C Set.univ = 1 := by
  rw [unifIccMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le), show 2 * C - C = C by ring,
    inv_mul_cancel₀ hC.ne', ENNReal.ofReal_one]

private lemma unifIccMeasure_real_Icc {C : ℝ} (hC : 0 < C) :
    (unifIccMeasure C).real (Set.Icc C (2 * C)) = 1 := by
  rw [measureReal_def, unifIccMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc, Set.inter_self, ← Measure.restrict_apply_univ,
    ← smul_eq_mul, ← smul_apply, ← unifIccMeasure, unifIccMeasure_univ hC, ENNReal.toReal_one]

private lemma isProbabilityMeasure_unifIccMeasure {C : ℝ} (hC : 0 < C) :
    IsProbabilityMeasure (unifIccMeasure C) := ⟨unifIccMeasure_univ hC⟩

private def gaussProgramTarget {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η_gp ε : ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p : (Fin n → ℝ) × ℝ | ∀ x ∈ Discrepancy.spencerBody A p.2,
    dotProd p.1 x / √(n : ℝ) ≥ lpMax A p.2 p.1 / √(n : ℝ) - ε * η_gp * √(n : ℝ) →
    ((Finset.univ.filter fun j : Fin n ↦ 1 - ε ≤ |x j|).card : ℝ) ≥ η_gp * (n : ℝ)}

private lemma spencerBody_eq_box_of_le {m n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : maxEntryNorm A ≤ 1) {C_Alg : ℝ} (hC : (n : ℝ) ≤ C_Alg / 2) :
    Discrepancy.spencerBody A C_Alg = {y : Fin n → ℝ | ∀ j, |y j| ≤ 1} := by
  ext y; rw [Discrepancy.mem_spencerBody_iff]; refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun i ↦ ?_⟩⟩
  have hlog2 : (1 / 2 : ℝ) < Real.log ((m : ℝ) / n + 2) := (Real.log_two_gt_d9.trans' (by
    norm_num)).trans_le (Real.log_le_log zero_lt_two (le_add_of_nonneg_left (by positivity)))
  have hrad : (1 / 2 : ℝ) ≤ √((n : ℝ) * Real.log ((m : ℝ) / n + 2)) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]))
  exact ((((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦
    abs_mul _ _)).trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul
      ((abs_apply_le_maxEntryNorm A i j).trans hA) (hy j) (abs_nonneg _) zero_le_one)).trans
    (by simpa using hC)).trans (by rw [Discrepancy.spencerThreshold_apply]; nlinarith)

private lemma gaussProgram_spec_one {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℝ) (hA : maxEntryNorm A ≤ 1)
    {C_gp : ℝ} (hC2 : 2 ≤ C_gp) :
    4 / 5 ≤ ((Discrepancy.gaussianPiFin 1).prod (unifIccMeasure C_gp)).real
      (gaussProgramTarget A (1 / (2 : ℝ) ^ 25) (1 / Real.log ((1 : ℕ) : ℝ))) := by
  have hC_pos : 0 < C_gp := by linarith
  have : IsProbabilityMeasure (unifIccMeasure C_gp) := isProbabilityMeasure_unifIccMeasure hC_pos
  let G₁ : Set (Fin 1 → ℝ) := (Set.univ.pi fun _ : Fin 1 ↦ ({0} : Set ℝ))ᶜ
  have hG₁_prob : (Discrepancy.gaussianPiFin 1).real G₁ = 1 := by
    rw [measureReal_compl_eq_one_sub _ (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0),
      Discrepancy.gaussianPi_real_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_one, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero ({0} : Set ℝ),
      MeasureTheory.integral_singleton, Measure.real, Real.volume_singleton]; simp
  have hGood_sub : G₁ ×ˢ Set.Icc C_gp (2 * C_gp) ⊆
      gaussProgramTarget A (1 / (2 : ℝ) ^ 25) (1 / Real.log ((1 : ℕ) : ℝ)) := by
    rintro ⟨g, C_Alg⟩ ⟨hg, hC_mem⟩ x _ hopt
    have hg0 : g 0 ≠ 0 := fun hz ↦ hg (fun j _ ↦ by fin_cases j; exact hz)
    have hbox := spencerBody_eq_box_of_le (C_Alg := C_Alg) le_rfl A hA (by linarith [hC_mem.1])
    let y : Fin 1 → ℝ := fun _ ↦ if 0 ≤ g 0 then 1 else -1
    have hy : y ∈ Discrepancy.spencerBody A C_Alg :=
      hbox ▸ fun _ ↦ by dsimp [y]; split_ifs <;> norm_num
    have hdot_le : |g 0| ≤ lpMax A C_Alg g := (by
      rw [dotProd_apply, Fin.sum_univ_one]; dsimp [y]
      by_cases h : 0 ≤ g 0 <;> simp [h, abs_of_nonneg, abs_of_neg, lt_of_not_ge] :
      dotProd g y = |g 0|) ▸ le_lpMax_of_mem hy
    simp only [Nat.cast_one, Real.log_one, div_zero, zero_mul, sub_zero, Real.sqrt_one,
      div_one, dotProd_apply, Fin.sum_univ_one] at hopt ⊢
    have hx1 : (1 : ℝ) ≤ |x 0| := le_of_mul_le_mul_left
      (by simpa [abs_mul] using (hdot_le.trans hopt).trans (le_abs_self _)) (abs_pos.mpr hg0)
    rw [Finset.card_eq_one.mpr ⟨0, Finset.ext fun j ↦ by fin_cases j; simp [hx1]⟩]; norm_num
  refine ((by rw [unifIccMeasure_real_Icc hC_pos, hG₁_prob]; norm_num : (4 / 5 : ℝ) ≤
    (Discrepancy.gaussianPiFin 1).real G₁ *
      (unifIccMeasure C_gp).real (Set.Icc C_gp (2 * C_gp))).trans_eq ?_).trans
    (measureReal_mono hGood_sub (measure_ne_top _ _))
  rw [measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

private lemma gaussProgram_spec_small_n {m n : ℕ} (hn : 3 ≤ n) (hn_small : n < 2 ^ 24)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1)
    {C_gp : ℝ} (hC_ge_pow : (2 : ℝ) ^ 25 ≤ C_gp) :
    4 / 5 ≤ ((Discrepancy.gaussianPiFin n).prod (unifIccMeasure C_gp)).real
      (gaussProgramTarget A (1 / (2 : ℝ) ^ 25) (1 / Real.log (n : ℝ))) := by
  set η_gp : ℝ := 1 / (2 : ℝ) ^ 25; set ε : ℝ := 1 / Real.log (n : ℝ)
  have hC_pos : 0 < C_gp := lt_of_lt_of_le (by positivity) hC_ge_pow
  have hn_pos : 0 < n := by omega
  have hε_pos : 0 < ε := one_div_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)
  let G_small : Set (Fin n → ℝ) := {g | ¬ ∀ j : Fin n, |g j| ≤ 1 / 2}
  have hG_small_meas : MeasurableSet G_small := by
    rw [show G_small = (Set.univ.pi (fun _ : Fin n ↦ Icc (-1 / 2 : ℝ) (1 / 2)))ᶜ by
      ext g; simp only [G_small, mem_compl_iff, Set.mem_ofPred_eq, Set.mem_pi, mem_univ,
        forall_true_left, mem_Icc, abs_le]
      exact not_congr ⟨fun h j ↦ ⟨by linarith [(h j).1], (h j).2⟩,
        fun h j ↦ ⟨by linarith [(h j).1], (h j).2⟩⟩]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).compl
  have hG_small_prob : (4 / 5 : ℝ) ≤ (Discrepancy.gaussianPiFin n).real G_small := by
    have hprob_c := prob_all_abs_le_half_le n
    rw [show {g : Fin n → ℝ | ∀ j : Fin n, |g j| ≤ 1 / 2} = G_smallᶜ by ext; simp [G_small],
      measureReal_compl_eq_one_sub _ hG_small_meas] at hprob_c
    linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn,
      show (1 / 2 : ℝ) ^ 3 ≤ 1 / 5 by norm_num]
  have hGood_sub : G_small ×ˢ Set.Icc C_gp (2 * C_gp) ⊆ gaussProgramTarget A η_gp ε := by
    rintro ⟨g, C_Alg⟩ ⟨hg, hC_mem⟩ x _ hopt
    have hn_lt : (n : ℝ) < 2 ^ 24 := by exact_mod_cast hn_small
    have hbox_eq := spencerBody_eq_box_of_le (C_Alg := C_Alg) hn_pos A hA
      (by linarith [hC_mem.1, hC_ge_pow, hn_lt])
    have hlp_eq : lpMax A C_Alg g = ∑ j : Fin n, |g j| := le_antisymm
      (lpMax_le_sum_abs A (by linarith [hC_mem.1]) g) (by
        rw [← dotProd_signVecOfBool_bitOfReal n g]; apply le_lpMax_of_mem; rw [hbox_eq]
        exact fun j ↦ ((Discrepancy.isSignVector_signVecOfBool _).abs_eq_one j).le)
    have hsum_gt : (1 / 2 : ℝ) < ∑ j : Fin n, |g j| := by
      simp only [G_small, Set.mem_ofPred_eq, not_forall, not_le] at hg; obtain ⟨j₀, hj₀⟩ := hg
      exact hj₀.trans_le (Finset.single_le_sum (f := fun j ↦ |g j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀))
    have hexists_big : ∃ j : Fin n, 1 - ε ≤ |x j| := by
      by_contra! hall
      have hdot_le : dotProd g x ≤ (1 - ε) * ∑ j : Fin n, |g j| :=
        ((((le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)).trans
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hall j).le (abs_nonneg _)))
          |>.trans_eq (by rw [← Finset.sum_mul, mul_comm])
      rw [hlp_eq] at hopt; have h1 := mul_le_mul_of_nonneg_right hopt hsqrt_pos.le; dsimp only at h1
      rw [div_mul_cancel₀ _ hsqrt_pos.ne', sub_mul, div_mul_cancel₀ _ hsqrt_pos.ne',
        mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)] at h1
      have hη_lt : η_gp * (n : ℝ) < 1 / 2 := by
        change (1 / (2 : ℝ) ^ 25) * (n : ℝ) < 1 / 2; linarith
      nlinarith [mul_lt_mul_of_pos_left (hη_lt.trans hsum_gt) hε_pos]
    obtain ⟨j₁, hj₁⟩ := hexists_big
    have hcard_ge1 : (1 : ℝ) ≤ ((Finset.univ.filter fun j : Fin n ↦ 1 - ε ≤ |x j|).card : ℝ) :=
      by exact_mod_cast Finset.one_le_card.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩⟩
    change (1 / (2 : ℝ) ^ 25) * (n : ℝ) ≤ _; linarith
  have : IsProbabilityMeasure (unifIccMeasure C_gp) := isProbabilityMeasure_unifIccMeasure hC_pos
  refine ((by rw [unifIccMeasure_real_Icc hC_pos]; linarith : (4 / 5 : ℝ) ≤
    (Discrepancy.gaussianPiFin n).real G_small *
      (unifIccMeasure C_gp).real (Set.Icc C_gp (2 * C_gp))).trans_eq ?_).trans
    (measureReal_mono hGood_sub (measure_ne_top _ _))
  rw [measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

private def largeNGoodC {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C_gp ε : ℝ) : Set ℝ :=
  Set.Icc C_gp (2 * C_gp) ∩
    {C_Alg : ℝ | optProgram A (C_Alg + C_Alg * ε) - optProgram A C_Alg ≤ (1 / 16) * ε * √(n : ℝ)}

private lemma measurableSet_largeNGoodC {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C_gp ε : ℝ} (hC_pos : 0 < C_gp) (hε_pos : 0 < ε) : MeasurableSet (largeNGoodC A C_gp ε) := by
  have hm1 : Monotone (fun C' : ℝ ↦ optProgram A (max 0 C' + max 0 C' * ε)) := fun a _ hle ↦
    optProgram_mono_C A (by positivity)
      (by have := max_le_max_left (0 : ℝ) hle; nlinarith [le_max_left (0 : ℝ) a])
  have hm2 : Monotone (fun C' : ℝ ↦ optProgram A (max 0 C')) :=
    fun _ _ hle ↦ optProgram_mono_C A (le_max_left 0 _) (max_le_max_left 0 hle)
  rw [show largeNGoodC A C_gp ε = Set.Icc C_gp (2 * C_gp) ∩ {C' : ℝ | optProgram A
      (max 0 C' + max 0 C' * ε) - optProgram A (max 0 C') ≤ (1 / 16) * ε * √(n : ℝ)} by
    ext C'; simp only [largeNGoodC, mem_inter_iff, mem_Icc, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [max_eq_right (hC_pos.le.trans h1.1)]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [max_eq_right (hC_pos.le.trans h1.1)] at h2⟩⟩]
  exact measurableSet_Icc.inter ((hm1.measurable.sub hm2.measurable) measurableSet_Iic)

private lemma prob_largeNGoodC_ge {c_sub : ℝ} {C₀ : ℝ → ℝ} (hc_sub : 0 < c_sub)
    (hC₀_pos : ∀ δ > 0, 0 < C₀ δ)
    (hsub_prob : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), maxEntryNorm A ≤ 1 →
      ∀ {ε δ C : ℝ}, 0 ≤ ε → ε ≤ c_sub → 0 < δ → δ ≤ 1 → C₀ δ ≤ C →
        5 / 6 ≤ (MeasureTheory.volume.restrict (Set.Icc C (2 * C))).real
          {C' | optProgram A (C' + C * ε) - optProgram A C' ≤ δ * ε * √(n : ℝ)} / C)
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1)
    {C_gp ε : ℝ} (hC_ge_pow : (2 : ℝ) ^ 25 ≤ C_gp) (hC_ge_C0 : 3 * C₀ (1 / 32) ≤ C_gp)
    (hC_ge_big : 3 * 8192 + 8 * (64 / c_sub) ^ 2 ≤ C_gp) (hε_pos : 0 < ε) :
    (5 / 6 : ℝ) ≤ (unifIccMeasure C_gp).real (largeNGoodC A C_gp ε) := by
  have hC_pos : 0 < C_gp := lt_of_lt_of_le (by positivity) hC_ge_pow
  by_cases h2ε : 2 * ε ≤ c_sub
  · have hC0_pos : 0 < C₀ (1 / 32) := hC₀_pos (1 / 32) (by norm_num)
    have hsub_est := hsub_prob A hA (C := C_gp) (by positivity : 0 ≤ 2 * ε) h2ε
      (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num : (1 / 32 : ℝ) ≤ 1) (by linarith)
    let S_sub : Set ℝ :=
      {C' | optProgram A (C' + C_gp * (2 * ε)) - optProgram A C' ≤ (1 / 32) * (2 * ε) * √(n : ℝ)}
    have hsub_incl : Set.Icc C_gp (2 * C_gp) ∩ S_sub ⊆ largeNGoodC A C_gp ε := by
      rintro C' ⟨hC_mem, hopt'⟩; refine ⟨hC_mem, ?_⟩
      have hC'_nn : 0 ≤ C' := hC_pos.le.trans hC_mem.1
      have hmono := optProgram_mono_C A (by positivity)
        (by nlinarith [hC_mem.1, hC_mem.2] : C' + C' * ε ≤ C' + C_gp * (2 * ε))
      dsimp [S_sub] at hopt' ⊢; linarith
    have hEq : (MeasureTheory.volume.restrict (Set.Icc C_gp (2 * C_gp))).real S_sub =
        (MeasureTheory.volume.restrict (Set.Icc C_gp (2 * C_gp))).real
          (Set.Icc C_gp (2 * C_gp) ∩ S_sub) := by
      rw [measureReal_def, measureReal_def, Measure.restrict_apply' measurableSet_Icc,
        Measure.restrict_apply' measurableSet_Icc, Set.inter_comm (Set.Icc C_gp (2 * C_gp)),
        Set.inter_assoc, Set.inter_self]
    refine ((hEq ▸ hsub_est).trans (div_le_div_of_nonneg_right
      (measureReal_mono hsub_incl (measure_ne_top _ _)) hC_pos.le)).trans_eq ?_
    rw [measureReal_def, measureReal_def, unifIccMeasure, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hC_pos.le), inv_mul_eq_div]
  · have hε_gt : c_sub / 2 < ε := by linarith [not_le.mp h2ε]
    have hS_C_eq : largeNGoodC A C_gp ε = Set.Icc C_gp (2 * C_gp) := by
      refine Set.Subset.antisymm Set.inter_subset_left fun C' hC' ↦ ⟨hC', ?_⟩
      have hC'_pos : 0 < C' := by linarith [hC'.1, hC_pos]
      have hdef_le : spencerOptDeficit C' ≤ c_sub / 64 :=
        ((spencerOptDeficit_le_sqrt_eight_div (by linarith [hC'.1])).trans (Real.sqrt_le_sqrt
          ((div_le_iff₀ hC'_pos).mpr (by
            rw [show (8 : ℝ) = (c_sub / 64) ^ 2 * (8 * (64 / c_sub) ^ 2) by
              field_simp [hc_sub.ne']]
            exact mul_le_mul_of_nonneg_left (by linarith [hC'.1]) (sq_nonneg _))))).trans_eq
          (Real.sqrt_sq (by positivity))
      have h1 := optProgram_le_sqrt_two_div_pi A hA (by positivity : 0 < C' + C' * ε)
      have h2 := optProgram_ge_sub_delta A hA hC'_pos
      have h4 := mul_le_mul_of_nonneg_right
        (by linarith : spencerOptDeficit C' ≤ (1 / 16) * ε) (Real.sqrt_nonneg (n : ℝ))
      dsimp; linarith
    rw [hS_C_eq, unifIccMeasure_real_Icc hC_pos]; norm_num

private def largeNGoodG {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (ε C_Alg : ℝ) :
    Set (Fin n → ℝ) :=
  {g | lpMax A (C_Alg + C_Alg * ε) g / √(n : ℝ) - lpMax A C_Alg g / √(n : ℝ) <
    (3 / 16) * ε * √(n : ℝ)} ∩
  ⋂ S ∈ Finset.univ.powersetCard k, {g | √(n : ℝ) / 4 ≤ restrictedLpMax A C_Alg S g / √(n : ℝ)}

private lemma prob_largeNGoodG_ge {m n : ℕ} (hn_large : 2 ^ 24 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1)
    {C_gp C_Alg ε : ℝ} (hC_ge_8192 : 3 * 8192 ≤ C_gp)
    (hε_pos : 0 < ε) (hε2n_ge : (16384 : ℝ) ≤ ε ^ 2 * (n : ℝ))
    (hC_Alg : C_Alg ∈ largeNGoodC A C_gp ε) :
    (29 / 30 : ℝ) ≤ (Discrepancy.gaussianPiFin n).real
      (largeNGoodG A ⌊(1 - 1 / (2 : ℝ) ^ 25) * (n : ℝ)⌋₊ ε C_Alg) := by
  set η_gp : ℝ := 1 / (2 : ℝ) ^ 25; set k : ℕ := ⌊(1 - η_gp) * (n : ℝ)⌋₊
  have hn_pos : 0 < n := by omega
  have hn_large_r : (2 : ℝ) ^ 24 ≤ (n : ℝ) := by exact_mod_cast hn_large
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hC_pos' : 0 < C_Alg := by linarith [hC_Alg.1.1, hC_ge_8192]
  have hC_opt : optProgram A (C_Alg + C_Alg * ε) - optProgram A C_Alg ≤
      (1 / 16) * ε * √(n : ℝ) := hC_Alg.2
  have hk_le_n : k ≤ n := Nat.floor_le_of_le (by dsimp [η_gp]; linarith)
  have hk_ge : (1 - η_gp) * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  let Δ : (Fin n → ℝ) → ℝ := fun g ↦
    lpMax A (C_Alg + C_Alg * ε) g / √(n : ℝ) - lpMax A C_Alg g / √(n : ℝ)
  have hΔ_lip : LipschitzWith 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ Δ x.ofLp) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro g₁ g₂
    rw [Real.dist_eq, dist_euclideanSpace_eq_vecL2Norm, NNReal.coe_ofNat]; dsimp [Δ]
    let f₁ := lpMax A (C_Alg + C_Alg * ε); let f₀ := lpMax A C_Alg
    have hd : ∀ f : (Fin n → ℝ) → ℝ, (∀ u v, |f u - f v| ≤ √(n : ℝ) * vecL2Norm (u - v)) →
        |f g₁.ofLp - f g₂.ofLp| / √(n : ℝ) ≤ vecL2Norm (g₁.ofLp - g₂.ofLp) := fun f hf ↦
      (div_le_div_of_nonneg_right (hf _ _) hsqrt_pos.le).trans_eq
        (mul_div_cancel_left₀ _ hsqrt_pos.ne')
    rw [show (f₁ g₁.ofLp / √(n : ℝ) - f₀ g₁.ofLp / √(n : ℝ)) -
        (f₁ g₂.ofLp / √(n : ℝ) - f₀ g₂.ofLp / √(n : ℝ)) =
        (f₁ g₁.ofLp - f₁ g₂.ofLp) / √(n : ℝ) - (f₀ g₁.ofLp - f₀ g₂.ofLp) / √(n : ℝ) by ring]
    have htri := abs_sub ((f₁ g₁.ofLp - f₁ g₂.ofLp) / √(n : ℝ))
      ((f₀ g₁.ofLp - f₀ g₂.ofLp) / √(n : ℝ))
    rw [abs_div, abs_div, abs_of_pos hsqrt_pos] at htri
    have h1 := hd f₁ (abs_lpMax_sub_le_sqrt_mul_vecL2Norm A (by positivity))
    have h2 := hd f₀ (abs_lpMax_sub_le_sqrt_mul_vecL2Norm A hC_pos'.le)
    exact htri.trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)
  have hΔ_mean : ∫ g, Δ g ∂Discrepancy.gaussianPiFin n =
      optProgram A (C_Alg + C_Alg * ε) - optProgram A C_Alg := by
    dsimp [Δ]; rw [integral_sub ((integrable_lpMax A (by positivity)).div_const _)
      ((integrable_lpMax A hC_pos'.le).div_const _), integral_div, integral_div]; rfl
  have hA_prob :
      (Discrepancy.gaussianPiFin n).real {g | (3 / 16) * ε * √(n : ℝ) ≤ Δ g} ≤ 1 / 60 := by
    have hsubA : {g | (3 / 16) * ε * √(n : ℝ) ≤ Δ g} ⊆
        {g | (1 / 8) * ε * √(n : ℝ) ≤ Δ g - ∫ y, Δ y ∂Discrepancy.gaussianPiFin n} :=
      fun g hg ↦ by rw [Set.mem_ofPred_eq] at hg ⊢; rw [hΔ_mean]; linarith
    have hconc := (measureReal_mono hsubA (measure_ne_top _ _)).trans
      (gaussianPi_lipschitz_one_sided_concentration (t := (1 / 8) * ε * √(n : ℝ)) hΔ_lip
        (by positivity))
    rw [show -((1 / 8 : ℝ) * ε * √(n : ℝ)) ^ 2 / (2 * ((2 : ℝ≥0) : ℝ) ^ 2) =
      -(1 / 512 : ℝ) * (ε ^ 2 * (n : ℝ)) by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), NNReal.coe_ofNat]; ring] at hconc
    exact hconc.trans ((Real.exp_le_exp.mpr (by linarith)).trans exp_neg_32_le_one_div_sixty)
  have hB_single : ∀ S ∈ Finset.univ.powersetCard k, (Discrepancy.gaussianPiFin n).real
      {g | restrictedLpMax A C_Alg S g / √(n : ℝ) < √(n : ℝ) / 4} ≤ Real.exp (-(n : ℝ) / 32) := by
    intro S hS; have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hdef3 : spencerOptDeficit (C_Alg / 3) ≤ 1 / 32 := ((spencerOptDeficit_le_sqrt_eight_div
      (by linarith [hC_Alg.1.1])).trans (Real.sqrt_le_sqrt ((div_le_iff₀ (by linarith)).mpr
        (by nlinarith [hC_Alg.1.1])))).trans_eq (Real.sqrt_sq (by norm_num))
    have hmp := measurePreserving_colRestrict_gaussianPiFin S
    have h_int_ge : √(n : ℝ) / 2 ≤
        ∫ g, (restrictedLpMax A C_Alg S g / √(n : ℝ)) ∂Discrepancy.gaussianPiFin n := by
      have hint_rest : Integrable (fun g ↦ restrictedLpMax A C_Alg S g / √(n : ℝ))
          (Discrepancy.gaussianPiFin n) :=
        ((integrable_sum_abs_gaussianPiFin n).div_const √(n : ℝ)).mono'
          ((lipschitzWith_restrictedLpMax_div_sqrt A hC_pos'.le S hn_pos).continuous.comp
            (PiLp.continuous_toLp 2 _)).aestronglyMeasurable (.of_forall fun g ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
              (restrictedLpMax_nonneg A hC_pos'.le S g) hsqrt_pos.le)]
            exact div_le_div_of_nonneg_right (csSup_le ⟨dotProd g 0, Set.mem_image_of_mem _
              ⟨Discrepancy.zero_mem_spencerBody A hC_pos'.le, fun _ _ ↦ rfl⟩⟩ (by
                rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans
                  (abs_dotProd_le_sum_abs_of_mem_spencerBody hy.1 g))) hsqrt_pos.le)
      have hC3_nn : 0 ≤ C_Alg / 3 := by positivity
      have hmono_int := integral_mono ((hmp.integrable_comp_of_integrable
        (integrable_lpMax (colRestrict A S) hC3_nn)).div_const √(n : ℝ)) hint_rest fun g ↦
          div_le_div_of_nonneg_right
            (lpMax_colRestrict_div_three_le_restrictedLpMax A hC_pos'.le S g) hsqrt_pos.le
      have hsub_val : ∫ g : Fin n → ℝ, lpMax (colRestrict A S) (C_Alg / 3)
          (fun t : Fin S.card ↦ g (S.orderEmbOfFin rfl t)) ∂Discrepancy.gaussianPiFin n =
          optProgram (colRestrict A S) (C_Alg / 3) * √(S.card : ℝ) := by
        have hlp_sm : StronglyMeasurable (lpMax (colRestrict A S) (C_Alg / 3)) :=
          ((lipschitzWith_lpMax (colRestrict A S) hC3_nn).continuous.comp
            (PiLp.continuous_toLp 2 _)).stronglyMeasurable
        rw [(MeasureTheory.integral_map hmp.measurable.aemeasurable
          hlp_sm.aestronglyMeasurable).symm, hmp.map_eq, optProgram_def]
        rcases Nat.eq_zero_or_pos S.card with h0 | hpos
        · have hzero : ∀ y : Fin S.card → ℝ, lpMax (colRestrict A S) (C_Alg / 3) y = 0 := fun y ↦
            le_antisymm ((lpMax_le_sum_abs _ hC3_nn y).trans_eq (Finset.sum_eq_zero fun i _ ↦
              by have := i.isLt; omega)) (lpMax_nonneg _ hC3_nn y)
          simp [h0, hzero]
        · rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne']
      have hopt_lb := optProgram_ge_sub_delta (colRestrict A S)
        ((maxEntryNorm_colRestrict_le A S).trans hA) (by positivity : 0 < C_Alg / 3)
      have hpi_lb : (3 / 4 : ℝ) ≤ √(2 / Real.pi) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)
        ).symm.trans_le (Real.sqrt_le_sqrt ((le_div_iff₀ Real.pi_pos).mpr
          (by linarith [Real.pi_lt_d2])))
      have hScard_ge : (99 / 100 : ℝ) * (n : ℝ) ≤ (S.card : ℝ) := by
        rw [hS_card]; dsimp [η_gp] at hk_ge; linarith
      have hnum_ge : (n : ℝ) / 2 ≤
          ∫ g, restrictedLpMax A C_Alg S g ∂Discrepancy.gaussianPiFin n := by
        rw [integral_div, integral_div] at hmono_int
        have h1 := mul_le_mul_of_nonneg_right hmono_int hsqrt_pos.le
        rw [div_mul_cancel₀ _ hsqrt_pos.ne', div_mul_cancel₀ _ hsqrt_pos.ne'] at h1
        dsimp only [Function.comp_apply] at h1; rw [hsub_val] at h1
        have h2 := mul_le_mul_of_nonneg_right hopt_lb (Real.sqrt_nonneg (S.card : ℝ))
        have h3 : (√(2 * (S.card : ℝ) / Real.pi) - spencerOptDeficit (C_Alg / 3) *
            √(S.card : ℝ)) * √(S.card : ℝ) =
            (√(2 / Real.pi) - spencerOptDeficit (C_Alg / 3)) * (S.card : ℝ) := by
          rw [sub_mul, show 2 * (S.card : ℝ) / Real.pi = (2 / Real.pi) * (S.card : ℝ) by ring,
            Real.sqrt_mul (by positivity), mul_assoc, mul_assoc,
            Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring
        nlinarith
      rw [integral_div, div_le_div_iff₀ (by norm_num) hsqrt_pos, Real.mul_self_sqrt (by linarith)]
      linarith
    let negF : (Fin n → ℝ) → ℝ := fun g ↦ -(restrictedLpMax A C_Alg S g / √(n : ℝ))
    have hS_sub : {g | restrictedLpMax A C_Alg S g / √(n : ℝ) < √(n : ℝ) / 4} ⊆
        {g | √(n : ℝ) / 4 ≤ negF g - ∫ y, negF y ∂Discrepancy.gaussianPiFin n} := fun g hg ↦ by
      rw [Set.mem_ofPred_eq] at hg ⊢; dsimp [negF]; rw [integral_neg]; linarith
    refine ((measureReal_mono hS_sub (measure_ne_top _ _)).trans
      (gaussianPi_lipschitz_one_sided_concentration (K := 1) (t := √(n : ℝ) / 4)
        (lipschitzWith_restrictedLpMax_div_sqrt A hC_pos'.le S hn_pos).neg
        (by positivity))).trans_eq (by
          congr 1; rw [div_pow, Real.sq_sqrt (by linarith), NNReal.coe_one]; ring)
  have hB_prob : (Discrepancy.gaussianPiFin n).real (⋃ S ∈ Finset.univ.powersetCard k,
        {g | restrictedLpMax A C_Alg S g / √(n : ℝ) < √(n : ℝ) / 4}) ≤ 1 / 60 := by
    have hchoose_le : ((Finset.univ.powersetCard k : Finset (Finset (Fin n))).card : ℝ) ≤
        Real.exp ((n : ℝ) / 100) := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, ← Nat.choose_symm hk_le_n]
      exact choose_le_exp_linear (by rw [Nat.cast_sub hk_le_n]; dsimp [η_gp] at hk_ge; linarith)
    refine (((((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hB_single)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right hchoose_le
        (Real.exp_pos _).le)).trans_eq (Real.exp_add _ _).symm).trans
      ((Real.exp_le_exp.mpr (by linarith)).trans exp_neg_32_le_one_div_sixty)
  have hG_meas : MeasurableSet (largeNGoodG A k ε C_Alg) :=
    (isOpen_lt ((((lipschitzWith_lpMax A (by positivity)).continuous.comp (PiLp.continuous_toLp 2 _)
      ).div_const _).sub (((lipschitzWith_lpMax A hC_pos'.le).continuous.comp
        (PiLp.continuous_toLp 2 _)).div_const _)) continuous_const).measurableSet.inter
      (Finset.measurableSet_biInter _ fun S _ ↦ (isClosed_le continuous_const
        ((lipschitzWith_restrictedLpMax_div_sqrt A hC_pos'.le S hn_pos).continuous.comp
          (PiLp.continuous_toLp 2 _))).measurableSet)
  have hcompl_le : (Discrepancy.gaussianPiFin n).real (largeNGoodG A k ε C_Alg)ᶜ ≤ 1 / 30 := by
    rw [show (largeNGoodG A k ε C_Alg)ᶜ = {g | (3 / 16) * ε * √(n : ℝ) ≤ Δ g} ∪ ⋃ S ∈
      Finset.univ.powersetCard k, {g | restrictedLpMax A C_Alg S g / √(n : ℝ) < √(n : ℝ) / 4} by
        ext g; simp [largeNGoodG, Δ, not_lt, not_le]]
    exact (measureReal_union_le _ _).trans (by linarith)
  rw [measureReal_compl_eq_one_sub _ hG_meas] at hcompl_le; linarith

private lemma largeN_good_subset_target {m n : ℕ} (hn_large : 2 ^ 24 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {C_gp ε : ℝ} (hC_pos : 0 < C_gp) (hε_pos : 0 < ε) :
    let η_gp : ℝ := 1 / (2 : ℝ) ^ 25; let k : ℕ := ⌊(1 - η_gp) * (n : ℝ)⌋₊
    {p : (Fin n → ℝ) × ℝ | p.2 ∈ largeNGoodC A C_gp ε ∧ p.1 ∈ largeNGoodG A k ε p.2} ⊆
      gaussProgramTarget A η_gp ε := by
  dsimp only; set η_gp : ℝ := 1 / (2 : ℝ) ^ 25; set k : ℕ := ⌊(1 - η_gp) * (n : ℝ)⌋₊
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  rintro ⟨g, C_Alg⟩ ⟨hC_Alg, hg⟩ x hx hopt; by_contra! hsmall_card
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ |x j| < 1 - ε
  have hT_card : (k : ℝ) ≤ (T.card : ℝ) := by
    have hU : (Finset.univ.filter fun j : Fin n ↦ 1 - ε ≤ |x j|) ∪ T = Finset.univ := by
      ext j; simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt _ _⟩
    have hcomp_card : (Finset.univ.filter fun j : Fin n ↦ 1 - ε ≤ |x j|).card + T.card = n := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
        not_lt.mpr h1 h2), hU, Finset.card_univ, Fintype.card_fin]
    have hcast : ((Finset.univ.filter fun j : Fin n ↦ 1 - ε ≤ |x j|).card : ℝ) + (T.card : ℝ) =
        (n : ℝ) := by exact_mod_cast hcomp_card
    linarith [Nat.floor_le (by dsimp [η_gp]; linarith : 0 ≤ (1 - η_gp) * (n : ℝ))]
  obtain ⟨S, hST, hS_card⟩ := Finset.exists_subset_card_eq (Nat.cast_le.mp hT_card)
  have hC_pos' : 0 < C_Alg := lt_of_lt_of_le hC_pos hC_Alg.1.1
  have hrest_ge : √(n : ℝ) / 4 ≤ restrictedLpMax A C_Alg S g / √(n : ℝ) :=
    Set.mem_iInter₂.mp hg.2 S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩)
  obtain ⟨z, hz, hz_off, hz_eq⟩ := exists_mem_restricted_dotProd_eq A hC_pos'.le S g
  let z' : Fin n → ℝ := fun j ↦ x j + ε * z j
  have hz'_box : ∀ j, |z' j| ≤ 1 := fun j ↦ by
    dsimp [z']; by_cases hjS : j ∈ S
    · rw [Discrepancy.mem_spencerBody_iff] at hz
      have htri : |x j + ε * z j| ≤ |x j| + ε * |z j| := by
        simpa [abs_mul, abs_of_nonneg hε_pos.le] using abs_add_le (x j) (ε * z j)
      exact (htri.trans (add_le_add ((Finset.mem_filter.mp (hST hjS)).2).le
        (mul_le_mul_of_nonneg_left (hz.1 j) hε_pos.le))).trans_eq (by ring)
    · rw [hz_off j hjS, mul_zero, add_zero]
      exact ((Discrepancy.mem_spencerBody_iff A C_Alg x).mp hx).1 j
  have hdot_z' : dotProd g z' = dotProd g x + ε * dotProd g z := by
    simp only [dotProd_apply, z', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : dotProd g z' / √(n : ℝ) ≤ lpMax A (C_Alg + C_Alg * ε) g / √(n : ℝ) :=
    div_le_div_of_nonneg_right
      (le_lpMax_of_mem (g := g) (spencerBody_add_smul_mem hx hz hε_pos.le hz'_box)) hsqrt_pos.le
  rw [hdot_z', add_div, mul_div_assoc, hz_eq] at h1
  have h2 := mul_le_mul_of_nonneg_left hrest_ge hε_pos.le
  exact not_lt_of_ge (by dsimp [η_gp] at hopt; linarith [mul_pos hε_pos hsqrt_pos] :
    (3 / 16) * ε * √(n : ℝ) ≤
      lpMax A (C_Alg + C_Alg * ε) g / √(n : ℝ) - lpMax A C_Alg g / √(n : ℝ)) hg.1

private lemma measurableSet_largeN_goodProd {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) {C_gp ε : ℝ} (hC_pos : 0 < C_gp) (hε_pos : 0 < ε) :
    MeasurableSet
      {p : (Fin n → ℝ) × ℝ | p.2 ∈ largeNGoodC A C_gp ε ∧ p.1 ∈ largeNGoodG A k ε p.2} := by
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hlp_meas := measurable_ite_pos_of_continuous_monotone
    (fun _ hC ↦ (lipschitzWith_lpMax A hC.le).continuous.comp (PiLp.continuous_toLp 2 _))
    (fun g {C₁ _} hC₁ hle ↦ lpMax_mono_C A hC₁.le hle g)
    (fun g _ _ hC hlt ↦ lpMax_right_lt A g hC hlt)
  have hlp_hi_meas := measurable_ite_pos_of_continuous_monotone
    (f := fun g C ↦ lpMax A (C + C * ε) g)
    (fun _ _ ↦ (lipschitzWith_lpMax A (by positivity)).continuous.comp (PiLp.continuous_toLp 2 _))
    (fun g {C₁ _} _ hle ↦ lpMax_mono_C A (by positivity) (by nlinarith) g) (fun g {C b} _ hlt ↦ by
      obtain ⟨δ, _, hδ_lt⟩ := lpMax_right_lt A g (by positivity : 0 < C + C * ε) hlt
      exact ⟨δ / (1 + ε), by positivity, by
        simpa [show (C + δ / (1 + ε)) + (C + δ / (1 + ε)) * ε = C + C * ε + δ by
          field_simp [show 1 + ε ≠ 0 by positivity]] using hδ_lt⟩)
  have hrest_meas : ∀ S : Finset (Fin n),
      Measurable (fun p : (Fin n → ℝ) × ℝ ↦ if 0 < p.2 then restrictedLpMax A p.2 S p.1 else 0) :=
    fun S ↦ measurable_ite_pos_of_continuous_monotone
      (fun _ hC ↦ (((lipschitzWith_restrictedLpMax_div_sqrt A hC.le S hn).continuous.comp
        (PiLp.continuous_toLp 2 _)).mul continuous_const).congr
        fun _ ↦ div_mul_cancel₀ _ hsqrt_pos.ne')
      (fun g {C₁ _} hC₁ hle ↦ restrictedLpMax_mono_C A hC₁.le hle S g)
      (fun g _ _ hC hlt ↦ restrictedLpMax_right_lt A S g hC hlt)
  rw [show {p : (Fin n → ℝ) × ℝ | p.2 ∈ largeNGoodC A C_gp ε ∧ p.1 ∈ largeNGoodG A k ε p.2} =
      {p | p.2 ∈ largeNGoodC A C_gp ε} ∩ {p | (if 0 < p.2 then lpMax A (p.2 + p.2 * ε) p.1
        else 0) / √(n : ℝ) - (if 0 < p.2 then lpMax A p.2 p.1 else 0) / √(n : ℝ) <
        (3 / 16) * ε * √(n : ℝ)} ∩ ⋂ S ∈ Finset.univ.powersetCard k,
        {p | √(n : ℝ) / 4 ≤ (if 0 < p.2 then restrictedLpMax A p.2 S p.1 else 0) / √(n : ℝ)} by
    ext ⟨g, C_Alg⟩; simp only [largeNGoodG, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨hC, h1, h2⟩ ↦ by
        have hp : 0 < C_Alg := lt_of_lt_of_le hC_pos hC.1.1; simp only [hp, ↓reduceIte]
        exact ⟨⟨hC, h1⟩, h2⟩,
      fun ⟨⟨hC, h1⟩, h2⟩ ↦ by
        have hp : 0 < C_Alg := lt_of_lt_of_le hC_pos hC.1.1; simp only [hp, ↓reduceIte] at h1 h2
        exact ⟨hC, h1, h2⟩⟩]
  exact ((measurable_snd (measurableSet_largeNGoodC A hC_pos hε_pos)).inter
    (((hlp_hi_meas.div_const _).sub (hlp_meas.div_const _)) measurableSet_Iio)).inter
    (Finset.measurableSet_biInter _ fun S _ ↦ ((hrest_meas S).div_const _) measurableSet_Ici)

private lemma gaussProgram_spec_large_n {c_sub : ℝ} {C₀ : ℝ → ℝ} (hc_sub : 0 < c_sub)
    (hC₀_pos : ∀ δ > 0, 0 < C₀ δ)
    (hsub_prob : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), maxEntryNorm A ≤ 1 →
      ∀ {ε δ C : ℝ}, 0 ≤ ε → ε ≤ c_sub → 0 < δ → δ ≤ 1 → C₀ δ ≤ C →
        5 / 6 ≤ (MeasureTheory.volume.restrict (Set.Icc C (2 * C))).real
          {C' | optProgram A (C' + C * ε) - optProgram A C' ≤ δ * ε * √(n : ℝ)} / C)
    {m n : ℕ} (hn_large : 2 ^ 24 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1)
    {C_gp : ℝ} (hC_ge_pow : (2 : ℝ) ^ 25 ≤ C_gp)
    (hC_ge_C0 : 3 * C₀ (1 / 32) ≤ C_gp) (hC_ge_big : 3 * 8192 + 8 * (64 / c_sub) ^ 2 ≤ C_gp) :
    4 / 5 ≤ ((Discrepancy.gaussianPiFin n).prod (unifIccMeasure C_gp)).real
      (gaussProgramTarget A (1 / (2 : ℝ) ^ 25) (1 / Real.log (n : ℝ))) := by
  set η_gp : ℝ := 1 / (2 : ℝ) ^ 25; set ε : ℝ := 1 / Real.log (n : ℝ)
  set k : ℕ := ⌊(1 - η_gp) * (n : ℝ)⌋₊; have hn_pos : 0 < n := by omega
  have hC_pos : 0 < C_gp := lt_of_lt_of_le (by positivity) hC_ge_pow
  have hlog_gt4 : (4 : ℝ) < Real.log (n : ℝ) := four_lt_log_hundred.trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 100 ≤ n)))
  have hε_pos : 0 < ε := one_div_pos.mpr (by linarith)
  have : IsProbabilityMeasure (unifIccMeasure C_gp) := isProbabilityMeasure_unifIccMeasure hC_pos
  have hε2n_ge : (16384 : ℝ) ≤ ε ^ 2 * (n : ℝ) := by
    have hlog_sq : Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) / 16384 :=
      (pow_le_pow_left₀ (by linarith) (log_le_sqrt_div_of_ge (by exact_mod_cast hn_large)) 2)
        |>.trans_eq (by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num)
    dsimp [ε]; rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hC_ge_8192 : 3 * 8192 ≤ C_gp := by linarith [show 0 ≤ 8 * (64 / c_sub) ^ 2 by positivity]
  let GoodProd : Set ((Fin n → ℝ) × ℝ) :=
    {p | p.2 ∈ largeNGoodC A C_gp ε ∧ p.1 ∈ largeNGoodG A k ε p.2}
  have hprod_ge : ENNReal.ofReal (4 / 5) ≤
      ((Discrepancy.gaussianPiFin n).prod (unifIccMeasure C_gp)) GoodProd := by
    rw [Measure.prod_apply_symm (measurableSet_largeN_goodProd hn_pos A k hC_pos hε_pos)]
    have hc1 : ENNReal.ofReal (4 / 5) ≤
        ENNReal.ofReal (29 / 30) * unifIccMeasure C_gp (largeNGoodC A C_gp ε) :=
      ((ENNReal.ofReal_le_ofReal (by norm_num : (4 / 5 : ℝ) ≤ (29 / 30) * (5 / 6))).trans_eq
        (ENNReal.ofReal_mul (by norm_num))).trans (mul_le_mul' le_rfl (by
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (prob_largeNGoodC_ge hc_sub hC₀_pos hsub_prob A hA
            hC_ge_pow hC_ge_C0 hC_ge_big hε_pos)))
    refine ((hc1.trans_eq (setLIntegral_const _ _).symm).trans
      (setLIntegral_mono' (measurableSet_largeNGoodC A hC_pos hε_pos) fun C_Alg hC_Alg ↦ by
        rw [show (fun g ↦ (g, C_Alg)) ⁻¹' GoodProd = largeNGoodG A k ε C_Alg by
          ext g; simp [GoodProd, hC_Alg], ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (prob_largeNGoodG_ge hn_large A hA hC_ge_8192 hε_pos
          hε2n_ge hC_Alg))).trans (setLIntegral_le_lintegral _ _)
  exact ((measureReal_def _ _).symm ▸ (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    hprod_ge).trans (measureReal_mono (largeN_good_subset_target hn_large A hC_pos hε_pos)
      (measure_ne_top _ _))

/-- **Logarithmic stability of the Gaussian linear program (`prop:gauss-program`)**:
there exist $C_{\mathrm{gp}}, \eta_{\mathrm{gp}}, c_{\mathrm{gp}} > 0$ such that for all
$m, n \in \mathbb{N}$ and $A \in \mathbb{R}^{m \times n}$ with $\|A\|_{1\to\infty} \le 1$:
1. $\mathbb{P}_{g \sim \mathcal{N}(0,1)^{\otimes n}}[\|g\|_2 \le 2\sqrt{n}] \ge
   1 - 2\exp(-c_{\mathrm{gp}} n)$, and
2. for $\varepsilon = 1 / \log n$, independently sampling $g \sim \mathcal{N}(0,1)^{\otimes n}$
   and $C_{\mathrm{Alg}} \sim \mathrm{Unif}[C_{\mathrm{gp}}, 2C_{\mathrm{gp}}]$, with probability
   at least $4/5$, every $x \in \Gamma_{A, C_{\mathrm{Alg}}}$ within
   $\varepsilon \eta_{\mathrm{gp}} \sqrt{n}$ of optimal has
   $|\{j \in [n] \mid |x_j| \ge 1 - \varepsilon\}| \ge \eta_{\mathrm{gp}} n$. -/
theorem gaussProgram_spec :
    ∃ (C_gp η_gp c_gp : ℝ), 1 ≤ C_gp ∧ 0 < η_gp ∧ 0 < c_gp ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), maxEntryNorm A ≤ 1 →
        (1 - 2 * Real.exp (-c_gp * (n : ℝ)) ≤
          (Discrepancy.gaussianPiFin n).real {g | vecL2Norm g ≤ 2 * √(n : ℝ)}) ∧
        (let ε : ℝ := 1 / Real.log (n : ℝ)
         4 / 5 ≤ ((Discrepancy.gaussianPiFin n).prod (ENNReal.ofReal C_gp⁻¹ •
             MeasureTheory.volume.restrict (Set.Icc C_gp (2 * C_gp)))).real
           {p : (Fin n → ℝ) × ℝ | ∀ x ∈ Discrepancy.spencerBody A p.2,
             dotProd p.1 x / √(n : ℝ) ≥ lpMax A p.2 p.1 / √(n : ℝ) - ε * η_gp * √(n : ℝ) →
             ((Finset.univ.filter fun j : Fin n ↦ 1 - ε ≤ |x j|).card : ℝ) ≥ η_gp * (n : ℝ)}) := by
  obtain ⟨c_sub, C₀, hc_sub, hC₀_pos, _hC₀_anti, hsub_prob⟩ := prob_optProgram_submultiplicative
  let η_gp : ℝ := 1 / (2 : ℝ) ^ 25
  let C_gp : ℝ := max ((2 : ℝ) ^ 25) (max (3 * C₀ (1 / 32)) (3 * 8192 + 8 * (64 / c_sub) ^ 2))
  have hC_ge_pow : (2 : ℝ) ^ 25 ≤ C_gp := le_max_left _ _
  refine ⟨C_gp, η_gp, 1 / 2, (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 25).trans hC_ge_pow,
    by norm_num [η_gp], by norm_num, fun {m n} A hA ↦ ⟨prob_vecL2Norm_le_two_sqrt_ge n, ?_⟩⟩
  change 4 / 5 ≤ ((Discrepancy.gaussianPiFin n).prod (unifIccMeasure C_gp)).real
    (gaussProgramTarget A η_gp (1 / Real.log (n : ℝ)))
  have : IsProbabilityMeasure (unifIccMeasure C_gp) :=
    isProbabilityMeasure_unifIccMeasure (by linarith)
  rcases n with _ | _ | _ | n
  · rw [show gaussProgramTarget A η_gp (1 / Real.log ((0 : ℕ) : ℝ)) = Set.univ from
      Set.eq_univ_of_forall fun _ _ _ _ ↦ by simp [η_gp]]; simp; norm_num
  · exact gaussProgram_spec_one A hA (by linarith)
  · have hε_gt : 1 < 1 / Real.log ((2 : ℕ) : ℝ) := (one_lt_div (Real.log_pos (by norm_num))).mpr
      (by simpa using Real.log_two_lt_d9.trans (by norm_num))
    rw [show gaussProgramTarget A η_gp (1 / Real.log ((2 : ℕ) : ℝ)) = Set.univ from
      Set.eq_univ_of_forall fun _ x _ _ ↦ by
        rw [Finset.filter_true_of_mem fun j _ ↦ by linarith [abs_nonneg (x j)]]; norm_num [η_gp]]
    simp; norm_num
  · by_cases hn_small : n + 3 < 2 ^ 24
    · exact gaussProgram_spec_small_n (by omega) hn_small A hA hC_ge_pow
    · exact gaussProgram_spec_large_n hc_sub hC₀_pos hsub_prob (not_lt.mp hn_small) A hA hC_ge_pow
        ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))

end GaussianProgramStability

attribute [nolint defsWithUnderscore] lpMax optProgram spencerOptDeficit

end Papers.arxiv_2206_04549
