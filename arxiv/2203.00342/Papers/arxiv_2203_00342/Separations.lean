module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Adam Ibrahim,
   Baptiste Goujaud, and Ioannis Mitliagkas, "Gradient Descent Is Optimal Under Lower Restricted
   Secant Inequality And Upper Error Bound", arXiv:2203.00342, https://arxiv.org/abs/2203.00342.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2203_00342.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2203_00342.Convergence

/-!
# Smooth Non-Convex Witnesses and Parameter-Shifted Separations

This module formalizes explicit smooth non-convex functions in
$\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$, the implications from $\mu$-strong convexity
to $\mathrm{RSI}^-(\mu)$ and from $L$-smoothness to $\mathrm{EB}^+(L)$, and all four strict
parameter-shifted non-implication separations from Section 2 of
Guille-Escuret, Ibrahim, Goujaud, and Mitliagkas (arXiv:2203.00342).

## Main declarations

- `Papers.arxiv_2203_00342.realNonconvexRSIWitness`,
  `Papers.arxiv_2203_00342.hasDerivAt_realNonconvexRSIWitness`,
  `Papers.arxiv_2203_00342.globalMinSet_realNonconvexRSIWitness`,
  `Papers.arxiv_2203_00342.realNonconvexRSIWitness_mem_lowerRSI_inter_upperEB`,
  `Papers.arxiv_2203_00342.not_convexOn_realNonconvexRSIWitness`,
  `Papers.arxiv_2203_00342.euclideanNonconvexRSIWitness`,
  `Papers.arxiv_2203_00342.globalMinSet_euclideanNonconvexRSIWitness`,
  `Papers.arxiv_2203_00342.euclideanNonconvexRSIWitness_mem_lowerRSI_inter_upperEB`,
  `Papers.arxiv_2203_00342.not_convexOn_euclideanNonconvexRSIWitness`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_and_not_convexOn`,
  `Papers.arxiv_2203_00342.convex_globalMinSet_of_convexOn`,
  `Papers.arxiv_2203_00342.hasLipschitzGrad_gradient_iff`,
  `Papers.arxiv_2203_00342.mem_upperEB_of_hasLipschitzGrad`,
  `Papers.arxiv_2203_00342.exists_globalMinSet_eq_singleton_of_strongConvexOn`,
  `Papers.arxiv_2203_00342.mem_lowerRSI_of_strongConvexOn`,
  `Papers.arxiv_2203_00342.exists_strongConvexOn_and_not_mem_lowerRSI`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_and_not_strongConvexOn`,
  `Papers.arxiv_2203_00342.lowerRSI_neither_stronger_nor_weaker_strongConvexOn`,
  `Papers.arxiv_2203_00342.exists_hasLipschitzGrad_and_not_mem_upperEB`,
  `Papers.arxiv_2203_00342.exists_mem_upperEB_and_not_hasLipschitzGrad`,
  `Papers.arxiv_2203_00342.upperEB_neither_stronger_nor_weaker_hasLipschitzGrad`.

## Source correspondence

- `sections/RSI_EB.tex`: all declarations above.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2203_00342

/-! ### Hilbert-Space Gradient Helpers -/

section GradientHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma toDual_eq_innerSL (v : E) :
    (InnerProductSpace.toDual ℝ E v : E →L[ℝ] ℝ) = innerSL ℝ v := by
  ext y; rfl

private lemma hasGradientAt_const_mul_norm_sq (c : ℝ) (x : E) :
    HasGradientAt (fun z : E ↦ c * ‖z‖ ^ 2) ((2 * c) • x) x := by
  simpa only [hilbertProjection_singleton, sub_zero] using
    hasGradientAt_const_mul_norm_sub_hilbertProjection_sq
      (Set.singleton_nonempty (0 : E)) isClosed_singleton.isComplete (convex_singleton 0) c x

private lemma hasGradientAt_norm_sq (x : E) :
    HasGradientAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x := by
  simpa only [one_mul, mul_one] using hasGradientAt_const_mul_norm_sq 1 x

private lemma hasGradientAt_comp_inner {φ : ℝ → ℝ} {d : ℝ} (v x : E)
    (hφ : HasDerivAt φ d (inner ℝ v x)) :
    HasGradientAt (fun z : E ↦ φ (inner ℝ v z)) (d • v) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hφ.comp_hasFDerivAt x (InnerProductSpace.toDual ℝ E v).hasFDerivAt

private lemma hasGradientAt_add {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z : E ↦ f z + g z) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_const_mul {f : E → ℝ} {f' x : E} (c : ℝ)
    (hf : HasGradientAt f f' x) :
    HasGradientAt (fun z : E ↦ c * f z) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hf.hasFDerivAt.const_mul c

end GradientHelpers

section NonconvexWitnesses

private lemma hasDerivAt_two_mul_sin_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * Real.sin s ^ 2) (2 * Real.sin (2 * t)) t := by
  convert ((Real.hasDerivAt_sin t).pow 2).const_mul 2 using 1
  rw [Real.sin_two_mul]; ring

private lemma three_halves_sq_add_two_mul_sin_two_mul_nonneg (t : ℝ) :
    0 ≤ (3 / 2 : ℝ) * t ^ 2 + 2 * t * Real.sin (2 * t) := by
  by_cases ht : |t| ≤ Real.pi / 2
  · have hsin : 0 ≤ Real.sin (2 * |t|) :=
      Real.sin_nonneg_of_mem_Icc ⟨by positivity, by linarith⟩
    have hprod : 0 ≤ t * Real.sin (2 * t) := by
      rcases abs_cases t with ⟨habs, ht0⟩ | ⟨habs, ht0⟩
      · rw [habs] at hsin; exact mul_nonneg ht0 hsin
      · rw [habs, show 2 * (-t) = -(2 * t) by ring, Real.sin_neg] at hsin
        nlinarith
    nlinarith [sq_nonneg t]
  · have h32 : (3 / 2 : ℝ) < |t| := by linarith [not_le.mp ht, Real.pi_gt_three]
    have habs : |2 * t * Real.sin (2 * t)| ≤ 2 * |t| := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq
        (mul_one _)
    have hsq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
    nlinarith [abs_nonneg t, (abs_le.mp habs).1]

section UnitVecWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def unitVecSinWitness (v : E) (x : E) : ℝ :=
  ‖x‖ ^ 2 + 2 * Real.sin (inner ℝ v x) ^ 2

private lemma not_convexOn_unitVecSinWitness {v : E} (hv : ‖v‖ = 1) :
    ¬ ConvexOn ℝ Set.univ (unitVecSinWitness v) := by
  intro hconv
  let a : E := (Real.pi / 4) • v
  let b : E := (3 * Real.pi / 4) • v
  have hineq := hconv.2 (Set.mem_univ a) (Set.mem_univ b)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (Real.pi / 2) • v := by
    dsimp only [a, b]; rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
  have eval_smul : ∀ c : ℝ, unitVecSinWitness v (c • v) = c ^ 2 + 2 * Real.sin c ^ 2 := fun c ↦ by
    dsimp only [unitVecSinWitness]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  rw [hmid] at hineq
  simp only [smul_eq_mul] at hineq
  rw [eval_smul (Real.pi / 2), eval_smul (Real.pi / 4), eval_smul (3 * Real.pi / 4),
    show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_two]
    at hineq
  have hsq4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt two_pos.le]; norm_num
  rw [hsq4] at hineq
  nlinarith [Real.pi_pos, Real.pi_lt_four]

section CompleteUnitVecWitness

variable [CompleteSpace E]

private lemma hasGradientAt_unitVecSinWitness (v x : E) :
    HasGradientAt (unitVecSinWitness v)
      ((2 : ℝ) • x + (2 * Real.sin (2 * inner ℝ v x)) • v) x :=
  hasGradientAt_add (hasGradientAt_norm_sq x)
    (hasGradientAt_comp_inner v x (hasDerivAt_two_mul_sin_sq (inner ℝ v x)))

private lemma unitVecSinWitness_globalMinSet_and_mem {v : E} (hv : ‖v‖ = 1) :
    globalMinSet (unitVecSinWitness v) = {0} ∧
      unitVecSinWitness v ∈ lowerRSI (1 / 2) ∩ upperEB 6 := by
  have hdiff : Differentiable ℝ (unitVecSinWitness v) :=
    fun x ↦ (hasGradientAt_unitVecSinWitness v x).differentiableAt
  have hgrad : ∀ x : E, gradient (unitVecSinWitness v) x =
      (2 : ℝ) • x + (2 * Real.sin (2 * inner ℝ v x)) • v :=
    fun x ↦ (hasGradientAt_unitVecSinWitness v x).gradient
  have ht_le : ∀ x : E, |inner ℝ v x| ≤ ‖x‖ := fun x ↦ by
    simpa only [hv, one_mul] using abs_real_inner_le_norm v x
  refine mem_lowerRSI_inter_upperEB_of_singleton (xStar := 0) hdiff (by norm_num) (by norm_num)
    (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [sub_zero, hgrad x, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have htsq : (inner ℝ v x) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ht_le x) 2
    linarith [three_halves_sq_add_two_mul_sin_two_mul_nonneg (inner ℝ v x)]
  · rw [sub_zero, hgrad x]
    have hsin_le : |2 * Real.sin (2 * inner ℝ v x)| ≤ 4 * ‖x‖ := by
      rw [abs_mul, abs_of_pos two_pos]
      calc 2 * |Real.sin (2 * inner ℝ v x)|
          ≤ 2 * |2 * inner ℝ v x| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs two_pos.le
        _ = 4 * |inner ℝ v x| := by rw [abs_mul, abs_of_pos two_pos]; ring
        _ ≤ 4 * ‖x‖ := mul_le_mul_of_nonneg_left (ht_le x) (by norm_num)
    calc ‖(2 : ℝ) • x + (2 * Real.sin (2 * inner ℝ v x)) • v‖
        ≤ ‖(2 : ℝ) • x‖ + ‖(2 * Real.sin (2 * inner ℝ v x)) • v‖ := norm_add_le _ _
      _ = 2 * ‖x‖ + |2 * Real.sin (2 * inner ℝ v x)| := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg two_pos.le, Real.norm_eq_abs, hv, mul_one]
      _ ≤ 2 * ‖x‖ + 4 * ‖x‖ := add_le_add_right hsin_le _
      _ = 6 * ‖x‖ := by ring

end CompleteUnitVecWitness

end UnitVecWitness

/-- Smooth non-convex one-dimensional witness `t ↦ t ^ 2 + 2 * Real.sin t ^ 2` belonging to
`lowerRSI (1 / 2) ∩ upperEB 6` with unique global minimizer `0`. -/
noncomputable def realNonconvexRSIWitness (t : ℝ) : ℝ :=
  t ^ 2 + 2 * Real.sin t ^ 2

/-- Definitional unfolding of `Papers.arxiv_2203_00342.realNonconvexRSIWitness`. -/
theorem realNonconvexRSIWitness_def (t : ℝ) :
    realNonconvexRSIWitness t = t ^ 2 + 2 * Real.sin t ^ 2 := rfl

@[simp, grind =]
theorem realNonconvexRSIWitness_apply (t : ℝ) :
    realNonconvexRSIWitness t = t ^ 2 + 2 * Real.sin t ^ 2 := rfl

private lemma realNonconvexRSIWitness_eq_unitVec :
    realNonconvexRSIWitness = unitVecSinWitness (1 : ℝ) := by
  ext t; simp [realNonconvexRSIWitness, unitVecSinWitness]

/-- Exact derivative of `Papers.arxiv_2203_00342.realNonconvexRSIWitness`:
`HasDerivAt realNonconvexRSIWitness (2 * t + 2 * Real.sin (2 * t)) t` for all `t : ℝ`. -/
theorem hasDerivAt_realNonconvexRSIWitness (t : ℝ) :
    HasDerivAt realNonconvexRSIWitness (2 * t + 2 * Real.sin (2 * t)) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa [pow_one] using hasDerivAt_pow 2 t
  exact hsq.add (hasDerivAt_two_mul_sin_sq t)

/-- The unique global minimizer of `Papers.arxiv_2203_00342.realNonconvexRSIWitness` is `0`. -/
theorem globalMinSet_realNonconvexRSIWitness :
    globalMinSet realNonconvexRSIWitness = {0} := by
  rw [realNonconvexRSIWitness_eq_unitVec]
  exact (unitVecSinWitness_globalMinSet_and_mem norm_one).1

/-- `Papers.arxiv_2203_00342.realNonconvexRSIWitness` belongs to `lowerRSI (1 / 2) ∩ upperEB 6`.
-/
theorem realNonconvexRSIWitness_mem_lowerRSI_inter_upperEB :
    realNonconvexRSIWitness ∈ lowerRSI (1 / 2) ∩ upperEB 6 := by
  rw [realNonconvexRSIWitness_eq_unitVec]
  exact (unitVecSinWitness_globalMinSet_and_mem norm_one).2

/-- `Papers.arxiv_2203_00342.realNonconvexRSIWitness` is not convex on `Set.univ`. -/
theorem not_convexOn_realNonconvexRSIWitness :
    ¬ ConvexOn ℝ Set.univ realNonconvexRSIWitness := by
  rw [realNonconvexRSIWitness_eq_unitVec]
  exact not_convexOn_unitVecSinWitness norm_one

/-- Smooth non-convex `d`-dimensional Euclidean witness (`1 ≤ d`)
`x ↦ ‖x‖ ^ 2 + 2 * Real.sin (x ⟨0, hd⟩) ^ 2` belonging to `lowerRSI (1 / 2) ∩ upperEB 6` with
unique global minimizer `0`. -/
noncomputable def euclideanNonconvexRSIWitness {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ 2 + 2 * Real.sin (x ⟨0, hd⟩) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2203_00342.euclideanNonconvexRSIWitness`. -/
theorem euclideanNonconvexRSIWitness_def {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanNonconvexRSIWitness hd x = ‖x‖ ^ 2 + 2 * Real.sin (x ⟨0, hd⟩) ^ 2 := rfl

@[simp, grind =]
theorem euclideanNonconvexRSIWitness_apply {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanNonconvexRSIWitness hd x = ‖x‖ ^ 2 + 2 * Real.sin (x ⟨0, hd⟩) ^ 2 := rfl

private lemma norm_euclideanSingle_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i

private lemma euclideanNonconvexRSIWitness_eq_unitVec {d : ℕ} (hd : 1 ≤ d) :
    euclideanNonconvexRSIWitness hd =
      unitVecSinWitness (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) := by
  ext x; simp [euclideanNonconvexRSIWitness, unitVecSinWitness, EuclideanSpace.inner_single_left]

/-- The unique global minimizer of `Papers.arxiv_2203_00342.euclideanNonconvexRSIWitness hd` is
`0`. -/
theorem globalMinSet_euclideanNonconvexRSIWitness {d : ℕ} (hd : 1 ≤ d) :
    globalMinSet (euclideanNonconvexRSIWitness hd) = {0} := by
  rw [euclideanNonconvexRSIWitness_eq_unitVec hd]
  exact (unitVecSinWitness_globalMinSet_and_mem (norm_euclideanSingle_one ⟨0, hd⟩)).1

/-- `Papers.arxiv_2203_00342.euclideanNonconvexRSIWitness hd` belongs to `lowerRSI (1 / 2) ∩
upperEB 6`. -/
theorem euclideanNonconvexRSIWitness_mem_lowerRSI_inter_upperEB {d : ℕ} (hd : 1 ≤ d) :
    euclideanNonconvexRSIWitness hd ∈ lowerRSI (1 / 2) ∩ upperEB 6 := by
  rw [euclideanNonconvexRSIWitness_eq_unitVec hd]
  exact (unitVecSinWitness_globalMinSet_and_mem (norm_euclideanSingle_one ⟨0, hd⟩)).2

/-- `Papers.arxiv_2203_00342.euclideanNonconvexRSIWitness hd` is not convex on `Set.univ`. -/
theorem not_convexOn_euclideanNonconvexRSIWitness {d : ℕ} (hd : 1 ≤ d) :
    ¬ ConvexOn ℝ Set.univ (euclideanNonconvexRSIWitness hd) := by
  rw [euclideanNonconvexRSIWitness_eq_unitVec hd]
  exact not_convexOn_unitVecSinWitness (norm_euclideanSingle_one ⟨0, hd⟩)

/-- For every dimension `1 ≤ d` and secant parameter `0 < μ₀`, `lowerRSI μ₀` on
`EuclideanSpace ℝ (Fin d)` contains a smooth non-convex function. -/
theorem exists_mem_lowerRSI_and_not_convexOn {d : ℕ} (hd : 1 ≤ d) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, f ∈ lowerRSI μ₀ ∧ ¬ ConvexOn ℝ Set.univ f := by
  have hc : 0 < 2 * μ₀ := by positivity
  refine ⟨fun x ↦ (2 * μ₀) * euclideanNonconvexRSIWitness hd x, ?_, fun hconv ↦ ?_⟩
  · have hmem := const_mul_mem_lowerRSI hc
      (euclideanNonconvexRSIWitness_mem_lowerRSI_inter_upperEB hd).1
    rwa [show 2 * μ₀ * (1 / 2) = μ₀ by ring] at hmem
  · have hsmul := hconv.smul (inv_nonneg.mpr hc.le)
    have hfun : (fun x ↦ (2 * μ₀)⁻¹ • ((2 * μ₀) * euclideanNonconvexRSIWitness hd x)) =
        euclideanNonconvexRSIWitness hd := by
      ext x; simp only [smul_eq_mul, inv_mul_cancel_left₀ hc.ne']
    exact not_convexOn_euclideanNonconvexRSIWitness hd (hfun ▸ hsmul)

end NonconvexWitnesses

/-! ### Strong Convexity, Smoothness, and Strict Separations -/

section ConvexGlobalMin

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Any function `f : E → ℝ` that is convex on `Set.univ` has a convex global minimizer set
`globalMinSet f`. -/
theorem convex_globalMinSet_of_convexOn {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f) :
    Convex ℝ (globalMinSet f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_globalMinSet_iff] at hx hy ⊢
  intro z
  calc f (a • x + b • y) ≤ a * f x + b * f y := hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    _ ≤ a * f z + b * f z :=
        add_le_add (mul_le_mul_of_nonneg_left (hx z) ha) (mul_le_mul_of_nonneg_left (hy z) hb)
    _ = f z := by rw [← add_mul, hab, one_mul]

end ConvexGlobalMin

section SmoothAndStrongConvexImplications

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a differentiable objective `f : E → ℝ` on a real Hilbert space and `0 ≤ L`,
`TauCeti.HasLipschitzGrad L f (gradient f)` holds if and only if `gradient f` is globally
`L`-Lipschitz. -/
theorem hasLipschitzGrad_gradient_iff {L : ℝ} {f : E → ℝ} (hL : 0 ≤ L)
    (hf : Differentiable ℝ f) :
    TauCeti.HasLipschitzGrad L f (gradient f) ↔
      ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨fun h ↦ h.2.2, fun hlip ↦ ⟨hL, fun x ↦ ?_, hlip⟩⟩
  rw [← toDual_eq_innerSL]
  exact (hf x).hasGradientAt.hasFDerivAt

/-- Smoothness implies upper error bound: if `0 < L`, `f ∈ convexMinClass E`, and `f` is
`L`-smooth (`TauCeti.HasLipschitzGrad L f (gradient f)`), then `f ∈ upperEB L`. -/
theorem mem_upperEB_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} (hL : 0 < L)
    (hf : f ∈ convexMinClass E) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) :
    f ∈ upperEB L := by
  rw [mem_upperEB_iff]
  refine ⟨hL, hf, fun x ↦ ?_⟩
  have hzero := gradient_eq_zero_of_mem_globalMinSet (differentiable_of_mem_convexMinClass hf)
    (projGlobalMin_mem hf x)
  simpa only [hzero, sub_zero] using hsmooth.lipschitz x (projGlobalMin hf x)

/-- Every differentiable `μ`-strongly convex function (`0 < μ`) on a complete real Hilbert space
admits a unique global minimizer (`globalMinSet f = {xStar}`). -/
theorem exists_globalMinSet_eq_singleton_of_strongConvexOn {μ : ℝ} {f : E → ℝ} (hμ : 0 < μ)
    (hf_diff : Differentiable ℝ f) (hsc : StrongConvexOn Set.univ μ f) :
    ∃ xStar : E, globalMinSet f = {xStar} := by
  have hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradient f z)) z := fun z ↦ by
    rw [← toDual_eq_innerSL]; exact (hf_diff z).hasGradientAt.hasFDerivAt
  have hbdd : BddBelow (Set.range f) := by
    refine ⟨f 0 - ‖gradient f 0‖ ^ 2 / (2 * μ), ?_⟩
    rintro _ ⟨y, rfl⟩
    have hlow := hsc.add_inner_add_half_le_of_hasFDerivAt (hd 0) y
    rw [sub_zero] at hlow
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (gradient f 0) y)
    have hsq : 0 ≤ (μ * ‖y‖ - ‖gradient f 0‖) ^ 2 / (2 * μ) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hident : f 0 - ‖gradient f 0‖ * ‖y‖ + μ / 2 * ‖y‖ ^ 2 =
        f 0 - ‖gradient f 0‖ ^ 2 / (2 * μ) + (μ * ‖y‖ - ‖gradient f 0‖) ^ 2 / (2 * μ) := by
      have hμ0 : μ ≠ 0 := hμ.ne'; field_simp; ring
    linarith
  set v₀ : ℝ := sInf (Set.range f)
  have hv₀_le : ∀ z : E, v₀ ≤ f z := fun z ↦ csInf_le hbdd ⟨z, rfl⟩
  have hseq : ∀ n : ℕ, ∃ z : E, f z < v₀ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f)
      (lt_add_of_pos_right v₀ (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    exact ⟨z, hz⟩
  choose x hx using hseq
  have hpair : ∀ n m : ℕ, (μ / 8) * ‖x n - x m‖ ^ 2 ≤
      (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) + (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1)) := fun n m ↦ by
    have hmid := hsc.2 (Set.mem_univ (x n)) (Set.mem_univ (x m))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    linarith [hv₀_le ((1 / 2 : ℝ) • x n + (1 / 2 : ℝ) • x m), hx n, hx m]
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < μ * ε ^ 2 / 8 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μ * ε ^ 2 / 8))
    have hbd : ∀ k : ℕ, N ≤ k → 1 / ((k : ℝ) + 1) < μ * ε ^ 2 / 8 := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlt : 1 / (μ * ε ^ 2 / 8) < (k : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast Nat.le_add_right_of_le hk)
      exact (div_lt_iff₀ hk_pos).mpr (by linarith [(div_lt_iff₀ hδ).mp hlt])
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hsq_lt : (μ / 8) * ‖x n - x m‖ ^ 2 < (μ / 8) * ε ^ 2 := by
      linarith [hpair n m, hbd n hn, hbd m hm]
    rw [dist_eq_norm]
    nlinarith [lt_of_mul_lt_mul_left hsq_lt (by positivity : 0 ≤ μ / 8), norm_nonneg (x n - x m)]
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv₀_lim : Filter.Tendsto (fun n : ℕ ↦ v₀ + 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 v₀) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := v₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hfx_le : f xStar ≤ v₀ := le_of_tendsto_of_tendsto
    ((hf_diff.continuous.tendsto xStar).comp hxStar) hv₀_lim
    (Filter.Eventually.of_forall fun n ↦ (hx n).le)
  have hxStar_mem : xStar ∈ globalMinSet f := mem_globalMinSet_iff.mpr fun y ↦
    hfx_le.trans (hv₀_le y)
  refine ⟨xStar, Set.ext fun z ↦ ⟨fun hz ↦ Set.mem_singleton_iff.mpr ?_, fun h ↦ ?_⟩⟩
  · have hmin_on : IsMinOn f Set.univ xStar := fun y _ ↦ (mem_globalMinSet_iff.mp hxStar_mem) y
    have hqg := hsc.half_mul_norm_sub_sq_le_of_isMin hmin_on z
    have hfz := (mem_globalMinSet_iff.mp hz) xStar
    have hnorm0 : ‖z - xStar‖ = 0 := by
      by_contra hne; linarith [mul_pos (half_pos hμ) (sq_pos_of_ne_zero hne)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · exact (Set.mem_singleton_iff.mp h) ▸ hxStar_mem

/-- Strong convexity implies the lower restricted secant inequality: if `0 < μ` and `f : E → ℝ` is
differentiable and `μ`-strongly convex on `Set.univ`, then `f ∈ lowerRSI μ`. -/
theorem mem_lowerRSI_of_strongConvexOn {μ : ℝ} {f : E → ℝ} (hμ : 0 < μ)
    (hf_diff : Differentiable ℝ f) (hsc : StrongConvexOn Set.univ μ f) :
    f ∈ lowerRSI μ := by
  obtain ⟨xStar, hmin⟩ := exists_globalMinSet_eq_singleton_of_strongConvexOn hμ hf_diff hsc
  have hfc : f ∈ convexMinClass E := by
    rw [mem_convexMinClass_iff, hmin]
    exact ⟨hf_diff, Set.singleton_nonempty xStar, convex_singleton xStar⟩
  have hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradient f z)) z := fun z ↦ by
    rw [← toDual_eq_innerSL]; exact (hf_diff z).hasGradientAt.hasFDerivAt
  rw [mem_lowerRSI_iff]
  refine ⟨hμ, hfc, fun x ↦ ?_⟩
  have hp_zero := gradient_eq_zero_of_mem_globalMinSet hf_diff (projGlobalMin_mem hfc x)
  simpa only [hp_zero, sub_zero] using
    TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hsc hd x (projGlobalMin hfc x)

end SmoothAndStrongConvexImplications

section SeparationWitnesses

private lemma quadratic_mem_lowerRSI_inter_upperEB_and_hasLipschitzGrad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {c : ℝ} (hc : 0 < c) :
    let f : E → ℝ := fun x ↦ (c / 2) * ‖x‖ ^ 2
    globalMinSet f = {0} ∧ f ∈ lowerRSI c ∩ upperEB c ∧
      StrongConvexOn Set.univ c f ∧ TauCeti.HasLipschitzGrad c f (gradient f) ∧
      ∀ x : E, gradient f x = c • x := by
  intro f
  have hgrad_at : ∀ x : E, HasGradientAt f (c • x) x := fun x ↦ by
    simpa [f, show 2 * (c / 2) = c by ring] using hasGradientAt_const_mul_norm_sq (c / 2) x
  have hdiff : Differentiable ℝ f := fun x ↦ (hgrad_at x).differentiableAt
  have hgrad : ∀ x : E, gradient f x = c • x := fun x ↦ (hgrad_at x).gradient
  have hmem : globalMinSet f = {0} ∧ f ∈ lowerRSI c ∩ upperEB c := by
    refine mem_lowerRSI_inter_upperEB_of_singleton hdiff hc hc (fun x ↦ ?_) (fun x ↦ ?_)
    · rw [sub_zero, hgrad x, real_inner_smul_left, real_inner_self_eq_norm_sq]
    · rw [sub_zero, hgrad x, norm_smul, Real.norm_of_nonneg hc.le]
  have hsmooth : TauCeti.HasLipschitzGrad c f (gradient f) := by
    rw [hasLipschitzGrad_gradient_iff hc.le hdiff]
    intro x y; rw [hgrad x, hgrad y, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
  exact ⟨hmem.1, hmem.2, TauCeti.strongConvexOn_half_mul_norm_sq c, hsmooth, hgrad⟩

/-- For `1 ≤ d` and `0 < μ₁ < μ₀`, there exists a `μ₁`-strongly convex function
`f ∈ convexMinClass (EuclideanSpace ℝ (Fin d))` that does not belong to `lowerRSI μ₀`. -/
theorem exists_strongConvexOn_and_not_mem_lowerRSI {d : ℕ} (hd : 1 ≤ d) {μ₁ μ₀ : ℝ}
    (hμ₁ : 0 < μ₁) (hlt : μ₁ < μ₀) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      f ∈ convexMinClass (EuclideanSpace ℝ (Fin d)) ∧
        StrongConvexOn Set.univ μ₁ f ∧ f ∉ lowerRSI μ₀ := by
  obtain ⟨hmin, hmem, hsc, _, hgrad⟩ :=
    quadratic_mem_lowerRSI_inter_upperEB_and_hasLipschitzGrad (E := EuclideanSpace ℝ (Fin d)) hμ₁
  refine ⟨_, mem_convexMinClass_of_mem_lowerRSI hmem.1, hsc, fun hf₀ ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hproj := projGlobalMin_of_globalMinSet_singleton
    (mem_convexMinClass_of_mem_lowerRSI hf₀) hmin e₀
  have hsec := mul_norm_sub_projGlobalMin_sq_le_inner_of_mem_lowerRSI hf₀ e₀
  rw [hproj, sub_zero, hgrad e₀, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_euclideanSingle_one ⟨0, hd⟩] at hsec
  linarith

private lemma convexOn_of_strongConvexOn_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} (hμ : 0 ≤ μ) {f : E → ℝ} (hsc : StrongConvexOn Set.univ μ f) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hsc.2 hx hy ha hb hab
  have hnonneg : 0 ≤ a * b * (μ / 2 * ‖x - y‖ ^ 2) := by positivity
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- For `1 ≤ d`, `0 < μ₁`, and `0 < μ₀`, there exists a function `f ∈ lowerRSI μ₀` on
`EuclideanSpace ℝ (Fin d)` that is not `μ₁`-strongly convex on `Set.univ`. -/
theorem exists_mem_lowerRSI_and_not_strongConvexOn {d : ℕ} (hd : 1 ≤ d) {μ₁ μ₀ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₀ : 0 < μ₀) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      f ∈ lowerRSI μ₀ ∧ ¬ StrongConvexOn Set.univ μ₁ f := by
  obtain ⟨f, hf_rsi, hf_nconv⟩ := exists_mem_lowerRSI_and_not_convexOn hd hμ₀
  exact ⟨f, hf_rsi, fun hsc ↦ hf_nconv (convexOn_of_strongConvexOn_nonneg hμ₁.le hsc)⟩

/-- Mutual non-implication between `lowerRSI μ₀` and `μ₁`-strong convexity for `0 < μ₁ < μ₀` on
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`). -/
theorem lowerRSI_neither_stronger_nor_weaker_strongConvexOn {d : ℕ} (hd : 1 ≤ d) {μ₁ μ₀ : ℝ}
    (hμ₁ : 0 < μ₁) (hlt : μ₁ < μ₀) :
    (∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        f ∈ convexMinClass (EuclideanSpace ℝ (Fin d)) ∧
          StrongConvexOn Set.univ μ₁ f ∧ f ∉ lowerRSI μ₀) ∧
      (∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        f ∈ lowerRSI μ₀ ∧ ¬ StrongConvexOn Set.univ μ₁ f) :=
  ⟨exists_strongConvexOn_and_not_mem_lowerRSI hd hμ₁ hlt,
    exists_mem_lowerRSI_and_not_strongConvexOn hd hμ₁ (hμ₁.trans hlt)⟩

/-- For `1 ≤ d` and `0 < L₀ < L₁`, there exists an `L₁`-smooth function
`f ∈ convexMinClass (EuclideanSpace ℝ (Fin d))` that does not belong to `upperEB L₀`. -/
theorem exists_hasLipschitzGrad_and_not_mem_upperEB {d : ℕ} (hd : 1 ≤ d) {L₀ L₁ : ℝ}
    (hL₀ : 0 < L₀) (hlt : L₀ < L₁) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      f ∈ convexMinClass (EuclideanSpace ℝ (Fin d)) ∧
        TauCeti.HasLipschitzGrad L₁ f (gradient f) ∧ f ∉ upperEB L₀ := by
  have hL₁ : 0 < L₁ := hL₀.trans hlt
  obtain ⟨hmin, hmem, _, hsmooth, hgrad⟩ :=
    quadratic_mem_lowerRSI_inter_upperEB_and_hasLipschitzGrad (E := EuclideanSpace ℝ (Fin d)) hL₁
  refine ⟨_, mem_convexMinClass_of_mem_upperEB hmem.2, hsmooth, fun hf₀ ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hproj := projGlobalMin_of_globalMinSet_singleton
    (mem_convexMinClass_of_mem_upperEB hf₀) hmin e₀
  have heb := norm_gradient_le_mul_norm_sub_projGlobalMin_of_mem_upperEB hf₀ e₀
  rw [hproj, sub_zero, hgrad e₀, norm_smul, Real.norm_of_nonneg hL₁.le,
    norm_euclideanSingle_one ⟨0, hd⟩, mul_one, mul_one] at heb
  linarith

private noncomputable def oscPerturb (M t : ℝ) : ℝ :=
  t ^ 2 / (1 + t ^ 4) * Real.sin (M * t)

private noncomputable def oscPerturbDeriv (M t : ℝ) : ℝ :=
  2 * t * (1 - t ^ 4) / (1 + t ^ 4) ^ 2 * Real.sin (M * t) +
    t ^ 2 / (1 + t ^ 4) * (M * Real.cos (M * t))

private lemma hasDerivAt_oscPerturb (M t : ℝ) :
    HasDerivAt (oscPerturb M) (oscPerturbDeriv M t) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa [pow_one] using hasDerivAt_pow 2 t
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 4) (4 * t ^ 3) t := by
    simpa using (hasDerivAt_pow 4 t).const_add (1 : ℝ)
  have hquot : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (1 + s ^ 4))
      (2 * t * (1 - t ^ 4) / (1 + t ^ 4) ^ 2) t := by
    convert hnum.div hden (by positivity) using 1; ring
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (M * s)) (M * Real.cos (M * t)) t := by
    simpa only [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (M * t)).comp t (by simpa using (hasDerivAt_id t).const_mul M)
  exact hquot.mul hsin

private lemma abs_oscPerturbDeriv_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    |oscPerturbDeriv M t| ≤ (2 + M) * |t| := by
  have ht4 : 0 ≤ t ^ 4 := by positivity
  have hden_pos : 0 < 1 + t ^ 4 := by positivity
  have hnum_abs : |1 - t ^ 4| ≤ 1 + t ^ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm1 : |2 * t * (1 - t ^ 4) / (1 + t ^ 4) ^ 2 * Real.sin (M * t)| ≤ 2 * |t| := by
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos (sq_pos_of_pos hden_pos)]
    have hq_le : 2 * |t| * |1 - t ^ 4| / (1 + t ^ 4) ^ 2 ≤ 2 * |t| := by
      rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
      have hden_sq : 1 + t ^ 4 ≤ (1 + t ^ 4) ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left (hnum_abs.trans hden_sq) (by positivity))
    exact (mul_le_mul hq_le (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  have hsq_le : t ^ 2 / (1 + t ^ 4) ≤ |t| := by
    rw [div_le_iff₀ hden_pos]
    have hpoly : 0 ≤ |t| * (1 - |t|) ^ 2 * (1 + |t| + t ^ 2) + t ^ 4 := by positivity
    have hs2 : |t| ^ 2 = t ^ 2 := sq_abs t
    have hs4 : |t| ^ 4 = t ^ 4 := by
      calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
        _ = t ^ 4 := by rw [hs2]; ring
    have hid : |t| * (1 + t ^ 4) - t ^ 2 =
        |t| * (1 - |t|) ^ 2 * (1 + |t| + t ^ 2) + t ^ 4 := by
      rw [← hs2, ← hs4]; ring
    linarith
  have hterm2 : |t ^ 2 / (1 + t ^ 4) * (M * Real.cos (M * t))| ≤ M * |t| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg t) hden_pos.le), abs_of_nonneg hM]
    exact (mul_le_mul hsq_le (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hM)
      (by positivity) (abs_nonneg t)).trans_eq (by ring)
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private noncomputable def oscSmoothWitness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L₀ M : ℝ) (v x : E) : ℝ :=
  (L₀ / 4) * ‖x‖ ^ 2 + (L₀ / (4 * (2 + M))) * oscPerturb M (inner ℝ v x)

private lemma oscSmoothWitness_mem_upperEB_and_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L₀ M : ℝ} (hL₀ : 0 < L₀) (hM : 0 < M) {v : E}
    (hv : ‖v‖ = 1) :
    oscSmoothWitness L₀ M v ∈ upperEB L₀ ∧
      ∀ x : E, gradient (oscSmoothWitness L₀ M v) x =
        (L₀ / 2) • x + ((L₀ / (4 * (2 + M))) * oscPerturbDeriv M (inner ℝ v x)) • v := by
  let c : ℝ := L₀ / (4 * (2 + M))
  have hc_pos : 0 < c := div_pos hL₀ (by positivity)
  have hgrad_at : ∀ x : E, HasGradientAt (oscSmoothWitness L₀ M v)
      ((L₀ / 2) • x + (c * oscPerturbDeriv M (inner ℝ v x)) • v) x := fun x ↦ by
    have h1 : HasGradientAt (fun z : E ↦ (L₀ / 4) * ‖z‖ ^ 2) ((L₀ / 2) • x) x := by
      simpa [show 2 * (L₀ / 4) = L₀ / 2 by ring] using hasGradientAt_const_mul_norm_sq (L₀ / 4) x
    have h2 : HasGradientAt (fun z : E ↦ c * oscPerturb M (inner ℝ v z))
        ((c * oscPerturbDeriv M (inner ℝ v x)) • v) x := by
      simpa only [smul_smul] using hasGradientAt_const_mul c
        (hasGradientAt_comp_inner v x (hasDerivAt_oscPerturb M (inner ℝ v x)))
    exact hasGradientAt_add h1 h2
  have hdiff : Differentiable ℝ (oscSmoothWitness L₀ M v) := fun x ↦ (hgrad_at x).differentiableAt
  have hgrad : ∀ x : E, gradient (oscSmoothWitness L₀ M v) x =
      (L₀ / 2) • x + (c * oscPerturbDeriv M (inner ℝ v x)) • v := fun x ↦ (hgrad_at x).gradient
  have hvx : ∀ x : E, |inner ℝ v x| ≤ ‖x‖ := fun x ↦ by
    simpa only [hv, one_mul] using abs_real_inner_le_norm v x
  have hc_bound : ∀ x : E, |c * oscPerturbDeriv M (inner ℝ v x)| ≤ (L₀ / 4) * ‖x‖ := fun x ↦ by
    rw [abs_mul, abs_of_pos hc_pos]
    calc c * |oscPerturbDeriv M (inner ℝ v x)|
        ≤ c * ((2 + M) * |inner ℝ v x|) :=
          mul_le_mul_of_nonneg_left (abs_oscPerturbDeriv_le hM.le _) hc_pos.le
      _ = (L₀ / 4) * |inner ℝ v x| := by
          dsimp only [c]
          have hne : 2 + M ≠ 0 := by positivity
          field_simp
      _ ≤ (L₀ / 4) * ‖x‖ := mul_le_mul_of_nonneg_left (hvx x) (by positivity)
  refine ⟨(mem_lowerRSI_inter_upperEB_of_singleton (xStar := 0) hdiff (μ := L₀ / 4)
    (by positivity) hL₀ (fun x ↦ ?_) (fun x ↦ ?_)).2.2, hgrad⟩
  · rw [sub_zero, hgrad x, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hprod : |c * oscPerturbDeriv M (inner ℝ v x) * inner ℝ v x| ≤ (L₀ / 4) * ‖x‖ ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hc_bound x) (hvx x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    linarith [(abs_le.mp hprod).1]
  · rw [sub_zero, hgrad x]
    calc ‖(L₀ / 2) • x + (c * oscPerturbDeriv M (inner ℝ v x)) • v‖
        ≤ ‖(L₀ / 2) • x‖ + ‖(c * oscPerturbDeriv M (inner ℝ v x)) • v‖ := norm_add_le _ _
      _ = (L₀ / 2) * ‖x‖ + |c * oscPerturbDeriv M (inner ℝ v x)| := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, hv,
            mul_one]
      _ ≤ (L₀ / 2) * ‖x‖ + (L₀ / 4) * ‖x‖ := add_le_add_right (hc_bound x) _
      _ ≤ L₀ * ‖x‖ := by nlinarith [norm_nonneg x]

/-- For every dimension `1 ≤ d`, error-bound constant `0 < L₀`, and candidate smoothness constant
`L₁ : ℝ`, there exists a smooth objective `f ∈ upperEB L₀` on `EuclideanSpace ℝ (Fin d)` whose
gradient is not `L₁`-Lipschitz (`¬ TauCeti.HasLipschitzGrad L₁ f (gradient f)`). -/
theorem exists_mem_upperEB_and_not_hasLipschitzGrad {d : ℕ} (hd : 1 ≤ d) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (L₁ : ℝ) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      f ∈ upperEB L₀ ∧ ¬ TauCeti.HasLipschitzGrad L₁ f (gradient f) := by
  let m : ℕ := Nat.floor (max 0 (8 * L₁ / L₀))
  let k : ℕ := m + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hk_gt : 8 * L₁ / L₀ < (k : ℝ) :=
    (le_max_right 0 _).trans_lt
      (by simpa only [m, k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one _)
  let M : ℝ := ((2 * k : ℕ) : ℝ) * Real.pi
  have hM_ge : 6 ≤ M := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    dsimp only [M]; rw [hcast]; nlinarith [Real.pi_gt_three]
  have hM_pos : 0 < M := by linarith
  let c : ℝ := L₀ / (4 * (2 + M))
  have hc_pos : 0 < c := div_pos hL₀ (by positivity)
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hv : ‖v‖ = 1 := norm_euclideanSingle_one ⟨0, hd⟩
  obtain ⟨hf_eb, hgrad⟩ := oscSmoothWitness_mem_upperEB_and_gradient hL₀ hM_pos hv
  refine ⟨oscSmoothWitness L₀ M v, hf_eb, fun hsmooth ↦ ?_⟩
  let t₁ : ℝ := 1
  let t₂ : ℝ := 1 - 1 / (2 * (k : ℝ))
  have hin_smul : ∀ t : ℝ, inner ℝ v (t • v) = t := fun t ↦ by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  have hφ1 : oscPerturbDeriv M t₁ = M / 2 := by
    dsimp only [oscPerturbDeriv, t₁]
    rw [mul_one M, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow]; ring
  have hφ2 : oscPerturbDeriv M t₂ ≤ 0 := by
    dsimp only [oscPerturbDeriv]
    have hMt₂ : M * t₂ = ((2 * m + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp only [M, t₂, k]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp; ring
    have hcos_odd : Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
      rw [Real.cos_nat_mul_pi, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    rw [hMt₂, Real.sin_nat_mul_pi, hcos_odd, mul_zero, zero_add]
    have hnonneg : 0 ≤ t₂ ^ 2 / (1 + t₂ ^ 4) := div_nonneg (sq_nonneg _) (by positivity)
    nlinarith
  have hdiff_t : t₁ - t₂ = 1 / (2 * (k : ℝ)) := by dsimp only [t₁, t₂]; ring
  have hgrad_diff :
      gradient (oscSmoothWitness L₀ M v) (t₁ • v) -
          gradient (oscSmoothWitness L₀ M v) (t₂ • v) =
        ((L₀ / 2) * (t₁ - t₂) + c * (oscPerturbDeriv M t₁ - oscPerturbDeriv M t₂)) • v := by
    rw [hgrad (t₁ • v), hgrad (t₂ • v), hin_smul t₁, hin_smul t₂, smul_smul, smul_smul,
      ← add_smul, ← add_smul, ← sub_smul]
    congr 1; ring
  have hcoef_ge : L₀ / 16 ≤
      (L₀ / 2) * (t₁ - t₂) + c * (oscPerturbDeriv M t₁ - oscPerturbDeriv M t₂) := by
    have hterm_pos : 0 ≤ (L₀ / 2) * (t₁ - t₂) := by rw [hdiff_t]; positivity
    calc L₀ / 16
        = L₀ * (2 * M) / (16 * (2 * M)) := by
          have hne : 2 * M ≠ 0 := by positivity
          field_simp
      _ ≤ L₀ * (2 * M) / (16 * (2 + M)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = c * (M / 2) := by
          dsimp only [c]
          have hne : 2 + M ≠ 0 := by positivity
          field_simp; ring
      _ ≤ c * (oscPerturbDeriv M t₁ - oscPerturbDeriv M t₂) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      _ ≤ (L₀ / 2) * (t₁ - t₂) + c * (oscPerturbDeriv M t₁ - oscPerturbDeriv M t₂) := by linarith
  have hlip := hsmooth.lipschitz (t₁ • v) (t₂ • v)
  rw [hgrad_diff, ← sub_smul, norm_smul, norm_smul, hv, mul_one, mul_one,
    Real.norm_of_nonneg ((by positivity : 0 ≤ L₀ / 16).trans hcoef_ge), hdiff_t,
    Real.norm_of_nonneg (by positivity)] at hlip
  rw [hdiff_t] at hcoef_ge
  have hle_L₁ : L₀ / 16 ≤ L₁ * (1 / (2 * (k : ℝ))) := hcoef_ge.trans hlip
  have hk_le : (k : ℝ) ≤ 8 * L₁ / L₀ := by
    have h := mul_le_mul_of_nonneg_right hle_L₁ (show (0 : ℝ) ≤ 16 * (2 * (k : ℝ)) by positivity)
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hlhs : L₀ / 16 * (16 * (2 * (k : ℝ))) = L₀ * (2 * (k : ℝ)) := by ring
    have hrhs : L₁ * (1 / (2 * (k : ℝ))) * (16 * (2 * (k : ℝ))) = 16 * L₁ := by field_simp
    rw [le_div_iff₀ hL₀]; linarith
  linarith

/-- Mutual non-implication between `upperEB L₀` and `L₁`-smoothness for `0 < L₀ < L₁` on
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`). -/
theorem upperEB_neither_stronger_nor_weaker_hasLipschitzGrad {d : ℕ} (hd : 1 ≤ d) {L₀ L₁ : ℝ}
    (hL₀ : 0 < L₀) (hlt : L₀ < L₁) :
    (∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        f ∈ convexMinClass (EuclideanSpace ℝ (Fin d)) ∧
          TauCeti.HasLipschitzGrad L₁ f (gradient f) ∧ f ∉ upperEB L₀) ∧
      (∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        f ∈ upperEB L₀ ∧ ¬ TauCeti.HasLipschitzGrad L₁ f (gradient f)) :=
  ⟨exists_hasLipschitzGrad_and_not_mem_upperEB hd hL₀ hlt,
    exists_mem_upperEB_and_not_hasLipschitzGrad hd hL₀ L₁⟩

end SeparationWitnesses

end Papers.arxiv_2203_00342
