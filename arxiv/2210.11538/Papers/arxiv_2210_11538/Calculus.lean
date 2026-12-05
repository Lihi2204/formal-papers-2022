module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshvardhan, Avishek Ghosh, and Arya
   Mazumdar, "An Improved Algorithm for Clustered Federated Learning", arXiv:2210.11538 (v1),
   https://arxiv.org/abs/2210.11538v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11538.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Convexity, Smoothness, Projected Gradient Contraction, and Linear Regression KL

Analytical infrastructure and theoretical results for "An Improved Algorithm for Clustered
Federated Learning" (`arXiv:2210.11538v1`):

1. **Combination and coordinate-Lipschitz lemmas (Appendix F)**: preservation of strong
   convexity (`strongConvexOn_average`, `strongConvexOn_midpoint`), `L`-smoothness
   (`hasLipschitzGrad_average`, `hasLipschitzGrad_midpoint`), Lipschitz continuity
   (`lipschitz_on_average`, `lipschitz_on_midpoint`), and coordinate-wise Lipschitz bounds
   (`isCoordLipschitzOn_average`, `lipschitz_on_of_isCoordLipschitzOn`,
   `lipschitz_of_coord_variation`).
2. **Population and empirical risk regularity**: differentiation under the integral sign for
   `popLoss` (`hasFDerivAt_popLoss`) and inheritance of `μ`-strong convexity, `L`-smoothness,
   and `L_k`-coordinate Lipschitzness to `popLoss`, `subsetPopLoss`, `clusterPopLoss`, and
   `empLoss`.
3. **Constrained minimizer separation (Lemma 6) and projected gradient contraction**: existence
   and uniqueness of constrained minimizers on bounded closed convex domains, the inter-minimizer
   distance bound `‖ω_c^* - w_i^*‖ ≤ √(2 L̂ ε₁ / μ)` (`norm_clusterMinimizer_sub_nodeMinimizer_le`),
   and unrolled projected gradient contraction under inexact gradients
   (`norm_iterate_projGDStep_sub_le`).
4. **Gaussian linear regression KL divergence**: exact identity
   `𝔼_{x ∼ 𝒩(0, I_d)}[KL(p(y_i | x) ‖ p(y_j | x))] = ‖w_i^* - w_j^*‖^2 / (2 σ^2)`
   (`integral_toReal_klDiv_gaussianReal_linear`).

## Main declarations

* `Papers.arxiv_2210_11538.strongConvexOn_midpoint`,
  `Papers.arxiv_2210_11538.hasLipschitzGrad_midpoint`,
  `Papers.arxiv_2210_11538.lipschitz_on_midpoint`,
  `Papers.arxiv_2210_11538.lipschitz_on_of_isCoordLipschitzOn`,
  `Papers.arxiv_2210_11538.lipschitz_of_coord_variation`.
* `Papers.arxiv_2210_11538.hasFDerivAt_popLoss`,
  `Papers.arxiv_2210_11538.strongConvexOn_popLoss`,
  `Papers.arxiv_2210_11538.hasLipschitzGrad_popLoss`,
  `Papers.arxiv_2210_11538.isCoordLipschitzOn_popLoss`.
* `Papers.arxiv_2210_11538.norm_subsetMinimizer_sub_nodeMinimizer_le`,
  `Papers.arxiv_2210_11538.norm_clusterMinimizer_sub_nodeMinimizer_le`,
  `Papers.arxiv_2210_11538.norm_iterate_projGDStep_sub_le`,
  `Papers.arxiv_2210_11538.norm_iterate_projGDStep_sub_le_rpow`,
  `Papers.arxiv_2210_11538.norm_iterate_projGDStep_sub_le_inv_kappa`.
* `Papers.arxiv_2210_11538.stdGaussianVec`,
  `Papers.arxiv_2210_11538.integral_toReal_klDiv_gaussianReal_linear`.

## Source correspondence

* `theoretical_results.tex`: Proposition `\label{prop:lin_reg}`.
* `proof.tex`: Appendix B (Proposition `\label{prop:lin_reg}`),
  Appendix D.5 (Lemma `\label{lem:cluster_minima}`), and Appendix F (Lemmas
  `\label{lem:sum_str_cvx}`,
  and Corollary `\label{corr:sum_lipschitz}`).

## Formalization Notes

* Proposition `\label{prop:lin_reg}` states `(d / (2 σ^2)) ‖w_i - w_j‖^2` with an extraneous
  factor of `d` and `w_i, w_j` in place of `w_i^*, w_j^*`.
  `integral_toReal_klDiv_gaussianReal_linear` establishes the exact Gaussian KL identity
  `‖w_i^* - w_j^*‖^2 / (2 σ^2)`; see `Papers/arxiv_2210_11538/README.md` and
  `Errata.lean` (`erratum_lin_reg_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2210_11538

/-! ### 1. Combination and Coordinate-Lipschitz Lemmas (Appendix F) -/

section CombinationLemmas

/-- Finite uniform averages of `μ`-strongly convex functions over a nonempty index set `S` are
`μ`-strongly convex on the same convex domain `C`. -/
theorem strongConvexOn_average {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {μ : ℝ} {S : Finset ι} (hS : S.Nonempty)
    {f : ι → E → ℝ} (hf : ∀ i ∈ S, StrongConvexOn C μ (f i)) :
    StrongConvexOn C μ (fun w ↦ (1 / (S.card : ℝ)) * ∑ i ∈ S, f i w) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hsum : ∑ i ∈ S, f i (a • x + b • y) ≤
      ∑ i ∈ S, (a • f i x + b • f i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) :=
    Finset.sum_le_sum fun i hi ↦ (hf i hi).2 hx hy ha hb hab
  have hcard_div : (1 / (S.card : ℝ)) * ((S.card : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2))) =
      a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    field_simp [hcard_pos.ne']
  calc
    (1 / (S.card : ℝ)) * ∑ i ∈ S, f i (a • x + b • y)
      ≤ (1 / (S.card : ℝ)) *
          ∑ i ∈ S, (a • f i x + b • f i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / (S.card : ℝ)) *
          (a * ∑ i ∈ S, f i x + b * ∑ i ∈ S, f i y -
            (S.card : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2))) := by
        simp only [smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ = a • ((1 / (S.card : ℝ)) * ∑ i ∈ S, f i x) +
          b • ((1 / (S.card : ℝ)) * ∑ i ∈ S, f i y) - a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
        simp only [smul_eq_mul]
        rw [mul_sub, mul_add, hcard_div]
        ring

/-- Appendix F, Lemma `lem:sum_str_cvx`: the midpoint `(f + g) / 2` of two `μ`-strongly convex
functions on `𝒲` is `μ`-strongly convex on `𝒲`. -/
theorem strongConvexOn_midpoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝒲 : Set E} {μ : ℝ} {f g : E → ℝ}
    (hf : StrongConvexOn 𝒲 μ f) (hg : StrongConvexOn 𝒲 μ g) :
    StrongConvexOn 𝒲 μ (fun w ↦ (f w + g w) / 2) := by
  have havg := strongConvexOn_average hf.1 (Finset.univ_nonempty (α := Bool))
    (f := fun b : Bool ↦ if b then f else g) (fun b _ ↦ by cases b <;> assumption)
  convert havg using 1
  ext w
  simp [div_eq_inv_mul]

/-- Finite uniform averages of `L`-smooth functions (`0 ≤ L`) are `L`-smooth. -/
theorem hasLipschitzGrad_average {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 ≤ L) (S : Finset ι) {f : ι → E → ℝ} {g : ι → E → E}
    (hf : ∀ i ∈ S, TauCeti.HasLipschitzGrad L (f i) (g i)) :
    TauCeti.HasLipschitzGrad L
      (fun w ↦ (1 / (S.card : ℝ)) * ∑ i ∈ S, f i w)
      (fun w ↦ (1 / (S.card : ℝ)) • ∑ i ∈ S, g i w) := by
  refine ⟨hL, fun w ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun u ↦ ∑ i ∈ S, f i u)
        (∑ i ∈ S, innerSL ℝ (g i w)) w :=
      HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt w
    convert hsum.const_smul (1 / (S.card : ℝ)) using 1
    ext v
    simp
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [mul_nonneg hL (norm_nonneg (x - y))]
    · have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
      have hsum_norm : ‖∑ i ∈ S, (g i x - g i y)‖ ≤ (S.card : ℝ) * (L * ‖x - y‖) := by
        calc
          ‖∑ i ∈ S, (g i x - g i y)‖ ≤ ∑ i ∈ S, ‖g i x - g i y‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ S, L * ‖x - y‖ := Finset.sum_le_sum fun i hi ↦ (hf i hi).lipschitz x y
          _ = (S.card : ℝ) * (L * ‖x - y‖) := by simp
      calc
        ‖(1 / (S.card : ℝ)) • ∑ i ∈ S, g i x - (1 / (S.card : ℝ)) • ∑ i ∈ S, g i y‖
          = (1 / (S.card : ℝ)) * ‖∑ i ∈ S, (g i x - g i y)‖ := by
            rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
              Real.norm_of_nonneg (by positivity)]
        _ ≤ (1 / (S.card : ℝ)) * ((S.card : ℝ) * (L * ‖x - y‖)) :=
            mul_le_mul_of_nonneg_left hsum_norm (by positivity)
        _ = L * ‖x - y‖ := by field_simp [hcard_pos.ne']

/-- Appendix F, Lemma `lem:sum_smooth`: the midpoint `(f + g) / 2` of two `L`-smooth functions
is `L`-smooth with gradient `(1 / 2) • (gf + gg)`. -/
theorem hasLipschitzGrad_midpoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f g : E → ℝ} {gf gg : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gf) (hg : TauCeti.HasLipschitzGrad L g gg) :
    TauCeti.HasLipschitzGrad L (fun w ↦ (f w + g w) / 2)
      (fun w ↦ (1 / 2 : ℝ) • (gf w + gg w)) := by
  have havg := hasLipschitzGrad_average hf.nonneg (Finset.univ (α := Bool))
    (f := fun b : Bool ↦ if b then f else g) (g := fun b : Bool ↦ if b then gf else gg)
    (fun b _ ↦ by cases b <;> assumption)
  convert havg using 1
  · ext w; simp [div_eq_inv_mul]
  · ext w; simp

/-- Finite uniform averages of `L`-Lipschitz functions (`0 ≤ L`) on `𝒲` are `L`-Lipschitz on
`𝒲`. -/
theorem lipschitz_on_average {E ι : Type*} [NormedAddCommGroup E]
    {𝒲 : Set E} {L : ℝ} (hL : 0 ≤ L) (S : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ S, ∀ x ∈ 𝒲, ∀ y ∈ 𝒲, |f i x - f i y| ≤ L * ‖x - y‖) :
    ∀ x ∈ 𝒲, ∀ y ∈ 𝒲,
      |(1 / (S.card : ℝ)) * ∑ i ∈ S, f i x - (1 / (S.card : ℝ)) * ∑ i ∈ S, f i y| ≤
        L * ‖x - y‖ := by
  intro x hx y hy
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [mul_nonneg hL (norm_nonneg (x - y))]
  · have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hsum : |∑ i ∈ S, (f i x - f i y)| ≤ (S.card : ℝ) * (L * ‖x - y‖) := by
      calc
        |∑ i ∈ S, (f i x - f i y)| ≤ ∑ i ∈ S, |f i x - f i y| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ S, L * ‖x - y‖ := Finset.sum_le_sum fun i hi ↦ hf i hi x hx y hy
        _ = (S.card : ℝ) * (L * ‖x - y‖) := by simp
    calc
      |(1 / (S.card : ℝ)) * ∑ i ∈ S, f i x - (1 / (S.card : ℝ)) * ∑ i ∈ S, f i y|
        = (1 / (S.card : ℝ)) * |∑ i ∈ S, (f i x - f i y)| := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
      _ ≤ (1 / (S.card : ℝ)) * ((S.card : ℝ) * (L * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = L * ‖x - y‖ := by field_simp [hcard_pos.ne']

/-- Appendix F, Corollary `corr:sum_lipschitz`: the midpoint `(f + g) / 2` of two `L`-Lipschitz
functions on `𝒲` (`0 ≤ L`) is `L`-Lipschitz on `𝒲`. -/
theorem lipschitz_on_midpoint {E : Type*} [NormedAddCommGroup E]
    {𝒲 : Set E} {L : ℝ} {f g : E → ℝ}
    (hf : ∀ x ∈ 𝒲, ∀ y ∈ 𝒲, |f x - f y| ≤ L * ‖x - y‖)
    (hg : ∀ x ∈ 𝒲, ∀ y ∈ 𝒲, |g x - g y| ≤ L * ‖x - y‖) :
    ∀ x ∈ 𝒲, ∀ y ∈ 𝒲, |(f x + g x) / 2 - (f y + g y) / 2| ≤ L * ‖x - y‖ := by
  intro x hx y hy
  have h1 := hf x hx y hy
  have h2 := hg x hx y hy
  have htri : |(f x + g x) / 2 - (f y + g y) / 2| ≤ (|f x - f y| + |g x - g y|) / 2 := by
    rw [show (f x + g x) / 2 - (f y + g y) / 2 = ((f x - f y) + (g x - g y)) / 2 by ring,
      abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) two_pos.le
  linarith

/-- Finite uniform averages of `L_k`-coordinate Lipschitz functions on `𝒲` preserve
`IsCoordLipschitzOn 𝒲`. -/
theorem isCoordLipschitzOn_average {d : ℕ} {ι : Type*}
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {L : Fin d → ℝ}
    (hL : ∀ k : Fin d, 0 ≤ L k) (S : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ S, IsCoordLipschitzOn 𝒲 L (f i) (g i)) :
    IsCoordLipschitzOn 𝒲 L
      (fun w ↦ (1 / (S.card : ℝ)) * ∑ i ∈ S, f i w)
      (fun w ↦ (1 / (S.card : ℝ)) • ∑ i ∈ S, g i w) := by
  rw [isCoordLipschitzOn_iff]
  refine ⟨hL, fun w ↦ ?_, fun w hw k ↦ ?_⟩
  · have hsum : HasFDerivAt (fun u ↦ ∑ i ∈ S, f i u)
        (∑ i ∈ S, innerSL ℝ (g i w)) w :=
      HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).2.1 w
    convert hsum.const_smul (1 / (S.card : ℝ)) using 1
    ext v
    simp
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [hL k]
    · have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
      rw [coord_smul, coord_sum, abs_mul, abs_of_pos (by positivity)]
      have hsum : |∑ i ∈ S, coord (g i w) k| ≤ (S.card : ℝ) * L k := by
        calc
          |∑ i ∈ S, coord (g i w) k| ≤ ∑ i ∈ S, |coord (g i w) k| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ S, L k := Finset.sum_le_sum fun i hi ↦ (hf i hi).2.2 w hw k
          _ = (S.card : ℝ) * L k := by simp
      calc
        (1 / (S.card : ℝ)) * |∑ i ∈ S, coord (g i w) k|
          ≤ (1 / (S.card : ℝ)) * ((S.card : ℝ) * L k) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = L k := by field_simp [hcard_pos.ne']

/-- Every `L_k`-coordinate Lipschitz function on `𝒲` has gradient norm at most `euclidLipNorm L`
for all `w ∈ 𝒲`. -/
theorem norm_grad_le_euclidLipNorm_of_mem {d : ℕ} {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {L : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IsCoordLipschitzOn 𝒲 L f g) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ 𝒲) :
    ‖g w‖ ≤ euclidLipNorm L := by
  rw [euclidLipNorm_def]
  exact norm_le_sqrt_sum_sq_coord (g w) L (hf.2.2 w hw)

/-- Appendix F, Lemma `lem:coordinate_lipschitz` (differential form under Definition 5): any
function satisfying `IsCoordLipschitzOn 𝒲 L f g` on a convex set `𝒲` is `euclidLipNorm L`-Lipschitz
on `𝒲`. -/
theorem lipschitz_on_of_isCoordLipschitzOn {d : ℕ} {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {L : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IsCoordLipschitzOn 𝒲 L f g) (h𝒲 : Convex ℝ 𝒲)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ 𝒲) (hy : y ∈ 𝒲) :
    |f x - f y| ≤ euclidLipNorm L * ‖x - y‖ := by
  have hbound : ∀ w ∈ 𝒲, ‖innerSL ℝ (g w)‖ ≤ euclidLipNorm L := fun w hw ↦ by
    rw [innerSL_apply_norm]
    exact norm_grad_le_euclidLipNorm_of_mem hf hw
  have hmv := h𝒲.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ ↦ (hf.2.1 w).hasFDerivWithinAt) hbound hy hx
  simpa only [Real.norm_eq_abs] using hmv

/-- Appendix F, Lemma `lem:coordinate_lipschitz` (coordinate-variation telescoping form): if
`0 ≤ L k` and varying only the `k`-th coordinate of `w` changes `f w` by at most
`L k * |coord u k - coord v k|` on a coordinate-closed set `𝒲`, then `f` is
`euclidLipNorm L`-Lipschitz on `𝒲`. -/
theorem lipschitz_of_coord_variation {d : ℕ} {L : Fin d → ℝ}
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hclosed : ∀ x ∈ 𝒲, ∀ y ∈ 𝒲, ∀ m : ℕ,
      ofCoord (fun j : Fin d ↦ if j.1 < m then coord x j else coord y j) ∈ 𝒲)
    (hcoord : ∀ k : Fin d, ∀ u ∈ 𝒲, ∀ v ∈ 𝒲,
      (∀ j : Fin d, j ≠ k → coord u j = coord v j) →
      |f u - f v| ≤ L k * |coord u k - coord v k|)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ 𝒲) (hy : y ∈ 𝒲) :
    |f x - f y| ≤ euclidLipNorm L * ‖x - y‖ := by
  let w : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦
    ofCoord (fun j : Fin d ↦ if j.1 < m then coord x j else coord y j)
  have hw_mem : ∀ m : ℕ, w m ∈ 𝒲 := fun m ↦ hclosed x hx y hy m
  have hw0 : w 0 = y := by
    ext j
    simp [w]
  have hwd : w d = x := by
    ext j
    simp [w]
  have htele : f x - f y = ∑ k : Fin d, (f (w (k.1 + 1)) - f (w k.1)) := by
    rw [← hwd, ← hw0, Fin.sum_univ_eq_sum_range (fun m ↦ f (w (m + 1)) - f (w m))]
    exact (Finset.sum_range_sub (fun m ↦ f (w m)) d).symm
  have hstep : ∀ k : Fin d, |f (w (k.1 + 1)) - f (w k.1)| ≤ L k * |coord x k - coord y k| := by
    intro k
    have hagree : ∀ j : Fin d, j ≠ k → coord (w (k.1 + 1)) j = coord (w k.1) j := by
      intro j hjk
      have hjne : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
      simp only [w, coord_ofCoord]
      by_cases hlt : j.1 < k.1
      · have hlt' : j.1 < k.1 + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt']
      · have hge : ¬ (j.1 < k.1 + 1) := by omega
        simp [hlt, hge]
    have hck1 : coord (w (k.1 + 1)) k = coord x k := by
      simp [w]
    have hck0 : coord (w k.1) k = coord y k := by
      simp [w]
    calc
      |f (w (k.1 + 1)) - f (w k.1)| ≤ L k * |coord (w (k.1 + 1)) k - coord (w k.1) k| :=
        hcoord k (w (k.1 + 1)) (hw_mem _) (w k.1) (hw_mem _) hagree
      _ = L k * |coord x k - coord y k| := by rw [hck1, hck0]
  let v : EuclideanSpace ℝ (Fin d) := ofCoord L
  have hv_norm : ‖v‖ = euclidLipNorm L := by
    rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_eq_sum_coord_sq, euclidLipNorm_def]
    simp [v]
  have hcs : ∑ k : Fin d, L k * |coord x k - coord y k| ≤ euclidLipNorm L * ‖x - y‖ := by
    let u : EuclideanSpace ℝ (Fin d) := ofCoord (fun k ↦ |coord x k - coord y k|)
    have hu_norm : ‖u‖ = ‖x - y‖ := by
      rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_sq (norm_nonneg (x - y)),
        norm_sq_eq_sum_coord_sq, norm_sq_eq_sum_coord_sq]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [u, sq_abs]
    calc
      ∑ k : Fin d, L k * |coord x k - coord y k| = ⟪v, u⟫_ℝ := by
        rw [inner_eq_sum_coord]
        simp [v, u]
      _ ≤ ‖v‖ * ‖u‖ := real_inner_le_norm v u
      _ = euclidLipNorm L * ‖x - y‖ := by rw [hv_norm, hu_norm]
  calc
    |f x - f y| = |∑ k : Fin d, (f (w (k.1 + 1)) - f (w k.1))| := by rw [htele]
    _ ≤ ∑ k : Fin d, |f (w (k.1 + 1)) - f (w k.1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin d, L k * |coord x k - coord y k| := Finset.sum_le_sum fun k _ ↦ hstep k
    _ ≤ euclidLipNorm L * ‖x - y‖ := hcs

end CombinationLemmas

/-! ### 2. Population and Empirical Risk Regularity -/

section RiskRegularity

/-- Measurability of the gradient `gradF w` follows automatically from measurability of `f w`
whenever `HasFDerivAt (f · z) (innerSL ℝ (gradF w z)) w` holds for all `w, z`. -/
theorem measurable_grad_of_hasFDerivAt {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hf_meas : ∀ w : EuclideanSpace ℝ (Fin d), Measurable (f w))
    (hdiff : ∀ w z, HasFDerivAt (fun u ↦ f u z) (innerSL ℝ (gradF w z)) w)
    (w : EuclideanSpace ℝ (Fin d)) :
    Measurable (gradF w) := by
  have hcoord : ∀ k : Fin d, Measurable (fun z ↦ coord (gradF w z) k) := by
    intro k
    let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
    let seq : ℕ → 𝒵 → ℝ := fun n z ↦ ((n : ℝ) + 1) * (f (w + (((n : ℝ) + 1)⁻¹) • ek) z - f w z)
    have hseq_meas : ∀ n : ℕ, Measurable (seq n) := fun n ↦
      measurable_const.mul ((hf_meas _).sub (hf_meas w))
    have htend : ∀ z : 𝒵, Tendsto (fun n ↦ seq n z) atTop (𝓝 (coord (gradF w z) k)) := by
      intro z
      have hline : HasDerivAt (fun t : ℝ ↦ w + t • ek) ek 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ek).const_add w
      have hcomp : HasDerivAt (fun t : ℝ ↦ f (w + t • ek) z) (innerSL ℝ (gradF w z) ek) 0 := by
        have hw0 : HasFDerivAt (fun u ↦ f u z) (innerSL ℝ (gradF w z)) (w + (0 : ℝ) • ek) := by
          simpa using hdiff w z
        exact hw0.comp_hasDerivAt 0 hline
      have hslope : Tendsto (slope (fun t : ℝ ↦ f (w + t • ek) z) 0) (𝓝[>] 0)
          (𝓝 (innerSL ℝ (gradF w z) ek)) :=
        (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hcomp.hasDerivWithinAt
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div ((n : ℝ) + 1))
          (Eventually.of_forall fun n ↦ by simp only [Set.mem_Ioi]; positivity)
      have hlim := hslope.comp hinv
      have hval : innerSL ℝ (gradF w z) ek = coord (gradF w z) k := by
        simp [ek, innerSL_apply_apply, EuclideanSpace.inner_single_right, coord_def]
      rw [hval] at hlim
      refine hlim.congr fun n ↦ ?_
      simp [seq, slope_def_field, div_eq_inv_mul, inv_inv]
    exact measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.mpr htend)
  have hvec : gradF w = fun z ↦ ofCoord (fun k ↦ coord (gradF w z) k) := by
    ext z k
    simp
  rw [hvec]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr hcoord)

/-- `AEStronglyMeasurable` analogue of `measurable_grad_of_hasFDerivAt`. -/
theorem aestronglyMeasurable_grad_of_hasFDerivAt {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μ₀ : Measure 𝒵} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hf_meas : ∀ w : EuclideanSpace ℝ (Fin d), AEStronglyMeasurable (f w) μ₀)
    (hdiff : ∀ w z, HasFDerivAt (fun u ↦ f u z) (innerSL ℝ (gradF w z)) w)
    (w : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (gradF w) μ₀ := by
  have hcoord : ∀ k : Fin d, AEStronglyMeasurable (fun z ↦ coord (gradF w z) k) μ₀ := by
    intro k
    let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
    let seq : ℕ → 𝒵 → ℝ := fun n z ↦ ((n : ℝ) + 1) * (f (w + (((n : ℝ) + 1)⁻¹) • ek) z - f w z)
    have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable (seq n) μ₀ := fun n ↦
      ((hf_meas _).sub (hf_meas w)).const_mul _
    have htend : ∀ᵐ z ∂μ₀, Tendsto (fun n ↦ seq n z) atTop (𝓝 (coord (gradF w z) k)) := by
      refine Eventually.of_forall fun z ↦ ?_
      have hline : HasDerivAt (fun t : ℝ ↦ w + t • ek) ek 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ek).const_add w
      have hcomp : HasDerivAt (fun t : ℝ ↦ f (w + t • ek) z) (innerSL ℝ (gradF w z) ek) 0 := by
        have hw0 : HasFDerivAt (fun u ↦ f u z) (innerSL ℝ (gradF w z)) (w + (0 : ℝ) • ek) := by
          simpa using hdiff w z
        exact hw0.comp_hasDerivAt 0 hline
      have hslope : Tendsto (slope (fun t : ℝ ↦ f (w + t • ek) z) 0) (𝓝[>] 0)
          (𝓝 (innerSL ℝ (gradF w z) ek)) :=
        (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hcomp.hasDerivWithinAt
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div ((n : ℝ) + 1))
          (Eventually.of_forall fun n ↦ by simp only [Set.mem_Ioi]; positivity)
      have hlim := hslope.comp hinv
      have hval : innerSL ℝ (gradF w z) ek = coord (gradF w z) k := by
        simp [ek, innerSL_apply_apply, EuclideanSpace.inner_single_right, coord_def]
      rw [hval] at hlim
      refine hlim.congr fun n ↦ ?_
      simp [seq, slope_def_field, div_eq_inv_mul, inv_inv]
    exact aestronglyMeasurable_of_tendsto_ae atTop hseq_meas htend
  have hvec : gradF w = fun z ↦ ofCoord (fun k ↦ coord (gradF w z) k) := by
    ext z k
    simp
  rw [hvec]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun k ↦ (hcoord k).aemeasurable)).aestronglyMeasurable

private lemma norm_gradF_le_of_isRegularSampleLoss {d : ℕ} {𝒵 : Type*}
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲)
    (u : EuclideanSpace ℝ (Fin d)) (z : 𝒵) :
    ‖gradF u z‖ ≤ euclidLipNorm Lcoord + L * ‖u - w₀‖ := by
  have h0 : ‖gradF w₀ z‖ ≤ euclidLipNorm Lcoord :=
    norm_grad_le_euclidLipNorm_of_mem (hreg.2.2.2.2 z) hw₀
  have hdiff : ‖gradF u z - gradF w₀ z‖ ≤ L * ‖u - w₀‖ :=
    (hreg.2.2.2.1 z).lipschitz u w₀
  calc
    ‖gradF u z‖ = ‖(gradF u z - gradF w₀ z) + gradF w₀ z‖ := by simp
    _ ≤ ‖gradF u z - gradF w₀ z‖ + ‖gradF w₀ z‖ := norm_add_le _ _
    _ ≤ euclidLipNorm Lcoord + L * ‖u - w₀‖ := by linarith

/-- Under `IsRegularSampleLoss 𝒲` and integrability at a base point `w₀ ∈ 𝒲`, `f w` is
integrable under any finite measure `𝒟 i` for every `w`. -/
theorem integrable_popLoss {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m) [IsFiniteMeasure (𝒟 i)]
    (hf_meas : ∀ w, AEStronglyMeasurable (f w) (𝒟 i))
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀𝒲 : w₀ ∈ 𝒲) (hw₀ : Integrable (f w₀) (𝒟 i))
    (w : EuclideanSpace ℝ (Fin d)) :
    Integrable (f w) (𝒟 i) := by
  have hdom : Integrable
      (fun z ↦ ‖f w₀ z‖ + (euclidLipNorm Lcoord + L * ‖w - w₀‖) * ‖w - w₀‖) (𝒟 i) :=
    hw₀.norm.add (integrable_const _)
  refine hdom.mono' (hf_meas w) (Eventually.of_forall fun z ↦ ?_)
  have hmv : |f w z - f w₀ z| ≤ (euclidLipNorm Lcoord + L * ‖w - w₀‖) * ‖w - w₀‖ := by
    have hbound : ∀ u ∈ Metric.closedBall w₀ ‖w - w₀‖,
        ‖innerSL ℝ (gradF u z)‖ ≤ euclidLipNorm Lcoord + L * ‖w - w₀‖ := by
      intro u hu
      rw [innerSL_apply_norm]
      have hu_norm : ‖u - w₀‖ ≤ ‖w - w₀‖ := Metric.mem_closedBall.mp hu
      have hgrad := norm_gradF_le_of_isRegularSampleLoss hreg hw₀𝒲 u z
      nlinarith [hreg.2.1.le]
    have hmv' := (convex_closedBall w₀ ‖w - w₀‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u _ ↦ ((hreg.2.2.2.2 z).2.1 u).hasFDerivWithinAt) hbound
      (Metric.mem_closedBall_self (norm_nonneg _))
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
    simpa only [Real.norm_eq_abs] using hmv'
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (f w z) (f w₀ z)]

/-- Under `IsRegularSampleLoss 𝒲` with `𝒲.Nonempty`, `gradF w` is Bochner integrable under any
finite measure `𝒟 i` for every `w`. -/
theorem integrable_popGrad {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} (h𝒲 : 𝒲.Nonempty)
    {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m) [IsFiniteMeasure (𝒟 i)]
    (hf_meas : ∀ w, AEStronglyMeasurable (f w) (𝒟 i))
    (w : EuclideanSpace ℝ (Fin d)) :
    Integrable (gradF w) (𝒟 i) := by
  obtain ⟨w₀, hw₀𝒲⟩ := h𝒲
  have hg_meas := aestronglyMeasurable_grad_of_hasFDerivAt hf_meas
    (fun u z ↦ (hreg.2.2.2.2 z).2.1 u) w
  refine (integrable_const (euclidLipNorm Lcoord + L * ‖w - w₀‖)).mono' hg_meas
    (Eventually.of_forall fun z ↦ norm_gradF_le_of_isRegularSampleLoss hreg hw₀𝒲 w z)

/-- Differentiation under the integral sign for `popLoss`: the Fréchet derivative of
`popLoss f 𝒟 i` at `w` is `innerSL ℝ (popGrad gradF 𝒟 i w)`. -/
theorem hasFDerivAt_popLoss {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m) [IsFiniteMeasure (𝒟 i)]
    (hf_meas : ∀ w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (popLoss f 𝒟 i) (innerSL ℝ (popGrad gradF 𝒟 i w)) w := by
  obtain ⟨w₀, hw₀𝒲, hw₀⟩ := hf_int
  have hfw_int : Integrable (f w) (𝒟 i) := integrable_popLoss hreg 𝒟 i hf_meas hw₀𝒲 hw₀ w
  have hgw_int : Integrable (gradF w) (𝒟 i) := integrable_popGrad ⟨w₀, hw₀𝒲⟩ hreg 𝒟 i hf_meas w
  let toDualCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
  have hF'_meas : AEStronglyMeasurable (fun z ↦ innerSL ℝ (gradF w z)) (𝒟 i) :=
    toDualCLM.continuous.comp_aestronglyMeasurable hgw_int.aestronglyMeasurable
  let B : ℝ := euclidLipNorm Lcoord + L * (‖w - w₀‖ + 1)
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := 𝒟 i)
    (F := fun u z ↦ f u z) (F' := fun u z ↦ innerSL ℝ (gradF u z))
    (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds w zero_lt_one)
    (Eventually.of_forall hf_meas)
    hfw_int
    hF'_meas
    (Eventually.of_forall fun z u hu ↦ by
      rw [innerSL_apply_norm]
      have huw : ‖u - w‖ < 1 := Metric.mem_ball.mp hu
      have huw₀ : ‖u - w₀‖ ≤ ‖w - w₀‖ + 1 := by
        calc ‖u - w₀‖ = ‖(u - w) + (w - w₀)‖ := by simp
          _ ≤ ‖u - w‖ + ‖w - w₀‖ := norm_add_le _ _
          _ ≤ ‖w - w₀‖ + 1 := by linarith
      have hgrad := norm_gradF_le_of_isRegularSampleLoss hreg hw₀𝒲 u z
      nlinarith [hreg.2.1.le])
    (integrable_const _)
    (Eventually.of_forall fun z u _ ↦ (hreg.2.2.2.2 z).2.1 u)
  have hcomm : ∫ z, innerSL ℝ (gradF w z) ∂(𝒟 i) = innerSL ℝ (popGrad gradF 𝒟 i w) := by
    rw [popGrad_def]
    exact toDualCLM.integral_comp_comm hgw_int
  rw [hcomm] at hd
  exact hd.congr_fderiv rfl

/-- `popLoss f 𝒟 i` is `μ`-strongly convex on `Set.univ` under a probability measure `𝒟 i`. -/
theorem strongConvexOn_popLoss {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m) [IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i)) :
    StrongConvexOn Set.univ μ (popLoss f 𝒟 i) := by
  obtain ⟨w₀, hw₀𝒲, hw₀⟩ := hf_int
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hx_int : Integrable (f x) (𝒟 i) := integrable_popLoss hreg 𝒟 i hf_meas hw₀𝒲 hw₀ x
  have hy_int : Integrable (f y) (𝒟 i) := integrable_popLoss hreg 𝒟 i hf_meas hw₀𝒲 hw₀ y
  have hxy_int : Integrable (f (a • x + b • y)) (𝒟 i) :=
    integrable_popLoss hreg 𝒟 i hf_meas hw₀𝒲 hw₀ (a • x + b • y)
  have hrhs_int : Integrable
      (fun z ↦ (a * f x z + b * f y z) - a * b * (μ / 2 * ‖x - y‖ ^ 2)) (𝒟 i) :=
    ((hx_int.const_mul a).add (hy_int.const_mul b)).sub (integrable_const _)
  have hpt : ∀ z, f (a • x + b • y) z ≤
      (a * f x z + b * f y z) - a * b * (μ / 2 * ‖x - y‖ ^ 2) := fun z ↦
    (hreg.2.2.1 z).2 (mem_univ x) (mem_univ y) ha hb hab
  have hint := integral_mono hxy_int hrhs_int hpt
  have hsub := integral_sub ((hx_int.const_mul a).add (hy_int.const_mul b))
    (integrable_const (a * b * (μ / 2 * ‖x - y‖ ^ 2)))
  have hadd : (∫ z, ((fun z ↦ a * f x z) + (fun z ↦ b * f y z)) z ∂(𝒟 i)) =
      (∫ z, a * f x z ∂(𝒟 i)) + ∫ z, b * f y z ∂(𝒟 i) :=
    integral_add (hx_int.const_mul a) (hy_int.const_mul b)
  have hrhs_eq :
      (∫ z, ((a * f x z + b * f y z) - a * b * (μ / 2 * ‖x - y‖ ^ 2)) ∂(𝒟 i)) =
        a * (∫ z, f x z ∂(𝒟 i)) + b * (∫ z, f y z ∂(𝒟 i)) -
          a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    calc
      (∫ z, ((a * f x z + b * f y z) - a * b * (μ / 2 * ‖x - y‖ ^ 2)) ∂(𝒟 i))
        = (∫ z, ((fun z ↦ a * f x z) + (fun z ↦ b * f y z)) z ∂(𝒟 i)) -
            ∫ _z, a * b * (μ / 2 * ‖x - y‖ ^ 2) ∂(𝒟 i) := hsub
      _ = a * (∫ z, f x z ∂(𝒟 i)) + b * (∫ z, f y z ∂(𝒟 i)) -
            a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
          rw [hadd, integral_const_mul, integral_const_mul, integral_const,
            probReal_univ, smul_eq_mul, one_mul]
  rw [hrhs_eq] at hint
  simpa only [popLoss_def, smul_eq_mul] using hint

/-- `popLoss f 𝒟 i` is `L`-smooth with gradient `popGrad gradF 𝒟 i` under a probability
measure `𝒟 i`. -/
theorem hasLipschitzGrad_popLoss {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m) [IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i)) :
    TauCeti.HasLipschitzGrad L (popLoss f 𝒟 i) (popGrad gradF 𝒟 i) := by
  obtain ⟨w₀, hw₀𝒲, hw₀_int⟩ := hf_int
  refine ⟨hreg.2.1.le, hasFDerivAt_popLoss hreg 𝒟 i hf_meas ⟨w₀, hw₀𝒲, hw₀_int⟩, fun x y ↦ ?_⟩
  have hgx := integrable_popGrad ⟨w₀, hw₀𝒲⟩ hreg 𝒟 i hf_meas x
  have hgy := integrable_popGrad ⟨w₀, hw₀𝒲⟩ hreg 𝒟 i hf_meas y
  rw [popGrad_def, popGrad_def, ← integral_sub hgx hgy]
  calc
    ‖∫ z, (gradF x z - gradF y z) ∂(𝒟 i)‖
      ≤ ∫ z, ‖gradF x z - gradF y z‖ ∂(𝒟 i) := norm_integral_le_integral_norm _
    _ ≤ ∫ _z, L * ‖x - y‖ ∂(𝒟 i) :=
        integral_mono (hgx.sub hgy).norm (integrable_const _) fun z ↦
          (hreg.2.2.2.1 z).lipschitz x y
    _ = L * ‖x - y‖ := by simp [probReal_univ]

/-- `popLoss f 𝒟 i` is `L_k`-coordinate Lipschitz on `𝒲` with gradient `popGrad gradF 𝒟 i`
under a probability measure `𝒟 i`. -/
theorem isCoordLipschitzOn_popLoss {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m) [IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i)) :
    IsCoordLipschitzOn 𝒲 Lcoord (popLoss f 𝒟 i) (popGrad gradF 𝒟 i) := by
  obtain ⟨w₀, hw₀𝒲, hw₀_int⟩ := hf_int
  have hZ : Nonempty 𝒵 := by
    by_contra! h
    have hemp : (Set.univ : Set 𝒵) = ∅ := Set.eq_empty_of_forall_notMem fun z _ ↦ h.false z
    have hzero : 𝒟 i = 0 := Measure.measure_univ_eq_zero.mp (by rw [hemp, measure_empty])
    exact IsProbabilityMeasure.ne_zero (𝒟 i) hzero
  obtain ⟨z₀⟩ := hZ
  rw [isCoordLipschitzOn_iff]
  refine ⟨(hreg.2.2.2.2 z₀).1, hasFDerivAt_popLoss hreg 𝒟 i hf_meas ⟨w₀, hw₀𝒲, hw₀_int⟩,
    fun w hw k ↦ ?_⟩
  have hgw := integrable_popGrad ⟨w₀, hw₀𝒲⟩ hreg 𝒟 i hf_meas w
  let pk : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hcomm : coord (popGrad gradF 𝒟 i w) k = ∫ z, coord (gradF w z) k ∂(𝒟 i) := by
    rw [popGrad_def]
    simpa [pk, coord_def] using (pk.integral_comp_comm hgw).symm
  rw [hcomm]
  calc
    |∫ z, coord (gradF w z) k ∂(𝒟 i)|
      ≤ ∫ z, |coord (gradF w z) k| ∂(𝒟 i) := abs_integral_le_integral_abs
    _ ≤ ∫ _z, Lcoord k ∂(𝒟 i) :=
        integral_mono (pk.integrable_comp hgw).abs (integrable_const _) fun z ↦
          (hreg.2.2.2.2 z).2.2 w hw k
    _ = Lcoord k := by simp [probReal_univ]

/-- `subsetPopLoss` is `μ`-strongly convex on `Set.univ` for every nonempty subset `S`. -/
theorem strongConvexOn_subsetPopLoss {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    {S : Finset (Fin m)} (hS : S.Nonempty) :
    StrongConvexOn Set.univ μ (subsetPopLoss f 𝒟 S) := by
  have havg := strongConvexOn_average convex_univ hS fun i _ ↦
    strongConvexOn_popLoss hreg 𝒟 i (hf_meas i) (hf_int i)
  convert havg using 1
  ext w
  rw [subsetPopLoss_def]

/-- `subsetPopLoss` is `L`-smooth with gradient `subsetPopGrad` for every subset `S`. -/
theorem hasLipschitzGrad_subsetPopLoss {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (S : Finset (Fin m)) :
    TauCeti.HasLipschitzGrad L (subsetPopLoss f 𝒟 S) (subsetPopGrad gradF 𝒟 S) := by
  have havg := hasLipschitzGrad_average hreg.2.1.le S fun i _ ↦
    hasLipschitzGrad_popLoss hreg 𝒟 i (hf_meas i) (hf_int i)
  convert havg using 1 <;> ext w <;> simp [subsetPopLoss_def, subsetPopGrad_def]

/-- `subsetPopLoss` is `L_k`-coordinate Lipschitz on `𝒲` with gradient `subsetPopGrad`. -/
theorem isCoordLipschitzOn_subsetPopLoss {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) (i₀ : Fin m) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (S : Finset (Fin m)) :
    IsCoordLipschitzOn 𝒲 Lcoord (subsetPopLoss f 𝒟 S) (subsetPopGrad gradF 𝒟 S) := by
  have hL0 : ∀ k, 0 ≤ Lcoord k :=
    (isCoordLipschitzOn_popLoss hreg 𝒟 i₀ (hf_meas i₀) (hf_int i₀)).1
  have havg := isCoordLipschitzOn_average hL0 S fun i _ ↦
    isCoordLipschitzOn_popLoss hreg 𝒟 i (hf_meas i) (hf_int i)
  convert havg using 1 <;> ext w <;> simp [subsetPopLoss_def, subsetPopGrad_def]

/-- `clusterPopLoss` is `μ`-strongly convex on `Set.univ` whenever `clusterNodes CStar c` is
nonempty. -/
theorem strongConvexOn_clusterPopLoss {d m C : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (CStar : Fin m → Fin C) (c : Fin C) (hc : (clusterNodes CStar c).Nonempty) :
    StrongConvexOn Set.univ μ (clusterPopLoss f 𝒟 CStar c) := by
  have hsub := strongConvexOn_subsetPopLoss hreg 𝒟 hf_meas hf_int hc
  convert hsub using 1
  ext w
  rw [clusterPopLoss_def]

/-- `empLoss` is `μ`-strongly convex on `Set.univ` when `0 < n i`. -/
theorem strongConvexOn_empLoss {d m : ℕ} {𝒵 : Type*}
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵) (i : Fin m) (hn : 0 < n i) :
    StrongConvexOn Set.univ μ (empLoss f n samp i) := by
  have hne : (Finset.univ : Finset (Fin (n i))).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have havg := strongConvexOn_average convex_univ hne
    (f := fun j : Fin (n i) ↦ fun w ↦ f w (samp i j))
    (fun j _ ↦ hreg.2.2.1 (samp i j))
  convert havg using 1
  ext w
  simp [empLoss_def]

/-- `empLoss` is `L`-smooth with gradient `empGrad` for every client `i`. -/
theorem hasLipschitzGrad_empLoss {d m : ℕ} {𝒵 : Type*}
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵) (i : Fin m) :
    TauCeti.HasLipschitzGrad L (empLoss f n samp i) (empGrad gradF n samp i) := by
  have havg := hasLipschitzGrad_average hreg.2.1.le (Finset.univ (α := Fin (n i)))
    (f := fun j : Fin (n i) ↦ fun w ↦ f w (samp i j))
    (g := fun j : Fin (n i) ↦ fun w ↦ gradF w (samp i j))
    (fun j _ ↦ hreg.2.2.2.1 (samp i j))
  convert havg using 1 <;> ext w <;> simp [empLoss_def, empGrad_def]

end RiskRegularity

/-! ### 3. Constrained Minimizers, Lemma 6, and Projected Gradient Contraction -/

section MinimizersAndGD

/-- Every continuous function attains its minimum on a nonempty bounded closed convex set `𝒲`
in `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_isMinOn_of_isBoundedClosedConvex {d : ℕ}
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ} (h𝒲 : IsBoundedClosedConvex 𝒲 D)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContinuousOn F 𝒲) :
    ∃ wStar ∈ 𝒲, IsMinOn F 𝒲 wStar := by
  obtain ⟨x₀, hx₀⟩ := h𝒲.1
  have hsub : 𝒲 ⊆ Metric.closedBall x₀ D := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact h𝒲.2.2.2.2 x hx x₀ hx₀
  have hcomp : IsCompact 𝒲 :=
    Metric.isCompact_of_isClosed_isBounded h𝒲.2.1 (Metric.isBounded_closedBall.subset hsub)
  exact hcomp.exists_isMinOn h𝒲.1 hF

/-- Membership of `argminOn F 𝒲` in `𝒲` when `F` is continuous on `𝒲`. -/
theorem argminOn_mem {d : ℕ} {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContinuousOn F 𝒲) :
    argminOn F 𝒲 ∈ 𝒲 :=
  (argminOn_spec (exists_isMinOn_of_isBoundedClosedConvex h𝒲 hF)).1

/-- Constrained optimality of `argminOn F 𝒲` on `𝒲` when `F` is continuous on `𝒲`. -/
theorem argminOn_isMinOn {d : ℕ} {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContinuousOn F 𝒲) :
    IsMinOn F 𝒲 (argminOn F 𝒲) :=
  (argminOn_spec (exists_isMinOn_of_isBoundedClosedConvex h𝒲 hF)).2

/-- Uniqueness of constrained minimizers of a `μ`-strongly convex (`0 < μ`) continuous function on
`𝒲`. -/
theorem eq_argminOn_of_isMinOn {d : ℕ} {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D μ : ℝ}
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (hμ : 0 < μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : StrongConvexOn 𝒲 μ F) (hF : ContinuousOn F 𝒲)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ 𝒲) (hmin : IsMinOn F 𝒲 w) :
    w = argminOn F 𝒲 :=
  hconv.eq_of_isMinOn hμ hw (argminOn_mem h𝒲 hF) hmin (argminOn_isMinOn h𝒲 hF)

/-- Appendix D.5, Lemma `lem:cluster_minima` (subset form): if `S : Finset (Fin m)` contains `i`
and `‖w_i^* - w_j^*‖ ≤ ε₁` for all `j ∈ S`, then
`‖subsetMinimizer f 𝒟 𝒲 S - nodeMinimizer f 𝒟 𝒲 i‖ ≤ √(2 * euclidLipNorm Lcoord * ε₁ / μ)`. -/
theorem norm_subsetMinimizer_sub_nodeMinimizer_le {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L ε₁ D : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D)
    (_hε₁ : 0 ≤ ε₁) {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S)
    (hclose : ∀ j ∈ S, ‖nodeMinimizer f 𝒟 𝒲 i - nodeMinimizer f 𝒟 𝒲 j‖ ≤ ε₁) :
    ‖subsetMinimizer f 𝒟 𝒲 S - nodeMinimizer f 𝒟 𝒲 i‖ ≤
      Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) := by
  have hS : S.Nonempty := ⟨i, hi⟩
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hF_lip : ∀ j : Fin m,
      IsCoordLipschitzOn 𝒲 Lcoord (popLoss f 𝒟 j) (popGrad gradF 𝒟 j) :=
    fun j ↦ isCoordLipschitzOn_popLoss hreg 𝒟 j (hf_meas j) (hf_int j)
  have hF_cont : ∀ j : Fin m, Continuous (popLoss f 𝒟 j) := fun j ↦
    (hasLipschitzGrad_popLoss hreg 𝒟 j (hf_meas j) (hf_int j)).continuous
  have hFS_conv : StrongConvexOn 𝒲 μ (subsetPopLoss f 𝒟 S) := by
    refine ⟨h𝒲.2.2.1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    exact (strongConvexOn_subsetPopLoss hreg 𝒟 hf_meas hf_int hS).2
      (mem_univ x) (mem_univ y) ha hb hab
  have hFS_cont : Continuous (subsetPopLoss f 𝒟 S) :=
    (hasLipschitzGrad_subsetPopLoss hreg 𝒟 hf_meas hf_int S).continuous
  let wi : EuclideanSpace ℝ (Fin d) := nodeMinimizer f 𝒟 𝒲 i
  let wS : EuclideanSpace ℝ (Fin d) := subsetMinimizer f 𝒟 𝒲 S
  have hwi_mem : wi ∈ 𝒲 := by
    dsimp only [wi]; rw [nodeMinimizer_def]; exact argminOn_mem h𝒲 (hF_cont i).continuousOn
  have hwS_mem : wS ∈ 𝒲 := by
    dsimp only [wS]; rw [subsetMinimizer_def]; exact argminOn_mem h𝒲 hFS_cont.continuousOn
  have hwS_min : IsMinOn (subsetPopLoss f 𝒟 S) 𝒲 wS := by
    dsimp only [wS]; rw [subsetMinimizer_def]; exact argminOn_isMinOn h𝒲 hFS_cont.continuousOn
  have hgrowth : μ / 2 * ‖wi - wS‖ ^ 2 ≤ subsetPopLoss f 𝒟 S wi - subsetPopLoss f 𝒟 S wS :=
    hFS_conv.half_mul_norm_sub_sq_le_of_isMinOn hwS_mem hwS_min hwi_mem
  have hterm : ∀ j ∈ S, popLoss f 𝒟 j wi - popLoss f 𝒟 j wS ≤ euclidLipNorm Lcoord * ε₁ := by
    intro j hj
    let wj : EuclideanSpace ℝ (Fin d) := nodeMinimizer f 𝒟 𝒲 j
    have hwj_mem : wj ∈ 𝒲 := by
      dsimp only [wj]; rw [nodeMinimizer_def]; exact argminOn_mem h𝒲 (hF_cont j).continuousOn
    have hwj_min : IsMinOn (popLoss f 𝒟 j) 𝒲 wj := by
      dsimp only [wj]; rw [nodeMinimizer_def]; exact argminOn_isMinOn h𝒲 (hF_cont j).continuousOn
    have h1 : popLoss f 𝒟 j wj ≤ popLoss f 𝒟 j wS := hwj_min hwS_mem
    have h2 : popLoss f 𝒟 j wi - popLoss f 𝒟 j wj ≤ euclidLipNorm Lcoord * ‖wi - wj‖ :=
      (le_abs_self _).trans
        (lipschitz_on_of_isCoordLipschitzOn (hF_lip j) h𝒲.2.2.1 hwi_mem hwj_mem)
    have h3 : euclidLipNorm Lcoord * ‖wi - wj‖ ≤ euclidLipNorm Lcoord * ε₁ :=
      mul_le_mul_of_nonneg_left (hclose j hj) (euclidLipNorm_nonneg Lcoord)
    linarith
  have havg_le : subsetPopLoss f 𝒟 S wi - subsetPopLoss f 𝒟 S wS ≤ euclidLipNorm Lcoord * ε₁ := by
    rw [subsetPopLoss_def, subsetPopLoss_def, ← mul_sub, ← Finset.sum_sub_distrib]
    calc
      (1 / (S.card : ℝ)) * ∑ j ∈ S, (popLoss f 𝒟 j wi - popLoss f 𝒟 j wS)
        ≤ (1 / (S.card : ℝ)) * ∑ _j ∈ S, (euclidLipNorm Lcoord * ε₁) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (1 / (S.card : ℝ)) * ((S.card : ℝ) * (euclidLipNorm Lcoord * ε₁)) := by simp
      _ = euclidLipNorm Lcoord * ε₁ := by field_simp [hcard_pos.ne']
  have hsq : ‖wS - wi‖ ^ 2 ≤ 2 * euclidLipNorm Lcoord * ε₁ / μ := by
    rw [norm_sub_rev]
    rw [le_div_iff₀ hreg.1]
    linarith
  rw [← Real.sqrt_sq (norm_nonneg (wS - wi))]
  exact Real.sqrt_le_sqrt hsq

/-- Appendix D.5, Lemma `lem:cluster_minima` (cluster form): under `IsClusteringStructure`, for
every client `i : Fin m` in cluster `c = CStar i`,
`‖clusterMinimizer f 𝒟 𝒲 CStar c - nodeMinimizer f 𝒟 𝒲 i‖ ≤`
`√(2 * euclidLipNorm Lcoord * ε₁ / μ)`. -/
theorem norm_clusterMinimizer_sub_nodeMinimizer_le {d m C : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L ε₁ ε₂ D : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D)
    {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (i : Fin m) :
    ‖clusterMinimizer f 𝒟 𝒲 CStar (CStar i) - nodeMinimizer f 𝒟 𝒲 i‖ ≤
      Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) := by
  have heq : clusterMinimizer f 𝒟 𝒲 CStar (CStar i) =
      subsetMinimizer f 𝒟 𝒲 (clusterNodes CStar (CStar i)) := by
    rw [clusterMinimizer_def, subsetMinimizer_def]
    congr 1
  rw [heq]
  exact norm_subsetMinimizer_sub_nodeMinimizer_le hreg 𝒟 hf_meas hf_int h𝒲 hclust.1
    (mem_clusterNodes_iff.mpr rfl) fun j hj ↦ hclust.2.2.1 i j (mem_clusterNodes_iff.mp hj).symm

/-- Fixed-point property of constrained minimizers under projected gradient steps: if `0 ≤ μ`,
`0 ≤ η`, `wStar ∈ 𝒲`, and `IsMinOn F 𝒲 wStar`, then
`Optimization.metricProj 𝒲 (wStar - η • gradF wStar) = wStar`. -/
theorem metricProj_sub_smul_grad_eq_self {d : ℕ}
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D μ : ℝ} (h𝒲 : IsBoundedClosedConvex 𝒲 D)
    (hμ : 0 ≤ μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : StrongConvexOn Set.univ μ F)
    (hderiv : ∀ w, HasFDerivAt F (innerSL ℝ (gradF w)) w)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ 𝒲) (hmin : IsMinOn F 𝒲 wStar)
    {η : ℝ} (hη : 0 ≤ η) :
    Optimization.metricProj 𝒲 (wStar - η • gradF wStar) = wStar := by
  have hF_conv : ConvexOn ℝ Set.univ F :=
    hconv.convexOn fun r ↦ mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg r)
  have hvar := (TauCeti.isMinOn_iff_forall_inner_grad_nonneg h𝒲.2.2.1 hF_conv hwStar
    (hderiv wStar)).mp hmin
  refine ((Optimization.eq_metricProj_iff h𝒲.1 h𝒲.2.1 h𝒲.2.2.1).mpr ⟨hwStar, fun y hy ↦ ?_⟩).symm
  rw [show (wStar - η • gradF wStar) - wStar = -(η • gradF wStar) by abel,
    inner_neg_left, real_inner_smul_left]
  exact neg_nonpos.mpr (mul_nonneg hη (hvar y hy))

private lemma nontrivial_euclideanSpace (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  let idx : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  refine ⟨⟨EuclideanSpace.single idx 1, 0, fun h ↦ ?_⟩⟩
  have h0 : coord (EuclideanSpace.single idx (1 : ℝ)) idx =
      coord (0 : EuclideanSpace ℝ (Fin d)) idx :=
    congrArg (fun v ↦ coord v idx) h
  simp [idx, coord_def] at h0

/-- One-step contraction of `projGDStep 𝒲 η g` toward a constrained minimizer `wStar ∈ 𝒲` of a
`μ`-strongly convex, `L`-smooth potential `F` (`0 < μ`, `0 < L`, `0 ≤ η ≤ 1 / L`). -/
theorem norm_projGDStep_sub_le {d : ℕ} [NeZero d]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D μ L η : ℝ}
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (hμ : 0 < μ) (hL : 0 < L)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ 𝒲) (hmin : IsMinOn F 𝒲 wStar)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖projGDStep 𝒲 η g w - wStar‖ ≤
      (1 - μ * η) * ‖w - wStar‖ + η * ‖g w - gradF w‖ := by
  rw [projGDStep_def]
  have hfix := metricProj_sub_smul_grad_eq_self h𝒲 hμ.le hconv hsmooth.hasFDerivAt hwStar hmin hη0
  have hproj : ‖Optimization.metricProj 𝒲 (w - η • g w) - wStar‖ ≤
      ‖(w - η • g w) - (wStar - η • gradF wStar)‖ := by
    nth_rw 1 [← hfix]
    simpa [dist_eq_norm] using (Optimization.lipschitzWith_one_metricProj 𝒲).dist_le_mul
      (w - η • g w) (wStar - η • gradF wStar)
  have hsplit : (w - η • g w) - (wStar - η • gradF wStar) =
      ((w - η • gradF w) - (wStar - η • gradF wStar)) - η • (g w - gradF w) := by
    rw [smul_sub]
    abel
  have htri : ‖(w - η • g w) - (wStar - η • gradF wStar)‖ ≤
      ‖(w - η • gradF w) - (wStar - η • gradF wStar)‖ + η * ‖g w - gradF w‖ := by
    rw [hsplit]
    calc
      ‖((w - η • gradF w) - (wStar - η • gradF wStar)) - η • (g w - gradF w)‖
        ≤ ‖(w - η • gradF w) - (wStar - η • gradF wStar)‖ + ‖η • (g w - gradF w)‖ :=
          norm_sub_le _ _
      _ = ‖(w - η • gradF w) - (wStar - η • gradF wStar)‖ + η * ‖g w - gradF w‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη0]
  have hgd : ‖(w - η • gradF w) - (wStar - η • gradF wStar)‖ ≤ (1 - μ * η) * ‖w - wStar‖ := by
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace d
    have hμL : μ ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
    have hη2 : η ≤ 2 / (μ + L) := by
      refine hηL.trans ?_
      rw [div_le_div_iff₀ hL (add_pos hμ hL)]
      linarith
    exact @TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
      _ _ _ hnt _ _ _ _ _ hμ hL hconv hsmooth hη0 hη2 w wStar
  linarith

/-- Unrolled `T`-step projected gradient contraction under uniform gradient estimation error
`‖g w - gradF w‖ ≤ Λ` on `𝒲`. -/
theorem norm_iterate_projGDStep_sub_le {d : ℕ} [NeZero d]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D μ L η Λ : ℝ}
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (hμ : 0 < μ) (hL : 0 < L)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ 𝒲) (hmin : IsMinOn F 𝒲 wStar)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲)
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ w ∈ 𝒲, ‖g w - gradF w‖ ≤ Λ) (T : ℕ) :
    ‖(projGDStep 𝒲 η g)^[T] w₀ - wStar‖ ≤
      (1 - μ * η) ^ T * ‖w₀ - wStar‖ + (1 / μ) * Λ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace d
  have hμL : μ ≤ L := @StrongConvexOn.le_of_hasLipschitzGrad _ _ _ hnt _ _ _ _ hconv hsmooth
  have hq0 : 0 ≤ 1 - μ * η := by
    have hmul : μ * η ≤ 1 := by
      calc
        μ * η ≤ μ * (1 / L) := mul_le_mul_of_nonneg_left hηL hμ.le
        _ = μ / L := mul_one_div μ L
        _ ≤ 1 := (div_le_one hL).mpr hμL
    linarith
  have hmem : ∀ k : ℕ, (projGDStep 𝒲 η g)^[k] w₀ ∈ 𝒲 := by
    intro k
    induction k with
    | zero => exact hw₀
    | succ k _ =>
      rw [Function.iterate_succ_apply', projGDStep_def]
      exact Optimization.metricProj_mem h𝒲.1 h𝒲.2.1 h𝒲.2.2.1 _
  have hunroll : ∀ k : ℕ,
      ‖(projGDStep 𝒲 η g)^[k] w₀ - wStar‖ ≤
        (1 - μ * η) ^ k * ‖w₀ - wStar‖ +
          (∑ j ∈ Finset.range k, (1 - μ * η) ^ j) * (η * Λ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hstep := norm_projGDStep_sub_le (g := g) h𝒲 hμ hL hconv hsmooth hη0 hηL hwStar hmin
        ((projGDStep 𝒲 η g)^[k] w₀)
      have hgk : ‖g ((projGDStep 𝒲 η g)^[k] w₀) - gradF ((projGDStep 𝒲 η g)^[k] w₀)‖ ≤ Λ :=
        hΛ _ (hmem k)
      have hstep' : ‖projGDStep 𝒲 η g ((projGDStep 𝒲 η g)^[k] w₀) - wStar‖ ≤
          (1 - μ * η) * ‖(projGDStep 𝒲 η g)^[k] w₀ - wStar‖ + η * Λ := by
        linarith [mul_le_mul_of_nonneg_left hgk hη0]
      calc
        ‖projGDStep 𝒲 η g ((projGDStep 𝒲 η g)^[k] w₀) - wStar‖
          ≤ (1 - μ * η) *
              ((1 - μ * η) ^ k * ‖w₀ - wStar‖ +
                (∑ j ∈ Finset.range k, (1 - μ * η) ^ j) * (η * Λ)) + η * Λ := by
            linarith [mul_le_mul_of_nonneg_left ih hq0]
        _ = (1 - μ * η) ^ (k + 1) * ‖w₀ - wStar‖ +
              (∑ j ∈ Finset.range (k + 1), (1 - μ * η) ^ j) * (η * Λ) := by
            have hshift :
                ∑ j ∈ Finset.range k, (1 - μ * η) ^ (j + 1) =
                  (1 - μ * η) * ∑ j ∈ Finset.range k, (1 - μ * η) ^ j := by
              simp_rw [pow_succ', ← Finset.mul_sum]
            rw [Finset.sum_range_succ', pow_succ', hshift]
            ring
  rcases hη0.eq_or_lt with rfl | hη_pos
  · have h := hunroll T
    simp only [mul_zero, sub_zero, one_pow, one_mul, zero_mul, add_zero] at h ⊢
    have hnonneg : 0 ≤ 1 / μ * Λ := by positivity
    linarith
  · have hgeom : (∑ j ∈ Finset.range T, (1 - μ * η) ^ j) * (μ * η) = 1 - (1 - μ * η) ^ T := by
      simpa [sub_sub_cancel] using geom_sum_mul_neg (1 - μ * η) T
    have hsum_le : (∑ j ∈ Finset.range T, (1 - μ * η) ^ j) * (η * Λ) ≤ (1 / μ) * Λ := by
      have h1 : (∑ j ∈ Finset.range T, (1 - μ * η) ^ j) * (μ * η) ≤ 1 := by
        linarith [pow_nonneg hq0 T]
      have h2 : (∑ j ∈ Finset.range T, (1 - μ * η) ^ j) * η ≤ 1 / μ := by
        rw [le_div_iff₀ hμ]
        linarith
      calc
        (∑ j ∈ Finset.range T, (1 - μ * η) ^ j) * (η * Λ)
          = ((∑ j ∈ Finset.range T, (1 - μ * η) ^ j) * η) * Λ := by ring
        _ ≤ (1 / μ) * Λ := mul_le_mul_of_nonneg_right h2 hΛ0
    linarith [hunroll T]

/-- Paper-rate corollary (`(1 - μ * η) ^ ((T : ℝ) / 2) * D + (2 / μ) * Λ`) matching Lemma 3 and
Lemma 5 in `proof.tex`. -/
theorem norm_iterate_projGDStep_sub_le_rpow {d : ℕ} [NeZero d]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D μ L η Λ : ℝ}
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (hμ : 0 < μ) (hL : 0 < L)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ 𝒲) (hmin : IsMinOn F 𝒲 wStar)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲)
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ w ∈ 𝒲, ‖g w - gradF w‖ ≤ Λ) (T : ℕ) :
    ‖(projGDStep 𝒲 η g)^[T] w₀ - wStar‖ ≤
      (1 - μ * η) ^ ((T : ℝ) / 2) * D + (2 / μ) * Λ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace d
  have hμL : μ ≤ L := @StrongConvexOn.le_of_hasLipschitzGrad _ _ _ hnt _ _ _ _ hconv hsmooth
  have hq0 : 0 ≤ 1 - μ * η := by
    have hmul : μ * η ≤ 1 := by
      calc
        μ * η ≤ μ * (1 / L) := mul_le_mul_of_nonneg_left hηL hμ.le
        _ = μ / L := mul_one_div μ L
        _ ≤ 1 := (div_le_one hL).mpr hμL
    linarith
  have hq1 : 1 - μ * η ≤ 1 := by linarith [mul_nonneg hμ.le hη0]
  have hpow : (1 - μ * η) ^ T ≤ (1 - μ * η) ^ ((T : ℝ) / 2) := by
    rcases hq0.eq_or_lt with hq_eq | hq_pos
    · rw [← hq_eq]
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp
      · rw [zero_pow hT.ne']
        exact Real.rpow_nonneg le_rfl _
    · have hhalf : (T : ℝ) / 2 ≤ (T : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) T]
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq1 hhalf
  have hdiam : ‖w₀ - wStar‖ ≤ D := h𝒲.2.2.2.2 w₀ hw₀ wStar hwStar
  have h1 : (1 - μ * η) ^ T * ‖w₀ - wStar‖ ≤ (1 - μ * η) ^ ((T : ℝ) / 2) * D :=
    mul_le_mul hpow hdiam (norm_nonneg _) (Real.rpow_nonneg hq0 _)
  have h2 : (1 / μ) * Λ ≤ (2 / μ) * Λ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hμ.le) hΛ0
  linarith [norm_iterate_projGDStep_sub_le h𝒲 hμ hL hconv hsmooth hη0 hηL hwStar hmin
    hw₀ hΛ0 hΛ T]

/-- Specialization of `norm_iterate_projGDStep_sub_le_rpow` at step size `η = 1 / L` with
condition number `κ = L / μ`. -/
theorem norm_iterate_projGDStep_sub_le_inv_kappa {d : ℕ} [NeZero d]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D μ L Λ : ℝ}
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (hμ : 0 < μ) (hL : 0 < L)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ 𝒲) (hmin : IsMinOn F 𝒲 wStar)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲)
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ w ∈ 𝒲, ‖g w - gradF w‖ ≤ Λ) (T : ℕ) :
    ‖(projGDStep 𝒲 (1 / L) g)^[T] w₀ - wStar‖ ≤
      (1 - (L / μ)⁻¹) ^ ((T : ℝ) / 2) * D + (2 / μ) * Λ := by
  have h := norm_iterate_projGDStep_sub_le_rpow h𝒲 hμ hL hconv hsmooth
    (one_div_nonneg.mpr hL.le) le_rfl hwStar hmin hw₀ hΛ0 hΛ T
  have heq : 1 - μ * (1 / L) = 1 - (L / μ)⁻¹ := by
    rw [inv_div, mul_one_div]
  rwa [heq] at h

end MinimizersAndGD

/-! ### 4. Gaussian Linear Regression KL Divergence (Proposition 1) -/

section LinearRegressionKL

/-- Standard `d`-dimensional Gaussian distribution `𝒩(0, I_d)` on `EuclideanSpace ℝ (Fin d)`,
constructed as the pushforward of `Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)` along
`ofCoord`. -/
def stdGaussianVec (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1).map ofCoord

/-- Definitional unfolding of `stdGaussianVec`. -/
theorem stdGaussianVec_def (d : ℕ) :
    stdGaussianVec d =
      (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1).map ofCoord := rfl

private lemma measurable_ofCoord (d : ℕ) :
    Measurable (ofCoord : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable

instance instIsProbabilityMeasureStdGaussianVec (d : ℕ) :
    IsProbabilityMeasure (stdGaussianVec d) := by
  rw [stdGaussianVec_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_ofCoord d).aemeasurable).mpr
    inferInstance

/-- For any vector `u : EuclideanSpace ℝ (Fin d)`, `𝔼_{x ∼ 𝒩(0, I_d)}[⟪u, x⟫^2] = ‖u‖^2`. -/
theorem integral_inner_sq_stdGaussianVec {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪u, x⟫_ℝ ^ 2 ∂(stdGaussianVec d) = ‖u‖ ^ 2 := by
  let P : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫_ℝ ^ 2) :=
    (continuous_const.inner continuous_id).pow 2
  rw [stdGaussianVec_def,
    integral_map (measurable_ofCoord d).aemeasurable hcont.aestronglyMeasurable]
  have hcoord_sq_int : ∀ k : Fin d, Integrable (fun v : Fin d → ℝ ↦ (v k) ^ 2) P := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1) k
    have hsq_cont : Continuous (fun t : ℝ ↦ t ^ 2) := by fun_prop
    exact (integrable_map_measure hsq_cont.aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).mp
      (by rw [hmp.map_eq]; exact (memLp_id_gaussianReal 2).integrable_sq)
  have hcoord_memLp : ∀ k : Fin d, MemLp (fun v : Fin d → ℝ ↦ v k) 2 P := fun k ↦
    (memLp_two_iff_integrable_sq (measurable_pi_apply k).aestronglyMeasurable).mpr
      (hcoord_sq_int k)
  have hcoord_int : ∀ k : Fin d, Integrable (fun v : Fin d → ℝ ↦ v k) P := fun k ↦
    (hcoord_memLp k).integrable one_le_two
  have hcoord_mean : ∀ k : Fin d, ∫ v : Fin d → ℝ, v k ∂P = 0 := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1) k
    have hid_cont : Continuous (id : ℝ → ℝ) := continuous_id
    have hmap := integral_map (μ := P) (φ := Function.eval k) (f := id)
      (measurable_pi_apply k).aemeasurable hid_cont.aestronglyMeasurable
    simp only [id_eq] at hmap
    rw [hmp.map_eq, integral_id_gaussianReal] at hmap
    simpa [P] using hmap.symm
  have hcoord_sq : ∀ k : Fin d, ∫ v : Fin d → ℝ, v k * v k ∂P = 1 := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1) k
    have hsq_cont : Continuous (fun t : ℝ ↦ t * t) := by fun_prop
    have hmap := integral_map (μ := P) (φ := Function.eval k) (f := fun t : ℝ ↦ t * t)
      (measurable_pi_apply k).aemeasurable hsq_cont.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    have h1 : ∫ t : ℝ, t * t ∂ProbabilityTheory.gaussianReal 0 1 = 1 := by
      simpa [sq] using TauCeti.Probability.integral_sq_gaussianReal 0 1
    simpa [P, h1] using hmap.symm
  have hindep : iIndepFun (fun (k : Fin d) (v : Fin d → ℝ) ↦ v k) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hprod_int : ∀ k l : Fin d, Integrable (fun v : Fin d → ℝ ↦ v k * v l) P := fun k l ↦
    (hcoord_memLp k).integrable_mul (hcoord_memLp l)
  have hterm_int : ∀ k l : Fin d,
      Integrable (fun v : Fin d → ℝ ↦ (coord u k * coord u l) * (v k * v l)) P := fun k l ↦
    (hprod_int k l).const_mul _
  have hcross : ∀ k l : Fin d, k ≠ l → ∫ v : Fin d → ℝ, v k * v l ∂P = 0 := fun k l hkl ↦ by
    have h := (hindep.indepFun hkl).integral_fun_mul_eq_mul_integral
      (hcoord_int k).aestronglyMeasurable (hcoord_int l).aestronglyMeasurable
    rw [h, hcoord_mean k, hcoord_mean l, mul_zero]
  have hexp : ∀ v : Fin d → ℝ, ⟪u, ofCoord v⟫_ℝ ^ 2 =
      ∑ k : Fin d, ∑ l : Fin d, (coord u k * coord u l) * (v k * v l) := by
    intro v
    rw [inner_eq_sum_coord]
    simp_rw [coord_ofCoord]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm_int k l]
  rw [norm_sq_eq_sum_coord_sq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hterm_int k l]
  rw [Finset.sum_eq_single k]
  · rw [integral_const_mul, hcoord_sq k]
    ring
  · intro l _ hlk
    rw [integral_const_mul, hcross k l hlk.symm, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Pointwise conditional KL divergence between two Gaussian linear regression models
`y₁ | x ∼ 𝒩(⟪w₁, x⟫, σ^2)` and `y₂ | x ∼ 𝒩(⟪w₂, x⟫, σ^2)` (`σ > 0`). -/
theorem toReal_klDiv_gaussianReal_linear {d : ℕ} (w₁ w₂ x : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    (InformationTheory.klDiv
      (ProbabilityTheory.gaussianReal ⟪w₁, x⟫_ℝ ⟨σ ^ 2, sq_nonneg σ⟩)
      (ProbabilityTheory.gaussianReal ⟪w₂, x⟫_ℝ ⟨σ ^ 2, sq_nonneg σ⟩)).toReal =
      ⟪w₁ - w₂, x⟫_ℝ ^ 2 / (2 * σ ^ 2) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hσ).ne' this
  rw [InformationTheory.toReal_klDiv_gaussianReal_same_var ⟪w₁, x⟫_ℝ ⟪w₂, x⟫_ℝ hv,
    ← inner_sub_left]
  rfl

/-- Exact expected KL divergence for Gaussian linear regression: for `x ∼ 𝒩(0, I_d)` and
`y_i | x ∼ 𝒩(⟪w_i^*, x⟫, σ^2)` (`σ > 0`),
`𝔼_x[KL(p(y_i | x) ‖ p(y_j | x))] = ‖w_i^* - w_j^*‖^2 / (2 σ^2)`
(contrast Proposition `\label{prop:lin_reg}`, refuted in `Errata.lean`). -/
theorem integral_toReal_klDiv_gaussianReal_linear {d : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, (InformationTheory.klDiv
      (ProbabilityTheory.gaussianReal ⟪w₁, x⟫_ℝ ⟨σ ^ 2, sq_nonneg σ⟩)
      (ProbabilityTheory.gaussianReal ⟪w₂, x⟫_ℝ ⟨σ ^ 2, sq_nonneg σ⟩)).toReal
      ∂(stdGaussianVec d) =
      ‖w₁ - w₂‖ ^ 2 / (2 * σ ^ 2) := by
  simp_rw [toReal_klDiv_gaussianReal_linear w₁ w₂ _ hσ, div_eq_mul_inv,
    integral_mul_const, integral_inner_sq_stdGaussianVec]

end LinearRegressionKL

end Papers.arxiv_2210_11538

end
