module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10004.CountingForms
public import Papers.arxiv_2206_10004.Defs
public import Papers.arxiv_2206_10004.HeatTelescoping
public import Papers.arxiv_2206_10004.SimplexMeasure
public import Papers.arxiv_2206_10004.UniformKernelBounds
public import Papers.arxiv_2206_10004.UniformSingleSimplex

import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The Uniform Part: Proof of Lemma 3

This module establishes the uniform smoothing bound (`uniform_lemma`) showing that the sharp
multilinear simplex counting form `countingFormZero` ($\mathcal{N}^0_\lambda$) and the smoothed
counting form `countingFormSmooth` ($\mathcal{N}^\varepsilon_\lambda$) differ by at most
$C \varepsilon^{1/2}$ uniformly in the scale $\lambda \in (0, 1]$ and measurable subset
$A \subseteq \prod_{i=1}^n [0, 1]^{k_i + 1}$.

## Main declarations

- `abs_errorIntegralForm_le`: uniform $O(b^{1/2})$ bound for `errorIntegralForm` across all
  $0 < a \le b$ and $\lambda > 0$.
- `uniform_lemma`: uniform $O(\varepsilon^{1/2})$ bound on
  $|\mathcal{N}^0_\lambda(A) - \mathcal{N}^\varepsilon_\lambda(A)|$.

## Source correspondence

Formalizes Lemma 3 (`\label{unilemma}`, `\eqref{lemma3}`, `main.tex:208-213`) and Section 5
(`main.tex:552-609`) of `main.tex` (Polona Durcik and Mario
Stipčić, *Quantitative bounds for products of simplices in subsets of the unit cube*,
arXiv:2206.10004v1), proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Real Set Filter
open scoped Topology BigOperators ENNReal

/-! ### Multilinear Slicing, Heat-Derivative Integration, and Proof of Lemma 3 -/

section UniformLemma

private abbrev Vec (D : ℕ) := EuclideanSpace ℝ (Fin D)

private lemma measurable_simplexMeasureConvGaussian {d : ℕ} (v : Fin d → Vec d) (lam s : ℝ) :
    Measurable (simplexMeasureConvGaussian v lam s) := by
  let P := Fin d → Vec (d + 1)
  let κ : ProbabilityTheory.Kernel P P := ProbabilityTheory.Kernel.const _ (simplexMeasure v lam)
  have hm_in : Measurable fun q : P × P ↦
      prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (q.1 - q.2) := by
    refine Continuous.measurable ?_
    rw [show (fun q : P × P ↦ prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (q.1 - q.2)) =
        fun q : P × P ↦
          ∏ r : Fin d, rescaledKernel (d + 1) s (unitGaussian (d + 1)) (q.1 r - q.2 r) by
      ext q; simp only [prodRescaledGaussian_apply, mul_one]; rfl]
    exact continuous_finsetProd Finset.univ fun r _ ↦
      (continuous_rescaledGaussian (d + 1) s).comp
        (((continuous_apply r).comp continuous_fst).sub ((continuous_apply r).comp continuous_snd))
  rw [show simplexMeasureConvGaussian v lam s = fun z : P ↦
      ∫ p, prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (z - p) ∂κ z from
    funext fun z ↦ simplexMeasureConvGaussian_def v lam s z]
  exact (hm_in.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

private lemma measurable_simplexMeasureConvLaplacian {d : ℕ} (v : Fin d → Vec d) (lam s : ℝ) :
    Measurable (simplexMeasureConvLaplacian v lam s) := by
  let P := Fin d → Vec (d + 1)
  let κ : ProbabilityTheory.Kernel P P := ProbabilityTheory.Kernel.const _ (simplexMeasure v lam)
  have hm_in : Measurable fun q : P × P ↦
      prodRescaledGaussianLaplacian (d + 1) d (fun _ ↦ 1) s (q.1 - q.2) := by
    refine Continuous.measurable ?_
    rw [show (fun q : P × P ↦
          prodRescaledGaussianLaplacian (d + 1) d (fun _ ↦ 1) s (q.1 - q.2)) =
        fun q : P × P ↦ ∑ w : Fin d,
          rescaledKernel (d + 1) s (unitGaussianLaplacian (d + 1)) (q.1 w - q.2 w) *
            ∏ r ∈ Finset.univ.erase w,
              rescaledKernel (d + 1) s (unitGaussian (d + 1)) (q.1 r - q.2 r) by
      ext q; simp only [prodRescaledGaussianLaplacian_apply, mul_one]; rfl]
    exact continuous_finsetSum Finset.univ fun w _ ↦
      ((continuous_rescaledLaplacian (d + 1) s).comp
        (((continuous_apply w).comp continuous_fst).sub
          ((continuous_apply w).comp continuous_snd))).mul
      (continuous_finsetProd (Finset.univ.erase w) fun r _ ↦
        (continuous_rescaledGaussian (d + 1) s).comp
          (((continuous_apply r).comp continuous_fst).sub
            ((continuous_apply r).comp continuous_snd)))
  rw [show simplexMeasureConvLaplacian v lam s = fun z : P ↦
      ∫ p, prodRescaledGaussianLaplacian (d + 1) d (fun _ ↦ 1) s (z - p) ∂κ z from
    funext fun z ↦ simplexMeasureConvLaplacian_def v lam s z]
  exact (hm_in.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

private lemma abs_simplexMeasureConvLaplacian_le_const {d : ℕ} (v : Fin d → Vec d) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) (z : Fin d → Vec (d + 1)) :
    |simplexMeasureConvLaplacian v lam s z| ≤
      (d : ℝ) * (laplacianBoundConst (d + 1) s * (s ^ (-((d + 1 : ℕ) : ℝ))) ^ (d - 1)) := by
  let B : ℝ :=
    (d : ℝ) * (laplacianBoundConst (d + 1) s * (s ^ (-((d + 1 : ℕ) : ℝ))) ^ (d - 1))
  rw [simplexMeasureConvLaplacian_def]
  have hbd := norm_integral_le_of_norm_le_const (μ := simplexMeasure v lam)
    (f := fun p ↦ prodRescaledGaussianLaplacian (d + 1) d (fun _ ↦ 1) s (z - p)) (C := B)
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, prodRescaledGaussianLaplacian_apply]
      calc |∑ w : Fin d,
              rescaledKernel (d + 1) (s * 1) (unitGaussianLaplacian (d + 1)) ((z - p) w) *
                ∏ r ∈ Finset.univ.erase w,
                  rescaledKernel (d + 1) (s * 1) (unitGaussian (d + 1)) ((z - p) r)|
          ≤ ∑ w : Fin d,
              |rescaledKernel (d + 1) (s * 1) (unitGaussianLaplacian (d + 1)) ((z - p) w) *
                ∏ r ∈ Finset.univ.erase w,
                  rescaledKernel (d + 1) (s * 1) (unitGaussian (d + 1)) ((z - p) r)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin d,
              (laplacianBoundConst (d + 1) s * (s ^ (-((d + 1 : ℕ) : ℝ))) ^ (d - 1)) := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            simp only [mul_one]
            rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦
              rescaledKernel_nonneg hs.le unitGaussian_nonneg _)]
            have hcard : (Finset.univ.erase w : Finset (Fin d)).card = d - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_fin]
            refine mul_le_mul (abs_rescaledKernel_unitGaussianLaplacian_le_const _ hs _) ?_
              (Finset.prod_nonneg fun _ _ ↦ rescaledKernel_nonneg hs.le unitGaussian_nonneg _)
              (laplacianBoundConst_nonneg _ hs)
            exact (prod_rescaledGaussian_le (d + 1) (Finset.univ.erase w) hs (z - p)).trans_eq
              (by rw [hcard])
        _ = B := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one,
    mul_one] using hbd

private lemma integrable_prodRescaledGaussian_sub_simplex {d : ℕ} (v : Fin d → Vec d) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun q : (Fin d → Vec (d + 1)) × (Fin d → Vec (d + 1)) ↦
      prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (q.1 - q.2))
      (volume.prod (simplexMeasure v lam)) := by
  let P := Fin d → Vec (d + 1)
  have hm : Measurable fun q : P × P ↦
      prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (q.1 - q.2) := by
    refine Continuous.measurable ?_
    rw [show (fun q : P × P ↦ prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (q.1 - q.2)) =
        fun q : P × P ↦
          ∏ r : Fin d, rescaledKernel (d + 1) s (unitGaussian (d + 1)) (q.1 r - q.2 r) by
      ext q; simp only [prodRescaledGaussian_apply, mul_one]; rfl]
    exact continuous_finsetProd Finset.univ fun r _ ↦
      (continuous_rescaledGaussian (d + 1) s).comp
        (((continuous_apply r).comp continuous_fst).sub ((continuous_apply r).comp continuous_snd))
  have hm_ofReal : Measurable fun q : P × P ↦
      ENNReal.ofReal (prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (q.1 - q.2)) :=
    ENNReal.measurable_ofReal.comp hm
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ ↦ prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hs.le _),
    lintegral_prod_symm _ hm_ofReal.aemeasurable]
  have hp1 : ∀ p : P, (∫⁻ y : P, ENNReal.ofReal
      (prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (y - p)) ∂volume) = 1 := fun p ↦ by
    have heq : (fun y : P ↦
          ENNReal.ofReal (prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (y - p))) =
        fun y : P ↦ ENNReal.ofReal
          (prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (fun r ↦ y r - p r)) :=
      funext fun y ↦ congrArg ENNReal.ofReal
        (congrArg (prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s)
          (funext fun r ↦ Pi.sub_apply y p r))
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_prodRescaledGaussian_shift (d + 1) d s p)
        (Eventually.of_forall fun _ ↦ prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hs.le _),
      integral_prodRescaledGaussian_shift (d + 1) d hs, ENNReal.ofReal_one]
  simp_rw [hp1, lintegral_const, measure_univ, mul_one]
  exact ENNReal.one_lt_top

private lemma integrable_simplexMeasureConvGaussian {d : ℕ} (v : Fin d → Vec d) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) : Integrable (simplexMeasureConvGaussian v lam s) volume := by
  rw [show simplexMeasureConvGaussian v lam s = fun y : Fin d → Vec (d + 1) ↦
      ∫ p, prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (y - p) ∂simplexMeasure v lam from
    funext fun y ↦ simplexMeasureConvGaussian_def v lam s y]
  exact (integrable_prodRescaledGaussian_sub_simplex v lam hs).integral_prod_left

private lemma integral_simplexMeasureConvGaussian {d : ℕ} (v : Fin d → Vec d) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) : ∫ y, simplexMeasureConvGaussian v lam s y = 1 := by
  simp_rw [simplexMeasureConvGaussian_def]
  rw [integral_integral_swap (integrable_prodRescaledGaussian_sub_simplex v lam hs)]
  simp_rw [show ∀ p : Fin d → Vec (d + 1),
      (∫ y : Fin d → Vec (d + 1),
        prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (y - p)) = 1 from
    fun p ↦ by
      have heq : (fun y : Fin d → Vec (d + 1) ↦
            prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (y - p)) =
          fun y : Fin d → Vec (d + 1) ↦
            prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (fun r ↦ y r - p r) :=
        funext fun y ↦ congrArg (prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s)
          (funext fun r ↦ Pi.sub_apply y p r)
      rw [heq]; exact integral_prodRescaledGaussian_shift (d + 1) d hs p]
  simp

private lemma integrable_unitCube_origin_convGaussian {d : ℕ} (v : Fin d → Vec d) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun u : Fin (d + 1) → Vec (d + 1) ↦
      indUnitCube (d + 1) (u 0) *
        simplexMeasureConvGaussian v lam s (fun a ↦ u a.succ - u 0)) volume := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ Vec (d + 1)) 0).symm
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ Vec (d + 1)) 0).symm
  rw [← he_mp.integrable_comp_emb e.measurableEmbedding]
  have heq : ((fun u : Fin (d + 1) → Vec (d + 1) ↦ indUnitCube (d + 1) (u 0) *
        simplexMeasureConvGaussian v lam s (fun a ↦ u a.succ - u 0)) ∘ e) =
      fun q : Vec (d + 1) × (Fin d → Vec (d + 1)) ↦
        indUnitCube (d + 1) q.1 * simplexMeasureConvGaussian v lam s (q.2 - fun _ ↦ q.1) := by
    ext ⟨u₀, u_rest⟩
    dsimp only [Function.comp_apply, e]
    simp only [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.cons_zero, Fin.cons_succ]
    rfl
  rw [heq]
  have hm : Measurable fun q : Vec (d + 1) × (Fin d → Vec (d + 1)) ↦
      indUnitCube (d + 1) q.1 * simplexMeasureConvGaussian v lam s (q.2 - fun _ ↦ q.1) :=
    ((measurable_indUnitCube (d + 1)).comp measurable_fst).mul
      ((measurable_simplexMeasureConvGaussian v lam s).comp
        ((measurable_snd : Measurable fun q : Vec (d + 1) × (Fin d → Vec (d + 1)) ↦ q.2).sub
          (Measurable.of_eval fun _ ↦ measurable_fst)))
  have hm_ofReal : Measurable fun q : Vec (d + 1) × (Fin d → Vec (d + 1)) ↦ ENNReal.ofReal
      (indUnitCube (d + 1) q.1 * simplexMeasureConvGaussian v lam s (q.2 - fun _ ↦ q.1)) :=
    ENNReal.measurable_ofReal.comp hm
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
    mul_nonneg (indUnitCube_nonneg (d + 1) _)
      (simplexMeasureConvGaussian_nonneg v lam hs.le _)),
    Measure.volume_eq_prod, lintegral_prod _ hm_ofReal.aemeasurable]
  have hsl : ∀ u₀ : Vec (d + 1),
      (∫⁻ u_rest : Fin d → Vec (d + 1), ENNReal.ofReal
          (indUnitCube (d + 1) u₀ *
            simplexMeasureConvGaussian v lam s (u_rest - fun _ ↦ u₀)) ∂volume) =
        ENNReal.ofReal (indUnitCube (d + 1) u₀) := fun u₀ ↦ by
    simp_rw [ENNReal.ofReal_mul (indUnitCube_nonneg (d + 1) u₀)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_simplexMeasureConvGaussian v lam hs).comp_sub_right (fun _ ↦ u₀))
        (Eventually.of_forall fun _ ↦ simplexMeasureConvGaussian_nonneg v lam hs.le _),
      integral_sub_right_eq_self (simplexMeasureConvGaussian v lam s) (fun _ ↦ u₀),
      integral_simplexMeasureConvGaussian v lam hs, ENNReal.ofReal_one, mul_one]
  simp_rw [hsl]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_indUnitCube (d + 1))
    (Eventually.of_forall fun _ ↦ indUnitCube_nonneg (d + 1) _), integral_indUnitCube]
  exact ENNReal.ofReal_lt_top

private lemma integral_unitCube_origin_convGaussian {d : ℕ} (v : Fin d → Vec d) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) :
    ∫ u : Fin (d + 1) → Vec (d + 1),
      indUnitCube (d + 1) (u 0) *
        simplexMeasureConvGaussian v lam s (fun a ↦ u a.succ - u 0) = 1 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ Vec (d + 1)) 0).symm
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ Vec (d + 1)) 0).symm
  have hint : Integrable (fun q : Vec (d + 1) × (Fin d → Vec (d + 1)) ↦
      indUnitCube (d + 1) (e q 0) *
        simplexMeasureConvGaussian v lam s (fun a ↦ e q a.succ - e q 0)) volume :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr
      (integrable_unitCube_origin_convGaussian v lam hs)
  rw [← he_mp.integral_comp']
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  have hsl : ∀ u₀ : Vec (d + 1),
      (∫ u_rest : Fin d → Vec (d + 1), indUnitCube (d + 1) (e (u₀, u_rest) 0) *
          simplexMeasureConvGaussian v lam s
            (fun a ↦ e (u₀, u_rest) a.succ - e (u₀, u_rest) 0)) =
        indUnitCube (d + 1) u₀ := fun u₀ ↦ by
    have heq : (fun u_rest : Fin d → Vec (d + 1) ↦ indUnitCube (d + 1) (e (u₀, u_rest) 0) *
        simplexMeasureConvGaussian v lam s (fun a ↦ e (u₀, u_rest) a.succ - e (u₀, u_rest) 0)) =
        fun u_rest ↦ indUnitCube (d + 1) u₀ *
          simplexMeasureConvGaussian v lam s (u_rest - fun _ ↦ u₀) := by
      ext u_rest
      simp only [e, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
        Fin.cons_zero, Fin.cons_succ]
      rfl
    rw [heq, integral_const_mul,
      integral_sub_right_eq_self (simplexMeasureConvGaussian v lam s) (fun _ ↦ u₀),
      integral_simplexMeasureConvGaussian v lam hs, mul_one]
  simp_rw [hsl]
  exact integral_indUnitCube (d + 1)

private lemma abs_errorIntegralForm_slice_le {m' : ℕ} {k : Fin (m' + 1) → ℕ}
    {v : (i : Fin (m' + 1)) → Fin (k i) → Vec (k i)} (i₀ : Fin (m' + 1)) {C₀ lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 < t)
    (hsingle : ∀ {F : Vec (k i₀ + 1) → ℝ}, Measurable F → (∀ z, 0 ≤ F z) →
      (∀ z, F z ≤ indUnitCube (k i₀ + 1) z) →
      |∫ x : Fin (k i₀ + 1) → Vec (k i₀ + 1), (∏ a, F (x a)) *
          simplexMeasureConvLaplacian (v i₀) lam (t * lam) (fun r ↦ x r.succ - x 0)| ≤
        C₀ * t ^ (1 / 2 : ℝ))
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    |∫ x : ConfigSpace k k, hypergraphProdInd A x *
        (simplexMeasureConvLaplacian (v i₀) lam (t * lam) (diffConfig x i₀) *
          ∏ j ∈ Finset.univ.erase i₀,
            simplexMeasureConvGaussian (v j) lam (t * lam) (diffConfig x j))| ≤
      C₀ * t ^ (1 / 2 : ℝ) := by
  let s : ℝ := t * lam
  have hs : 0 < s := mul_pos ht hlam
  let X := fun i : Fin (m' + 1) ↦ Fin (k i + 1) → Vec (k i + 1)
  let e := (MeasurableEquiv.piFinSuccAbove X i₀).symm
  have he_mp : MeasurePreserving e volume volume := (volume_preserving_piFinSuccAbove X i₀).symm
  let F_rest : ((r : Fin m') → X (i₀.succAbove r)) → Vec (k i₀ + 1) → ℝ := fun x_rest z ↦
    ∏ h_rest : ((r : Fin m') → Fin (k (i₀.succAbove r) + 1)),
      A.indicator (fun _ ↦ (1 : ℝ)) (i₀.insertNth z (fun r ↦ x_rest r (h_rest r)))
  let P_rest : ((r : Fin m') → X (i₀.succAbove r)) → ℝ := fun x_rest ↦
    ∏ r : Fin m', indUnitCube (k (i₀.succAbove r) + 1) (x_rest r 0)
  have hF_nn : ∀ x_rest z, 0 ≤ F_rest x_rest z := fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hF_meas : ∀ x_rest, Measurable (F_rest x_rest) := fun x_rest ↦
    Finset.measurable_prod Finset.univ fun h_rest _ ↦
      (measurable_const.indicator hAm).comp (Measurable.of_eval fun j ↦ by
        rcases Fin.eq_self_or_eq_succAbove i₀ j with rfl | ⟨r, rfl⟩
        · simp only [Fin.insertNth_apply_same]; exact measurable_id
        · simp only [Fin.insertNth_apply_succAbove]; exact measurable_const)
  have hF_supp : ∀ x_rest z, F_rest x_rest z ≠ 0 →
      z ∈ EuclideanSpace.unitCube (k i₀ + 1) ∧
        ∀ r : Fin m', x_rest r 0 ∈ EuclideanSpace.unitCube (k (i₀.succAbove r) + 1) := by
    intro x_rest z hne
    have h0 : A.indicator (fun _ ↦ (1 : ℝ)) (i₀.insertNth z (fun r ↦ x_rest r 0)) ≠ 0 :=
      fun h0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ (fun _ ↦ 0)) h0)
    have hcube := hA (by by_contra hnot; exact h0 (Set.indicator_of_notMem hnot _))
    exact ⟨by simpa only [Fin.insertNth_apply_same] using hcube i₀ (Set.mem_univ i₀),
      fun r ↦ by
        simpa only [Fin.insertNth_apply_succAbove] using
          hcube (i₀.succAbove r) (Set.mem_univ _)⟩
  have hF_le_cube : ∀ x_rest z, F_rest x_rest z ≤ indUnitCube (k i₀ + 1) z := fun x_rest z ↦ by
    by_cases hne : F_rest x_rest z = 0
    · rw [hne]; exact indUnitCube_nonneg _ _
    · rw [indUnitCube_apply, Set.indicator_of_mem (hF_supp x_rest z hne).1]
      exact Finset.prod_le_one₀ (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        fun _ _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
  have hprod_mul_Prest : ∀ (x_i : X i₀) (x_rest : (r : Fin m') → X (i₀.succAbove r)),
      (∏ a, F_rest x_rest (x_i a)) = P_rest x_rest * ∏ a, F_rest x_rest (x_i a) :=
    fun x_i x_rest ↦ by
      by_cases hall : ∀ r : Fin m', x_rest r 0 ∈ EuclideanSpace.unitCube (k (i₀.succAbove r) + 1)
      · rw [show P_rest x_rest = 1 from by
            dsimp only [P_rest]; simp_rw [indUnitCube_apply]
            exact Finset.prod_eq_one fun r _ ↦ Set.indicator_of_mem (hall r) _,
          one_mul]
      · push Not at hall
        obtain ⟨r, hr⟩ := hall
        have hF0 : F_rest x_rest (x_i 0) = 0 := by
          by_contra hne; exact hr ((hF_supp x_rest (x_i 0) hne).2 r)
        rw [Finset.prod_eq_zero (Finset.mem_univ 0) hF0, mul_zero]
  have hhyp_eq : ∀ (x_i : X i₀) (x_rest : (r : Fin m') → X (i₀.succAbove r)),
      hypergraphProdInd A (i₀.insertNth x_i x_rest) = ∏ a, F_rest x_rest (x_i a) := by
    intro x_i x_rest
    let eIdx := (MeasurableEquiv.piFinSuccAbove (fun i ↦ Fin (k i + 1)) i₀).toEquiv.symm
    rw [hypergraphProdInd_def, ← Equiv.prod_comp eIdx, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun h_rest _ ↦ ?_
    congr 1; ext j
    have heIdx : eIdx (a, h_rest) = i₀.insertNth a h_rest := rfl
    rw [heIdx]
    rcases Fin.eq_self_or_eq_succAbove i₀ j with rfl | ⟨r, rfl⟩ <;> simp [simplexProj_apply]
  have herase_eq : ∀ (x_i : X i₀) (x_rest : (r : Fin m') → X (i₀.succAbove r)),
      (∏ j ∈ Finset.univ.erase i₀,
          simplexMeasureConvGaussian (v j) lam s (diffConfig (i₀.insertNth x_i x_rest) j)) =
        ∏ r : Fin m', simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s
          (fun b ↦ x_rest r b.succ - x_rest r 0) := fun x_i x_rest ↦ by
    have himg :
        (Finset.univ.erase i₀ : Finset (Fin (m' + 1))) = Finset.univ.image i₀.succAbove := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      refine ⟨fun hj ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ i₀.succAbove_ne r⟩
      rcases Fin.eq_self_or_eq_succAbove i₀ j with rfl | ⟨r, rfl⟩
      · exact absurd rfl hj
      · exact ⟨r, rfl⟩
    rw [himg, Finset.prod_image (fun _ _ _ _ hab ↦ Fin.succAbove_right_injective hab)]
    exact Finset.prod_congr rfl fun r _ ↦ by congr 1; ext b; simp [diffConfig_apply]
  let G : X i₀ × ((r : Fin m') → X (i₀.succAbove r)) → ℝ := fun q ↦
    (P_rest q.2 * ∏ r : Fin m', simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s
        (fun b ↦ q.2 r b.succ - q.2 r 0)) *
      ((∏ a, F_rest q.2 (q.1 a)) *
        simplexMeasureConvLaplacian (v i₀) lam s (fun b ↦ q.1 b.succ - q.1 0))
  have hrew_G : (∫ x : ConfigSpace k k, hypergraphProdInd A x *
        (simplexMeasureConvLaplacian (v i₀) lam s (diffConfig x i₀) *
          ∏ j ∈ Finset.univ.erase i₀,
            simplexMeasureConvGaussian (v j) lam s (diffConfig x j))) =
      ∫ q : X i₀ × ((r : Fin m') → X (i₀.succAbove r)), G q := by
    rw [← he_mp.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun ⟨x_i, x_rest⟩ ↦ ?_)
    have he_eq : e (x_i, x_rest) = i₀.insertNth x_i x_rest := rfl
    dsimp only [Function.comp_apply, G]
    rw [he_eq, hhyp_eq, herase_eq, show diffConfig (i₀.insertNth x_i x_rest) i₀ =
      fun b ↦ x_i b.succ - x_i 0 by ext b; simp [diffConfig_apply]]
    calc (∏ a, F_rest x_rest (x_i a)) * _
        = (P_rest x_rest * ∏ a, F_rest x_rest (x_i a)) * _ := by rw [← hprod_mul_Prest]
      _ = _ := by ring
  rw [hrew_G]
  let B_i₀ : ℝ := (k i₀ : ℝ) *
    (laplacianBoundConst (k i₀ + 1) s * (s ^ (-((k i₀ + 1 : ℕ) : ℝ))) ^ (k i₀ - 1))
  have hB_nn : 0 ≤ B_i₀ := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (laplacianBoundConst_nonneg _ hs) (pow_nonneg (Real.rpow_nonneg hs.le _) _))
  have hW_eq : ∀ x_rest : (r : Fin m') → X (i₀.succAbove r),
      P_rest x_rest * (∏ r : Fin m', simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s
        (fun b ↦ x_rest r b.succ - x_rest r 0)) =
      ∏ r : Fin m', (indUnitCube (k (i₀.succAbove r) + 1) (x_rest r 0) *
        simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s
          (fun b ↦ x_rest r b.succ - x_rest r 0)) := fun _ ↦ (Finset.prod_mul_distrib).symm
  have hdom_rest : Integrable (fun x_rest : (r : Fin m') → X (i₀.succAbove r) ↦
      P_rest x_rest * ∏ r : Fin m', simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s
        (fun b ↦ x_rest r b.succ - x_rest r 0)) volume := by
    simp_rw [hW_eq]; rw [volume_pi]
    exact Integrable.fintype_prod_dep
      (f := fun (r : Fin m') (u : X (i₀.succAbove r)) ↦
        indUnitCube (k (i₀.succAbove r) + 1) (u 0) *
          simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s (fun b ↦ u b.succ - u 0))
      fun r ↦ integrable_unitCube_origin_convGaussian (v (i₀.succAbove r)) lam hs
  have hG_meas : Measurable G := by
    have hm_Prest : Measurable P_rest := Finset.measurable_prod Finset.univ fun r _ ↦
      (measurable_indUnitCube _).comp ((measurable_pi_apply 0).comp (measurable_pi_apply r))
    have hm_grest : Measurable fun x_rest : (r : Fin m') → X (i₀.succAbove r) ↦
        ∏ r : Fin m', simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s
          (fun b ↦ x_rest r b.succ - x_rest r 0) :=
      Finset.measurable_prod Finset.univ fun r _ ↦
        (measurable_simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s).comp
          (Measurable.of_eval fun b ↦ by
            have hm_r : Measurable fun x_rest : (r' : Fin m') → X (i₀.succAbove r') ↦ x_rest r :=
              measurable_pi_apply r
            exact ((measurable_pi_apply b.succ).comp hm_r).sub ((measurable_pi_apply 0).comp hm_r))
    have hm_Fprod : Measurable fun q : X i₀ × ((r : Fin m') → X (i₀.succAbove r)) ↦
        ∏ a, F_rest q.2 (q.1 a) :=
      Finset.measurable_prod Finset.univ fun a _ ↦
        Finset.measurable_prod Finset.univ fun h_rest _ ↦
          (measurable_const.indicator hAm).comp (Measurable.of_eval fun j ↦ by
            rcases Fin.eq_self_or_eq_succAbove i₀ j with rfl | ⟨r, rfl⟩
            · simp only [Fin.insertNth_apply_same]
              exact (measurable_pi_apply a).comp measurable_fst
            · simp only [Fin.insertNth_apply_succAbove]
              exact (measurable_pi_apply (h_rest r)).comp ((measurable_pi_apply r).comp
                measurable_snd))
    have hm_lap : Measurable fun x_i : X i₀ ↦
        simplexMeasureConvLaplacian (v i₀) lam s (fun b ↦ x_i b.succ - x_i 0) :=
      (measurable_simplexMeasureConvLaplacian (v i₀) lam s).comp
        (Measurable.of_eval fun b ↦ (measurable_pi_apply b.succ).sub (measurable_pi_apply 0))
    exact ((hm_Prest.mul hm_grest).comp measurable_snd).mul
      (hm_Fprod.mul (hm_lap.comp measurable_fst))
  have hG_int : Integrable G volume := by
    have hdom_i : Integrable (fun x_i : X i₀ ↦ B_i₀ * ∏ a, indUnitCube (k i₀ + 1) (x_i a))
        volume := by
      refine Integrable.const_mul ?_ B_i₀
      rw [volume_pi]; exact Integrable.fintype_prod fun _ ↦ integrable_indUnitCube _
    have hdom : Integrable (fun q : X i₀ × ((r : Fin m') → X (i₀.succAbove r)) ↦
        (B_i₀ * ∏ a, indUnitCube (k i₀ + 1) (q.1 a)) *
          (P_rest q.2 * ∏ r : Fin m', simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s
            (fun b ↦ q.2 r b.succ - q.2 r 0))) volume := by
      rw [Measure.volume_eq_prod]; exact hdom_i.mul_prod hdom_rest
    refine hdom.mono' hG_meas.aestronglyMeasurable (Eventually.of_forall fun ⟨x_i, x_rest⟩ ↦ ?_)
    dsimp only [G]
    have hW_nn : 0 ≤ P_rest x_rest *
        ∏ r : Fin m', simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s
          (fun b ↦ x_rest r b.succ - x_rest r 0) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ indUnitCube_nonneg _ _)
        (Finset.prod_nonneg fun _ _ ↦ simplexMeasureConvGaussian_nonneg _ lam hs.le _)
    have hF_prod_nn : 0 ≤ ∏ a, F_rest x_rest (x_i a) := Finset.prod_nonneg fun _ _ ↦ hF_nn _ _
    have hF_prod_le : (∏ a, F_rest x_rest (x_i a)) ≤ ∏ a, indUnitCube (k i₀ + 1) (x_i a) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hF_nn _ _) fun _ _ ↦ hF_le_cube _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn, abs_mul, abs_of_nonneg hF_prod_nn,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hW_nn
    rw [mul_comm]
    exact mul_le_mul (abs_simplexMeasureConvLaplacian_le_const (v i₀) lam hs _) hF_prod_le
      hF_prod_nn hB_nn
  rw [Measure.volume_eq_prod] at hG_int ⊢
  rw [integral_prod_symm _ hG_int]
  calc |∫ x_rest : (r : Fin m') → X (i₀.succAbove r), ∫ x_i : X i₀, G (x_i, x_rest)|
      ≤ ∫ x_rest : (r : Fin m') → X (i₀.succAbove r), |∫ x_i : X i₀, G (x_i, x_rest)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x_rest : (r : Fin m') → X (i₀.succAbove r),
          (P_rest x_rest * ∏ r : Fin m', simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s
            (fun b ↦ x_rest r b.succ - x_rest r 0)) * (C₀ * t ^ (1 / 2 : ℝ)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hdom_rest.mul_const _) (Eventually.of_forall fun x_rest ↦ ?_)
        dsimp only [G]
        rw [integral_const_mul, abs_mul]
        have hW_nn : 0 ≤ P_rest x_rest *
            ∏ r : Fin m', simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s
              (fun b ↦ x_rest r b.succ - x_rest r 0) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ ↦ indUnitCube_nonneg _ _)
            (Finset.prod_nonneg fun _ _ ↦ simplexMeasureConvGaussian_nonneg _ lam hs.le _)
        rw [abs_of_nonneg hW_nn]
        exact mul_le_mul_of_nonneg_left
          (hsingle (hF_meas x_rest) (hF_nn x_rest) (hF_le_cube x_rest)) hW_nn
    _ = C₀ * t ^ (1 / 2 : ℝ) := by
        rw [integral_mul_const]
        simp_rw [hW_eq]
        rw [integral_fintype_prod_volume_eq_prod
          (fun (r : Fin m') (u : X (i₀.succAbove r)) ↦
            indUnitCube (k (i₀.succAbove r) + 1) (u 0) *
              simplexMeasureConvGaussian (v (i₀.succAbove r)) lam s (fun b ↦ u b.succ - u 0))]
        rw [Finset.prod_eq_one fun r _ ↦
          integral_unitCube_origin_convGaussian (v (i₀.succAbove r)) lam hs, one_mul]

/-- **Uniform bound on the heat-equation error integral form.**
For `1 ≤ k i` and linearly independent `v i`, there exists `C > 0` such that for all `lam > 0`,
`0 < a ≤ b`, and measurable `A ⊆ unitCubeProd k`,
`|errorIntegralForm v i₀ lam a b A| ≤ C * b ^ (1 / 2 : ℝ)`. -/
theorem abs_errorIntegralForm_le {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    {v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))}
    (hv : ∀ i, LinearIndependent ℝ (v i)) (i₀ : Fin n) :
    ∃ C > 0, ∀ {lam a b : ℝ}, 0 < lam → 0 < a → a ≤ b →
      ∀ {A : Set (TargetSpace k)}, A ⊆ unitCubeProd k → MeasurableSet A →
        |errorIntegralForm v i₀ lam a b A| ≤ C * b ^ (1 / 2 : ℝ) := by
  rcases n with _ | m'
  · exact i₀.elim0
  obtain ⟨C₀, hC₀, hsingle⟩ := abs_singleSimplexLaplacian_le (hk i₀) (hv i₀)
  refine ⟨2 * C₀, by positivity, fun {lam a b} hlam ha hab {A} hA hAm ↦ ?_⟩
  rw [errorIntegralForm_def, intervalIntegral.integral_of_le hab]
  have hrpow_cont : ContinuousOn (fun t : ℝ ↦ C₀ * t ^ (-(1 / 2 : ℝ))) (Set.Icc a b) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ha.trans_le ht.1).ne')
  have hrpow_int_Ioc :
      IntegrableOn (fun t : ℝ ↦ C₀ * t ^ (-(1 / 2 : ℝ))) (Set.Ioc a b) volume :=
    hrpow_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun τ : ℝ ↦ 2 * C₀ * τ ^ (1 / 2 : ℝ)) (C₀ * t ^ (-(1 / 2 : ℝ))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    exact ((Real.hasDerivAt_rpow_const (x := t) (p := (1 / 2 : ℝ))
      (Or.inl ht_pos.ne')).const_mul (2 * C₀)).congr_deriv (by norm_num; ring)
  calc |∫ t in Set.Ioc a b, t⁻¹ * ∫ x : ConfigSpace k k, hypergraphProdInd A x *
          (simplexMeasureConvLaplacian (v i₀) lam (t * lam) (diffConfig x i₀) *
            ∏ j ∈ Finset.univ.erase i₀,
              simplexMeasureConvGaussian (v j) lam (t * lam) (diffConfig x j))|
      ≤ ∫ t in Set.Ioc a b, |t⁻¹ * ∫ x : ConfigSpace k k, hypergraphProdInd A x *
          (simplexMeasureConvLaplacian (v i₀) lam (t * lam) (diffConfig x i₀) *
            ∏ j ∈ Finset.univ.erase i₀,
              simplexMeasureConvGaussian (v j) lam (t * lam) (diffConfig x j))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t in Set.Ioc a b, C₀ * t ^ (-(1 / 2 : ℝ)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hrpow_int_Ioc
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
        have ht_pos : 0 < t := ha.trans ht.1
        dsimp only; rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
        calc t⁻¹ * |∫ x : ConfigSpace k k, hypergraphProdInd A x *
                (simplexMeasureConvLaplacian (v i₀) lam (t * lam) (diffConfig x i₀) *
                  ∏ j ∈ Finset.univ.erase i₀,
                    simplexMeasureConvGaussian (v j) lam (t * lam) (diffConfig x j))|
            ≤ t⁻¹ * (C₀ * t ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (abs_errorIntegralForm_slice_le i₀ hlam ht_pos (hsingle hlam ht_pos) hA hAm)
                (inv_nonneg.mpr ht_pos.le)
          _ = C₀ * (t ^ (-1 : ℝ) * t ^ (1 / 2 : ℝ)) := by rw [Real.rpow_neg_one]; ring
          _ = C₀ * t ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add ht_pos]; norm_num
    _ = ∫ t in a..b, C₀ * t ^ (-(1 / 2 : ℝ)) := (intervalIntegral.integral_of_le hab).symm
    _ = 2 * C₀ * b ^ (1 / 2 : ℝ) - 2 * C₀ * a ^ (1 / 2 : ℝ) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hrpow_cont.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
    _ ≤ 2 * C₀ * b ^ (1 / 2 : ℝ) :=
        sub_le_self _ (mul_nonneg (by positivity) (Real.rpow_nonneg ha.le _))

/-- **Uniform part bound between sharp and smoothed multilinear counting forms.**
For `1 ≤ k i` and linearly independent `v i`, there exists `C > 0` such that for all
`lam, eps ∈ (0, 1]` and measurable `A ⊆ unitCubeProd k`,
`|countingFormZero v lam A - countingFormSmooth v eps lam A| ≤ C * eps ^ (1 / 2 : ℝ)`. -/
theorem uniform_lemma {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    {v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))}
    (hv : ∀ i, LinearIndependent ℝ (v i)) :
    ∃ C > 0, ∀ {lam eps : ℝ}, 0 < lam → lam ≤ 1 → 0 < eps → eps ≤ 1 →
      ∀ {A : Set (TargetSpace k)}, A ⊆ unitCubeProd k → MeasurableSet A →
        |countingFormZero v lam A - countingFormSmooth v eps lam A| ≤ C * eps ^ (1 / 2 : ℝ) := by
  choose C_i hC_i_pos hC_i_bd using fun i : Fin n ↦ abs_errorIntegralForm_le hk hv i
  let C : ℝ := max 1 ((2 * Real.pi)⁻¹ * ∑ i : Fin n, C_i i)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {lam eps} hlam ↦ Function.const _ fun heps ↦ Function.const _ fun {A} hA hAm ↦ ?_⟩
  have hθ_bd : ∀ θ ∈ Set.Ioo (0 : ℝ) eps,
      |countingFormSmooth v θ lam A - countingFormSmooth v eps lam A| ≤
        C * eps ^ (1 / 2 : ℝ) := by
    intro θ hθ
    rw [abs_sub_comm,
      countingFormSmooth_sub_eq_sum_errorIntegralForm v hlam hθ.1 hθ.2.le hA hAm, abs_mul,
      abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    calc (2 * Real.pi)⁻¹ * |∑ i : Fin n, errorIntegralForm v i lam θ eps A|
        ≤ (2 * Real.pi)⁻¹ * ∑ i : Fin n, |errorIntegralForm v i lam θ eps A| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr Real.two_pi_pos.le)
      _ ≤ (2 * Real.pi)⁻¹ * ∑ i : Fin n, C_i i * eps ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ hC_i_bd i hlam hθ.1 hθ.2.le hA hAm)
            (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = ((2 * Real.pi)⁻¹ * ∑ i : Fin n, C_i i) * eps ^ (1 / 2 : ℝ) := by
          rw [← Finset.sum_mul, mul_assoc]
      _ ≤ C * eps ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg heps.le _)
  have hlim : Tendsto
      (fun θ ↦ |countingFormSmooth v θ lam A - countingFormSmooth v eps lam A|)
      (𝓝[>] 0) (𝓝 |countingFormZero v lam A - countingFormSmooth v eps lam A|) :=
    ((tendsto_countingFormSmooth_zero hlam hA hAm).sub_const _).abs
  exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT heps) hθ_bd)

end UniformLemma

end Papers.arxiv_2206_10004

end
end
