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

public import Papers.arxiv_2208_07996.AsymptoticMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic Empirical and Bootstrap Moment Approximations

This module formalizes integrability criteria, exact bootstrap quadratic-form expectations, and
sharp asymptotic moment approximations for empirical centered quadratic sums, their squares, and
their couplings with centered sample-average linear, quadratic, and trilinear forms under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.integrable_empirical_quadForm_sum`,
  `Papers.arxiv_2208_07996.integrable_bootstrap_quadForm_expect`,
  `Papers.arxiv_2208_07996.integrable_empirical_quadForm_sum_sq`,
  `Papers.arxiv_2208_07996.integrable_sampleAvg_quadForm_mul_empirical_quadForm`,
  `Papers.arxiv_2208_07996.integrable_sampleAvg_inner_mul_empirical_quadForm`,
  `Papers.arxiv_2208_07996.integrable_sampleAvg_inner_mul_empirical_thirdForm`:
  integrability under `sampleLaw μ n` of empirical quadratic, squared quadratic, and coupled
  sample-average sums under `HasFiniteMomentsUpTo8 μ`.
- `Papers.arxiv_2208_07996.bootstrap_quadForm_expect_eq`,
  `Papers.arxiv_2208_07996.integral_bootstrap_quadForm_expect`,
  `Papers.arxiv_2208_07996.bootstrap_quadForm_expect_approx`,
  `Papers.arxiv_2208_07996.bootstrap_inner_sq_expect_approx`:
  exact conditional and unconditional expectations and $O(n^{-2})$ trace approximations for
  centered bootstrap quadratic and rank-one squared linear forms.
- `Papers.arxiv_2208_07996.empirical_quadForm_sum_sq_approx`:
  $O(n^{-3})$ approximation of
  $n^{-4} \mathbb{E}[(\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_A^2)^2]$ by
  $n^{-2} \mathrm{Tr}(M_2 A)^2$.
- `Papers.arxiv_2208_07996.sampleAvg_quadForm_mul_empirical_quadForm_approx`:
  $O(n^{-1})$ approximation of
  $\mathbb{E}[\|\bar{\mathbf{x}} - \mathbf{x}^*\|_{H_1}^2
  \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_{H_2}^2]$ by
  $\mathrm{Tr}(M_2 H_1) \mathrm{Tr}(M_2 H_2)$.
- `Papers.arxiv_2208_07996.sampleAvg_inner_mul_empirical_quadForm_approx`:
  $O(n^{-5/2})$ approximation of
  $n^{-2} \mathbb{E}[\langle \mathbf{g}, \bar{\mathbf{x}} - \mathbf{x}^* \rangle
  \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_A^2]$ by
  $n^{-2} \mathbb{E}_\mu[\langle \mathbf{g}, \mathbf{z} - \mathbf{x}^* \rangle
  \|\mathbf{z} - \mathbf{x}^*\|_A^2]$.
- `Papers.arxiv_2208_07996.sampleAvg_inner_mul_empirical_thirdForm_approx`:
  $O(n^{-3})$ approximation of
  $n^{-2} \mathbb{E}[\langle \mathbf{g}, \bar{\mathbf{x}} - \mathbf{x}^* \rangle
  \sum_{i=1}^n T[\mathbf{x}_i - \bar{\mathbf{x}}, \mathbf{x}_i - \bar{\mathbf{x}},
  \bar{\mathbf{x}} - \mathbf{x}^*]]$ by $n^{-2} \sum_{e,a,b,c} g^e (M_2)^{ec} T_{abc} (M_2)^{ab}$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{lm:quadratic_form}`, `\label{eqn:pf_sketch_c2_0}` (§3.1, §6.3):
  `bootstrap_quadForm_expect_eq`.
- `\label{eqn:used_in_next_thm}` (§6.2.2):
  `integral_bootstrap_quadForm_expect`, `bootstrap_quadForm_expect_approx`,
  `bootstrap_inner_sq_expect_approx`.
- `\label{eqn:I_est}` (§6.2.1), `\label{eqn:est_cbar2}` (§7.2.5):
  `empirical_quadForm_sum_sq_approx`.
- `\label{eqn:J_est_J2}` (§6.2.3), `\label{eqn:cbar_Fdiff_term3}` (§7.2.7):
  `sampleAvg_quadForm_mul_empirical_quadForm_approx`.
- `\label{eqn:J_est_J1_2}` (§6.2.3), `\label{eqn:cbar_Fdiff_term1}` (§7.2.7):
  `sampleAvg_inner_mul_empirical_quadForm_approx`.
- `\label{eqn:J_est_J1_c1}` (§6.2.3), `\label{eqn:cbar_Fdiff_term2}` (§7.2.7):
  `sampleAvg_inner_mul_empirical_thirdForm_approx`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Continuity, Norm Domination, and Algebraic Helpers -/

private lemma abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    |v a| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v a

private lemma inner_eq_sum_mul {d : ℕ} (g v : EuclideanSpace ℝ (Fin d)) :
    ⟪g, v⟫_ℝ = ∑ a : Fin d, g a * v a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma continuous_finset_sum_fn {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by fun_prop

private lemma continuous_thirdForm {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ)
    {α : Type*} [TopologicalSpace α] {u v w : α → EuclideanSpace ℝ (Fin d)}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x ↦ thirdForm T (u x) (v x) (w x)) := by
  have hrew : (fun x ↦ thirdForm T (u x) (v x) (w x)) =
      fun x ↦ ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, T a b c * u x a * v x b * w x c := by
    funext x; exact thirdForm_def T (u x) (v x) (w x)
  rw [hrew]
  exact continuous_finset_sum_fn Finset.univ fun a _ ↦
    continuous_finset_sum_fn Finset.univ fun b _ ↦
      continuous_finset_sum_fn Finset.univ fun c _ ↦
        ((continuous_const.mul ((EuclideanSpace.proj a).continuous.comp hu)).mul
          ((EuclideanSpace.proj b).continuous.comp hv)).mul
          ((EuclideanSpace.proj c).continuous.comp hw)

private lemma sampleAvg_sub_xStar_eq {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleAvg x - xStar μ = (n : ℝ)⁻¹ • ∑ r : Fin n, (x r - xStar μ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sampleAvg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hn0,
    one_smul]

private lemma norm_eval_sub_xStar_le_sum {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ‖x i - xStar μ‖ ≤ ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖ := by
  have hi := Finset.single_le_sum (fun r _ ↦ norm_nonneg (x r - xStar μ)) (Finset.mem_univ i)
  linarith [norm_nonneg (xStar μ)]

private lemma norm_eval_sub_sampleAvg_le_two_sum {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ‖x i - sampleAvg x‖ ≤ 2 * (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) := by
  have htri : ‖x i - sampleAvg x‖ ≤ ‖x i - xStar μ‖ + ‖sampleAvg x - xStar μ‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (x i - xStar μ) (sampleAvg x - xStar μ)
  linarith [norm_eval_sub_xStar_le_sum μ x i, norm_sampleAvg_sub_xStar_le_sum μ x]

private lemma integrable_norm_sampleAvg_sub_xStar_pow_of_upTo8 {d n k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (hk : k ≤ 8) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖sampleAvg x - xStar μ‖ ^ k)
      (sampleLaw μ n) := by
  refine integrable_sampleLaw_of_sum_norm_pow hμ hk
    (((continuous_sampleAvg.sub continuous_const).norm).pow k) (C := 1) fun x ↦ ?_
  rw [one_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) k

private lemma integrable_quadForm_eval_sub_xStar {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ quadForm A (x i - xStar μ))
      (sampleLaw μ n) := by
  let CA : ℝ := ∑ a : Fin d, ∑ b : Fin d, |A a b|
  have hCA : 0 ≤ CA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 2 ≤ 8)
    ((continuous_quadForm A).comp ((continuous_apply i).sub continuous_const)) (C := CA) fun x ↦ ?_
  exact (abs_quadForm_le_sum_abs_mul_norm_sq A (x i - xStar μ)).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_eval_sub_xStar_le_sum μ x i) 2) hCA)

private lemma integrable_quadForm_sampleAvg_sub_xStar {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ quadForm A (sampleAvg x - xStar μ))
      (sampleLaw μ n) := by
  let CA : ℝ := ∑ a : Fin d, ∑ b : Fin d, |A a b|
  have hCA : 0 ≤ CA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 2 ≤ 8)
    ((continuous_quadForm A).comp (continuous_sampleAvg.sub continuous_const)) (C := CA) fun x ↦ ?_
  exact (abs_quadForm_le_sum_abs_mul_norm_sq A (sampleAvg x - xStar μ)).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) 2) hCA)

private lemma integral_inner_sub_xStar_eq_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (g : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ⟪g, z - xStar μ⟫_ℝ ∂μ = 0 := by
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z - xStar μ) μ :=
    hμ.integrable_id.sub (integrable_const (xStar μ))
  have hid : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) μ := hμ.integrable_id
  have hcomm := (innerSL ℝ g).integral_comp_comm hint
  change ∫ z, (innerSL ℝ g) (z - xStar μ) ∂μ = 0
  rw [hcomm, integral_sub hid (integrable_const (xStar μ)), integral_const,
    probReal_univ, one_smul, ← xStar_def, sub_self, map_zero]

private lemma sum_mul_moment2Matrix_eq_trace {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∑ a : Fin d, ∑ b : Fin d, A a b * moment2Matrix μ a b) =
      Matrix.trace (moment2Matrix μ * A) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [moment2Matrix_symm μ b a, mul_comm]

private lemma abs_sum_quadForm_sub_sampleAvg_le {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (A : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    |∑ i : Fin n, quadForm A (x i - sampleAvg x)| ≤
      (n : ℝ) * (4 * (∑ a : Fin d, ∑ b : Fin d, |A a b|)) *
        (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) ^ 2 := by
  let CA : ℝ := ∑ a : Fin d, ∑ b : Fin d, |A a b|
  have hCA : 0 ≤ CA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let S : ℝ := ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖
  have hterm : ∀ i : Fin n, |quadForm A (x i - sampleAvg x)| ≤ 4 * CA * S ^ 2 := fun i ↦ by
    have h1 := abs_quadForm_le_sum_abs_mul_norm_sq A (x i - sampleAvg x)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_eval_sub_sampleAvg_le_two_sum μ x i) 2
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hCA)).trans_eq (by ring)
  calc |∑ i : Fin n, quadForm A (x i - sampleAvg x)|
      ≤ ∑ i : Fin n, |quadForm A (x i - sampleAvg x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (4 * CA * S ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n : ℝ) * (4 * CA) * S ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### Section 2: Integrability Helpers for Empirical Quadratic and Trilinear Sums -/

/-- Under `HasFiniteMomentsUpTo8 μ`, the empirical centered quadratic-form sum
$\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_A^2$ is integrable under `sampleLaw μ n`. -/
theorem integrable_empirical_quadForm_sum {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin n, quadForm A (x i - sampleAvg x))
      (sampleLaw μ n) := by
  let CA : ℝ := ∑ a : Fin d, ∑ b : Fin d, |A a b|
  refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 2 ≤ 8)
    (continuous_finset_sum_fn Finset.univ fun i _ ↦
      (continuous_quadForm A).comp ((continuous_apply i).sub continuous_sampleAvg))
    (C := (n : ℝ) * (4 * CA)) fun x ↦ abs_sum_quadForm_sub_sampleAvg_le μ A x

/-- Under `HasFiniteMomentsUpTo8 μ`, the squared empirical centered quadratic-form sum
$(\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_A^2)^2$ is integrable under `sampleLaw μ n`. -/
theorem integrable_empirical_quadForm_sum_sq {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (∑ i : Fin n, quadForm A (x i - sampleAvg x)) ^ 2)
      (sampleLaw μ n) := by
  let CA : ℝ := ∑ a : Fin d, ∑ b : Fin d, |A a b|
  refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 4 ≤ 8)
    ((continuous_finset_sum_fn Finset.univ fun i _ ↦
      (continuous_quadForm A).comp ((continuous_apply i).sub continuous_sampleAvg)).pow 2)
    (C := ((n : ℝ) * (4 * CA)) ^ 2) fun x ↦ ?_
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _)
    (abs_sum_quadForm_sub_sampleAvg_le μ A x) 2).trans_eq (by ring)

/-- Under `HasFiniteMomentsUpTo8 μ`, the product
$\|\bar{\mathbf{x}} - \mathbf{x}^*\|_{H_1}^2
\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_{H_2}^2$ is integrable under `sampleLaw μ n`. -/
theorem integrable_sampleAvg_quadForm_mul_empirical_quadForm {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (H₁ H₂ : Matrix (Fin d) (Fin d) ℝ) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        quadForm H₁ (sampleAvg x - xStar μ) * ∑ i : Fin n, quadForm H₂ (x i - sampleAvg x))
      (sampleLaw μ n) := by
  let C₁ : ℝ := ∑ a : Fin d, ∑ b : Fin d, |H₁ a b|
  let C₂ : ℝ := ∑ a : Fin d, ∑ b : Fin d, |H₂ a b|
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 4 ≤ 8)
    (((continuous_quadForm H₁).comp (continuous_sampleAvg.sub continuous_const)).mul
      (continuous_finset_sum_fn Finset.univ fun i _ ↦
        (continuous_quadForm H₂).comp ((continuous_apply i).sub continuous_sampleAvg)))
    (C := C₁ * ((n : ℝ) * (4 * C₂))) fun x ↦ ?_
  let S : ℝ := ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖
  have h1 : |quadForm H₁ (sampleAvg x - xStar μ)| ≤ C₁ * S ^ 2 :=
    (abs_quadForm_le_sum_abs_mul_norm_sq H₁ (sampleAvg x - xStar μ)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) 2) hC₁)
  have h2 := abs_sum_quadForm_sub_sampleAvg_le μ H₂ x
  rw [abs_mul]
  exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Under `HasFiniteMomentsUpTo8 μ`, the product
$\langle \mathbf{g}, \bar{\mathbf{x}} - \mathbf{x}^* \rangle
\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_A^2$ is integrable under `sampleLaw μ n`. -/
theorem integrable_sampleAvg_inner_mul_empirical_quadForm {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ⟪g, sampleAvg x - xStar μ⟫_ℝ * ∑ i : Fin n, quadForm A (x i - sampleAvg x))
      (sampleLaw μ n) := by
  let CA : ℝ := ∑ a : Fin d, ∑ b : Fin d, |A a b|
  refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 3 ≤ 8)
    ((continuous_const.inner (continuous_sampleAvg.sub continuous_const)).mul
      (continuous_finset_sum_fn Finset.univ fun i _ ↦
        (continuous_quadForm A).comp ((continuous_apply i).sub continuous_sampleAvg)))
    (C := ‖g‖ * ((n : ℝ) * (4 * CA))) fun x ↦ ?_
  let S : ℝ := ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖
  have h1 : |⟪g, sampleAvg x - xStar μ⟫_ℝ| ≤ ‖g‖ * S :=
    (abs_real_inner_le_norm g (sampleAvg x - xStar μ)).trans
      (mul_le_mul_of_nonneg_left (norm_sampleAvg_sub_xStar_le_sum μ x) (norm_nonneg g))
  have h2 := abs_sum_quadForm_sub_sampleAvg_le μ A x
  rw [abs_mul]
  exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Under `HasFiniteMomentsUpTo8 μ`, the product
$\langle \mathbf{g}, \bar{\mathbf{x}} - \mathbf{x}^* \rangle
\sum_{i=1}^n T[\mathbf{x}_i - \bar{\mathbf{x}}, \mathbf{x}_i - \bar{\mathbf{x}},
\bar{\mathbf{x}} - \mathbf{x}^*]$ is integrable under `sampleLaw μ n`. -/
theorem integrable_sampleAvg_inner_mul_empirical_thirdForm {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (g : EuclideanSpace ℝ (Fin d))
    (T : Fin d → Fin d → Fin d → ℝ) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ⟪g, sampleAvg x - xStar μ⟫_ℝ *
          ∑ i : Fin n,
            thirdForm T (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ))
      (sampleLaw μ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let CT : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T a b c|
    have hCT : 0 ≤ CT :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        abs_nonneg _
    refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 4 ≤ 8)
      ((continuous_const.inner (continuous_sampleAvg.sub continuous_const)).mul
        (continuous_finset_sum_fn Finset.univ fun i _ ↦
          continuous_thirdForm T ((continuous_apply i).sub continuous_sampleAvg)
            ((continuous_apply i).sub continuous_sampleAvg)
            (continuous_sampleAvg.sub continuous_const)))
      (C := ‖g‖ * ((n : ℝ) * (4 * CT))) fun x ↦ ?_
    let S : ℝ := ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖
    have hS0 : 0 ≤ S := by positivity
    have h1 : |⟪g, sampleAvg x - xStar μ⟫_ℝ| ≤ ‖g‖ * S :=
      (abs_real_inner_le_norm g (sampleAvg x - xStar μ)).trans
        (mul_le_mul_of_nonneg_left (norm_sampleAvg_sub_xStar_le_sum μ x) (norm_nonneg g))
    have h2 : |∑ i : Fin n,
        thirdForm T (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
        (n : ℝ) * (4 * CT) * S ^ 3 := by
      have hterm : ∀ i : Fin n,
          |thirdForm T (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
            4 * CT * S ^ 3 := fun i ↦ by
        have ha := abs_thirdForm_le_sum_abs_mul_norm T
          (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)
        have hb := norm_eval_sub_sampleAvg_le_two_sum μ x i
        have hc := norm_sampleAvg_sub_xStar_le_sum μ x
        have hmul1 : CT * ‖x i - sampleAvg x‖ * ‖x i - sampleAvg x‖ ≤
            CT * (2 * S) * (2 * S) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb hCT) hb (norm_nonneg _) (by positivity)
        have hmul2 := mul_le_mul hmul1 hc (norm_nonneg _) (by positivity)
        exact (ha.trans hmul2).trans_eq (by ring)
      calc |∑ i : Fin n,
              thirdForm T (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)|
          ≤ ∑ i : Fin n,
              |thirdForm T (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (4 * CT * S ^ 3) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ) * (4 * CT) * S ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-! ### Section 3: Conditional and Unconditional Bootstrap Quadratic Expectations -/

/-- Exact conditional bootstrap expectation of a centered quadratic form for equal sample and
resample sizes $m = n \ge 1$:
$\mathbb{E}_{\tilde{\mathbf{x}}}[\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|_A^2] =
\frac{1}{n^2} \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_A^2$. -/
theorem bootstrap_quadForm_expect_eq {d n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ quadForm A (bootstrapMean x k₀ - sampleAvg x)) =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm A (x i - sampleAvg x) := by
  rw [bootstrapSingleExpect_quadForm hn hn x A, sq]

/-- Under `HasFiniteMomentsUpTo8 μ`, the conditional bootstrap quadratic-form expectation is
integrable under `sampleLaw μ n` for $n \ge 1$. -/
theorem integrable_bootstrap_quadForm_expect {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ quadForm A (bootstrapMean x k₀ - sampleAvg x)))
      (sampleLaw μ n) := by
  simp_rw [bootstrap_quadForm_expect_eq hn A]
  exact (integrable_empirical_quadForm_sum μ hμ A).const_mul _

/-- Exact unconditional expectation of the conditional bootstrap quadratic form for a symmetric
matrix $A$ and $n \ge 1$:
$\mathbb{E}[\mathbb{E}_{\tilde{\mathbf{x}}}[\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|_A^2]] =
(\frac{1}{n} - \frac{1}{n^2}) \mathrm{Tr}(M_2 A)$. -/
theorem integral_bootstrap_quadForm_expect {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ a b : Fin d, A a b = A b a) :
    ∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ quadForm A (bootstrapMean x k₀ - sampleAvg x))
        ∂sampleLaw μ n =
      ((n : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹) * Matrix.trace (moment2Matrix μ * A) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [bootstrap_quadForm_expect_eq hn A, sum_quadForm_sub_sampleAvg_eq hn A hA _ (xStar μ)]
  have hint_sum : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin n, quadForm A (x i - xStar μ))
      (sampleLaw μ n) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_quadForm_eval_sub_xStar hμ A i
  have hint_avg : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (n : ℝ) * quadForm A (sampleAvg x - xStar μ))
      (sampleLaw μ n) :=
    (integrable_quadForm_sampleAvg_sub_xStar hμ A).const_mul (n : ℝ)
  rw [integral_const_mul, integral_sub hint_sum hint_avg,
    integral_finsetSum Finset.univ (fun i _ ↦ integrable_quadForm_eval_sub_xStar hμ A i),
    integral_const_mul, integral_quadForm_sampleAvg_sub_xStar hn μ hμ A]
  simp_rw [integral_sampleLaw_eval_fn μ (fun z ↦ quadForm A (z - xStar μ)),
    integral_quadForm_sub_xStar_eq_trace μ hμ A, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- Asymptotic $O(n^{-2})$ trace approximation for the unconditional expectation of the conditional
bootstrap quadratic form of a symmetric matrix $A$. -/
theorem bootstrap_quadForm_expect_approx {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ a b : Fin d, A a b = A b a) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |∫ x, bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ quadForm A (bootstrapMean x k₀ - sampleAvg x))
          ∂sampleLaw μ n -
        (n : ℝ)⁻¹ * Matrix.trace (moment2Matrix μ * A)| ≤
        C / (n : ℝ) ^ 2 := by
  refine ⟨|Matrix.trace (moment2Matrix μ * A)|, abs_nonneg _, fun n hn ↦ ?_⟩
  rw [integral_bootstrap_quadForm_expect hn μ hμ A hA]
  have hdiff : ((n : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹) * Matrix.trace (moment2Matrix μ * A) -
      (n : ℝ)⁻¹ * Matrix.trace (moment2Matrix μ * A) =
      -(((n : ℝ) ^ 2)⁻¹ * Matrix.trace (moment2Matrix μ * A)) := by ring
  rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹),
    div_eq_inv_mul]

/-- Asymptotic $O(n^{-2})$ approximation for the unconditional expectation of the conditional
bootstrap squared inner product $\langle \mathbf{g}, \tilde{\mathbf{x}} - \bar{\mathbf{x}}
\rangle^2$ by $n^{-1} \mathbf{g}^T M_2 \mathbf{g}$. -/
theorem bootstrap_inner_sq_expect_approx {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (g : EuclideanSpace ℝ (Fin d)) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |∫ x, bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ ⟪g, bootstrapMean x k₀ - sampleAvg x⟫_ℝ ^ 2)
          ∂sampleLaw μ n -
        (n : ℝ)⁻¹ * quadForm (moment2Matrix μ) g| ≤
        C / (n : ℝ) ^ 2 := by
  let A : Matrix (Fin d) (Fin d) ℝ := fun a b ↦ g a * g b
  have hA : ∀ a b : Fin d, A a b = A b a := fun a b ↦ mul_comm (g a) (g b)
  have hquad : ∀ v : EuclideanSpace ℝ (Fin d), quadForm A v = ⟪g, v⟫_ℝ ^ 2 := fun v ↦ by
    rw [quadForm_def, inner_eq_sum_mul, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp [A]; ring
  have htr : Matrix.trace (moment2Matrix μ * A) = quadForm (moment2Matrix μ) g := by
    rw [← sum_mul_moment2Matrix_eq_trace μ A, quadForm_def]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [A]; ring
  obtain ⟨C, hC0, hC⟩ := bootstrap_quadForm_expect_approx μ hμ A hA
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  have h := hC n hn
  simp_rw [hquad, htr] at h
  exact h

/-! ### Section 4: Squared Empirical Quadratic Sum and Coupled Sample-Average Approximations -/

private lemma integral_sampleAvg_sub_xStar_pow_four_le {d n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {C4 : ℝ}
    (hC4 : ∀ n : ℕ, 1 ≤ n → ∀ i : Fin n,
      ∫ z, ‖z - xStar μ‖ ^ 4 ∂μ ≤ C4 ∧
      ∫ x, ‖x i - sampleAvg x‖ ^ 4 ∂sampleLaw μ n ≤ C4 ∧
      ∫ x, ‖sampleAvg x - xStar μ‖ ^ 4 ∂sampleLaw μ n ≤ C4 / (n : ℝ) ^ ((4 : ℝ) / 2)) :
    ∫ x, ‖sampleAvg x - xStar μ‖ ^ 4 ∂sampleLaw μ n ≤ C4 / (n : ℝ) ^ 2 := by
  have h := (hC4 n hn ⟨0, hn⟩).2.2
  have hrpow : (n : ℝ) ^ ((4 : ℝ) / 2) = (n : ℝ) ^ 2 := by
    rw [show ((4 : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simpa only [Nat.cast_ofNat, hrpow] using h

/-- Asymptotic $O(n^{-3})$ approximation of the rescaled second moment of the empirical centered
quadratic-form sum:
$n^{-4} \mathbb{E}[(\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_A^2)^2] =
n^{-2} \mathrm{Tr}(M_2 A)^2 + O(n^{-3})$. -/
theorem empirical_quadForm_sum_sq_approx {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ a b : Fin d, A a b = A b a) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |((n : ℝ) ^ 4)⁻¹ * ∫ x, (∑ i : Fin n, quadForm A (x i - sampleAvg x)) ^ 2
          ∂sampleLaw μ n -
        (Matrix.trace (moment2Matrix μ * A)) ^ 2 / (n : ℝ) ^ 2| ≤
        C / (n : ℝ) ^ 3 := by
  let T : ℝ := Matrix.trace (moment2Matrix μ * A)
  let CA : ℝ := ∑ a : Fin d, ∑ b : Fin d, |A a b|
  have hCA : 0 ≤ CA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let M4A : ℝ := ∫ z, (quadForm A (z - xStar μ)) ^ 2 ∂μ
  have hM4A : 0 ≤ M4A := integral_nonneg fun z ↦ sq_nonneg _
  obtain ⟨C4, hC4_nn, hC4⟩ := moments_bound_upTo8 (k := 4) (by omega) (by omega) μ hμ
  let C : ℝ := |M4A - T ^ 2| + T ^ 2 + M4A + 2 * CA ^ 2 * C4
  refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  let Sx : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ ∑ i : Fin n, quadForm A (x i - xStar μ)
  let Qx : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ quadForm A (sampleAvg x - xStar μ)
  have hcont_Sx : Continuous Sx :=
    continuous_finset_sum_fn Finset.univ fun i _ ↦
      (continuous_quadForm A).comp ((continuous_apply i).sub continuous_const)
  have hcont_Qx : Continuous Qx :=
    (continuous_quadForm A).comp (continuous_sampleAvg.sub continuous_const)
  have hSx_bound : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      |Sx x| ≤ (n : ℝ) * CA * (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) ^ 2 := fun x ↦ by
    let S : ℝ := ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖
    calc |∑ i : Fin n, quadForm A (x i - xStar μ)|
        ≤ ∑ i : Fin n, |quadForm A (x i - xStar μ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (CA * S ^ 2) := Finset.sum_le_sum fun i _ ↦
          (abs_quadForm_le_sum_abs_mul_norm_sq A (x i - xStar μ)).trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (norm_eval_sub_xStar_le_sum μ x i) 2) hCA)
      _ = (n : ℝ) * CA * S ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hQx_bound : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      |Qx x| ≤ CA * (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) ^ 2 := fun x ↦
    (abs_quadForm_le_sum_abs_mul_norm_sq A (sampleAvg x - xStar μ)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) 2) hCA)
  have hint_Sx2 : Integrable (fun x ↦ (Sx x) ^ 2) (sampleLaw μ n) := by
    refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 4 ≤ 8) (hcont_Sx.pow 2)
      (C := ((n : ℝ) * CA) ^ 2) fun x ↦ ?_
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hSx_bound x) 2).trans_eq (by ring)
  have hint_Qx2 : Integrable (fun x ↦ (Qx x) ^ 2) (sampleLaw μ n) := by
    refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 4 ≤ 8) (hcont_Qx.pow 2)
      (C := CA ^ 2) fun x ↦ ?_
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hQx_bound x) 2).trans_eq (by ring)
  have hint_cross : Integrable (fun x ↦ 2 * (n : ℝ) * (Sx x * Qx x)) (sampleLaw μ n) := by
    refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 4 ≤ 8)
      (continuous_const.mul (hcont_Sx.mul hcont_Qx))
      (C := 2 * (n : ℝ) * ((n : ℝ) * CA * CA)) fun x ↦ ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ)), abs_mul]
    have hmul := mul_le_mul (hSx_bound x) (hQx_bound x) (abs_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * (n : ℝ))).trans_eq (by ring)
  have hint_ij : ∀ i j : Fin n,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        quadForm A (x i - xStar μ) * quadForm A (x j - xStar μ)) (sampleLaw μ n) := fun i j ↦ by
    refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 4 ≤ 8)
      (((continuous_quadForm A).comp ((continuous_apply i).sub continuous_const)).mul
        ((continuous_quadForm A).comp ((continuous_apply j).sub continuous_const)))
      (C := CA ^ 2) fun x ↦ ?_
    have hi : |quadForm A (x i - xStar μ)| ≤
        CA * (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) ^ 2 :=
      (abs_quadForm_le_sum_abs_mul_norm_sq A (x i - xStar μ)).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_eval_sub_xStar_le_sum μ x i) 2) hCA)
    have hj : |quadForm A (x j - xStar μ)| ≤
        CA * (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) ^ 2 :=
      (abs_quadForm_le_sum_abs_mul_norm_sq A (x j - xStar μ)).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_eval_sub_xStar_le_sum μ x j) 2) hCA)
    rw [abs_mul]
    exact (mul_le_mul hi hj (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hISx2 : ∫ x, (Sx x) ^ 2 ∂sampleLaw μ n =
      (n : ℝ) ^ 2 * T ^ 2 + (n : ℝ) * (M4A - T ^ 2) := by
    have hexp : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (Sx x) ^ 2) =
        fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
          quadForm A (x i - xStar μ) * quadForm A (x j - xStar μ) := by
      funext x
      dsimp only [Sx]
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hexp, integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j)]
    simp_rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_ij _ j)]
    rw [sum_pair_sampleLaw_integral_eq μ
      (fun z ↦ quadForm A (z - xStar μ)) (fun z ↦ quadForm A (z - xStar μ)),
      integral_quadForm_sub_xStar_eq_trace μ hμ A]
    have hsq_eq : (∫ z, quadForm A (z - xStar μ) * quadForm A (z - xStar μ) ∂μ) = M4A := by
      dsimp only [M4A]; simp_rw [← sq]
    rw [hsq_eq]; dsimp only [T]; ring
  have hISx2_le : ∫ x, (Sx x) ^ 2 ∂sampleLaw μ n ≤ (n : ℝ) ^ 2 * (T ^ 2 + M4A) := by
    rw [hISx2]
    have h1 : (n : ℝ) * (M4A - T ^ 2) ≤ (n : ℝ) * M4A :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg T]) hn_pos.le
    have h2 : (n : ℝ) * M4A ≤ (n : ℝ) ^ 2 * M4A :=
      mul_le_mul_of_nonneg_right (by nlinarith) hM4A
    linarith
  have hIQx2_le : ∫ x, (Qx x) ^ 2 ∂sampleLaw μ n ≤ CA ^ 2 * C4 / (n : ℝ) ^ 2 := by
    have havg4 := integral_sampleAvg_sub_xStar_pow_four_le hn hC4
    have hint_avg4 :=
      integrable_norm_sampleAvg_sub_xStar_pow_of_upTo8 (n := n) hμ (k := 4) (by omega)
    have hmono := integral_mono hint_Qx2 (hint_avg4.const_mul (CA ^ 2)) fun x ↦ by
      have h1 := abs_quadForm_le_sum_abs_mul_norm_sq A (sampleAvg x - xStar μ)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      exact h2.trans_eq (by ring)
    rw [integral_const_mul] at hmono
    calc ∫ x, (Qx x) ^ 2 ∂sampleLaw μ n
        ≤ CA ^ 2 * ∫ x, ‖sampleAvg x - xStar μ‖ ^ 4 ∂sampleLaw μ n := hmono
      _ ≤ CA ^ 2 * (C4 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left havg4 (sq_nonneg CA)
      _ = CA ^ 2 * C4 / (n : ℝ) ^ 2 := by ring
  have hIcross_le : |∫ x, 2 * (n : ℝ) * (Sx x * Qx x) ∂sampleLaw μ n| ≤
      (n : ℝ) * (T ^ 2 + M4A + CA ^ 2 * C4) := by
    have hpt : ∀ x, |2 * (n : ℝ) * (Sx x * Qx x)| ≤
        (n : ℝ)⁻¹ * (Sx x) ^ 2 + (n : ℝ) ^ 3 * (Qx x) ^ 2 := fun x ↦ by
      have hsq : 0 ≤ (|Sx x| - (n : ℝ) ^ 2 * |Qx x|) ^ 2 := sq_nonneg _
      have hmul : 2 * (n : ℝ) ^ 2 * (|Sx x| * |Qx x|) ≤
          (Sx x) ^ 2 + (n : ℝ) ^ 4 * (Qx x) ^ 2 := by
        rw [← sq_abs (Sx x), ← sq_abs (Qx x)]
        nlinarith [hsq]
      have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hn_pos.le)
      have hlhs : (n : ℝ)⁻¹ * (2 * (n : ℝ) ^ 2 * (|Sx x| * |Qx x|)) =
          |2 * (n : ℝ) * (Sx x * Qx x)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ)), abs_mul]
        field_simp [hn0]
      have hrhs : (n : ℝ)⁻¹ * ((Sx x) ^ 2 + (n : ℝ) ^ 4 * (Qx x) ^ 2) =
          (n : ℝ)⁻¹ * (Sx x) ^ 2 + (n : ℝ) ^ 3 * (Qx x) ^ 2 := by
        field_simp [hn0]
      linarith
    have habs_le : |∫ x, 2 * (n : ℝ) * (Sx x * Qx x) ∂sampleLaw μ n| ≤
        ∫ x, ((n : ℝ)⁻¹ * (Sx x) ^ 2 + (n : ℝ) ^ 3 * (Qx x) ^ 2) ∂sampleLaw μ n := by
      refine (abs_integral_le_integral_abs).trans ?_
      exact integral_mono hint_cross.norm
        ((hint_Sx2.const_mul _).add (hint_Qx2.const_mul _)) fun x ↦ by
          simpa only [Real.norm_eq_abs] using hpt x
    rw [integral_add (hint_Sx2.const_mul _) (hint_Qx2.const_mul _),
      integral_const_mul ((n : ℝ)⁻¹), integral_const_mul ((n : ℝ) ^ 3)] at habs_le
    have h1 : (n : ℝ)⁻¹ * ∫ x, (Sx x) ^ 2 ∂sampleLaw μ n ≤ (n : ℝ) * (T ^ 2 + M4A) := by
      calc (n : ℝ)⁻¹ * ∫ x, (Sx x) ^ 2 ∂sampleLaw μ n
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * (T ^ 2 + M4A)) :=
            mul_le_mul_of_nonneg_left hISx2_le (inv_nonneg.mpr hn_pos.le)
        _ = (n : ℝ) * (T ^ 2 + M4A) := by field_simp [hn0]
    have h2 : (n : ℝ) ^ 3 * ∫ x, (Qx x) ^ 2 ∂sampleLaw μ n ≤ (n : ℝ) * (CA ^ 2 * C4) := by
      calc (n : ℝ) ^ 3 * ∫ x, (Qx x) ^ 2 ∂sampleLaw μ n
          ≤ (n : ℝ) ^ 3 * (CA ^ 2 * C4 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hIQx2_le (by positivity)
        _ = (n : ℝ) * (CA ^ 2 * C4) := by field_simp [hn0]
    linarith
  have hsplit : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (∑ i : Fin n, quadForm A (x i - sampleAvg x)) ^ 2) =
      fun x ↦ ((Sx x) ^ 2 - 2 * (n : ℝ) * (Sx x * Qx x)) + (n : ℝ) ^ 2 * (Qx x) ^ 2 := by
    funext x
    rw [sum_quadForm_sub_sampleAvg_eq hn A hA x (xStar μ)]
    dsimp only [Sx, Qx]; ring
  have hi_sub : Integrable (fun x ↦ (Sx x) ^ 2 - 2 * (n : ℝ) * (Sx x * Qx x)) (sampleLaw μ n) :=
    hint_Sx2.sub hint_cross
  rw [hsplit, integral_add hi_sub (hint_Qx2.const_mul _),
    integral_sub hint_Sx2 hint_cross, integral_const_mul ((n : ℝ) ^ 2), hISx2]
  have hdiff : ((n : ℝ) ^ 4)⁻¹ *
      (((n : ℝ) ^ 2 * T ^ 2 + (n : ℝ) * (M4A - T ^ 2) -
        ∫ x, 2 * (n : ℝ) * (Sx x * Qx x) ∂sampleLaw μ n) +
        (n : ℝ) ^ 2 * ∫ x, (Qx x) ^ 2 ∂sampleLaw μ n) - T ^ 2 / (n : ℝ) ^ 2 =
      ((n : ℝ) ^ 4)⁻¹ *
        ((n : ℝ) * (M4A - T ^ 2) - ∫ x, 2 * (n : ℝ) * (Sx x * Qx x) ∂sampleLaw μ n +
          (n : ℝ) ^ 2 * ∫ x, (Qx x) ^ 2 ∂sampleLaw μ n) := by
    field_simp [hn0]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) ^ 4)⁻¹)]
  have hQx_term : |(n : ℝ) ^ 2 * ∫ x, (Qx x) ^ 2 ∂sampleLaw μ n| ≤ (n : ℝ) * (CA ^ 2 * C4) := by
    have hnn : 0 ≤ (n : ℝ) ^ 2 * ∫ x, (Qx x) ^ 2 ∂sampleLaw μ n :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun x ↦ sq_nonneg _)
    rw [abs_of_nonneg hnn]
    calc (n : ℝ) ^ 2 * ∫ x, (Qx x) ^ 2 ∂sampleLaw μ n
        ≤ (n : ℝ) ^ 2 * (CA ^ 2 * C4 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hIQx2_le (sq_nonneg _)
      _ = CA ^ 2 * C4 := by field_simp [hn0]
      _ ≤ (n : ℝ) * (CA ^ 2 * C4) := by nlinarith [mul_nonneg (sq_nonneg CA) hC4_nn]
  have htri : |(n : ℝ) * (M4A - T ^ 2) - ∫ x, 2 * (n : ℝ) * (Sx x * Qx x) ∂sampleLaw μ n +
      (n : ℝ) ^ 2 * ∫ x, (Qx x) ^ 2 ∂sampleLaw μ n| ≤ (n : ℝ) * C := by
    have h1 := abs_add_le
      ((n : ℝ) * (M4A - T ^ 2) - ∫ x, 2 * (n : ℝ) * (Sx x * Qx x) ∂sampleLaw μ n)
      ((n : ℝ) ^ 2 * ∫ x, (Qx x) ^ 2 ∂sampleLaw μ n)
    have h2 := abs_sub ((n : ℝ) * (M4A - T ^ 2))
      (∫ x, 2 * (n : ℝ) * (Sx x * Qx x) ∂sampleLaw μ n)
    rw [abs_mul, abs_of_nonneg hn_pos.le] at h2
    dsimp only [C]
    linarith
  calc ((n : ℝ) ^ 4)⁻¹ *
        |(n : ℝ) * (M4A - T ^ 2) - ∫ x, 2 * (n : ℝ) * (Sx x * Qx x) ∂sampleLaw μ n +
          (n : ℝ) ^ 2 * ∫ x, (Qx x) ^ 2 ∂sampleLaw μ n|
      ≤ ((n : ℝ) ^ 4)⁻¹ * ((n : ℝ) * C) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = C / (n : ℝ) ^ 3 := by field_simp [hn0]

/-- Asymptotic $O(n^{-1})$ approximation of the expectation coupling a centered sample-average
quadratic form and an empirical centered quadratic-form sum:
$\mathbb{E}[\|\bar{\mathbf{x}} - \mathbf{x}^*\|_{H_1}^2
\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_{H_2}^2] =
\mathrm{Tr}(M_2 H_1)\,\mathrm{Tr}(M_2 H_2) + O(n^{-1})$. -/
theorem sampleAvg_quadForm_mul_empirical_quadForm_approx {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ)
    (H₁ H₂ : Matrix (Fin d) (Fin d) ℝ) (hH2 : ∀ a b : Fin d, H₂ a b = H₂ b a) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |∫ x, quadForm H₁ (sampleAvg x - xStar μ) *
          (∑ i : Fin n, quadForm H₂ (x i - sampleAvg x)) ∂sampleLaw μ n -
        Matrix.trace (moment2Matrix μ * H₁) * Matrix.trace (moment2Matrix μ * H₂)| ≤
        C / (n : ℝ) := by
  let T₁ : ℝ := Matrix.trace (moment2Matrix μ * H₁)
  let T₂ : ℝ := Matrix.trace (moment2Matrix μ * H₂)
  let C₁ : ℝ := ∑ a : Fin d, ∑ b : Fin d, |H₁ a b|
  let C₂ : ℝ := ∑ a : Fin d, ∑ b : Fin d, |H₂ a b|
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ quadForm H₂ (z - xStar μ)
  have hf_cont : Continuous f := (continuous_quadForm H₂).comp (continuous_id.sub continuous_const)
  have hf_le : ∀ z : EuclideanSpace ℝ (Fin d), |f z| ≤ C₂ * ‖z - xStar μ‖ ^ 2 := fun z ↦
    abs_quadForm_le_sum_abs_mul_norm_sq H₂ (z - xStar μ)
  have hf_int : ∫ z, f z ∂μ = T₂ := integral_quadForm_sub_xStar_eq_trace μ hμ H₂
  let R : Fin d → Fin d → ℝ := fun u v ↦
    (∫ z, (z u - xStar μ u) * (z v - xStar μ v) * f z ∂μ) - moment2Matrix μ u v * T₂
  obtain ⟨C4, hC4_nn, hC4⟩ := moments_bound_upTo8 (k := 4) (by omega) (by omega) μ hμ
  let C : ℝ := (∑ u : Fin d, ∑ v : Fin d, |H₁ u v * R u v|) + C₁ * C₂ * C4
  have hC_nn : 0 ≤ C := by
    have hsum_nn : 0 ≤ ∑ u : Fin d, ∑ v : Fin d, |H₁ u v * R u v| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [C]; positivity
  refine ⟨C, hC_nn, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hpair := fun u v : Fin d ↦
    integral_sampleAvg_coord_mul_sum_eval hn μ hμ u v hf_cont hC₂ hf_le
  have hint_first : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        quadForm H₁ (sampleAvg x - xStar μ) * ∑ i : Fin n, f (x i))
      (sampleLaw μ n) := by
    have hexp : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        quadForm H₁ (sampleAvg x - xStar μ) * ∑ i : Fin n, f (x i)) =
        fun x ↦ ∑ u : Fin d, ∑ v : Fin d, H₁ u v *
          ((sampleAvg x u - xStar μ u) * (sampleAvg x v - xStar μ v) * ∑ i : Fin n, f (x i)) := by
      funext x
      rw [quadForm_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [PiLp.sub_apply]; ring
    rw [hexp]
    exact integrable_finsetSum Finset.univ fun u _ ↦
      integrable_finsetSum Finset.univ fun v _ ↦ (hpair u v).1.const_mul (H₁ u v)
  have hint_second : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        quadForm H₁ (sampleAvg x - xStar μ) * quadForm H₂ (sampleAvg x - xStar μ))
      (sampleLaw μ n) := by
    refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 4 ≤ 8)
      (((continuous_quadForm H₁).comp (continuous_sampleAvg.sub continuous_const)).mul
        ((continuous_quadForm H₂).comp (continuous_sampleAvg.sub continuous_const)))
      (C := C₁ * C₂) fun x ↦ ?_
    have h1 := (abs_quadForm_le_sum_abs_mul_norm_sq H₁ (sampleAvg x - xStar μ)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) 2) hC₁)
    have h2 := (abs_quadForm_le_sum_abs_mul_norm_sq H₂ (sampleAvg x - xStar μ)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) 2) hC₂)
    rw [abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsplit : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      quadForm H₁ (sampleAvg x - xStar μ) * ∑ i : Fin n, quadForm H₂ (x i - sampleAvg x)) =
      fun x ↦ quadForm H₁ (sampleAvg x - xStar μ) * ∑ i : Fin n, f (x i) -
        (n : ℝ) * (quadForm H₁ (sampleAvg x - xStar μ) * quadForm H₂ (sampleAvg x - xStar μ)) := by
    funext x
    rw [sum_quadForm_sub_sampleAvg_eq hn H₂ hH2 x (xStar μ)]
    dsimp only [f]; ring
  have hI1 : ∫ x, quadForm H₁ (sampleAvg x - xStar μ) * (∑ i : Fin n, f (x i)) ∂sampleLaw μ n =
      T₁ * T₂ + (n : ℝ)⁻¹ * ∑ u : Fin d, ∑ v : Fin d, H₁ u v * R u v := by
    have hexp : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        quadForm H₁ (sampleAvg x - xStar μ) * ∑ i : Fin n, f (x i)) =
        fun x ↦ ∑ u : Fin d, ∑ v : Fin d, H₁ u v *
          ((sampleAvg x u - xStar μ u) * (sampleAvg x v - xStar μ v) * ∑ i : Fin n, f (x i)) := by
      funext x
      rw [quadForm_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [PiLp.sub_apply]; ring
    rw [hexp, integral_finsetSum Finset.univ
      (fun u _ ↦ integrable_finsetSum Finset.univ fun v _ ↦ (hpair u v).1.const_mul (H₁ u v))]
    simp_rw [integral_finsetSum Finset.univ (fun v _ ↦ (hpair _ v).1.const_mul _),
      integral_const_mul, fun u v ↦ (hpair u v).2, hf_int]
    have hsplit_sum : (∑ u : Fin d, ∑ v : Fin d,
        H₁ u v * (moment2Matrix μ u v * T₂ + (n : ℝ)⁻¹ * R u v)) =
        (∑ u : Fin d, ∑ v : Fin d, H₁ u v * moment2Matrix μ u v) * T₂ +
          (n : ℝ)⁻¹ * ∑ u : Fin d, ∑ v : Fin d, H₁ u v * R u v := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      · exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    dsimp only [R] at hsplit_sum ⊢
    rw [hsplit_sum, sum_mul_moment2Matrix_eq_trace μ H₁]
  have hI2 : |(n : ℝ) * ∫ x, quadForm H₁ (sampleAvg x - xStar μ) *
      quadForm H₂ (sampleAvg x - xStar μ) ∂sampleLaw μ n| ≤ C₁ * C₂ * C4 / (n : ℝ) := by
    have havg4 := integral_sampleAvg_sub_xStar_pow_four_le hn hC4
    have hint_avg4 :=
      integrable_norm_sampleAvg_sub_xStar_pow_of_upTo8 (n := n) hμ (k := 4) (by omega)
    have habs_int : |∫ x, quadForm H₁ (sampleAvg x - xStar μ) *
        quadForm H₂ (sampleAvg x - xStar μ) ∂sampleLaw μ n| ≤
        C₁ * C₂ * (C4 / (n : ℝ) ^ 2) := by
      refine (abs_integral_le_integral_abs).trans ?_
      have hmono := integral_mono hint_second.norm (hint_avg4.const_mul (C₁ * C₂)) fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := abs_quadForm_le_sum_abs_mul_norm_sq H₁ (sampleAvg x - xStar μ)
        have h2 := abs_quadForm_le_sum_abs_mul_norm_sq H₂ (sampleAvg x - xStar μ)
        exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left havg4 (mul_nonneg hC₁ hC₂))
    rw [abs_mul, abs_of_nonneg hn_pos.le]
    calc (n : ℝ) * |∫ x, quadForm H₁ (sampleAvg x - xStar μ) *
            quadForm H₂ (sampleAvg x - xStar μ) ∂sampleLaw μ n|
        ≤ (n : ℝ) * (C₁ * C₂ * (C4 / (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left habs_int hn_pos.le
      _ = C₁ * C₂ * C4 / (n : ℝ) := by field_simp [hn0]
  rw [hsplit, integral_sub hint_first (hint_second.const_mul _), integral_const_mul, hI1]
  change |(T₁ * T₂ + (n : ℝ)⁻¹ * ∑ u : Fin d, ∑ v : Fin d, H₁ u v * R u v) -
      (n : ℝ) * (∫ x, quadForm H₁ (sampleAvg x - xStar μ) *
        quadForm H₂ (sampleAvg x - xStar μ) ∂sampleLaw μ n) - T₁ * T₂| ≤ C / (n : ℝ)
  have hcancel : (T₁ * T₂ + (n : ℝ)⁻¹ * ∑ u : Fin d, ∑ v : Fin d, H₁ u v * R u v) -
      (n : ℝ) * (∫ x, quadForm H₁ (sampleAvg x - xStar μ) *
        quadForm H₂ (sampleAvg x - xStar μ) ∂sampleLaw μ n) - T₁ * T₂ =
      (n : ℝ)⁻¹ * (∑ u : Fin d, ∑ v : Fin d, H₁ u v * R u v) -
        (n : ℝ) * ∫ x, quadForm H₁ (sampleAvg x - xStar μ) *
          quadForm H₂ (sampleAvg x - xStar μ) ∂sampleLaw μ n := by ring
  rw [hcancel]
  have hR_bound : |(n : ℝ)⁻¹ * ∑ u : Fin d, ∑ v : Fin d, H₁ u v * R u v| ≤
      (∑ u : Fin d, ∑ v : Fin d, |H₁ u v * R u v|) / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _)
  have htri := abs_sub ((n : ℝ)⁻¹ * ∑ u : Fin d, ∑ v : Fin d, H₁ u v * R u v)
    ((n : ℝ) * ∫ x, quadForm H₁ (sampleAvg x - xStar μ) *
      quadForm H₂ (sampleAvg x - xStar μ) ∂sampleLaw μ n)
  calc |(n : ℝ)⁻¹ * (∑ u : Fin d, ∑ v : Fin d, H₁ u v * R u v) -
        (n : ℝ) * ∫ x, quadForm H₁ (sampleAvg x - xStar μ) *
          quadForm H₂ (sampleAvg x - xStar μ) ∂sampleLaw μ n|
      ≤ (∑ u : Fin d, ∑ v : Fin d, |H₁ u v * R u v|) / (n : ℝ) + C₁ * C₂ * C4 / (n : ℝ) :=
        by linarith
    _ = C / (n : ℝ) := by dsimp only [C]; rw [add_div]

/-- Asymptotic $O(n^{-5/2})$ approximation of the rescaled expectation coupling a centered
sample-average inner product and an empirical centered quadratic-form sum:
$n^{-2} \mathbb{E}[\langle \mathbf{g}, \bar{\mathbf{x}} - \mathbf{x}^* \rangle
\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_A^2] =
n^{-2} \mathbb{E}_\mu[\langle \mathbf{g}, \mathbf{z} - \mathbf{x}^* \rangle
\|\mathbf{z} - \mathbf{x}^*\|_A^2] + O(n^{-5/2})$. -/
theorem sampleAvg_inner_mul_empirical_quadForm_approx {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ a b : Fin d, A a b = A b a) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |((n : ℝ) ^ 2)⁻¹ * ∫ x, ⟪g, sampleAvg x - xStar μ⟫_ℝ *
          (∑ i : Fin n, quadForm A (x i - sampleAvg x)) ∂sampleLaw μ n -
        ((n : ℝ) ^ 2)⁻¹ * centeredInnerQuadFormIntegral μ g A| ≤
        C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  let CA : ℝ := ∑ a : Fin d, ∑ b : Fin d, |A a b|
  have hCA : 0 ≤ CA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨C3, hC3_nn, hC3⟩ := moments_bound_upTo8 (k := 3) (by omega) (by omega) μ hμ
  refine ⟨‖g‖ * CA * C3, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hint_ij : ∀ i j : Fin n,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ⟪g, x i - xStar μ⟫_ℝ * quadForm A (x j - xStar μ)) (sampleLaw μ n) := fun i j ↦ by
    refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 3 ≤ 8)
      ((continuous_const.inner ((continuous_apply i).sub continuous_const)).mul
        ((continuous_quadForm A).comp ((continuous_apply j).sub continuous_const)))
      (C := ‖g‖ * CA) fun x ↦ ?_
    have hi : |⟪g, x i - xStar μ⟫_ℝ| ≤
        ‖g‖ * (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) :=
      (abs_real_inner_le_norm g (x i - xStar μ)).trans
        (mul_le_mul_of_nonneg_left (norm_eval_sub_xStar_le_sum μ x i) (norm_nonneg g))
    have hj : |quadForm A (x j - xStar μ)| ≤
        CA * (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) ^ 2 :=
      (abs_quadForm_le_sum_abs_mul_norm_sq A (x j - xStar μ)).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_eval_sub_xStar_le_sum μ x j) 2) hCA)
    rw [abs_mul]
    exact (mul_le_mul hi hj (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hexp1 : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ⟪g, sampleAvg x - xStar μ⟫_ℝ * ∑ j : Fin n, quadForm A (x j - xStar μ)) =
      fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        ⟪g, x i - xStar μ⟫_ℝ * quadForm A (x j - xStar μ) := by
    funext x
    rw [sampleAvg_sub_xStar_eq hn μ x, inner_smul_right, inner_sum, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hint_first : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ⟪g, sampleAvg x - xStar μ⟫_ℝ * ∑ j : Fin n, quadForm A (x j - xStar μ))
      (sampleLaw μ n) := by
    rw [hexp1]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j).const_mul _
  have hint_second : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ⟪g, sampleAvg x - xStar μ⟫_ℝ * quadForm A (sampleAvg x - xStar μ))
      (sampleLaw μ n) := by
    refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 3 ≤ 8)
      ((continuous_const.inner (continuous_sampleAvg.sub continuous_const)).mul
        ((continuous_quadForm A).comp (continuous_sampleAvg.sub continuous_const)))
      (C := ‖g‖ * CA) fun x ↦ ?_
    have h1 : |⟪g, sampleAvg x - xStar μ⟫_ℝ| ≤
        ‖g‖ * (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) :=
      (abs_real_inner_le_norm g (sampleAvg x - xStar μ)).trans
        (mul_le_mul_of_nonneg_left (norm_sampleAvg_sub_xStar_le_sum μ x) (norm_nonneg g))
    have h2 : |quadForm A (sampleAvg x - xStar μ)| ≤
        CA * (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) ^ 2 :=
      (abs_quadForm_le_sum_abs_mul_norm_sq A (sampleAvg x - xStar μ)).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) 2) hCA)
    rw [abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hI1 : ∫ x, ⟪g, sampleAvg x - xStar μ⟫_ℝ *
      (∑ j : Fin n, quadForm A (x j - xStar μ)) ∂sampleLaw μ n =
      centeredInnerQuadFormIntegral μ g A := by
    rw [hexp1, integral_const_mul, integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j)]
    simp_rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_ij _ j)]
    rw [sum_pair_sampleLaw_integral_eq μ
      (fun z ↦ ⟪g, z - xStar μ⟫_ℝ) (fun z ↦ quadForm A (z - xStar μ)),
      integral_inner_sub_xStar_eq_zero μ hμ g, zero_mul, mul_zero, zero_add, sub_zero,
      ← centeredInnerQuadFormIntegral_def]
    field_simp [hn0]
  have hsplit : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ⟪g, sampleAvg x - xStar μ⟫_ℝ * ∑ i : Fin n, quadForm A (x i - sampleAvg x)) =
      fun x ↦ ⟪g, sampleAvg x - xStar μ⟫_ℝ * ∑ j : Fin n, quadForm A (x j - xStar μ) -
        (n : ℝ) * (⟪g, sampleAvg x - xStar μ⟫_ℝ * quadForm A (sampleAvg x - xStar μ)) := by
    funext x
    rw [sum_quadForm_sub_sampleAvg_eq hn A hA x (xStar μ)]
    ring
  rw [hsplit, integral_sub hint_first (hint_second.const_mul _), integral_const_mul, hI1]
  have hcancel : ((n : ℝ) ^ 2)⁻¹ *
      (centeredInnerQuadFormIntegral μ g A -
        (n : ℝ) * ∫ x, ⟪g, sampleAvg x - xStar μ⟫_ℝ *
          quadForm A (sampleAvg x - xStar μ) ∂sampleLaw μ n) -
      ((n : ℝ) ^ 2)⁻¹ * centeredInnerQuadFormIntegral μ g A =
      -((n : ℝ)⁻¹ * ∫ x, ⟪g, sampleAvg x - xStar μ⟫_ℝ *
        quadForm A (sampleAvg x - xStar μ) ∂sampleLaw μ n) := by
    field_simp [hn0]; ring
  rw [hcancel, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hint_avg3 :=
    integrable_norm_sampleAvg_sub_xStar_pow_of_upTo8 (n := n) hμ (k := 3) (by omega)
  have hI2 : |∫ x, ⟪g, sampleAvg x - xStar μ⟫_ℝ *
      quadForm A (sampleAvg x - xStar μ) ∂sampleLaw μ n| ≤
      ‖g‖ * CA * (C3 / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hmono := integral_mono hint_second.norm (hint_avg3.const_mul (‖g‖ * CA)) fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_real_inner_le_norm g (sampleAvg x - xStar μ)
      have h2 := abs_quadForm_le_sum_abs_mul_norm_sq A (sampleAvg x - xStar μ)
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [integral_const_mul] at hmono
    have havg3 : ∫ x, ‖sampleAvg x - xStar μ‖ ^ 3 ∂sampleLaw μ n ≤
        C3 / (n : ℝ) ^ ((3 : ℝ) / 2) := by
      simpa only [Nat.cast_ofNat] using (hC3 n hn ⟨0, hn⟩).2.2
    exact hmono.trans (mul_le_mul_of_nonneg_left havg3 (by positivity))
  have hrpow : (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ ((5 : ℝ) / 2) := by
    calc (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + (3 : ℝ) / 2) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ ((5 : ℝ) / 2) := by norm_num
  calc (n : ℝ)⁻¹ * |∫ x, ⟪g, sampleAvg x - xStar μ⟫_ℝ *
          quadForm A (sampleAvg x - xStar μ) ∂sampleLaw μ n|
      ≤ (n : ℝ)⁻¹ * (‖g‖ * CA * (C3 / (n : ℝ) ^ ((3 : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left hI2 (inv_nonneg.mpr hn_pos.le)
    _ = ‖g‖ * CA * C3 / ((n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by ring
    _ = ‖g‖ * CA * C3 / (n : ℝ) ^ ((5 : ℝ) / 2) := by rw [hrpow]

/-- Asymptotic $O(n^{-3})$ approximation of the rescaled expectation coupling a centered
sample-average inner product and an empirical trilinear form sum:
$n^{-2} \mathbb{E}[\langle \mathbf{g}, \bar{\mathbf{x}} - \mathbf{x}^* \rangle
\sum_{i=1}^n T[\mathbf{x}_i - \bar{\mathbf{x}}, \mathbf{x}_i - \bar{\mathbf{x}},
\bar{\mathbf{x}} - \mathbf{x}^*]] =
n^{-2} \sum_{e,a,b,c} g^e (M_2)^{ec} T_{abc} (M_2)^{ab} + O(n^{-3})$. -/
theorem sampleAvg_inner_mul_empirical_thirdForm_approx {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (g : EuclideanSpace ℝ (Fin d))
    (T : Fin d → Fin d → Fin d → ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |((n : ℝ) ^ 2)⁻¹ * ∫ x, ⟪g, sampleAvg x - xStar μ⟫_ℝ *
          (∑ i : Fin n, thirdForm T (x i - sampleAvg x) (x i - sampleAvg x)
            (sampleAvg x - xStar μ)) ∂sampleLaw μ n -
        ((n : ℝ) ^ 2)⁻¹ * contractedThirdScalar μ g T| ≤
        C / (n : ℝ) ^ 3 := by
  let R : Fin d → Fin d → Fin d → Fin d → ℝ := fun e a b c ↦
    moment4Tensor μ e c a b - moment2Matrix μ e c * moment2Matrix μ a b
  obtain ⟨C4, hC4_nn, hC4⟩ := moments_bound_upTo8 (k := 4) (by omega) (by omega) μ hμ
  let C : ℝ :=
    (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |g e * T a b c * R e a b c|) +
    (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |g e * T a b c|) * C4
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        |g e * T a b c * R e a b c| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h2 : 0 ≤ ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |g e * T a b c| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [C]; positivity
  refine ⟨C, hC_nn, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  let f : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun a b z ↦ (z a - xStar μ a) * (z b - xStar μ b)
  have hf_cont : ∀ a b : Fin d, Continuous (f a b) := fun a b ↦
    (((EuclideanSpace.proj a).continuous.sub continuous_const).mul
      ((EuclideanSpace.proj b).continuous.sub continuous_const))
  have hf_le : ∀ (a b : Fin d) (z : EuclideanSpace ℝ (Fin d)),
      |f a b z| ≤ 1 * ‖z - xStar μ‖ ^ 2 := fun a b z ↦ by
    dsimp only [f]
    rw [one_mul, abs_mul, sq]
    exact mul_le_mul (abs_coord_le_norm (z - xStar μ) a) (abs_coord_le_norm (z - xStar μ) b)
      (abs_nonneg _) (norm_nonneg _)
  have hpair := fun e a b c : Fin d ↦
    integral_sampleAvg_coord_mul_sum_eval hn μ hμ e c (hf_cont a b) zero_le_one (hf_le a b)
  have hint_tail : ∀ e a b c : Fin d,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
          ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b))) (sampleLaw μ n) :=
    fun e a b c ↦ by
      refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 4 ≤ 8)
        (((((EuclideanSpace.proj e).continuous.comp continuous_sampleAvg).sub continuous_const).mul
          (((EuclideanSpace.proj c).continuous.comp continuous_sampleAvg).sub continuous_const)).mul
          ((((EuclideanSpace.proj a).continuous.comp continuous_sampleAvg).sub continuous_const).mul
            (((EuclideanSpace.proj b).continuous.comp continuous_sampleAvg).sub continuous_const)))
        (C := 1) fun x ↦ ?_
      let S : ℝ := ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖
      have hS0 : 0 ≤ S := by positivity
      have hcoord : ∀ u : Fin d, |sampleAvg x u - xStar μ u| ≤ S := fun u ↦
        (abs_coord_le_norm (sampleAvg x - xStar μ) u).trans (norm_sampleAvg_sub_xStar_le_sum μ x)
      rw [one_mul, abs_mul, abs_mul, abs_mul]
      exact (mul_le_mul
        (mul_le_mul (hcoord e) (hcoord c) (abs_nonneg _) hS0)
        (mul_le_mul (hcoord a) (hcoord b) (abs_nonneg _) hS0)
        (by positivity) (by positivity)).trans_eq (by ring)
  have hint_term : ∀ e a b c : Fin d,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        g e * T a b c *
          ((sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
            ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b)))
        (sampleLaw μ n) := fun e a b c ↦ by
    have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        g e * T a b c *
          ((sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
            ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b))) =
        fun x ↦ g e * T a b c *
          ((sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
              ∑ i : Fin n, f a b (x i) -
            (n : ℝ) * ((sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
              ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)))) := by
      funext x
      rw [sum_mul_sub_sampleAvg_eq hn x (xStar μ) a b]
      dsimp only [f]; ring
    rw [hrew]
    exact ((hpair e a b c).1.sub ((hint_tail e a b c).const_mul (n : ℝ))).const_mul (g e * T a b c)
  have hexp : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ⟪g, sampleAvg x - xStar μ⟫_ℝ *
        ∑ i : Fin n, thirdForm T (x i - sampleAvg x) (x i - sampleAvg x)
          (sampleAvg x - xStar μ)) =
      fun x ↦ ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        g e * T a b c *
          ((sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
            ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b)) := by
    funext x
    rw [inner_eq_sum_mul]
    simp_rw [thirdForm_def, PiLp.sub_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hswap : (∑ i : Fin n, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        T a b c * (x i a - sampleAvg x a) * (x i b - sampleAvg x b) *
          (sampleAvg x c - xStar μ c)) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ i : Fin n,
          T a b c * (x i a - sampleAvg x a) * (x i b - sampleAvg x b) *
            (sampleAvg x c - xStar μ c) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm_int : ∀ e a b c : Fin d,
      (∫ x, g e * T a b c *
          ((sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
            ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b)) ∂sampleLaw μ n) =
        g e * moment2Matrix μ e c * T a b c * moment2Matrix μ a b +
          (n : ℝ)⁻¹ * (g e * T a b c * R e a b c) -
          (n : ℝ) * (g e * T a b c *
            ∫ x, (sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
              ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) ∂sampleLaw μ n) := by
    intro e a b c
    have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        g e * T a b c *
          ((sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
            ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b))) =
        fun x ↦ g e * T a b c *
          ((sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
              ∑ i : Fin n, f a b (x i) -
            (n : ℝ) * ((sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
              ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)))) := by
      funext x
      rw [sum_mul_sub_sampleAvg_eq hn x (xStar μ) a b]
      dsimp only [f]; ring
    rw [hrew, integral_const_mul, integral_sub (hpair e a b c).1 ((hint_tail e a b c).const_mul _),
      integral_const_mul, (hpair e a b c).2]
    have hf_eq : ∫ z, f a b z ∂μ = moment2Matrix μ a b := by
      dsimp only [f]; rw [moment2Matrix_apply]
    have hm4_eq : ∫ z, (z e - xStar μ e) * (z c - xStar μ c) * f a b z ∂μ =
        moment4Tensor μ e c a b := by
      dsimp only [f]; rw [moment4Tensor_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
    rw [hf_eq, hm4_eq]
    dsimp only [R]; ring
  have htotal : (∫ x, ⟪g, sampleAvg x - xStar μ⟫_ℝ *
      (∑ i : Fin n, thirdForm T (x i - sampleAvg x) (x i - sampleAvg x)
        (sampleAvg x - xStar μ)) ∂sampleLaw μ n) - contractedThirdScalar μ g T =
      (n : ℝ)⁻¹ * (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          g e * T a b c * R e a b c) -
        (n : ℝ) * (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          g e * T a b c *
            ∫ x, (sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
              ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b))
              ∂sampleLaw μ n) := by
    rw [hexp, integral_finsetSum Finset.univ
      (fun e _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦
          integrable_finsetSum Finset.univ fun c _ ↦ hint_term e a b c)]
    simp_rw [integral_finsetSum Finset.univ
        (fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
          integrable_finsetSum Finset.univ fun c _ ↦ hint_term _ a b c),
      integral_finsetSum Finset.univ
        (fun b _ ↦ integrable_finsetSum Finset.univ fun c _ ↦ hint_term _ _ b c),
      integral_finsetSum Finset.univ (fun c _ ↦ hint_term _ _ _ c),
      hterm_int, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← contractedThirdScalar_def]
    ring
  have havg4 := integral_sampleAvg_sub_xStar_pow_four_le hn hC4
  have hint_avg4 :=
    integrable_norm_sampleAvg_sub_xStar_pow_of_upTo8 (n := n) hμ (k := 4) (by omega)
  have htail_bound : ∀ e a b c : Fin d,
      |∫ x, (sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
          ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) ∂sampleLaw μ n| ≤
        C4 / (n : ℝ) ^ 2 := fun e a b c ↦ by
    refine (abs_integral_le_integral_abs).trans ?_
    have hmono := integral_mono (hint_tail e a b c).norm hint_avg4 fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have h1 := mul_le_mul (abs_coord_le_norm (sampleAvg x - xStar μ) e)
        (abs_coord_le_norm (sampleAvg x - xStar μ) c) (abs_nonneg _) (norm_nonneg _)
      have h2 := mul_le_mul (abs_coord_le_norm (sampleAvg x - xStar μ) a)
        (abs_coord_le_norm (sampleAvg x - xStar μ) b) (abs_nonneg _) (norm_nonneg _)
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
    exact hmono.trans havg4
  have hsum1_bound : |(n : ℝ)⁻¹ * ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      g e * T a b c * R e a b c| ≤
      (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        |g e * T a b c * R e a b c|) / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun e _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun b _ ↦ Finset.abs_sum_le_sum_abs _ _)))
  have hsum2_bound : |(n : ℝ) * ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      g e * T a b c *
        ∫ x, (sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
          ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) ∂sampleLaw μ n| ≤
      (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |g e * T a b c|) * C4 / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg hn_pos.le]
    have hinner : |∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        g e * T a b c *
          ∫ x, (sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
            ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) ∂sampleLaw μ n| ≤
        (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |g e * T a b c|) *
          (C4 / (n : ℝ) ^ 2) := by
      calc |∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
              g e * T a b c *
                ∫ x, (sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
                  ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) ∂sampleLaw μ n|
          ≤ ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
              |g e * T a b c *
                ∫ x, (sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
                  ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) ∂sampleLaw μ n| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun e _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun b _ ↦ Finset.abs_sum_le_sum_abs _ _)))
        _ ≤ ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
              |g e * T a b c| * (C4 / (n : ℝ) ^ 2) :=
            Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun a _ ↦
              Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (htail_bound e a b c) (abs_nonneg _)
        _ = (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |g e * T a b c|) *
              (C4 / (n : ℝ) ^ 2) := by
            simp_rw [← Finset.sum_mul]
    calc (n : ℝ) * |∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            g e * T a b c *
              ∫ x, (sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
                ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) ∂sampleLaw μ n|
        ≤ (n : ℝ) * ((∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |g e * T a b c|) *
            (C4 / (n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hinner hn_pos.le
      _ = (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |g e * T a b c|) *
            C4 / (n : ℝ) := by field_simp [hn0]
  rw [← mul_sub, htotal, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹)]
  have hdiff_bound : |(n : ℝ)⁻¹ * (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        g e * T a b c * R e a b c) -
      (n : ℝ) * (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        g e * T a b c *
          ∫ x, (sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
            ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) ∂sampleLaw μ n)| ≤
      C / (n : ℝ) := by
    have htri := abs_sub
      ((n : ℝ)⁻¹ * ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        g e * T a b c * R e a b c)
      ((n : ℝ) * ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        g e * T a b c *
          ∫ x, (sampleAvg x e - xStar μ e) * (sampleAvg x c - xStar μ c) *
            ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) ∂sampleLaw μ n)
    calc _ ≤ (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
              |g e * T a b c * R e a b c|) / (n : ℝ) +
            (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |g e * T a b c|) *
              C4 / (n : ℝ) := by linarith
      _ = C / (n : ℝ) := by dsimp only [C]; rw [add_div]
  calc ((n : ℝ) ^ 2)⁻¹ * _
      ≤ ((n : ℝ) ^ 2)⁻¹ * (C / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiff_bound (by positivity)
    _ = C / (n : ℝ) ^ 3 := by field_simp [hn0]

end Papers.arxiv_2208_07996
