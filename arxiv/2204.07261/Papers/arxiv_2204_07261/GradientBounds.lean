module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Cont, Alain Rossier, RenYuan Xu,
   "Convergence and Implicit Regularization Properties of Gradient Descent for Deep Residual
   Networks", arXiv:2204.07261 (v1), https://arxiv.org/abs/2204.07261. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07261.ForwardBackward

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Gradient Norm Lower Bounds and Linearized Forward Comparison

Lower bounds on backward Jacobian products, the first-layer gradient Frobenius norm, linearized
forward state error, and the full parameter gradient norm of the empirical MSE loss.

## Main declarations

- `Papers.arxiv_2204_07261.norm_backpropSens_ge`: reverse-product lower bound on the
  backpropagation sensitivity norm.
- `Papers.arxiv_2204_07261.norm_grad_firstLayer_mseLoss_sq_ge`: lower bound on the squared
  Frobenius norm of the first-layer MSE gradient.
- `Papers.arxiv_2204_07261.linearForwardMat`,
  `Papers.arxiv_2204_07261.norm_linearForwardMat_mulVec_ge`,
  `Papers.arxiv_2204_07261.norm_hiddenState_sub_linearForwardMat_le`: linearized forward flow
  matrix, its reverse norm bound, and its perturbation bound against the nonlinear hidden state.
- `Papers.arxiv_2204_07261.norm_grad_mseLoss_sq_ge`: lower bound on the squared Euclidean norm
  of the full MSE gradient.

## Source correspondence

Corresponds to `arXiv:2204.07261v1`:
- `sec/3_results.tex`: Lemma `\ref{lemma:gradient-lower}` (`norm_grad_firstLayer_mseLoss_sq_ge`)
  and Lemma `\ref{lemma:lower-bound-grad}` (`norm_grad_mseLoss_sq_ge`). Note that
  `norm_grad_mseLoss_sq_ge` establishes `\ref{lemma:lower-bound-grad}` in strictly stronger
  generality without needing the neighbouring-layer weight-difference bound.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped Gradient Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2204_07261

/-! ### 1. Elementary Exponential, Matrix, and Gram-Matrix Helpers -/

private lemma gram_inner_sum_ge {N d : ℕ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    (7 / 8 : ℝ) * ∑ i : Fin N, ‖w i‖ ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N,
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (x i) (x j) *
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w i) (w j) := by
  by_cases hN : N = 0
  · subst hN; simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hexp_le : Real.exp (-4 * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrow : ∀ i : Fin N, ‖w i‖ ^ 2 - (8 * (N : ℝ))⁻¹ * ∑ j : Fin N, ‖w i‖ * ‖w j‖ ≤
      ∑ j : Fin N, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (x i) (x j) *
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w i) (w j) := fun i ↦ by
    have hsplit : ∑ j : Fin N, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (x i) (x j) *
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w i) (w j) = ‖w i‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase i, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (x i) (x j) *
            @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w i) (w j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; congr 1
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hdata.norm_x i, one_pow, one_mul]
    have hoff : ∀ j ∈ Finset.univ.erase i, -((8 * (N : ℝ))⁻¹ * (‖w i‖ * ‖w j‖)) ≤
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (x i) (x j) *
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w i) (w j) := fun j hj ↦ by
      have hxi := (hdata.inner_le i j (Finset.mem_erase.mp hj).1.symm).trans
        (mul_le_of_le_one_right (by positivity) hexp_le)
      exact neg_le_of_abs_le ((abs_mul _ _).trans_le
        (mul_le_mul hxi (abs_real_inner_le_norm (w i) (w j)) (abs_nonneg _) (by positivity)))
    have hsub : ∑ j ∈ Finset.univ.erase i, (8 * (N : ℝ))⁻¹ * (‖w i‖ * ‖w j‖) ≤
        ∑ j : Fin N, (8 * (N : ℝ))⁻¹ * (‖w i‖ * ‖w j‖) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
    have hsum_off : -((8 * (N : ℝ))⁻¹ * ∑ j : Fin N, ‖w i‖ * ‖w j‖) ≤
        ∑ j ∈ Finset.univ.erase i, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (x i) (x j) *
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w i) (w j) := by
      rw [Finset.mul_sum]; refine (neg_le_neg hsub).trans ?_
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum hoff
    linarith [hsplit, hsum_off]
  have hsum_rows : ∑ i : Fin N, ‖w i‖ ^ 2 -
      (8 * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ‖w i‖ * ‖w j‖ ≤
      ∑ i : Fin N, ∑ j : Fin N, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (x i) (x j) *
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w i) (w j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun i _ ↦ hrow i
  have hcs : ∑ i : Fin N, ∑ j : Fin N, ‖w i‖ * ‖w j‖ ≤ (N : ℝ) * ∑ i : Fin N, ‖w i‖ ^ 2 := by
    have hfac : ∑ i : Fin N, ∑ j : Fin N, ‖w i‖ * ‖w j‖ = (∑ i : Fin N, ‖w i‖) ^ 2 := by
      rw [pow_two, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hfac]; simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin N ↦ ‖w i‖)
  have hc : (8 * (N : ℝ))⁻¹ * (N : ℝ) = (1 / 8 : ℝ) := by field_simp [hNpos.ne']
  have hmul : (8 * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ‖w i‖ * ‖w j‖ ≤
      (1 / 8 : ℝ) * ∑ i : Fin N, ‖w i‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by rw [← mul_assoc, hc])
  linarith

private lemma exp_neg_sub_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht5 : t ≤ 1 / 5) :
    Real.exp (-t - (5 / 8 : ℝ) * t ^ 2) ≤ 1 - t := by
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ t + (5 / 8 : ℝ) * t ^ 2 by positivity) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
    Nat.cast_one, div_one, pow_one] at hsum
  have hexp_poly : 1 + (t + (5 / 8 : ℝ) * t ^ 2) + (t + (5 / 8 : ℝ) * t ^ 2) ^ 2 / 2 ≤
      Real.exp (t + (5 / 8 : ℝ) * t ^ 2) := by norm_num at hsum; linarith
  have hinner : 0 ≤ 1 / 8 - 1 / 2 * t - 55 / 128 * t ^ 2 - 25 / 128 * t ^ 3 := by
    have : 55 / 128 * t ^ 2 ≤ 11 / 640 := by nlinarith
    have : 25 / 128 * t ^ 3 ≤ 1 / 640 := by nlinarith [sq_nonneg t]
    linarith
  have hprod_one : 1 ≤
      (1 - t) * (1 + (t + (5 / 8 : ℝ) * t ^ 2) + (t + (5 / 8 : ℝ) * t ^ 2) ^ 2 / 2) := by
    nlinarith [mul_nonneg (sq_nonneg t) hinner]
  rw [show -t - (5 / 8 : ℝ) * t ^ 2 = -(t + (5 / 8 : ℝ) * t ^ 2) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    (hprod_one.trans (mul_le_mul_of_nonneg_left hexp_poly (by linarith)))

private lemma one_sub_div_pow_ge_exp {L : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hL5 : 5 * c₀ ≤ L) (hL4 : 4 * c₀ ^ 2 ≤ L) :
    (11 / 16 : ℝ) * Real.exp (-2 * c₀) ≤ (1 - c₀ / L) ^ (2 * (L - 1)) := by
  have hLr : (0 : ℝ) < L := by linarith
  set t : ℝ := c₀ / L
  have ht0 : 0 ≤ t := div_nonneg hc₀.le hLr.le
  have ht5 : t ≤ 1 / 5 := (div_le_iff₀ hLr).mpr (by linarith)
  have hpow_le : (1 - t) ^ (2 * L) ≤ (1 - t) ^ (2 * (L - 1)) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have hexp_pow : Real.exp (-2 * c₀ - (5 / 4 : ℝ) * (c₀ ^ 2 / L)) ≤ (1 - t) ^ (2 * L) := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_sub_le_one_sub ht0 ht5) (2 * L)
    refine (Eq.le ?_).trans h1
    rw [← Real.exp_nat_mul]; congr 1; dsimp only [t]; push_cast; field_simp [hLr.ne']; ring
  have hquad : c₀ ^ 2 / (L : ℝ) ≤ 1 / 4 := (div_le_iff₀ hLr).mpr (by linarith)
  have hexp_ge : Real.exp (-5 / 16 : ℝ) * Real.exp (-2 * c₀) ≤
      Real.exp (-2 * c₀ - (5 / 4 : ℝ) * (c₀ ^ 2 / L)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h11 : (11 / 16 : ℝ) ≤ Real.exp (-5 / 16 : ℝ) := by
    linarith [Real.add_one_le_exp (-5 / 16 : ℝ)]
  exact (mul_le_mul_of_nonneg_right h11 (Real.exp_pos _).le).trans ((hexp_ge.trans hexp_pow).trans
    hpow_le)

private lemma abs_sigma_sub_self_le_half_sq {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ) (z : ℝ) :
    |σ z - z| ≤ (1 / 2 : ℝ) * z ^ 2 := by
  have hd : Differentiable ℝ σ := hσ.contDiff.differentiable (by norm_num)
  let g : ℝ → ℝ → ℝ := fun s t ↦ (1 / 2 : ℝ) * t ^ 2 + s * (σ t - t)
  have hg_deriv : ∀ s t : ℝ, HasDerivAt (g s) (t + s * (deriv σ t - 1)) t := fun s t ↦ by
    have hsq : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) t t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring
    exact hsq.add (((hd t).hasDerivAt.sub (hasDerivAt_id t)).const_mul s)
  have hbd_s : ∀ s : ℝ, |s| ≤ 1 → 0 ≤ g s z := fun s hs ↦ by
    have hdiff : Differentiable ℝ (g s) := fun t ↦ (hg_deriv s t).differentiableAt
    have hprod : ∀ t : ℝ, |s * (deriv σ t - 1)| ≤ |t| := fun t ↦
      (abs_mul s _).trans_le ((mul_le_mul hs (hσ.abs_deriv_sub_one_le t) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _))
    have hg0 : g s 0 = 0 := by simp [g, hσ.map_zero]
    rcases le_total 0 z with hz | hz
    · refine hg0 ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn (fun t ht ↦ ?_) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hz hz
      rw [interior_Ici] at ht; rw [(hg_deriv s t).deriv]
      linarith [(abs_le.mp ((hprod t).trans_eq (abs_of_pos ht))).1]
    · refine hg0 ▸ antitoneOn_of_deriv_nonpos (convex_Iic 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn (fun t ht ↦ ?_) hz (le_rfl : (0 : ℝ) ∈ Set.Iic 0) hz
      rw [interior_Iic] at ht; rw [(hg_deriv s t).deriv]
      linarith [(abs_le.mp ((hprod t).trans_eq (abs_of_neg ht))).2]
  have hp := hbd_s 1 (by norm_num); have hm := hbd_s (-1) (by norm_num)
  dsimp only [g] at hp hm; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ihs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; nlinarith

private lemma norm_sigmaCoordwise_sub_self_le {d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖sigmaCoordwise σ v - v‖ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ m : Fin d, (sigmaCoordwise σ v m - v m) ^ 2 ≤
      (1 / 4 : ℝ) * ∑ m : Fin d, ((v m) ^ 2) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sigma_sub_self_le_half_sq hσ (v m)) 2
    rw [sq_abs] at h; simpa [sigmaCoordwise_apply] using h.trans_eq (by ring)
  exact (hsum.trans (mul_le_mul_of_nonneg_left
    (sum_sq_le_sq_sum_of_nonneg Finset.univ fun m _ ↦ sq_nonneg (v m)) (by positivity))).trans_eq
    (by rw [← EuclideanSpace.real_norm_sq_eq]; ring)

private lemma abs_weightLayer_mulVec_apply_le {L d : ℕ} {c₀ : ℝ} {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ c₀ * deltaScale L) (k : Fin L)
    (v : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    |(weightLayer α k *ᵥ v.ofLp) m| ≤ c₀ * deltaScale L * ‖v‖ := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (weightLayer α k *ᵥ v.ofLp)
  have hm : |(weightLayer α k *ᵥ v.ofLp) m| ≤ ‖u‖ := by
    simpa [u, Real.norm_eq_abs] using PiLp.norm_apply_le u m
  exact hm.trans ((norm_toLp_mulVec_le (weightLayer α k) v).trans (mul_le_mul_of_nonneg_right
    ((l2OpNorm_le_frobenius _).trans ((norm_weightLayer_le_weightMaxFrobNorm α k).trans hα))
    (norm_nonneg v)))

private lemma deriv_sigma_ge_half_of_abs_le_half {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {z : ℝ} (hz : |z| ≤ 1 / 2) : (1 / 2 : ℝ) ≤ deriv σ z := by
  linarith [(abs_le.mp ((hσ.abs_deriv_sub_one_le z).trans hz)).1]

private lemma frobenius_norm_matrix_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M‖ ^ 2 = ∑ m : Fin d, ∑ n : Fin d, (M m n) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ (sq (M m n)).symm

private lemma norm_add_sq_ge_half_sub {E : Type*} [NormedAddCommGroup E] (A B : E) :
    (1 / 2 : ℝ) * ‖A‖ ^ 2 - ‖B‖ ^ 2 ≤ ‖A + B‖ ^ 2 := by
  have htri : ‖A‖ ≤ ‖A + B‖ + ‖B‖ := by simpa [add_sub_cancel_right] using norm_sub_le (A + B) B
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖A + B‖ - ‖B‖)]

private lemma sum_norm_resnetOutput_sub_sq {N L d : ℕ} (σ : ℝ → ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d) (hN : 0 < N) :
    ∑ i : Fin N, ‖resnetOutput σ (deltaScale L) α (x i) - y i‖ ^ 2 =
      2 * (N : ℝ) * mseLoss σ (deltaScale L) x y α := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mseLoss_def]
  have hsamp : ∀ i : Fin N, ‖resnetOutput σ (deltaScale L) α (x i) - y i‖ ^ 2 =
      2 * sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i)) := fun i ↦ by
    rw [sampleLoss_def, norm_sub_rev]; ring
  simp_rw [hsamp, ← Finset.mul_sum]; field_simp [hNpos.ne']

private lemma toLp_mulVec_eq_toEuclideanCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (M *ᵥ v.ofLp) = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M v := by
  ext m; simp [Matrix.mulVec, dotProduct]

private lemma l2OpNorm_deltaScale_smul_weightLayer_le {L d : ℕ} {c₀ : ℝ} {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ c₀ * deltaScale L) (j : Fin L) :
    l2OpNorm (deltaScale L • weightLayer α j) ≤ c₀ / L := by
  have hLpos : 0 < L := Nat.pos_of_ne_zero (Fin.pos j).ne'
  rw [l2OpNorm_smul, abs_of_nonneg (deltaScale_nonneg L)]
  have hw := (l2OpNorm_le_frobenius _).trans ((norm_weightLayer_le_weightMaxFrobNorm α j).trans hα)
  exact (mul_le_mul_of_nonneg_left hw (deltaScale_nonneg L)).trans_eq (by
    rw [show deltaScale L * (c₀ * deltaScale L) = c₀ * deltaScale L ^ 2 by ring,
      deltaScale_sq hLpos, div_eq_mul_inv])

/-! ### 2. Backward Product Lower Bound (`jacobianMat` transpose) -/

private lemma norm_toLp_jacobianMat_transpose_mulVec_ge {L d : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hL5 : 5 * c₀ ≤ L)
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c₀ * deltaScale L)
    (x v : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (1 - c₀ / L) ^ (L - k) * ‖v‖ ≤
      ‖WithLp.toLp 2 ((jacobianMat σ (deltaScale L) α x k)ᵀ *ᵥ v.ofLp)‖ := by
  have hLpos : (0 : ℝ) < L := by linarith
  have h1c : 0 ≤ 1 - c₀ / L := by
    have : c₀ / L ≤ 1 / 5 := (div_le_iff₀ hLpos).mpr (by linarith)
    linarith
  rw [toLp_mulVec_eq_toEuclideanCLM]
  suffices haux : ∀ r k', r = L - k' → (1 - c₀ / L) ^ r * ‖v‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (jacobianMat σ (deltaScale L) α x k')ᵀ v‖ from
    haux (L - k) k rfl
  intro r
  induction r with
  | zero =>
    intro k' hr
    rw [jacobianMat_of_le _ _ _ _ (Nat.sub_eq_zero_iff_le.mp hr.symm), Matrix.transpose_one,
      map_one, one_apply_eq_self]; simp
  | succ r ih =>
    intro k' hr
    have hk' : k' < L := by omega
    rw [jacobianMat_lt _ _ _ _ hk', Matrix.transpose_mul, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    let J := layerJac σ (deltaScale L) α x ⟨k', hk'⟩
    let w := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (jacobianMat σ (deltaScale L) α x (k' + 1))ᵀ v
    have hJ_eq : Jᵀ = 1 + (J - 1)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, add_sub_cancel]
    have hJ_norm : l2OpNorm (J - 1)ᵀ ≤ c₀ / L := by
      rw [l2OpNorm_transpose]; exact l2OpNorm_layerJac_sub_one_le hσ hα x ⟨k', hk'⟩
    have hstep := norm_one_add_toEuclideanCLM_ge (J - 1)ᵀ w
    rw [← l2OpNorm_def, ← hJ_eq] at hstep
    calc
      (1 - c₀ / L) ^ (r + 1) * ‖v‖ = (1 - c₀ / L) * ((1 - c₀ / L) ^ r * ‖v‖) := by
        rw [pow_succ']; ring
      _ ≤ (1 - c₀ / L) * ‖w‖ := mul_le_mul_of_nonneg_left (ih (k' + 1) (by omega)) h1c
      _ ≤ _ := (mul_le_mul_of_nonneg_right (sub_le_sub_left hJ_norm 1) (norm_nonneg w)).trans hstep

/-- Lower bound on the backpropagation sensitivity norm via reverse Jacobian products:
`(1 - c₀ / L) ^ (L - k) * ‖ŷ - y‖ ≤ ‖backpropSens σ (deltaScale L) α x y k‖`. -/
theorem norm_backpropSens_ge {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hL5 : 5 * c₀ ≤ L) {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ c₀ * deltaScale L) (x y : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (1 - c₀ / L) ^ (L - k) * ‖resnetOutput σ (deltaScale L) α x - y‖ ≤
      ‖backpropSens σ (deltaScale L) α x y k‖ :=
  (backpropSens_def _ _ _ _ _ _).symm ▸ norm_toLp_jacobianMat_transpose_mulVec_ge hσ hc₀ hL5 hα x
    (resnetOutput σ (deltaScale L) α x - y) k

/-! ### 3. Linearized Forward Flow -/

/-- Input-independent linearized forward matrix `P_k = ∏_{j < k} (I_d + δ α_j)` (`P_0 = I_d`). -/
def linearForwardMat (L d : ℕ) (δ : ℝ) (α : ParamSpace L d) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | j + 1 => if hj : j < L then (1 + δ • weightLayer α ⟨j, hj⟩) * linearForwardMat L d δ α j
      else linearForwardMat L d δ α j

/-- Base case `linearForwardMat L d δ α 0 = 1`. -/
@[simp]
theorem linearForwardMat_zero (L d : ℕ) (δ : ℝ) (α : ParamSpace L d) :
    linearForwardMat L d δ α 0 = 1 := by rfl

/-- One-step recurrence for `linearForwardMat` when `j < L`. -/
theorem linearForwardMat_succ (L d : ℕ) (δ : ℝ) (α : ParamSpace L d) {j : ℕ} (hj : j < L) :
    linearForwardMat L d δ α (j + 1) =
      (1 + δ • weightLayer α ⟨j, hj⟩) * linearForwardMat L d δ α j := by simp [linearForwardMat, hj]

/-- Reverse norm lower bound on the linearized forward transition matrix for `k ≤ L`:
`(1 - c₀ / L) ^ k * ‖v‖ ≤ ‖WithLp.toLp 2 (linearForwardMat L d (deltaScale L) α k *ᵥ v.ofLp)‖`. -/
theorem norm_linearForwardMat_mulVec_ge {L d : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hL5 : 5 * c₀ ≤ L)
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c₀ * deltaScale L)
    (v : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ L) :
    (1 - c₀ / L) ^ k * ‖v‖ ≤
      ‖WithLp.toLp 2 (linearForwardMat L d (deltaScale L) α k *ᵥ v.ofLp)‖ := by
  have hLr : (0 : ℝ) < L := by linarith
  have h1c : 0 ≤ 1 - c₀ / L := by
    have : c₀ / L ≤ 1 / 5 := (div_le_iff₀ hLr).mpr (by linarith)
    linarith
  rw [toLp_mulVec_eq_toEuclideanCLM]
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < L := hk
    rw [linearForwardMat_succ L d (deltaScale L) α hlt, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    let w := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (linearForwardMat L d (deltaScale L) α k) v
    have hstep := norm_one_add_toEuclideanCLM_ge (deltaScale L • weightLayer α ⟨k, hlt⟩) w
    rw [← l2OpNorm_def] at hstep
    calc
      (1 - c₀ / L) ^ (k + 1) * ‖v‖ = (1 - c₀ / L) * ((1 - c₀ / L) ^ k * ‖v‖) := by
        rw [pow_succ']; ring
      _ ≤ (1 - c₀ / L) * ‖w‖ := mul_le_mul_of_nonneg_left (ih hlt.le) h1c
      _ ≤ _ := (mul_le_mul_of_nonneg_right
          (sub_le_sub_left (l2OpNorm_deltaScale_smul_weightLayer_le hα ⟨k, hlt⟩) 1)
          (norm_nonneg w)).trans hstep

/-- Nonlinear vs linearized hidden-state error bound: for `k ≤ L` and `‖x₀‖ ≤ 1`,
`‖h_k(x₀) - P_k x₀‖ ≤ (1 / 2) c₀² exp (2 c₀) δ_L`. -/
theorem norm_hiddenState_sub_linearForwardMat_le {L d : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hL5 : 5 * c₀ ≤ L)
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c₀ * deltaScale L)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ‖x₀‖ ≤ 1) {k : ℕ} (hk : k ≤ L) :
    ‖hiddenState σ (deltaScale L) α x₀ k -
        WithLp.toLp 2 (linearForwardMat L d (deltaScale L) α k *ᵥ x₀.ofLp)‖ ≤
      (1 / 2 : ℝ) * c₀ ^ 2 * Real.exp (2 * c₀) * deltaScale L := by
  have hLpos : 0 < L := Nat.cast_pos.mp (by linarith : (0 : ℝ) < L)
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
  let u : ℝ := 1 + c₀ / L
  let C : ℝ := (1 / 2 : ℝ) * c₀ ^ 2 * (L : ℝ)⁻¹ * deltaScale L
  have hu1 : 1 ≤ u := le_add_of_nonneg_right (div_nonneg hc₀.le hLr.le)
  have hδ0 := deltaScale_nonneg L
  have hC0 : 0 ≤ C := by dsimp [C]; exact mul_nonneg (by positivity) hδ0
  have hind : ∀ j ≤ L, ‖hiddenState σ (deltaScale L) α x₀ j -
      WithLp.toLp 2 (linearForwardMat L d (deltaScale L) α j *ᵥ x₀.ofLp)‖ ≤
      (j : ℝ) * u ^ (2 * j) * C := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hjlt : j < L := hj
      let h_j := hiddenState σ (deltaScale L) α x₀ j
      let e_j := h_j - WithLp.toLp 2 (linearForwardMat L d (deltaScale L) α j *ᵥ x₀.ofLp)
      let z_j := WithLp.toLp 2 (weightLayer α ⟨j, hjlt⟩ *ᵥ h_j.ofLp)
      have he_eq : hiddenState σ (deltaScale L) α x₀ (j + 1) -
          WithLp.toLp 2 (linearForwardMat L d (deltaScale L) α (j + 1) *ᵥ x₀.ofLp) =
          WithLp.toLp 2 ((1 + deltaScale L • weightLayer α ⟨j, hjlt⟩) *ᵥ e_j.ofLp) +
            deltaScale L • (sigmaCoordwise σ z_j - z_j) := by
        ext m; rw [hiddenState_succ _ _ _ _ hjlt, linearForwardMat_succ L d (deltaScale L) α hjlt]
        simp only [e_j, z_j, h_j, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          sigmaCoordwise_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, Matrix.add_mulVec,
          Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply]; ring
      have hlin_bd : ‖WithLp.toLp 2 ((1 + deltaScale L • weightLayer α ⟨j, hjlt⟩) *ᵥ e_j.ofLp)‖ ≤
          u * ‖e_j‖ :=
        (norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ((l2OpNorm_add_le _ _).trans
          (add_le_add l2OpNorm_one_le (l2OpNorm_deltaScale_smul_weightLayer_le hα ⟨j, hjlt⟩)))
          (norm_nonneg _))
      have hz_norm : ‖z_j‖ ≤ c₀ * deltaScale L * u ^ j := by
        have h1 : ‖z_j‖ ≤ (c₀ * deltaScale L) * ‖h_j‖ := (norm_toLp_mulVec_le _ _).trans
          (mul_le_mul_of_nonneg_right ((l2OpNorm_le_frobenius _).trans
            ((norm_weightLayer_le_weightMaxFrobNorm α ⟨j, hjlt⟩).trans hα)) (norm_nonneg _))
        have h2 : ‖h_j‖ ≤ u ^ j := by
          simpa [u] using (norm_hiddenState_le_pow hσ hα x₀ hjlt.le).trans
            (mul_le_of_le_one_right (pow_nonneg (by positivity) _) hx₀)
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg hc₀.le hδ0)).trans_eq (by ring))
      have hrem_bd : ‖deltaScale L • (sigmaCoordwise σ z_j - z_j)‖ ≤ u ^ (2 * j) * C := by
        rw [norm_smul, Real.norm_of_nonneg hδ0]
        have hz_sq := pow_le_pow_left₀ (norm_nonneg _) hz_norm 2
        rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm j 2] at hz_sq
        refine (mul_le_mul_of_nonneg_left (norm_sigmaCoordwise_sub_self_le hσ z_j) hδ0).trans ?_
        exact (by gcongr : _ ≤ deltaScale L * ((1 / 2 : ℝ) *
          (c₀ ^ 2 * deltaScale L ^ 2 * u ^ (2 * j)))).trans_eq
          (by dsimp only [C]; rw [deltaScale_sq hLpos]; ring)
      have hpow1 := pow_le_pow_right₀ hu1 (show 2 * j + 1 ≤ 2 * (j + 1) by omega)
      have hpow2 := pow_le_pow_right₀ hu1 (show 2 * j ≤ 2 * (j + 1) by omega)
      have hcomb : ‖WithLp.toLp 2 ((1 + deltaScale L • weightLayer α ⟨j, hjlt⟩) *ᵥ e_j.ofLp) +
          deltaScale L • (sigmaCoordwise σ z_j - z_j)‖ ≤
          (j : ℝ) * u ^ (2 * j + 1) * C + u ^ (2 * j) * C :=
        ((norm_add_le_of_le hlin_bd hrem_bd).trans
          (add_le_add (mul_le_mul_of_nonneg_left (ih hjlt.le) (by linarith)) le_rfl)).trans_eq
          (by rw [pow_succ']; ring)
      rw [he_eq]
      exact (hcomb.trans (by gcongr : _ ≤ (j : ℝ) * u ^ (2 * (j + 1)) * C +
        u ^ (2 * (j + 1)) * C)).trans_eq (by push_cast; ring)
  have hk_le : (k : ℝ) ≤ L := Nat.cast_le.mpr hk
  have hu_pow : u ^ (2 * k) ≤ Real.exp (2 * c₀) := by
    have h1 : u ^ (2 * k) ≤ (u ^ L) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm L 2]; exact pow_le_pow_right₀ hu1 (by omega)
    exact (h1.trans (pow_le_pow_left₀ (pow_nonneg (by positivity) _)
      (pow_one_add_div_le_exp hc₀.le le_rfl) 2)).trans_eq (by rw [← Real.exp_nat_mul]; simp)
  exact ((hind k hk).trans (by gcongr : _ ≤ (L : ℝ) * Real.exp (2 * c₀) * C)).trans_eq
    (by dsimp only [C]; field_simp [hLr.ne'])

/-! ### 4. Layerwise Linearized Lower Bound, First-Layer Bound, and Full Gradient Bound -/

private lemma mul_deltaScale_mul_exp_le_half {L : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hL2 : 2 ≤ L)
    (hL_big : 272 * c₀ ^ 4 * Real.exp (8.4 * c₀) < L) :
    c₀ * deltaScale L * Real.exp c₀ ≤ 1 / 2 := by
  rw [deltaScale_of_pos (by omega)]
  rcases le_or_gt c₀ (1 / 8 : ℝ) with hc_le | hc_gt
  · have hinv : (Real.sqrt L)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ L)))
    have hexp_pos : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      rw [show (1 / 8 : ℝ) = -(-1 / 8 : ℝ) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
        (by linarith [Real.add_one_le_exp (-1 / 8 : ℝ)])
    have hexp_c := (Real.exp_le_exp.mpr hc_le).trans hexp_pos
    exact (by gcongr : c₀ * (Real.sqrt L)⁻¹ * Real.exp c₀ ≤ (1 / 8 : ℝ) * 1 * (8 / 7 : ℝ)).trans
      (by norm_num)
  · have hsq : (16 * c₀ ^ 2 * Real.exp (4.2 * c₀)) ^ 2 < L := by
      have he : Real.exp (4.2 * c₀) ^ 2 = Real.exp (8.4 * c₀) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have : 0 < c₀ ^ 4 * Real.exp (8.4 * c₀) := by positivity
      rw [mul_pow, mul_pow, he]; linarith
    have hinv := inv_anti₀ (by positivity) (Real.lt_sqrt_of_sq_lt hsq).le
    have hprod : c₀ * (16 * c₀ ^ 2 * Real.exp (4.2 * c₀))⁻¹ * Real.exp c₀ =
        (16 * c₀)⁻¹ * Real.exp (-3.2 * c₀) := by
      have hexp_sub : Real.exp c₀ * (Real.exp (4.2 * c₀))⁻¹ = Real.exp (-3.2 * c₀) := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      rw [← hexp_sub]; field_simp [hc₀.ne']
    have h16c : (16 * c₀)⁻¹ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
    have hexp_m : Real.exp (-3.2 * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc
      c₀ * (Real.sqrt L)⁻¹ * Real.exp c₀
          ≤ c₀ * (16 * c₀ ^ 2 * Real.exp (4.2 * c₀))⁻¹ * Real.exp c₀ := by gcongr
      _ = (16 * c₀)⁻¹ * Real.exp (-3.2 * c₀) := hprod
      _ ≤ (1 / 2 : ℝ) * 1 := by gcongr
      _ = 1 / 2 := mul_one _

private lemma grad_layer_decomp_norm_A_sq_ge {N L d : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hL5 : 5 * c₀ ≤ L) (hL4 : 4 * c₀ ^ 2 ≤ L)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y)
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c₀ * deltaScale L)
    (hN : 0 < N) (k : Fin L)
    (hderiv : ∀ (i : Fin N) (m : Fin d), (1 / 2 : ℝ) ≤
      deriv σ ((weightLayer α k *ᵥ (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m)) :
    (77 / 256 : ℝ) * (N : ℝ)⁻¹ * Real.exp (-2 * c₀) * (L : ℝ)⁻¹ *
        mseLoss σ (deltaScale L) x y α ≤
      ‖Matrix.of (fun m n : Fin d ↦ (deltaScale L / (N : ℝ)) * ∑ i : Fin N,
        (linearForwardMat L d (deltaScale L) α k.1 *ᵥ (x i).ofLp) n *
          (deriv σ ((weightLayer α k *ᵥ (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m) *
            backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m))‖ ^ 2 := by
  have hLpos : 0 < L := Nat.cast_pos.mp (by linarith : (0 : ℝ) < L)
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let w : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 fun m ↦
    deriv σ ((weightLayer α k *ᵥ (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m) *
      backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m
  let P := linearForwardMat L d (deltaScale L) α k.1
  let C : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r m ↦
    (deltaScale L / (N : ℝ)) * ∑ i : Fin N, w i m * x i r
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun m n ↦
    (deltaScale L / (N : ℝ)) * ∑ i : Fin N, (P *ᵥ (x i).ofLp) n * w i m
  change _ ≤ ‖A‖ ^ 2
  have hPC : ∀ m n : Fin d, A m n = (P * C) n m := fun m n ↦ by
    simp only [A, P, C, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h1c : 0 ≤ 1 - c₀ / L := by
    have : c₀ / L ≤ 1 / 5 := (div_le_iff₀ hLr).mpr (by linarith)
    linarith
  have hA_col_sum : (1 - c₀ / L) ^ (2 * k.1) * ∑ m : Fin d, ∑ r : Fin d, (C r m) ^ 2 ≤
      ‖A‖ ^ 2 := by
    have hA_eq : ‖A‖ ^ 2 = ∑ m : Fin d, ‖WithLp.toLp 2 (P *ᵥ fun r ↦ C r m)‖ ^ 2 := by
      rw [frobenius_norm_matrix_sq]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun n _ ↦ by rw [hPC m n]; rfl
    rw [hA_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun r ↦ C r m
    have h3 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg h1c _) (norm_nonneg _))
      (norm_linearForwardMat_mulVec_ge hc₀ hL5 hα v k.isLt.le) 2
    rw [mul_pow, ← pow_mul, Nat.mul_comm k.1 2, EuclideanSpace.real_norm_sq_eq] at h3; exact h3
  have hC_sum : ∑ m : Fin d, ∑ r : Fin d, (C r m) ^ 2 = (deltaScale L ^ 2 / (N : ℝ) ^ 2) *
      ∑ i : Fin N, ∑ j : Fin N, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (x i) (x j) *
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w i) (w j) := by
    have hC_sq : ∀ m r : Fin d, (C r m) ^ 2 = (deltaScale L ^ 2 / (N : ℝ) ^ 2) *
        ∑ i : Fin N, ∑ j : Fin N, (w i m * x i r) * (w j m * x j r) := fun m r ↦ by
      simp only [C, Matrix.of_apply, mul_pow, div_pow, pow_two (∑ i : Fin N, _), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [hC_sq]
    rw [Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum]; congr 1
    calc
      ∑ m : Fin d, ∑ r : Fin d, ∑ i : Fin N, ∑ j : Fin N, (w i m * x i r) * (w j m * x j r)
          = ∑ i : Fin N, ∑ j : Fin N, ∑ m : Fin d, ∑ r : Fin d,
              (w i m * x i r) * (w j m * x j r) := by
            rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
            simp only [star_trivial, dotProduct, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hgram := gram_inner_sum_ge hc₀.le hdata w
  have hsum_w : (1 / 4 : ℝ) * (1 - c₀ / L) ^ (2 * (L - (k.1 + 1))) *
      (2 * (N : ℝ) * mseLoss σ (deltaScale L) x y α) ≤ ∑ i : Fin N, ‖w i‖ ^ 2 := by
    rw [← sum_norm_resnetOutput_sub_sq σ x y α hN, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hw_back : (1 / 4 : ℝ) * ‖backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)‖ ^ 2 ≤
        ‖w i‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hd_sq : (1 / 4 : ℝ) ≤ (deriv σ ((weightLayer α k *ᵥ
          (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m)) ^ 2 := by nlinarith [hderiv i m]
      exact (mul_le_mul_of_nonneg_right hd_sq (sq_nonneg _)).trans_eq (by dsimp [w]; ring)
    have hback := pow_le_pow_left₀ (mul_nonneg (pow_nonneg h1c _) (norm_nonneg _))
      (norm_backpropSens_ge hσ hc₀ hL5 hα (x i) (y i) (k.1 + 1)) 2
    rw [mul_pow, ← pow_mul, Nat.mul_comm (L - (k.1 + 1)) 2] at hback
    exact ((mul_le_mul_of_nonneg_left hback (by positivity)).trans hw_back).trans_eq' (by ring)
  have hpow_merge : (1 - c₀ / L) ^ (2 * k.1) * (1 - c₀ / L) ^ (2 * (L - (k.1 + 1))) =
      (1 - c₀ / L) ^ (2 * (L - 1)) := by rw [← pow_add]; congr 1; omega
  have hpow_ge := one_sub_div_pow_ge_exp hc₀ hL5 hL4
  have hm := mseLoss_nonneg σ (deltaScale L) x y α
  have hNdiv : (N : ℝ) / (N : ℝ) ^ 2 = (N : ℝ)⁻¹ := by field_simp [hNpos.ne']
  calc
    (77 / 256 : ℝ) * (N : ℝ)⁻¹ * Real.exp (-2 * c₀) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α
        = (7 / 16 : ℝ) * ((11 / 16 : ℝ) * Real.exp (-2 * c₀)) * (N : ℝ)⁻¹ * (L : ℝ)⁻¹ *
            mseLoss σ (deltaScale L) x y α := by ring
    _ ≤ (7 / 16 : ℝ) * (1 - c₀ / L) ^ (2 * (L - 1)) * (N : ℝ)⁻¹ * (L : ℝ)⁻¹ *
          mseLoss σ (deltaScale L) x y α := by gcongr
    _ = (1 - c₀ / L) ^ (2 * k.1) * (deltaScale L ^ 2 / (N : ℝ) ^ 2) * ((7 / 8 : ℝ) *
          ((1 / 4 : ℝ) * (1 - c₀ / L) ^ (2 * (L - (k.1 + 1))) *
            (2 * (N : ℝ) * mseLoss σ (deltaScale L) x y α))) := by
          rw [deltaScale_sq hLpos, ← hpow_merge, ← hNdiv]; ring
    _ ≤ (1 - c₀ / L) ^ (2 * k.1) * (deltaScale L ^ 2 / (N : ℝ) ^ 2) *
          ((7 / 8 : ℝ) * ∑ i : Fin N, ‖w i‖ ^ 2) := by gcongr
    _ ≤ (1 - c₀ / L) ^ (2 * k.1) * (deltaScale L ^ 2 / (N : ℝ) ^ 2) *
          ∑ i : Fin N, ∑ j : Fin N, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (x i) (x j) *
            @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w i) (w j) := by gcongr
    _ ≤ ‖A‖ ^ 2 := (Eq.le (by rw [hC_sum]; ring)).trans hA_col_sum

private lemma grad_layer_decomp_norm_B_sq_le {N L d : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hL5 : 5 * c₀ ≤ L)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y)
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c₀ * deltaScale L)
    (hN : 0 < N) (k : Fin L) :
    ‖Matrix.of (fun m n : Fin d ↦ (deltaScale L / (N : ℝ)) * ∑ i : Fin N,
      (hiddenState σ (deltaScale L) α (x i) k.1 n -
        (linearForwardMat L d (deltaScale L) α k.1 *ᵥ (x i).ofLp) n) *
        (deriv σ ((weightLayer α k *ᵥ (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m) *
          backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m))‖ ^ 2 ≤
      (1 / 2 : ℝ) * c₀ ^ 4 * Real.exp (6 * c₀) * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ *
        mseLoss σ (deltaScale L) x y α := by
  have hLpos : 0 < L := Nat.cast_pos.mp (by linarith : (0 : ℝ) < L)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let ε : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦
    hiddenState σ (deltaScale L) α (x i) k.1 -
      WithLp.toLp 2 (linearForwardMat L d (deltaScale L) α k.1 *ᵥ (x i).ofLp)
  let w : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 fun m ↦
    deriv σ ((weightLayer α k *ᵥ (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m) *
      backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m
  let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun m n ↦
    (deltaScale L / (N : ℝ)) * ∑ i : Fin N, ε i n * w i m
  change ‖B‖ ^ 2 ≤ _; rw [frobenius_norm_matrix_sq]
  have hcs : ∀ m n : Fin d, (B m n) ^ 2 ≤
      (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N, (ε i n) ^ 2 * (w i m) ^ 2 := fun m n ↦ by
    simp only [B, Matrix.of_apply, mul_pow, div_pow]
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin N ↦ ε i n * w i m)
    simp only [Finset.card_fin] at hsq
    have h1 : (deltaScale L) ^ 2 / (N : ℝ) ^ 2 * (∑ i : Fin N, ε i n * w i m) ^ 2 ≤
        (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N, (ε i n * w i m) ^ 2 := by
      rw [← show (deltaScale L) ^ 2 / (N : ℝ) ^ 2 * (N : ℝ) = (L : ℝ)⁻¹ * (N : ℝ)⁻¹ by
        rw [deltaScale_sq hLpos]; field_simp [hNpos.ne'], mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    exact h1.trans_eq (by congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hsum_le : ∑ m : Fin d, ∑ n : Fin d, (B m n) ^ 2 ≤
      (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N, ‖ε i‖ ^ 2 * ‖w i‖ ^ 2 := by
    refine (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ hcs m n).trans_eq ?_
    simp_rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]; congr 1
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hitem : ∀ i : Fin N, ‖ε i‖ ^ 2 * ‖w i‖ ^ 2 ≤ (1 / 2 : ℝ) * c₀ ^ 4 * Real.exp (6 * c₀) *
      (L : ℝ)⁻¹ * sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i)) := fun i ↦ by
    have hε_sq : ‖ε i‖ ^ 2 ≤ (1 / 4 : ℝ) * c₀ ^ 4 * Real.exp (4 * c₀) * (L : ℝ)⁻¹ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_hiddenState_sub_linearForwardMat_le hσ hc₀ hL5 hα (hdata.norm_x i).le k.isLt.le) 2
      rw [mul_pow, mul_pow, mul_pow, deltaScale_sq hLpos, ← Real.exp_nat_mul,
        show Real.exp ((2 : ℕ) * (2 * c₀)) = Real.exp (4 * c₀) by norm_num; ring_nf] at h1
      linarith
    have hw_le := (norm_pointwise_mul_le_of_abs_le_one
        (fun m ↦ deriv σ ((weightLayer α k *ᵥ (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m))
        (fun m ↦ backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m)
        fun _ ↦ hσ.abs_deriv_le _).trans (norm_backpropSens_le hσ hc₀.le hα (x i) (y i) (k.1 + 1))
    have hG_sq : ‖w i‖ ^ 2 ≤
        Real.exp (2 * c₀) * (2 * sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i))) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
      rw [mul_pow, ← Real.exp_nat_mul, show Real.exp ((2 : ℕ) * c₀) = Real.exp (2 * c₀) by norm_num,
        show ‖resnetOutput σ (deltaScale L) α (x i) - y i‖ ^ 2 =
          2 * sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i)) by
          rw [sampleLoss_def, norm_sub_rev]; ring] at h1
      exact h1
    refine (mul_le_mul hε_sq hG_sq (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [show (1 / 4 : ℝ) * c₀ ^ 4 * Real.exp (4 * c₀) * (L : ℝ)⁻¹ *
        (Real.exp (2 * c₀) * (2 * sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i)))) =
        (1 / 2 : ℝ) * c₀ ^ 4 * (Real.exp (4 * c₀) * Real.exp (2 * c₀)) * (L : ℝ)⁻¹ *
          sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i)) by ring,
      ← Real.exp_add, show 4 * c₀ + 2 * c₀ = 6 * c₀ by ring]
  exact (hsum_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hitem i)
    (by positivity))).trans_eq (by rw [mseLoss_def, ← Finset.mul_sum]; ring)

/-- Lower bound on the squared Frobenius norm of the first-layer MSE gradient:
`(4 N)⁻¹ exp (-2 c₀) L⁻¹ J_L(α) ≤ ‖∇_{α₀} J_L(α)‖_F²`. -/
theorem norm_grad_firstLayer_mseLoss_sq_ge {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hL5 : 5 * c₀ ≤ L) (hL4 : 4 * c₀ ^ 2 ≤ L)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y)
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c₀ * deltaScale L) :
    (4 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α ≤
      ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) ⟨0, by
        have : (0 : ℝ) < L := by linarith
        exact Nat.cast_pos.mp this⟩‖ ^ 2 := by
  have hLpos : 0 < L := Nat.cast_pos.mp (by linarith : (0 : ℝ) < L)
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
  let k0 : Fin L := ⟨0, hLpos⟩
  by_cases hN : N = 0
  · subst hN; rw [mseLoss_def]; simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact sq_nonneg _
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hscale : c₀ * deltaScale L ≤ 1 / 2 := by
    have hsq : (c₀ * deltaScale L) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, deltaScale_sq hLpos]; exact (mul_inv_le_iff₀ hLr).mpr (by linarith)
    exact (sq_le_sq₀ (mul_nonneg hc₀.le (deltaScale_nonneg L)) (by positivity)).mp hsq
  have hderiv : ∀ (i : Fin N) (m : Fin d), (1 / 2 : ℝ) ≤
      deriv σ ((weightLayer α k0 *ᵥ (hiddenState σ (deltaScale L) α (x i) k0.1).ofLp) m) :=
    fun i m ↦ by
      have habs := abs_weightLayer_mulVec_apply_le hα k0 (x i) m
      rw [hdata.norm_x i, mul_one] at habs
      simpa [k0, hiddenState_zero] using deriv_sigma_ge_half_of_abs_le_half hσ (habs.trans hscale)
  have hA_eq : weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k0 = Matrix.of (fun m n : Fin d ↦
      (deltaScale L / (N : ℝ)) * ∑ i : Fin N,
        (linearForwardMat L d (deltaScale L) α k0.1 *ᵥ (x i).ofLp) n *
          (deriv σ ((weightLayer α k0 *ᵥ (hiddenState σ (deltaScale L) α (x i) k0.1).ofLp) m) *
            backpropSens σ (deltaScale L) α (x i) (y i) (k0.1 + 1) m)) := by
    ext m n
    rw [weightLayer_apply, gradient_mseLoss_apply σ (deltaScale L) hσ.contDiff x y α k0 m n]
    simp only [k0, linearForwardMat_zero, Matrix.one_mulVec, hiddenState_zero, Matrix.of_apply]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hA := hA_eq ▸ grad_layer_decomp_norm_A_sq_ge hσ hc₀ hL5 hL4 hdata hα hNpos k0 hderiv
  have hcoeff : (4 * (N : ℝ))⁻¹ ≤ (77 / 256 : ℝ) * (N : ℝ)⁻¹ := by
    rw [mul_inv]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hm := mseLoss_nonneg σ (deltaScale L) x y α
  exact (by gcongr : (4 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * (L : ℝ)⁻¹ *
    mseLoss σ (deltaScale L) x y α ≤ _).trans hA

/-- Lower bound on the squared Euclidean norm of the full MSE gradient:
`((16 N)⁻¹ exp (-2 c₀) - 17 d c₀⁴ exp (6.4 c₀) L⁻¹) J_L(α) ≤ ‖∇ J_L(α)‖²`. -/
theorem norm_grad_mseLoss_sq_ge {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hL5 : 5 * c₀ ≤ L) (hL4 : 4 * c₀ ^ 2 ≤ L)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y)
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c₀ * deltaScale L) :
    ((16 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) -
        17 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * (L : ℝ)⁻¹) *
      mseLoss σ (deltaScale L) x y α ≤ ‖∇ (mseLoss σ (deltaScale L) x y) α‖ ^ 2 := by
  by_cases hN : N = 0
  · subst hN; rw [mseLoss_def]; simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact sq_nonneg _
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hd_pos : 0 < d := by
    by_contra hd0; obtain rfl : d = 0 := by omega
    have h0 := hdata.norm_x ⟨0, hNpos⟩
    rw [show x ⟨0, hNpos⟩ = 0 by ext m; exact Fin.elim0 m, norm_zero] at h0; norm_num at h0
  let coef : ℝ := (16 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) -
    17 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * (L : ℝ)⁻¹
  change coef * mseLoss σ (deltaScale L) x y α ≤ ‖∇ (mseLoss σ (deltaScale L) x y) α‖ ^ 2
  rcases le_or_gt coef 0 with hcoef_le | hcoef_pos
  · exact (mul_nonpos_of_nonpos_of_nonneg hcoef_le
      (mseLoss_nonneg σ (deltaScale L) x y α)).trans (sq_nonneg _)
  have hLpos : 0 < L := Nat.cast_pos.mp (by linarith : (0 : ℝ) < L)
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
  rcases Nat.eq_or_lt_of_le hLpos with hL1 | hL2
  · have hnorm_ge : ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) ⟨0, hLpos⟩‖ ^ 2 ≤
        ‖∇ (mseLoss σ (deltaScale L) x y) α‖ ^ 2 := by
      rw [norm_paramSpace_sq]
      exact Finset.single_le_sum
        (f := fun k : Fin L ↦ ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
    have h4_16 : (16 * (N : ℝ))⁻¹ ≤ (4 * (N : ℝ))⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have hsub : coef ≤ (16 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) := by
      have : 0 ≤ 17 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * (L : ℝ)⁻¹ := by positivity
      dsimp only [coef]; linarith
    have hcoef_le_first : coef ≤ (4 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * (L : ℝ)⁻¹ := by
      rw [show (L : ℝ)⁻¹ = 1 by simp [hL1.symm], mul_one]
      exact hsub.trans (mul_le_mul_of_nonneg_right h4_16 (Real.exp_pos _).le)
    exact (mul_le_mul_of_nonneg_right hcoef_le_first
      (mseLoss_nonneg σ (deltaScale L) x y α)).trans
      ((norm_grad_firstLayer_mseLoss_sq_ge hσ hc₀ hL5 hL4 hdata hα).trans hnorm_ge)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hNpos
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_pos
  have hL_big : 272 * c₀ ^ 4 * Real.exp (8.4 * c₀) < L := by
    have h0 : 17 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * (L : ℝ)⁻¹ <
        (16 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) := by dsimp [coef] at hcoef_pos; linarith
    have h1 : 17 * (1 : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * (L : ℝ)⁻¹ <
        (16 * (1 : ℝ))⁻¹ * Real.exp (-2 * c₀) :=
      (by gcongr : 17 * (1 : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * (L : ℝ)⁻¹ ≤ _).trans_lt
        (h0.trans_le (by gcongr))
    have hmul := mul_lt_mul_of_pos_right h1
      (by positivity : (0 : ℝ) < 16 * (L : ℝ) * Real.exp (2 * c₀))
    have he1 : Real.exp (6.4 * c₀) * Real.exp (2 * c₀) = Real.exp (8.4 * c₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-2 * c₀) * Real.exp (2 * c₀) = 1 := by rw [← Real.exp_add]; simp
    rw [show 17 * (1 : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * (L : ℝ)⁻¹ *
          (16 * (L : ℝ) * Real.exp (2 * c₀)) =
          272 * c₀ ^ 4 * (Real.exp (6.4 * c₀) * Real.exp (2 * c₀)) * ((L : ℝ)⁻¹ * L) by ring,
      he1, inv_mul_cancel₀ hLr.ne', mul_one,
      show (16 * (1 : ℝ))⁻¹ * Real.exp (-2 * c₀) * (16 * (L : ℝ) * Real.exp (2 * c₀)) =
          ((16 : ℝ)⁻¹ * 16) * (Real.exp (-2 * c₀) * Real.exp (2 * c₀)) * L by ring, he2] at hmul
    linarith
  have hscale_exp := mul_deltaScale_mul_exp_le_half hc₀ hL2 hL_big
  have hderiv : ∀ (k : Fin L) (i : Fin N) (m : Fin d), (1 / 2 : ℝ) ≤
      deriv σ ((weightLayer α k *ᵥ (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m) :=
    fun k i m ↦ deriv_sigma_ge_half_of_abs_le_half hσ
      (((abs_weightLayer_mulVec_apply_le hα k (hiddenState σ (deltaScale L) α (x i) k.1) m).trans
        (mul_le_mul_of_nonneg_left ((norm_hiddenState_le_exp hσ hc₀.le hα (x i) k.1).trans
          (mul_le_of_le_one_left (Real.exp_pos _).le (hdata.norm_x i).le))
          (mul_nonneg hc₀.le (deltaScale_nonneg L)))).trans hscale_exp)
  have hlayer : ∀ k : Fin L, coef * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α ≤
      ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k‖ ^ 2 := fun k ↦ by
    let w : Fin N → Fin d → ℝ := fun i m ↦
      deriv σ ((weightLayer α k *ᵥ (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m) *
        backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m
    let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun m n ↦ (deltaScale L / (N : ℝ)) *
      ∑ i : Fin N, (linearForwardMat L d (deltaScale L) α k.1 *ᵥ (x i).ofLp) n * w i m
    let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun m n ↦ (deltaScale L / (N : ℝ)) *
      ∑ i : Fin N, (hiddenState σ (deltaScale L) α (x i) k.1 n -
        (linearForwardMat L d (deltaScale L) α k.1 *ᵥ (x i).ofLp) n) * w i m
    have hdecomp : weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k = A + B := by
      ext m n
      rw [weightLayer_apply, gradient_mseLoss_apply σ (deltaScale L) hσ.contDiff x y α k m n]
      simp only [A, B, Matrix.add_apply, Matrix.of_apply, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [w]; ring
    have hA := grad_layer_decomp_norm_A_sq_ge hσ hc₀ hL5 hL4 hdata hα hNpos k (hderiv k)
    have hB := grad_layer_decomp_norm_B_sq_le hσ hc₀ hL5 hdata hα hNpos k
    have hm := mseLoss_nonneg σ (deltaScale L) x y α
    have hB_dim : ‖B‖ ^ 2 ≤ 17 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * (L : ℝ)⁻¹ *
        (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α := by
      have h1_17 : (1 / 2 : ℝ) ≤ 17 * (d : ℝ) := by nlinarith [hd1]
      have hexp_le : Real.exp (6 * c₀) ≤ Real.exp (6.4 * c₀) := Real.exp_le_exp.mpr (by linarith)
      exact hB.trans (by gcongr)
    have htri := hdecomp ▸ norm_add_sq_ge_half_sub A B
    have h16_77 : (16 * (N : ℝ))⁻¹ ≤ (1 / 2 : ℝ) * ((77 / 256 : ℝ) * (N : ℝ)⁻¹) := by
      rw [show (16 * (N : ℝ))⁻¹ = (1 / 16 : ℝ) * (N : ℝ)⁻¹ by rw [mul_inv]; norm_num,
        show (1 / 2 : ℝ) * ((77 / 256 : ℝ) * (N : ℝ)⁻¹) = (77 / 512 : ℝ) * (N : ℝ)⁻¹ by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hA_half : (16 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * (L : ℝ)⁻¹ *
        mseLoss σ (deltaScale L) x y α ≤ (1 / 2 : ℝ) * ‖A‖ ^ 2 :=
      calc
        (16 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α
            ≤ ((1 / 2 : ℝ) * ((77 / 256 : ℝ) * (N : ℝ)⁻¹)) * Real.exp (-2 * c₀) * (L : ℝ)⁻¹ *
                mseLoss σ (deltaScale L) x y α := by gcongr
        _ = (1 / 2 : ℝ) * ((77 / 256 : ℝ) * (N : ℝ)⁻¹ * Real.exp (-2 * c₀) * (L : ℝ)⁻¹ *
              mseLoss σ (deltaScale L) x y α) := by ring
        _ ≤ (1 / 2 : ℝ) * ‖A‖ ^ 2 := mul_le_mul_of_nonneg_left hA (by positivity)
    have hsplit : coef * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α =
        (16 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α -
          17 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ *
            mseLoss σ (deltaScale L) x y α := by dsimp only [coef]; ring
    linarith
  rw [norm_paramSpace_sq]
  refine (Eq.le ?_).trans (Finset.sum_le_sum fun k _ ↦ hlayer k)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [show (L : ℝ) * (coef * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α) =
      ((L : ℝ) * (L : ℝ)⁻¹) * (coef * mseLoss σ (deltaScale L) x y α) by ring,
    mul_inv_cancel₀ hLr.ne', one_mul]

end Papers.arxiv_2204_07261
