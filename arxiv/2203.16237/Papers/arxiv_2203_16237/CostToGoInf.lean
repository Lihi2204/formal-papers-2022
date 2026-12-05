module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Karapetyan, Andrea Iannelli, John
   Lygeros, "On the Regret of $\mathcal{H}_{\infty}$ Control", arXiv:2203.16237,
   https://arxiv.org/abs/2203.16237. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16237.CostToGo

import Mathlib.Algebra.Order.Star.Real
import Papers.arxiv_2203_16237.HInftyRiccati

/-!
# Infinite-Horizon Quadratic Cost-to-Go

Formalizes the infinite-horizon case of Lemma 2 (, `main.tex:280-312`),
coefficient recurrences (`main.tex:301-304`), and the $\mathcal{H}_\infty$ specialization for Aren
Karapetyan, Andrea Iannelli, and John Lygeros, *On the Regret of $\mathcal{H}_{\infty}$ Control*
(`arXiv:2203.16237`).
-/

public section

namespace Papers.arxiv_2203_16237

open Filter Matrix
open scoped Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

section PrivateHelpers

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma norm_toLp_eq_sqrt_dotProduct {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ = √(x ⬝ᵥ x) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, sq]

private lemma sqrt_dotProduct_le_infL2Norm {n : Type*} [Fintype n] {w : ℕ → n → ℝ}
    (hw : IsL2Signal w) (t : ℕ) : √(w t ⬝ᵥ w t) ≤ infL2Norm w := by
  have h1 : finL2Norm (t + 1) w ≤ infL2Norm w := finL2Norm_le_infL2Norm_of_isL2Signal hw (t + 1)
  have h2 : w t ⬝ᵥ w t ≤ ∑ s ∈ Finset.range (t + 1), w s ⬝ᵥ w s :=
    Finset.single_le_sum (fun s _ ↦ dotProduct_self_star_nonneg (w s))
      (Finset.mem_range.mpr (Nat.lt_succ_self t))
  exact (Real.sqrt_le_sqrt h2).trans (by simpa [finL2Norm_def] using h1)

private lemma mulVec_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
  have h := ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℝ) M) (WithLp.toLp 2 x)
  rwa [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] at h

private lemma pi_norm_le_toLp_norm {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖x‖ ≤ ‖WithLp.toLp 2 x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a ↦ PiLp.norm_apply_le (WithLp.toLp 2 x) a

private lemma summable_dotProduct_of_isL2Signal {n : Type*} [Fintype n] {w : ℕ → n → ℝ}
    (hw : IsL2Signal w) : Summable (fun t : ℕ ↦ w t ⬝ᵥ w t) := by
  rw [isL2Signal_def, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hw
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, EuclideanSpace.real_norm_sq_eq] at hw
  refine hw.congr fun t ↦ ?_
  simp [dotProduct, sq]

private lemma tendsto_finset_sum_real {f : ℕ → ℕ → ℝ} {fInf : ℕ → ℝ}
    (hlim : ∀ j : ℕ, Tendsto (fun T : ℕ ↦ f T j) atTop (𝓝 (fInf j))) (s : Finset ℕ) :
    Tendsto (fun T : ℕ ↦ ∑ j ∈ s, f T j) atTop (𝓝 (∑ j ∈ s, fInf j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hlim a).add ih

private lemma tendsto_tsum_real_of_dom {f : ℕ → ℕ → ℝ} {fInf g : ℕ → ℝ}
    (hg : Summable g) (hlim : ∀ j : ℕ, Tendsto (fun T : ℕ ↦ f T j) atTop (𝓝 (fInf j)))
    (hbound : ∀ T j : ℕ, |f T j| ≤ g j) :
    Tendsto (fun T : ℕ ↦ ∑' j : ℕ, f T j) atTop (𝓝 (∑' j : ℕ, fInf j)) := by
  have hg_nn : ∀ j : ℕ, 0 ≤ g j := fun j ↦ (abs_nonneg _).trans (hbound 0 j)
  have hfInf_bound : ∀ j : ℕ, |fInf j| ≤ g j := fun j ↦
    le_of_tendsto' ((Continuous.tendsto continuous_abs _).comp (hlim j)) fun T ↦ hbound T j
  have hf_sum : ∀ T : ℕ, Summable (f T) := fun T ↦
    Summable.of_norm_bounded hg fun j ↦ by simpa [Real.norm_eq_abs] using hbound T j
  have hfInf_sum : Summable fInf :=
    Summable.of_norm_bounded hg fun j ↦ by simpa [Real.norm_eq_abs] using hfInf_bound j
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, g (k + N)) atTop (𝓝 0) :=
    tendsto_sum_nat_add g
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 3) (by linarith)
  have hN_lt : ∑' k : ℕ, g (k + N) < ε / 3 := by
    have h0 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦ hg_nn (k + N))] at h0
  obtain ⟨T₀, hT₀⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_finset_sum_real hlim (Finset.range N))) (ε / 3) (by linarith)
  refine ⟨T₀, fun T hT ↦ ?_⟩
  rw [← (hf_sum T).sum_add_tsum_nat_add N, ← hfInf_sum.sum_add_tsum_nat_add N, Real.dist_eq]
  have h1 : |(∑ j ∈ Finset.range N, f T j) - ∑ j ∈ Finset.range N, fInf j| < ε / 3 := by
    simpa [Real.dist_eq] using hT₀ T hT
  have htail_g : Summable (fun k : ℕ ↦ g (k + N)) := (summable_nat_add_iff N).mpr hg
  have htail_fT : Summable (fun k : ℕ ↦ f T (k + N)) := (summable_nat_add_iff N).mpr (hf_sum T)
  have htail_fInf : Summable (fun k : ℕ ↦ fInf (k + N)) := (summable_nat_add_iff N).mpr hfInf_sum
  have h2 : |∑' k : ℕ, f T (k + N)| ≤ ∑' k : ℕ, g (k + N) := by
    have hnorm := norm_tsum_le_tsum_norm htail_fT.norm
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (htail_fT.abs.tsum_le_tsum (fun k ↦ hbound T (k + N)) htail_g)
  have h3 : |∑' k : ℕ, fInf (k + N)| ≤ ∑' k : ℕ, g (k + N) := by
    have hnorm := norm_tsum_le_tsum_norm htail_fInf.norm
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (htail_fInf.abs.tsum_le_tsum (fun k ↦ hfInf_bound (k + N)) htail_g)
  have hsplit : ((∑ i ∈ Finset.range N, f T i) + ∑' i : ℕ, f T (i + N)) -
      ((∑ i ∈ Finset.range N, fInf i) + ∑' i : ℕ, fInf (i + N)) =
      ((∑ i ∈ Finset.range N, f T i) - ∑ i ∈ Finset.range N, fInf i) +
        (∑' i : ℕ, f T (i + N)) - (∑' i : ℕ, fInf (i + N)) := by ring
  rw [hsplit]
  have htri1 := abs_sub
    (((∑ i ∈ Finset.range N, f T i) - ∑ i ∈ Finset.range N, fInf i) + ∑' i : ℕ, f T (i + N))
    (∑' i : ℕ, fInf (i + N))
  have htri2 := abs_add_le
    ((∑ i ∈ Finset.range N, f T i) - ∑ i ∈ Finset.range N, fInf i)
    (∑' i : ℕ, f T (i + N))
  linarith

private lemma amgm_weighted_series_bound {n : Type*} [Fintype n] {w : ℕ → n → ℝ}
    (hw : IsL2Signal w) {lam C : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 ≤ C) (s : ℕ) :
    C * (2 * (√(w s ⬝ᵥ w s) *
        ∑' k : ℕ, lam ^ (k + 1) * √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)))) ≤
      C * (lam / (1 - lam)) * (w s ⬝ᵥ w s) +
        C * ∑' k : ℕ, lam ^ (k + 1) * (w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) := by
  have hgeom1 : Summable (fun k : ℕ ↦ lam ^ (k + 1)) :=
    (summable_geometric_of_lt_one hlam.1.le hlam.2).comp_injective (add_left_injective 1)
  have hsum_k : Summable (fun k : ℕ ↦ √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) * lam ^ (k + 1)) := by
    refine (hgeom1.mul_left (infL2Norm w)).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hlam.1.le _)) fun k ↦ ?_
    exact mul_le_mul_of_nonneg_right (sqrt_dotProduct_le_infL2Norm hw _)
      (pow_nonneg hlam.1.le _)
  have hsum_k1 : Summable (fun k : ℕ ↦ lam ^ (k + 1) * (w s ⬝ᵥ w s)) :=
    hgeom1.mul_right (w s ⬝ᵥ w s)
  have hsum_k2 : Summable (fun k : ℕ ↦ w (s + 1 + k) ⬝ᵥ w (s + 1 + k) * lam ^ (k + 1)) := by
    refine (hgeom1.mul_left (infL2Norm w ^ 2)).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (dotProduct_self_star_nonneg _) (pow_nonneg hlam.1.le _)) fun k ↦ ?_
    have hle : w (s + 1 + k) ⬝ᵥ w (s + 1 + k) ≤ infL2Norm w ^ 2 := by
      have hs := sqrt_dotProduct_le_infL2Norm hw (s + 1 + k)
      have h0 : 0 ≤ √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) := Real.sqrt_nonneg _
      have hsq : √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) ^ 2 = w (s + 1 + k) ⬝ᵥ w (s + 1 + k) :=
        Real.sq_sqrt (dotProduct_self_star_nonneg _)
      nlinarith
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg hlam.1.le _)
  have hgeom_val : (∑' k : ℕ, lam ^ (k + 1) * (w s ⬝ᵥ w s)) =
      (lam / (1 - lam)) * (w s ⬝ᵥ w s) := by
    rw [tsum_mul_right]
    congr 1
    have hpow : (fun k : ℕ ↦ lam ^ (k + 1)) = fun k : ℕ ↦ lam * lam ^ k := by
      funext k
      rw [pow_succ']
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hlam.1.le hlam.2, div_eq_mul_inv]
  have hcomm_k : (∑' k : ℕ, lam ^ (k + 1) * √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k))) =
      ∑' k : ℕ, √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) * lam ^ (k + 1) :=
    tsum_congr fun k ↦ mul_comm _ _
  have hcomm_k2 : (∑' k : ℕ, lam ^ (k + 1) * (w (s + 1 + k) ⬝ᵥ w (s + 1 + k))) =
      ∑' k : ℕ, w (s + 1 + k) ⬝ᵥ w (s + 1 + k) * lam ^ (k + 1) :=
    tsum_congr fun k ↦ mul_comm _ _
  have hsum_lhs : Summable (fun k : ℕ ↦
      2 * (√(w s ⬝ᵥ w s) * (√(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) * lam ^ (k + 1)))) :=
    (hsum_k.mul_left (√(w s ⬝ᵥ w s))).mul_left 2
  have hamgm : 2 * (√(w s ⬝ᵥ w s) *
      ∑' k : ℕ, √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) * lam ^ (k + 1)) ≤
      (∑' k : ℕ, lam ^ (k + 1) * (w s ⬝ᵥ w s)) +
        ∑' k : ℕ, w (s + 1 + k) ⬝ᵥ w (s + 1 + k) * lam ^ (k + 1) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← hsum_k1.tsum_add hsum_k2]
    refine hsum_lhs.tsum_le_tsum (fun k ↦ ?_) (hsum_k1.add hsum_k2)
    have hsq1 : √(w s ⬝ᵥ w s) ^ 2 = w s ⬝ᵥ w s := Real.sq_sqrt (dotProduct_self_star_nonneg _)
    have hsq2 : √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) ^ 2 = w (s + 1 + k) ⬝ᵥ w (s + 1 + k) :=
      Real.sq_sqrt (dotProduct_self_star_nonneg _)
    have hlamk : 0 ≤ lam ^ (k + 1) := pow_nonneg hlam.1.le _
    have hdiff_sq : 0 ≤ (√(w s ⬝ᵥ w s) - √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k))) ^ 2 *
        lam ^ (k + 1) := mul_nonneg (sq_nonneg _) hlamk
    have hid : (√(w s ⬝ᵥ w s) - √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k))) ^ 2 * lam ^ (k + 1) =
        lam ^ (k + 1) * (w s ⬝ᵥ w s) + w (s + 1 + k) ⬝ᵥ w (s + 1 + k) * lam ^ (k + 1) -
          2 * (√(w s ⬝ᵥ w s) * (√(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) * lam ^ (k + 1))) := by
      calc (√(w s ⬝ᵥ w s) - √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k))) ^ 2 * lam ^ (k + 1)
          = (√(w s ⬝ᵥ w s) ^ 2 + √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) ^ 2) * lam ^ (k + 1) -
              2 * (√(w s ⬝ᵥ w s) * (√(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) * lam ^ (k + 1))) := by
            ring
        _ = lam ^ (k + 1) * (w s ⬝ᵥ w s) + w (s + 1 + k) ⬝ᵥ w (s + 1 + k) * lam ^ (k + 1) -
              2 * (√(w s ⬝ᵥ w s) * (√(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) * lam ^ (k + 1))) := by
            rw [hsq1, hsq2]
            ring
    linarith
  rw [hcomm_k, hcomm_k2]
  calc C * (2 * (√(w s ⬝ᵥ w s) *
          ∑' k : ℕ, √(w (s + 1 + k) ⬝ᵥ w (s + 1 + k)) * lam ^ (k + 1)))
      ≤ C * ((∑' k : ℕ, lam ^ (k + 1) * (w s ⬝ᵥ w s)) +
          ∑' k : ℕ, w (s + 1 + k) ⬝ᵥ w (s + 1 + k) * lam ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hamgm hC
    _ = C * (lam / (1 - lam)) * (w s ⬝ᵥ w s) +
          C * ∑' k : ℕ, w (s + 1 + k) ⬝ᵥ w (s + 1 + k) * lam ^ (k + 1) := by
        rw [hgeom_val]
        ring

end PrivateHelpers

/-! ### Infinite-horizon extended quadratic cost-to-go (Lemma 2) -/

section InfiniteHorizonCostToGo

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Infinite-horizon linear cost-to-go vector
$v_i = 2 \sum_{j=0}^\infty (F^\top)^{j+1} P w_{i+j}$ where $F = A - B K$
(`main.tex:308`, `main.tex:323`). -/
noncomputable def costToGoLinearInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) (K : Matrix m n ℝ) (w : ℕ → n → ℝ) (i : ℕ) : n → ℝ :=
  (2 : ℝ) • ∑' j : ℕ, (((A - B * K)ᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j))

/-- Definitional formula for `costToGoLinearInf`. -/
theorem costToGoLinearInf_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) (K : Matrix m n ℝ) (w : ℕ → n → ℝ) (i : ℕ) :
    costToGoLinearInf A B P K w i =
      (2 : ℝ) • ∑' j : ℕ, (((A - B * K)ᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j)) := by
  unfold costToGoLinearInf
  rfl

/-- Infinite-horizon scalar cost-to-go offset
$q_i = \sum_{j=0}^\infty (w_{i+j}^\top v_{i+j+1} + w_{i+j}^\top P w_{i+j})$
(`main.tex:302`). -/
noncomputable def costToGoConstInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) (K : Matrix m n ℝ) (w : ℕ → n → ℝ) (i : ℕ) : ℝ :=
  ∑' j : ℕ,
    (w (i + j) ⬝ᵥ costToGoLinearInf A B P K w (i + j + 1) +
      w (i + j) ⬝ᵥ (P *ᵥ w (i + j)))

/-- Definitional formula for `costToGoConstInf`. -/
theorem costToGoConstInf_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) (K : Matrix m n ℝ) (w : ℕ → n → ℝ) (i : ℕ) :
    costToGoConstInf A B P K w i =
      ∑' j : ℕ,
        (w (i + j) ⬝ᵥ costToGoLinearInf A B P K w (i + j + 1) +
          w (i + j) ⬝ᵥ (P *ᵥ w (i + j))) := by
  unfold costToGoConstInf
  rfl

private lemma exists_gelfand_transpose_bound {F : Matrix n n ℝ} (hF : F.IsSchurStable) :
    ∃ c > 1, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ 1, ‖(Fᵀ) ^ k‖ ≤ c * lam ^ k := by
  have hFT : Fᵀ.realSpectralRadius < 1 :=
    (realSpectralRadius_lt_one_iff_isSchurStable Fᵀ).mpr hF.transpose
  obtain ⟨c, hc, hbound⟩ := exists_gelfand_pow_bound hFT
  refine ⟨c, hc, (1 + Fᵀ.realSpectralRadius) / 2, gelfand_decay_rate_mem_Ioo hFT, hbound⟩

/-- Summability of the series defining `costToGoLinearInf` when $F = A - B K$ is Schur stable and
$w \in \mathcal{L}_2$. -/
theorem summable_costToGoLinearInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) {K : Matrix m n ℝ} (hF : (A - B * K).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (i : ℕ) :
    Summable (fun j : ℕ ↦ (((A - B * K)ᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j))) := by
  obtain ⟨c, hc, lam, hlam, hbound⟩ := exists_gelfand_transpose_bound hF
  have hgeom : Summable (fun j : ℕ ↦ (c * ‖P‖ * infL2Norm w) * lam ^ (j + 1)) :=
    ((summable_geometric_of_lt_one hlam.1.le hlam.2).comp_injective
      (add_left_injective 1)).mul_left _
  refine Summable.of_norm_bounded hgeom fun j ↦ ?_
  have h1 : ‖WithLp.toLp 2 ((((A - B * K)ᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j)))‖ ≤
      ‖((A - B * K)ᵀ) ^ (j + 1)‖ * (‖P‖ * ‖WithLp.toLp 2 (w (i + j))‖) :=
    (mulVec_norm_le (((A - B * K)ᵀ) ^ (j + 1)) (P *ᵥ w (i + j))).trans
      (mul_le_mul_of_nonneg_left (mulVec_norm_le P (w (i + j))) (norm_nonneg _))
  have h2 : ‖WithLp.toLp 2 (w (i + j))‖ ≤ infL2Norm w := by
    rw [norm_toLp_eq_sqrt_dotProduct]
    exact sqrt_dotProduct_le_infL2Norm hw (i + j)
  calc ‖(((A - B * K)ᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j))‖
      ≤ ‖WithLp.toLp 2 ((((A - B * K)ᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j)))‖ :=
        pi_norm_le_toLp_norm _
    _ ≤ ‖((A - B * K)ᵀ) ^ (j + 1)‖ * (‖P‖ * ‖WithLp.toLp 2 (w (i + j))‖) := h1
    _ ≤ (c * lam ^ (j + 1)) * (‖P‖ * infL2Norm w) := by
        refine mul_le_mul (hbound (j + 1) (by omega))
          (mul_le_mul_of_nonneg_left h2 (norm_nonneg P))
          (mul_nonneg (norm_nonneg P) (norm_nonneg _))
          (mul_nonneg (by linarith) (pow_nonneg hlam.1.le _))
    _ = (c * ‖P‖ * infL2Norm w) * lam ^ (j + 1) := by ring

private lemma norm_weighted_tail_sum_le {F : Matrix n n ℝ} {Pseq : ℕ → Matrix n n ℝ}
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) {c lam M : ℝ} (hc : 1 < c)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hM : 0 ≤ M)
    (hbound : ∀ k ≥ 1, ‖(Fᵀ) ^ k‖ ≤ c * lam ^ k) (hP : ∀ k, ‖Pseq k‖ ≤ M)
    (N s : ℕ) :
    √((∑ k ∈ Finset.range N, ((Fᵀ) ^ (k + 1)) *ᵥ (Pseq k *ᵥ w (s + k))) ⬝ᵥ
      (∑ k ∈ Finset.range N, ((Fᵀ) ^ (k + 1)) *ᵥ (Pseq k *ᵥ w (s + k)))) ≤
      c * M * ∑' k : ℕ, lam ^ (k + 1) * √(w (s + k) ⬝ᵥ w (s + k)) := by
  rw [← norm_toLp_eq_sqrt_dotProduct]
  let term : ℕ → EuclideanSpace ℝ n := fun k ↦
    WithLp.toLp 2 (((Fᵀ) ^ (k + 1)) *ᵥ (Pseq k *ᵥ w (s + k)))
  have hlp_eq : WithLp.toLp 2 (∑ k ∈ Finset.range N, ((Fᵀ) ^ (k + 1)) *ᵥ (Pseq k *ᵥ w (s + k))) =
      ∑ k ∈ Finset.range N, term k := by
    ext a
    simp [term]
  have hgeom1 : Summable (fun k : ℕ ↦ lam ^ (k + 1)) :=
    (summable_geometric_of_lt_one hlam.1.le hlam.2).comp_injective (add_left_injective 1)
  have hsum_k : Summable (fun k : ℕ ↦ lam ^ (k + 1) * √(w (s + k) ⬝ᵥ w (s + k))) := by
    refine (hgeom1.mul_left (infL2Norm w)).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (pow_nonneg hlam.1.le _) (Real.sqrt_nonneg _)) fun k ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (sqrt_dotProduct_le_infL2Norm hw _) (pow_nonneg hlam.1.le _)
  have hsum_le : ‖∑ k ∈ Finset.range N, term k‖ ≤
      ∑ k ∈ Finset.range N, (c * M) * (lam ^ (k + 1) * √(w (s + k) ⬝ᵥ w (s + k))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    dsimp only [term]
    have h1 := (mulVec_norm_le ((Fᵀ) ^ (k + 1)) (Pseq k *ᵥ w (s + k))).trans
      (mul_le_mul_of_nonneg_left (mulVec_norm_le (Pseq k) (w (s + k))) (norm_nonneg _))
    rw [norm_toLp_eq_sqrt_dotProduct (w (s + k))] at h1
    calc ‖WithLp.toLp 2 (((Fᵀ) ^ (k + 1)) *ᵥ (Pseq k *ᵥ w (s + k)))‖
        ≤ ‖(Fᵀ) ^ (k + 1)‖ * (‖Pseq k‖ * √(w (s + k) ⬝ᵥ w (s + k))) := h1
      _ ≤ (c * lam ^ (k + 1)) * (M * √(w (s + k) ⬝ᵥ w (s + k))) :=
          mul_le_mul (hbound (k + 1) (by omega))
            (mul_le_mul_of_nonneg_right (hP k) (Real.sqrt_nonneg _))
            (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
            (mul_nonneg (by linarith) (pow_nonneg hlam.1.le _))
      _ = (c * M) * (lam ^ (k + 1) * √(w (s + k) ⬝ᵥ w (s + k))) := by ring
  rw [hlp_eq]
  calc ‖∑ k ∈ Finset.range N, term k‖
      ≤ ∑ k ∈ Finset.range N, (c * M) * (lam ^ (k + 1) * √(w (s + k) ⬝ᵥ w (s + k))) := hsum_le
    _ = (c * M) * ∑ k ∈ Finset.range N, lam ^ (k + 1) * √(w (s + k) ⬝ᵥ w (s + k)) := by
        rw [Finset.mul_sum]
    _ ≤ c * M * ∑' k : ℕ, lam ^ (k + 1) * √(w (s + k) ⬝ᵥ w (s + k)) :=
        mul_le_mul_of_nonneg_left
          (hsum_k.sum_le_tsum (Finset.range N) fun k _ ↦
            mul_nonneg (pow_nonneg hlam.1.le _) (Real.sqrt_nonneg _))
          (mul_nonneg (by linarith) hM)

omit [DecidableEq n] in
private lemma summable_weighted_energy_tail {w : ℕ → n → ℝ} (hw : IsL2Signal w)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) :
    Summable (fun j : ℕ ↦
      ∑' k : ℕ, lam ^ (k + 1) * (w (i + j + 1 + k) ⬝ᵥ w (i + j + 1 + k))) := by
  have hw_sum : Summable (fun t : ℕ ↦ w t ⬝ᵥ w t) := summable_dotProduct_of_isL2Signal hw
  have hgeom1 : Summable (fun k : ℕ ↦ lam ^ (k + 1)) :=
    (summable_geometric_of_lt_one hlam.1.le hlam.2).comp_injective (add_left_injective 1)
  let gSwap : ℕ × ℕ → ℝ := fun p ↦
    lam ^ (p.1 + 1) * (w (i + p.2 + 1 + p.1) ⬝ᵥ w (i + p.2 + 1 + p.1))
  have hgSwap_nn : ∀ p : ℕ × ℕ, 0 ≤ gSwap p := fun p ↦
    mul_nonneg (pow_nonneg hlam.1.le _) (dotProduct_self_star_nonneg _)
  have hrow_swap : ∀ k : ℕ, Summable (fun j : ℕ ↦ gSwap (k, j)) := by
    intro k
    have hsub : Summable (fun j : ℕ ↦ w (i + j + 1 + k) ⬝ᵥ w (i + j + 1 + k)) := by
      have := (summable_nat_add_iff (i + 1 + k)).mpr hw_sum
      refine this.congr fun j ↦ ?_
      have hidx : j + (i + 1 + k) = i + j + 1 + k := by omega
      rw [hidx]
    exact hsub.mul_left (lam ^ (k + 1))
  have hcol_swap : Summable (fun k : ℕ ↦ ∑' j : ℕ, gSwap (k, j)) := by
    have hinner_le : ∀ k : ℕ,
        (∑' j : ℕ, gSwap (k, j)) ≤ (∑' t : ℕ, w t ⬝ᵥ w t) * lam ^ (k + 1) := by
      intro k
      dsimp only [gSwap]
      rw [tsum_mul_left, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam.1.le _)
      have hsub : Summable (fun j : ℕ ↦ w (i + j + 1 + k) ⬝ᵥ w (i + j + 1 + k)) := by
        have := (summable_nat_add_iff (i + 1 + k)).mpr hw_sum
        refine this.congr fun j ↦ ?_
        have hidx : j + (i + 1 + k) = i + j + 1 + k := by omega
        rw [hidx]
      have hinj : Function.Injective (fun j : ℕ ↦ i + j + 1 + k) := fun a b hab ↦ by
        dsimp at hab
        omega
      exact hsub.tsum_le_tsum_of_inj (fun j ↦ i + j + 1 + k) hinj
        (fun t _ ↦ by simpa using dotProduct_self_star_nonneg (w t)) (fun _ ↦ le_rfl) hw_sum
    exact (hgeom1.mul_left (∑' t : ℕ, w t ⬝ᵥ w t)).of_nonneg_of_le
      (fun k ↦ tsum_nonneg fun j ↦ hgSwap_nn (k, j)) hinner_le
  have hprod_swap : Summable gSwap := (summable_prod_of_nonneg hgSwap_nn).mpr ⟨hrow_swap, hcol_swap⟩
  have hprod : Summable (fun p : ℕ × ℕ ↦
      lam ^ (p.2 + 1) * (w (i + p.1 + 1 + p.2) ⬝ᵥ w (i + p.1 + 1 + p.2))) :=
    hprod_swap.prod_symm
  exact ((summable_prod_of_nonneg (fun p ↦ mul_nonneg (pow_nonneg hlam.1.le _)
    (dotProduct_self_star_nonneg _))).mp hprod).2

omit [DecidableEq n] in
private lemma abs_dotProduct_vec_le_sqrt_mul (x y : n → ℝ) :
    |x ⬝ᵥ y| ≤ √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := by
  classical
  have h1norm : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have h0 := abs_dotProduct_mulVec_le (1 : Matrix n n ℝ) x y
  rw [Matrix.one_mulVec] at h0
  calc |x ⬝ᵥ y| ≤ ‖(1 : Matrix n n ℝ)‖ * √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := h0
    _ ≤ 1 * √(x ⬝ᵥ x) * √(y ⬝ᵥ y) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1norm (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := by ring

private lemma abs_dotProduct_weighted_tail_le {F : Matrix n n ℝ} {Pseq : ℕ → Matrix n n ℝ}
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) {c lam M : ℝ} (hc : 1 < c)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hM : 0 ≤ M)
    (hbound : ∀ k ≥ 1, ‖(Fᵀ) ^ k‖ ≤ c * lam ^ k) (hP : ∀ k, ‖Pseq k‖ ≤ M)
    (N i : ℕ) :
    |w i ⬝ᵥ ((2 : ℝ) • ∑ k ∈ Finset.range N,
      ((Fᵀ) ^ (k + 1)) *ᵥ (Pseq k *ᵥ w (i + 1 + k)))| ≤
      c * M * (lam / (1 - lam)) * (w i ⬝ᵥ w i) +
        c * M * ∑' k : ℕ, lam ^ (k + 1) * (w (i + 1 + k) ⬝ᵥ w (i + 1 + k)) := by
  set Svec : n → ℝ := ∑ k ∈ Finset.range N, ((Fᵀ) ^ (k + 1)) *ᵥ (Pseq k *ᵥ w (i + 1 + k))
  have hS_norm := norm_weighted_tail_sum_le hw hc hlam hM hbound hP N (i + 1)
  have h2S : √(((2 : ℝ) • Svec) ⬝ᵥ ((2 : ℝ) • Svec)) = 2 * √(Svec ⬝ᵥ Svec) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
      Real.sqrt_sq (by norm_num)]
  calc |w i ⬝ᵥ ((2 : ℝ) • Svec)|
      ≤ √(w i ⬝ᵥ w i) * √(((2 : ℝ) • Svec) ⬝ᵥ ((2 : ℝ) • Svec)) :=
        abs_dotProduct_vec_le_sqrt_mul _ _
    _ = √(w i ⬝ᵥ w i) * (2 * √(Svec ⬝ᵥ Svec)) := by rw [h2S]
    _ ≤ √(w i ⬝ᵥ w i) *
          (2 * (c * M * ∑' k : ℕ, lam ^ (k + 1) * √(w (i + 1 + k) ⬝ᵥ w (i + 1 + k)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hS_norm (by norm_num)) (Real.sqrt_nonneg _)
    _ = (c * M) * (2 * (√(w i ⬝ᵥ w i) *
          ∑' k : ℕ, lam ^ (k + 1) * √(w (i + 1 + k) ⬝ᵥ w (i + 1 + k)))) := by ring
    _ ≤ c * M * (lam / (1 - lam)) * (w i ⬝ᵥ w i) +
          c * M * ∑' k : ℕ, lam ^ (k + 1) * (w (i + 1 + k) ⬝ᵥ w (i + 1 + k)) :=
        amgm_weighted_series_bound hw hlam (mul_nonneg (by linarith) hM) i

private lemma abs_dotProduct_costToGoLinearInf_le (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) {K : Matrix m n ℝ} (hF : (A - B * K).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) {c lam normP : ℝ} (hc : 1 < c)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hnormP : normP = ‖P‖)
    (hbound : ∀ k ≥ 1, ‖((A - B * K)ᵀ) ^ k‖ ≤ c * lam ^ k) (t : ℕ) :
    |w t ⬝ᵥ costToGoLinearInf A B P K w (t + 1)| ≤
      c * normP * (lam / (1 - lam)) * (w t ⬝ᵥ w t) +
        c * normP * ∑' k : ℕ, lam ^ (k + 1) * (w (t + 1 + k) ⬝ᵥ w (t + 1 + k)) := by
  have hnormP_nn : 0 ≤ normP := hnormP ▸ norm_nonneg P
  have hsum_u := summable_costToGoLinearInf A B P hF hw (t + 1)
  have hsum_coord : ∀ a : n, Summable (fun k : ℕ ↦
      (((A - B * K)ᵀ) ^ (k + 1) *ᵥ (P *ᵥ w (t + 1 + k))) a) :=
    Pi.summable.mp hsum_u
  have hsum_dot : Summable (fun k : ℕ ↦
      w t ⬝ᵥ (((A - B * K)ᵀ) ^ (k + 1) *ᵥ (P *ᵥ w (t + 1 + k)))) := by
    simp only [dotProduct]
    exact summable_sum fun a _ ↦ (hsum_coord a).mul_left (w t a)
  have hproj : ∀ a : n,
      (∑' k : ℕ, (((A - B * K)ᵀ) ^ (k + 1)) *ᵥ (P *ᵥ w (t + 1 + k))) a =
        ∑' k : ℕ, (((A - B * K)ᵀ) ^ (k + 1) *ᵥ (P *ᵥ w (t + 1 + k))) a := by
    intro a
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a)
      (∑' k : ℕ, (((A - B * K)ᵀ) ^ (k + 1)) *ᵥ (P *ᵥ w (t + 1 + k))) = _
    rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a).map_tsum hsum_u]
    rfl
  have hdot_eq : w t ⬝ᵥ costToGoLinearInf A B P K w (t + 1) =
      (2 : ℝ) * ∑' k : ℕ,
        w t ⬝ᵥ (((A - B * K)ᵀ) ^ (k + 1) *ᵥ (P *ᵥ w (t + 1 + k))) := by
    simp only [costToGoLinearInf, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, hproj]
    simp_rw [← tsum_mul_left]
    exact ((hasSum_sum fun a _ ↦ ((hsum_coord a).mul_left (w t a)).hasSum).tsum_eq).symm
  have hlim_abs : Tendsto
      (fun N : ℕ ↦ |w t ⬝ᵥ ((2 : ℝ) • ∑ k ∈ Finset.range N,
        (((A - B * K)ᵀ) ^ (k + 1)) *ᵥ (P *ᵥ w (t + 1 + k)))|)
      atTop (𝓝 |w t ⬝ᵥ costToGoLinearInf A B P K w (t + 1)|) := by
    have heqN : ∀ N : ℕ,
        w t ⬝ᵥ ((2 : ℝ) • ∑ k ∈ Finset.range N,
          (((A - B * K)ᵀ) ^ (k + 1)) *ᵥ (P *ᵥ w (t + 1 + k))) =
        (2 : ℝ) * ∑ k ∈ Finset.range N,
          w t ⬝ᵥ (((A - B * K)ᵀ) ^ (k + 1) *ᵥ (P *ᵥ w (t + 1 + k))) := by
      intro N
      rw [dotProduct_smul, smul_eq_mul, dotProduct_sum]
    simp_rw [heqN, hdot_eq]
    exact (tendsto_const_nhds.mul hsum_dot.hasSum.tendsto_sum_nat).abs
  exact le_of_tendsto' hlim_abs fun N ↦
    abs_dotProduct_weighted_tail_le hw hc hlam hnormP_nn hbound (fun _ ↦ hnormP.symm.le) N t

/-- Summability of the series defining `costToGoConstInf` when $F = A - B K$ is Schur stable and
$w \in \mathcal{L}_2$. -/
theorem summable_costToGoConstInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) {K : Matrix m n ℝ} (hF : (A - B * K).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (i : ℕ) :
    Summable (fun j : ℕ ↦
      w (i + j) ⬝ᵥ costToGoLinearInf A B P K w (i + j + 1) +
        w (i + j) ⬝ᵥ (P *ᵥ w (i + j))) := by
  obtain ⟨c, hc, lam, hlam, hbound⟩ := exists_gelfand_transpose_bound hF
  obtain ⟨normP, hnormP⟩ : ∃ r : ℝ, r = ‖P‖ := ⟨‖P‖, rfl⟩
  obtain ⟨ew, hew⟩ : ∃ f : ℕ → ℝ, f = fun t ↦ w t ⬝ᵥ w t := ⟨_, rfl⟩
  have hnormP_nn : 0 ≤ normP := hnormP ▸ norm_nonneg P
  have hw_sum : Summable ew := by
    rw [hew]
    exact summable_dotProduct_of_isL2Signal hw
  have hw_shift : Summable (fun j : ℕ ↦ ew (i + j)) :=
    ((summable_nat_add_iff i).mpr hw_sum).congr fun j ↦ by simp only [add_comm i j]
  have htail_shift : Summable (fun j : ℕ ↦
      ∑' k : ℕ, lam ^ (k + 1) * ew (i + j + 1 + k)) := by
    have h0 := summable_weighted_energy_tail hw hlam i
    refine h0.congr fun j ↦ tsum_congr fun k ↦ ?_
    rw [hew]
  let a1 : ℝ := c * normP * (lam / (1 - lam))
  let a2 : ℝ := c * normP
  let g1 : ℕ → ℝ := fun j ↦ (a1 + normP) * ew (i + j)
  let g2 : ℕ → ℝ := fun j ↦ a2 * ∑' k : ℕ, lam ^ (k + 1) * ew (i + j + 1 + k)
  have hg1 : Summable g1 := hw_shift.mul_left (a1 + normP)
  have hg2 : Summable g2 := htail_shift.mul_left a2
  have hgDom : Summable (fun j : ℕ ↦ g1 j + g2 j) := Summable.add (f := g1) (g := g2) hg1 hg2
  have hpoint : ∀ j : ℕ,
      |w (i + j) ⬝ᵥ costToGoLinearInf A B P K w (i + j + 1) +
        w (i + j) ⬝ᵥ (P *ᵥ w (i + j))| ≤ g1 j + g2 j := by
    intro j
    have hlin : |w (i + j) ⬝ᵥ costToGoLinearInf A B P K w (i + j + 1)| ≤
        a1 * ew (i + j) + g2 j := by
      have h0 := abs_dotProduct_costToGoLinearInf_le A B P hF hw hc hlam hnormP hbound (i + j)
      simpa only [hew, a1, a2, g2] using h0
    have hquad : |w (i + j) ⬝ᵥ (P *ᵥ w (i + j))| ≤ normP * ew (i + j) := by
      have hnn : 0 ≤ w (i + j) ⬝ᵥ w (i + j) := dotProduct_self_star_nonneg (w (i + j))
      calc |w (i + j) ⬝ᵥ (P *ᵥ w (i + j))|
          ≤ ‖P‖ * √(w (i + j) ⬝ᵥ w (i + j)) * √(w (i + j) ⬝ᵥ w (i + j)) :=
            abs_dotProduct_mulVec_le P _ _
        _ = normP * (w (i + j) ⬝ᵥ w (i + j)) := by
            rw [← hnormP, mul_assoc, Real.mul_self_sqrt hnn]
        _ = normP * ew (i + j) := by rw [hew]
    calc |w (i + j) ⬝ᵥ costToGoLinearInf A B P K w (i + j + 1) +
            w (i + j) ⬝ᵥ (P *ᵥ w (i + j))|
        ≤ |w (i + j) ⬝ᵥ costToGoLinearInf A B P K w (i + j + 1)| +
            |w (i + j) ⬝ᵥ (P *ᵥ w (i + j))| := abs_add_le _ _
      _ ≤ (a1 * ew (i + j) + g2 j) + normP * ew (i + j) := add_le_add hlin hquad
      _ = g1 j + g2 j := by
          dsimp only [g1]
          rw [add_right_comm, ← add_mul]
  exact Summable.of_abs (hgDom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpoint)

private lemma exists_norm_lyapunovIter_bound {F : Matrix n n ℝ} (hF : F.IsSchurStable)
    (Qtilde QT : Matrix n n ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖lyapunovIter F Qtilde QT k‖ ≤ M := by
  let P := Matrix.steinSeries F Qtilde
  have htend : Tendsto (fun k : ℕ ↦ ‖lyapunovIter F Qtilde QT k‖) atTop (𝓝 ‖P‖) :=
    (tendsto_lyapunovIter hF Qtilde QT).norm
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K₀, hK₀⟩ := htend 1 zero_lt_one
  refine ⟨max (‖P‖ + 1) (∑ r ∈ Finset.range K₀, ‖lyapunovIter F Qtilde QT r‖),
    le_trans (by positivity) (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : K₀ ≤ k
  · have hdist := hK₀ k hk
    rw [Real.dist_eq, abs_lt] at hdist
    exact (by linarith : ‖lyapunovIter F Qtilde QT k‖ ≤ ‖P‖ + 1).trans (le_max_left _ _)
  · push Not at hk
    have hle : ‖lyapunovIter F Qtilde QT k‖ ≤
        ∑ r ∈ Finset.range K₀, ‖lyapunovIter F Qtilde QT r‖ :=
      Finset.single_le_sum (fun r _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)
    exact hle.trans (le_max_right _ _)

private lemma tendsto_costToGoLinearFinite_const (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    {K : Matrix m n ℝ} (hF : (A - B * K).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (i : ℕ) :
    Tendsto (fun T : ℕ ↦ costToGoLinearFinite A B Q R QT (fun _ ↦ K) T w i) atTop
      (𝓝 (costToGoLinearInf A B (Matrix.steinSeries (A - B * K) (Q + Kᵀ * R * K)) K w i)) := by
  let F := A - B * K
  let Qtilde := Q + Kᵀ * R * K
  let P := Matrix.steinSeries F Qtilde
  obtain ⟨c, hc, lam, hlam, hbound⟩ := exists_gelfand_transpose_bound hF
  obtain ⟨MP, hMP_nonneg, hMP⟩ := exists_norm_lyapunovIter_bound hF Qtilde QT
  let g : ℕ → ℝ := fun j ↦ (c * MP * infL2Norm w) * lam ^ (j + 1)
  have hg_sum : Summable g :=
    ((summable_geometric_of_lt_one hlam.1.le hlam.2).comp_injective
      (add_left_injective 1)).mul_left _
  rw [tendsto_pi_nhds]
  intro a
  have hcoord : Tendsto (fun T : ℕ ↦
      ∑' j : ℕ, (if j < T - i then
        (((Fᵀ) ^ (j + 1)) *ᵥ (lyapunovIter F Qtilde QT (T - (i + j + 1)) *ᵥ w (i + j))) a
      else 0)) atTop
      (𝓝 (∑' j : ℕ, (((Fᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j))) a)) := by
    refine tendsto_tsum_real_of_dom hg_sum (fun j ↦ ?_) (fun T j ↦ ?_)
    · have ht_idx : Tendsto (fun T : ℕ ↦ T - (i + j + 1)) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + (i + j + 1), fun T hT ↦ by omega⟩
      have hP_lim : Tendsto (fun T : ℕ ↦ lyapunovIter F Qtilde QT (T - (i + j + 1))) atTop (𝓝 P) :=
        (tendsto_lyapunovIter hF Qtilde QT).comp ht_idx
      have hvec_lim : Tendsto (fun T : ℕ ↦
          (((Fᵀ) ^ (j + 1)) *ᵥ (lyapunovIter F Qtilde QT (T - (i + j + 1)) *ᵥ w (i + j))) a)
          atTop (𝓝 ((((Fᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j))) a)) := by
        have hcont : Continuous fun M : Matrix n n ℝ ↦
            (((Fᵀ) ^ (j + 1)) *ᵥ (M *ᵥ w (i + j))) a := by fun_prop
        exact (hcont.tendsto P).comp hP_lim
      refine hvec_lim.congr' ?_
      filter_upwards [eventually_gt_atTop (i + j)] with T hT
      simp [show j < T - i by omega]
    · split_ifs with hj
      · rw [← Real.norm_eq_abs]
        have hnorm_a : ‖(((Fᵀ) ^ (j + 1)) *ᵥ
            (lyapunovIter F Qtilde QT (T - (i + j + 1)) *ᵥ w (i + j))) a‖ ≤
            ‖WithLp.toLp 2 (((Fᵀ) ^ (j + 1)) *ᵥ
              (lyapunovIter F Qtilde QT (T - (i + j + 1)) *ᵥ w (i + j)))‖ :=
          PiLp.norm_apply_le
            (WithLp.toLp 2 (((Fᵀ) ^ (j + 1)) *ᵥ
              (lyapunovIter F Qtilde QT (T - (i + j + 1)) *ᵥ w (i + j)))) a
        have h1 := (mulVec_norm_le ((Fᵀ) ^ (j + 1))
            (lyapunovIter F Qtilde QT (T - (i + j + 1)) *ᵥ w (i + j))).trans
          (mul_le_mul_of_nonneg_left
            (mulVec_norm_le (lyapunovIter F Qtilde QT (T - (i + j + 1))) (w (i + j)))
            (norm_nonneg _))
        have h2 : ‖WithLp.toLp 2 (w (i + j))‖ ≤ infL2Norm w := by
          rw [norm_toLp_eq_sqrt_dotProduct]
          exact sqrt_dotProduct_le_infL2Norm hw (i + j)
        calc ‖(((Fᵀ) ^ (j + 1)) *ᵥ
                (lyapunovIter F Qtilde QT (T - (i + j + 1)) *ᵥ w (i + j))) a‖
            ≤ ‖((Fᵀ) ^ (j + 1))‖ *
                (‖lyapunovIter F Qtilde QT (T - (i + j + 1))‖ * ‖WithLp.toLp 2 (w (i + j))‖) :=
              hnorm_a.trans h1
          _ ≤ (c * lam ^ (j + 1)) * (MP * infL2Norm w) := by
              refine mul_le_mul (hbound (j + 1) (by omega))
                (mul_le_mul (hMP _) h2 (norm_nonneg _) hMP_nonneg)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (mul_nonneg (by linarith) (pow_nonneg hlam.1.le _))
          _ = g j := by dsimp only [g]; ring
      · simp only [abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hMP_nonneg) (Real.sqrt_nonneg _))
          (pow_nonneg hlam.1.le _)
  have htsum_fin : ∀ T : ℕ, costToGoLinearFinite A B Q R QT (fun _ ↦ K) T w i a =
      2 * ∑' j : ℕ, (if j < T - i then
        (((Fᵀ) ^ (j + 1)) *ᵥ (lyapunovIter F Qtilde QT (T - (i + j + 1)) *ᵥ w (i + j))) a
      else 0) := by
    intro T
    rw [tsum_eq_sum (s := Finset.range (T - i)) (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      simp [hj]), costToGoLinearFinite_def]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, lyapunovBackwardIter_const]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < T - i := Finset.mem_range.mp hj
    have hidx : i + j + 1 = i + (j + 1) := by omega
    simp only [hjlt, ↓reduceIte, hidx, stateTransition_const, Matrix.transpose_pow, F, Qtilde]
  have htsum_inf : costToGoLinearInf A B P K w i a =
      2 * ∑' j : ℕ, (((Fᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j))) a := by
    have hproj : (∑' j : ℕ, (((Fᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j)))) a =
        ∑' j : ℕ, (((Fᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j))) a := by
      change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a)
        (∑' j : ℕ, (((Fᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j)))) = _
      rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a).map_tsum
        (summable_costToGoLinearInf A B P hF hw i)]
      rfl
    change 2 * (∑' j : ℕ, (((Fᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j)))) a = _
    rw [hproj]
  change Tendsto (fun T : ℕ ↦ costToGoLinearFinite A B Q R QT (fun _ ↦ K) T w i a) atTop
    (𝓝 (costToGoLinearInf A B P K w i a))
  simp_rw [htsum_fin]
  rw [htsum_inf]
  exact tendsto_const_nhds.mul hcoord

private lemma tendsto_costToGoConstFinite_const (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    {K : Matrix m n ℝ} (hF : (A - B * K).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (i : ℕ) :
    Tendsto (fun T : ℕ ↦ costToGoConstFinite A B Q R QT (fun _ ↦ K) T w i) atTop
      (𝓝 (costToGoConstInf A B (Matrix.steinSeries (A - B * K) (Q + Kᵀ * R * K)) K w i)) := by
  let F := A - B * K
  let Qtilde := Q + Kᵀ * R * K
  let P := Matrix.steinSeries F Qtilde
  obtain ⟨c, hc, lam, hlam, hbound⟩ := exists_gelfand_transpose_bound hF
  obtain ⟨MP, hMP_nonneg, hMP⟩ := exists_norm_lyapunovIter_bound hF Qtilde QT
  have hw_sum : Summable (fun t : ℕ ↦ w t ⬝ᵥ w t) := summable_dotProduct_of_isL2Signal hw
  have hw_shift : Summable (fun s : ℕ ↦ w (i + s) ⬝ᵥ w (i + s)) :=
    ((summable_nat_add_iff i).mpr hw_sum).congr fun s ↦ by rw [add_comm]
  have htail := summable_weighted_energy_tail hw hlam i
  let dom : ℕ → ℝ := fun s ↦
    (c * MP * (lam / (1 - lam)) + MP) * (w (i + s) ⬝ᵥ w (i + s)) +
      c * MP * ∑' k : ℕ, lam ^ (k + 1) * (w (i + s + 1 + k) ⬝ᵥ w (i + s + 1 + k))
  have hdom_sum : Summable dom :=
    (hw_shift.mul_left _).add (htail.mul_left _)
  have htsum_fin : ∀ T : ℕ, costToGoConstFinite A B Q R QT (fun _ ↦ K) T w i =
      ∑' s : ℕ, (if s < T - i then
        w (i + s) ⬝ᵥ costToGoLinearFinite A B Q R QT (fun _ ↦ K) T w (i + s + 1) +
          w (i + s) ⬝ᵥ (lyapunovIter F Qtilde QT (T - (i + s + 1)) *ᵥ w (i + s))
      else 0) := by
    intro T
    by_cases hiT : i ≤ T
    · rw [tsum_eq_sum (s := Finset.range (T - i)) (fun s hs ↦ by
          rw [Finset.mem_range] at hs
          simp [hs]),
        costToGoConstFinite_eq_sum A B Q R QT (fun _ ↦ K) T w hiT]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hslt : s < T - i := Finset.mem_range.mp hs
      simp only [hslt, ↓reduceIte, lyapunovBackwardIter_const, F, Qtilde]
    · have hTi : T ≤ i := Nat.le_of_not_ge hiT
      have hsub : T - i = 0 := Nat.sub_eq_zero_of_le hTi
      simp [costToGoConstFinite_of_le A B Q R QT (fun _ ↦ K) T w hTi, hsub]
  have htsum_inf : costToGoConstInf A B P K w i =
      ∑' s : ℕ,
        (w (i + s) ⬝ᵥ costToGoLinearInf A B P K w (i + s + 1) + w (i + s) ⬝ᵥ (P *ᵥ w (i + s))) :=
    rfl
  change Tendsto (fun T : ℕ ↦ costToGoConstFinite A B Q R QT (fun _ ↦ K) T w i) atTop
    (𝓝 (costToGoConstInf A B P K w i))
  simp_rw [htsum_fin]
  rw [htsum_inf]
  refine tendsto_tsum_real_of_dom hdom_sum (fun s ↦ ?_) (fun T s ↦ ?_)
  · have hv_lim := tendsto_costToGoLinearFinite_const A B Q R QT hF hw (i + s + 1)
    have hP_lim : Tendsto (fun T : ℕ ↦ lyapunovIter F Qtilde QT (T - (i + s + 1))) atTop (𝓝 P) :=
      (tendsto_lyapunovIter hF Qtilde QT).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + (i + s + 1), fun T hT ↦ by omega⟩)
    have hterm_lim : Tendsto (fun T : ℕ ↦
        w (i + s) ⬝ᵥ costToGoLinearFinite A B Q R QT (fun _ ↦ K) T w (i + s + 1) +
          w (i + s) ⬝ᵥ (lyapunovIter F Qtilde QT (T - (i + s + 1)) *ᵥ w (i + s))) atTop
        (𝓝 (w (i + s) ⬝ᵥ costToGoLinearInf A B P K w (i + s + 1) +
          w (i + s) ⬝ᵥ (P *ᵥ w (i + s)))) := by
      have h1 : Tendsto (fun T : ℕ ↦
          w (i + s) ⬝ᵥ costToGoLinearFinite A B Q R QT (fun _ ↦ K) T w (i + s + 1)) atTop
          (𝓝 (w (i + s) ⬝ᵥ costToGoLinearInf A B P K w (i + s + 1))) :=
        ((continuous_const.dotProduct continuous_id).tendsto
          (costToGoLinearInf A B P K w (i + s + 1))).comp hv_lim
      have h2 : Tendsto (fun T : ℕ ↦
          w (i + s) ⬝ᵥ (lyapunovIter F Qtilde QT (T - (i + s + 1)) *ᵥ w (i + s))) atTop
          (𝓝 (w (i + s) ⬝ᵥ (P *ᵥ w (i + s)))) := by
        have hcont : Continuous fun M : Matrix n n ℝ ↦ w (i + s) ⬝ᵥ (M *ᵥ w (i + s)) := by
          fun_prop
        exact (hcont.tendsto P).comp hP_lim
      exact h1.add h2
    refine hterm_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (i + s)] with T hT
    have hslt : s < T - i := by omega
    simp [hslt]
  · split_ifs with hslt
    · have hquad : |w (i + s) ⬝ᵥ (lyapunovIter F Qtilde QT (T - (i + s + 1)) *ᵥ w (i + s))| ≤
          MP * (w (i + s) ⬝ᵥ w (i + s)) := by
        calc |w (i + s) ⬝ᵥ (lyapunovIter F Qtilde QT (T - (i + s + 1)) *ᵥ w (i + s))|
            ≤ ‖lyapunovIter F Qtilde QT (T - (i + s + 1))‖ *
                √(w (i + s) ⬝ᵥ w (i + s)) * √(w (i + s) ⬝ᵥ w (i + s)) :=
              abs_dotProduct_mulVec_le _ _ _
          _ ≤ MP * √(w (i + s) ⬝ᵥ w (i + s)) * √(w (i + s) ⬝ᵥ w (i + s)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hMP _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
          _ = MP * (w (i + s) ⬝ᵥ w (i + s)) := by
              rw [mul_assoc,
                Real.mul_self_sqrt (by simpa using dotProduct_self_star_nonneg (w (i + s)))]
      have hv_eq : costToGoLinearFinite A B Q R QT (fun _ ↦ K) T w (i + s + 1) =
          (2 : ℝ) • ∑ k ∈ Finset.range (T - (i + s + 1)),
            ((Fᵀ) ^ (k + 1)) *ᵥ
              (lyapunovIter F Qtilde QT (T - (i + s + 1 + k + 1)) *ᵥ w (i + s + 1 + k)) := by
        rw [costToGoLinearFinite_def]
        simp only [lyapunovBackwardIter_const, F, Qtilde]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx : i + s + 1 + k + 1 = i + s + 1 + (k + 1) := by omega
        simp only [hidx, stateTransition_const, Matrix.transpose_pow]
      have hlin : |w (i + s) ⬝ᵥ costToGoLinearFinite A B Q R QT (fun _ ↦ K) T w (i + s + 1)| ≤
          c * MP * (lam / (1 - lam)) * (w (i + s) ⬝ᵥ w (i + s)) +
            c * MP * ∑' k : ℕ, lam ^ (k + 1) * (w (i + s + 1 + k) ⬝ᵥ w (i + s + 1 + k)) := by
        rw [hv_eq]
        exact abs_dotProduct_weighted_tail_le hw hc hlam hMP_nonneg hbound (fun _ ↦ hMP _) _
          (i + s)
      have htri := abs_add_le
        (w (i + s) ⬝ᵥ costToGoLinearFinite A B Q R QT (fun _ ↦ K) T w (i + s + 1))
        (w (i + s) ⬝ᵥ (lyapunovIter F Qtilde QT (T - (i + s + 1)) *ᵥ w (i + s)))
      dsimp only [dom]
      linarith
    · simp only [abs_zero]
      have hterm1 : 0 ≤ (c * MP * (lam / (1 - lam)) + MP) * (w (i + s) ⬝ᵥ w (i + s)) :=
        mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hMP_nonneg)
          (div_nonneg hlam.1.le (by linarith [hlam.2]))) hMP_nonneg) (dotProduct_self_star_nonneg _)
      have hterm2 : 0 ≤
          c * MP * ∑' k : ℕ, lam ^ (k + 1) * (w (i + s + 1 + k) ⬝ᵥ w (i + s + 1 + k)) :=
        mul_nonneg (mul_nonneg (by linarith) hMP_nonneg)
          (tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg hlam.1.le _) (dotProduct_self_star_nonneg _))
      exact add_nonneg hterm1 hterm2

omit [DecidableEq n] in
private lemma mulVec_tsum_eq (M : Matrix n n ℝ) {v : ℕ → n → ℝ} (hv : Summable v) :
    M *ᵥ (∑' j : ℕ, v j) = ∑' j : ℕ, M *ᵥ v j := by
  have hcoord : ∀ b : n, (∑' j : ℕ, v j) b = ∑' j : ℕ, v j b := fun b ↦ by
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) b) (∑' j : ℕ, v j) = _
    rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) b).map_tsum hv]
    rfl
  have hsumM : Summable (fun j : ℕ ↦ M *ᵥ v j) := by
    rw [Pi.summable]
    intro a
    simp only [Matrix.mulVec, dotProduct]
    exact summable_sum fun b _ ↦ ((Pi.summable.mp hv) b).mul_left (M a b)
  ext a
  have hL : (M *ᵥ ∑' j : ℕ, v j) a = ∑ b : n, M a b * ∑' j : ℕ, v j b := by
    simp only [Matrix.mulVec, dotProduct, hcoord]
  have hR : (∑' j : ℕ, M *ᵥ v j) a = ∑' j : ℕ, ∑ b : n, M a b * v j b := by
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a)
      (∑' j : ℕ, M *ᵥ v j) = _
    rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a).map_tsum hsumM]
    rfl
  rw [hL, hR]
  have hta : ∀ b : n, Summable (fun j : ℕ ↦ M a b * v j b) := fun b ↦
    (Pi.summable.mp hv b).mul_left (M a b)
  simp_rw [← tsum_mul_left]
  exact ((hasSum_sum fun b _ ↦ (hta b).hasSum).tsum_eq).symm

/-- Fixed-point Lyapunov equation $P = (A - B K)^\top P (A - B K) + Q + K^\top R K$ for the
infinite-horizon quadratic cost-to-go matrix $P = \mathrm{steinSeries}\ (A - B K)\ (Q + K^\top R K)$
(`main.tex:301, 310`). -/
theorem steinSeries_lyapunov_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) {K : Matrix m n ℝ} (hF : (A - B * K).IsSchurStable) :
    let P := Matrix.steinSeries (A - B * K) (Q + Kᵀ * R * K)
    P = (A - B * K)ᵀ * P * (A - B * K) + Q + Kᵀ * R * K := by
  intro P
  have hstein := hF.steinLinearMap_steinSeries (Q + Kᵀ * R * K)
  rw [Matrix.steinLinearMap_apply, sub_eq_iff_eq_add'] at hstein
  exact hstein.trans (add_assoc _ _ _).symm

/-- Infinite-horizon linear cost-to-go recurrence
$v_i = (A - B K)^\top (2 P w_i + v_{i+1})$ (`main.tex:302`). -/
theorem costToGoLinearInf_step (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) {K : Matrix m n ℝ} (hF : (A - B * K).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (i : ℕ) :
    costToGoLinearInf A B P K w i =
      (A - B * K)ᵀ *ᵥ ((2 : ℝ) • (P *ᵥ w i) + costToGoLinearInf A B P K w (i + 1)) := by
  have hsum := summable_costToGoLinearInf A B P hF hw i
  have hsum_next := summable_costToGoLinearInf A B P hF hw (i + 1)
  have hsplit :
      (∑' j : ℕ, (((A - B * K)ᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + j))) =
        (A - B * K)ᵀ *ᵥ (P *ᵥ w i) +
          (A - B * K)ᵀ *ᵥ ∑' j : ℕ, (((A - B * K)ᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + 1 + j)) := by
    rw [hsum.tsum_eq_zero_add, pow_one, mulVec_tsum_eq (A - B * K)ᵀ hsum_next, add_zero]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hidx : i + (k + 1) = i + 1 + k := by omega
    rw [hidx, pow_succ', ← mulVec_mulVec]
  rw [costToGoLinearInf_def, costToGoLinearInf_def, hsplit, smul_add, mulVec_add, mulVec_smul,
    mulVec_smul]

/-- Infinite-horizon scalar cost-to-go recurrence
$q_i = q_{i+1} + w_i^\top v_{i+1} + w_i^\top P w_i$ (`main.tex:302`). -/
theorem costToGoConstInf_step (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) {K : Matrix m n ℝ} (hF : (A - B * K).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (i : ℕ) :
    costToGoConstInf A B P K w i =
      costToGoConstInf A B P K w (i + 1) +
        w i ⬝ᵥ costToGoLinearInf A B P K w (i + 1) +
        w i ⬝ᵥ (P *ᵥ w i) := by
  have hsum := summable_costToGoConstInf A B P hF hw i
  rw [costToGoConstInf_def, hsum.tsum_eq_zero_add, add_zero, costToGoConstInf_def]
  have htail : ∑' j : ℕ, (w (i + (j + 1)) ⬝ᵥ costToGoLinearInf A B P K w (i + (j + 1) + 1) +
      w (i + (j + 1)) ⬝ᵥ (P *ᵥ w (i + (j + 1)))) =
      ∑' j : ℕ, (w (i + 1 + j) ⬝ᵥ costToGoLinearInf A B P K w (i + 1 + j + 1) +
        w (i + 1 + j) ⬝ᵥ (P *ᵥ w (i + 1 + j))) :=
    tsum_congr fun j ↦ by
      have hidx : i + (j + 1) = i + 1 + j := by omega
      simp only [hidx]
  rw [htail]
  ring

/-- **Infinite-horizon Lemma 2 (, `main.tex:280-312`, arbitrary $i \ge 0$)**:
for any static stabilizing feedback gain $K$ with $(A - B K).\mathrm{IsSchurStable}$, arbitrary
timestep $i \ge 0$ and state $x_i$, and any disturbance $w \in \mathcal{L}_2$, the infinite-horizon
cost-to-go `infFeedbackCostToGo` equals $x_i^\top P x_i + x_i^\top v_i + q_i$ where
$P = \mathrm{steinSeries}\ (A - B K)\ (Q + K^\top R K)$. -/
theorem infFeedbackCostToGo_staticFeedback_eq_quadratic (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hQT : QT.IsSymm)
    {K : Matrix m n ℝ} (hF : (A - B * K).IsSchurStable)
    (i : ℕ) (xᵢ : n → ℝ) {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    let P := Matrix.steinSeries (A - B * K) (Q + Kᵀ * R * K)
    infFeedbackCostToGo A B Q R QT (fun _ y ↦ -(K *ᵥ y)) i xᵢ w =
      xᵢ ⬝ᵥ (P *ᵥ xᵢ) +
        xᵢ ⬝ᵥ costToGoLinearInf A B P K w i +
        costToGoConstInf A B P K w i := by
  intro P
  have hquad_T : ∀ T : ℕ, i ≤ T →
      feedbackCostToGo A B Q R QT (fun _ y ↦ -(K *ᵥ y)) i T xᵢ w =
        xᵢ ⬝ᵥ (lyapunovIter (A - B * K) (Q + Kᵀ * R * K) QT (T - i) *ᵥ xᵢ) +
          xᵢ ⬝ᵥ costToGoLinearFinite A B Q R QT (fun _ ↦ K) T w i +
          costToGoConstFinite A B Q R QT (fun _ ↦ K) T w i := by
    intro T hiT
    rw [feedbackCostToGo_def,
      costToGo_timeFeedback_eq_quadratic A B hQ hR hQT (fun _ ↦ K) T w hiT xᵢ,
      lyapunovBackwardIter_const]
  have hidx : Tendsto (fun T : ℕ ↦ T - i) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + i, fun T hT ↦ by omega⟩
  have h1 : Tendsto
      (fun T : ℕ ↦ xᵢ ⬝ᵥ (lyapunovIter (A - B * K) (Q + Kᵀ * R * K) QT (T - i) *ᵥ xᵢ))
      atTop (𝓝 (xᵢ ⬝ᵥ (P *ᵥ xᵢ))) := by
    have hcont : Continuous fun M : Matrix n n ℝ ↦ xᵢ ⬝ᵥ (M *ᵥ xᵢ) := by fun_prop
    exact (hcont.tendsto P).comp ((tendsto_lyapunovIter hF (Q + Kᵀ * R * K) QT).comp hidx)
  have h2 : Tendsto
      (fun T : ℕ ↦ xᵢ ⬝ᵥ costToGoLinearFinite A B Q R QT (fun _ ↦ K) T w i)
      atTop (𝓝 (xᵢ ⬝ᵥ costToGoLinearInf A B P K w i)) :=
    ((continuous_const.dotProduct continuous_id).tendsto
      (costToGoLinearInf A B P K w i)).comp
      (tendsto_costToGoLinearFinite_const A B Q R QT hF hw i)
  have h3 : Tendsto
      (fun T : ℕ ↦ costToGoConstFinite A B Q R QT (fun _ ↦ K) T w i)
      atTop (𝓝 (costToGoConstInf A B P K w i)) :=
    tendsto_costToGoConstFinite_const A B Q R QT hF hw i
  have hlim_rhs : Tendsto
      (fun T : ℕ ↦
        xᵢ ⬝ᵥ (lyapunovIter (A - B * K) (Q + Kᵀ * R * K) QT (T - i) *ᵥ xᵢ) +
          xᵢ ⬝ᵥ costToGoLinearFinite A B Q R QT (fun _ ↦ K) T w i +
          costToGoConstFinite A B Q R QT (fun _ ↦ K) T w i)
      atTop
      (𝓝 (xᵢ ⬝ᵥ (P *ᵥ xᵢ) + xᵢ ⬝ᵥ costToGoLinearInf A B P K w i +
        costToGoConstInf A B P K w i)) :=
    (h1.add h2).add h3
  have hlim : Tendsto
      (fun T : ℕ ↦ feedbackCostToGo A B Q R QT (fun _ y ↦ -(K *ᵥ y)) i T xᵢ w)
      atTop
      (𝓝 (xᵢ ⬝ᵥ (P *ᵥ xᵢ) + xᵢ ⬝ᵥ costToGoLinearInf A B P K w i +
        costToGoConstInf A B P K w i)) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [eventually_ge_atTop i] with T hT
    exact (hquad_T T hT).symm
  exact hlim.limUnder_eq

/-- **Infinite-horizon Lemma 2 at $i = 0$ (, `main.tex:280-312`)**:
for any static stabilizing feedback gain $K$ with $(A - B K).\mathrm{IsSchurStable}$ and any
disturbance $w \in \mathcal{L}_2$, `infHorizonCost` equals $x_0^\top P x_0 + x_0^\top v_0 + q_0$
where $P = \mathrm{steinSeries}\ (A - B K)\ (Q + K^\top R K)$. -/
theorem infHorizonCost_staticFeedback_eq_quadratic (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hQT : QT.IsSymm)
    {K : Matrix m n ℝ} (hF : (A - B * K).IsSchurStable)
    (x₀ : n → ℝ) {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    let P := Matrix.steinSeries (A - B * K) (Q + Kᵀ * R * K)
    infHorizonCost A B Q R QT x₀ (policyControl A B x₀ (staticFeedbackPolicy K) w) w =
      x₀ ⬝ᵥ (P *ᵥ x₀) +
        x₀ ⬝ᵥ costToGoLinearInf A B P K w 0 +
        costToGoConstInf A B P K w 0 := by
  have htraj : ∀ t : ℕ,
      disturbedTrajectory A B x₀ (policyControl A B x₀ (staticFeedbackPolicy K) w) w t =
        feedbackTrajectoryFrom A B (fun _ y ↦ -(K *ᵥ y)) 0 x₀ w t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hpol : ∀ s : ℕ,
          policyTrajectory A B x₀ (staticFeedbackPolicy K) w s =
            feedbackTrajectoryFrom A B (fun _ y ↦ -(K *ᵥ y)) 0 x₀ w s := by
        intro s
        induction s with
        | zero => simp
        | succ s ihs =>
          simp [policyTrajectory_succ, staticFeedbackPolicy_apply, ihs]
      rw [disturbedTrajectory_succ, ih, policyControl_apply, staticFeedbackPolicy_apply,
        hpol t, feedbackTrajectoryFrom_succ]
      simp
  have hctrl : ∀ t : ℕ,
      policyControl A B x₀ (staticFeedbackPolicy K) w t =
        feedbackControl A B (fun _ y ↦ -(K *ᵥ y)) 0 x₀ w t := by
    intro t
    have hpol : policyTrajectory A B x₀ (staticFeedbackPolicy K) w t =
        feedbackTrajectoryFrom A B (fun _ y ↦ -(K *ᵥ y)) 0 x₀ w t := by
      induction t with
      | zero => simp
      | succ s ihs =>
        simp [policyTrajectory_succ, staticFeedbackPolicy_apply, ihs]
    simp [policyControl_apply, staticFeedbackPolicy_apply, feedbackControl_apply, hpol]
  have hcost_eq : ∀ T : ℕ,
      finiteHorizonCost A B Q R QT T x₀ (policyControl A B x₀ (staticFeedbackPolicy K) w) w =
        feedbackCostToGo A B Q R QT (fun _ y ↦ -(K *ᵥ y)) 0 T x₀ w := by
    intro T
    rw [finiteHorizonCost_def, feedbackCostToGo_def, costToGo_def, Nat.Ico_zero_eq_range]
    simp only [Nat.sub_zero, htraj, hctrl]
  have hinf_eq :
      infHorizonCost A B Q R QT x₀ (policyControl A B x₀ (staticFeedbackPolicy K) w) w =
        infFeedbackCostToGo A B Q R QT (fun _ y ↦ -(K *ᵥ y)) 0 x₀ w := by
    rw [infHorizonCost_def, infFeedbackCostToGo_def]
    simp only [hcost_eq]
  rw [hinf_eq]
  exact infFeedbackCostToGo_staticFeedback_eq_quadratic A B hQ hR hQT hF 0 x₀ hw

/-- **Standalone $\mathcal{H}_\infty$ specialization of Lemma 2 (,
, `main.tex:280-310`)**: under a stabilizing $\mathcal{H}_\infty$ ARE
solution $(\gamma, M)$ with $Q = C^\top C$, $R \succ 0$, $Q_T \succeq 0$, $(A, C)$ detectable,
and $w \in \mathcal{L}_2$, the infinite-horizon cost-to-go of $u^\infty = -K^\infty x$ satisfies
$J(u^\infty, w; x_i) = x_i^\top P^\infty x_i + x_i^\top v_i^\infty + q_i^\infty$ for all
$i \ge 0$ and $x_i$, together with the infinite-horizon coefficient recurrences in
`eq:cost_to_go_infty`. -/
theorem infFeedbackCostToGo_hinf_eq_quadratic {p : Type*} [Fintype p] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QT : Matrix n n ℝ} {C : Matrix p n ℝ} {γ : ℝ} {M : Matrix n n ℝ}
    (hARE : IsHInfStabilizingARE A B Q R γ M)
    (hQ : Q = Cᵀ * C) (hR : R.PosDef) (hQT : QT.PosSemidef) (hdet : Matrix.IsDetectable A C)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (i : ℕ) (xᵢ : n → ℝ) :
    let KInf := hinfFeedbackGain A B R γ M
    let FInf := A - B * KInf
    let PInf := Matrix.steinSeries FInf (Q + KInfᵀ * R * KInf)
    let vInf := costToGoLinearInf A B PInf KInf w
    let qInf := costToGoConstInf A B PInf KInf w
    infFeedbackCostToGo A B Q R QT (fun _ y ↦ -(KInf *ᵥ y)) i xᵢ w =
      xᵢ ⬝ᵥ (PInf *ᵥ xᵢ) + xᵢ ⬝ᵥ vInf i + qInf i ∧
    PInf = FInfᵀ * PInf * FInf + Q + KInfᵀ * R * KInf ∧
    vInf i = FInfᵀ *ᵥ ((2 : ℝ) • (PInf *ᵥ w i) + vInf (i + 1)) ∧
    qInf i = qInf (i + 1) + w i ⬝ᵥ vInf (i + 1) + w i ⬝ᵥ (PInf *ᵥ w i) := by
  classical
  have hQpsd : Q.PosSemidef := by
    rw [hQ, ← conjTranspose_eq_transpose_of_trivial]
    simpa only [Matrix.mul_one] using Matrix.PosSemidef.one.conjTranspose_mul_mul_same C
  have hFInf : (A - B * hinfFeedbackGain A B R γ M).IsSchurStable :=
    isSchurStable_hinfClosedLoop_of_isDetectable hARE hQ hR hdet
  exact ⟨infFeedbackCostToGo_staticFeedback_eq_quadratic A B hQpsd.isHermitian.isSymm
      hR.isHermitian.isSymm hQT.isHermitian.isSymm hFInf i xᵢ hw,
    steinSeries_lyapunov_eq A B Q R hFInf,
    costToGoLinearInf_step A B _ hFInf hw i,
    costToGoConstInf_step A B _ hFInf hw i⟩

end InfiniteHorizonCostToGo

end Papers.arxiv_2203_16237

end
