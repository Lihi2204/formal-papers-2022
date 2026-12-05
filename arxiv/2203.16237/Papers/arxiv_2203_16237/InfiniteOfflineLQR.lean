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

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Papers.arxiv_2203_16237.CostToGoInf
public import Papers.arxiv_2203_16237.FiniteOfflineLQR

import Mathlib.Algebra.Order.Star.Real

/-!
# Infinite-Horizon Offline Optimal LQR Controller and Cost-to-Go

Formalizes the infinite-horizon offline optimal LQR controller $u^\star$, its extended quadratic
cost-to-go representation, and its optimality (`eq:optimal_offline_infinite`,
`main.tex:314-326`) for Aren Karapetyan, Andrea Iannelli, and John Lygeros, *On the Regret of
$\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`).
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

private lemma tendsto_dotProduct_self_zero_of_isL2Signal {n : Type*} [Fintype n]
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    Tendsto (fun t : ℕ ↦ w t ⬝ᵥ w t) atTop (𝓝 0) :=
  (summable_dotProduct_of_isL2Signal hw).tendsto_atTop_zero

private lemma tendsto_vec_zero_of_isL2Signal {n : Type*} [Fintype n]
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    Tendsto w atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro a
  have hlim := (tendsto_dotProduct_self_zero_of_isL2Signal hw).sqrt
  rw [Real.sqrt_zero] at hlim
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) fun t ↦ ?_
  have h1 : ‖w t a‖ ≤ ‖WithLp.toLp 2 (w t)‖ := PiLp.norm_apply_le (WithLp.toLp 2 (w t)) a
  rwa [norm_toLp_eq_sqrt_dotProduct] at h1

private lemma l2_opNorm_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

private lemma l2_opNorm_transpose {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

private lemma tendsto_finset_sum_atTop {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) (f : ι → ℕ → α) (g : ι → α)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_dotProduct_zero {n : Type*} [Fintype n] {f g : ℕ → n → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ f t ⬝ᵥ g t) atTop (𝓝 0) := by
  have hcoord : ∀ a : n, Tendsto (fun t : ℕ ↦ f t a * g t a) atTop (𝓝 0) := fun a ↦ by
    simpa using (tendsto_pi_nhds.mp hf a).mul (tendsto_pi_nhds.mp hg a)
  have hsum := tendsto_finset_sum_atTop Finset.univ (fun a t ↦ f t a * g t a) (fun _ ↦ (0 : ℝ))
    fun a _ ↦ hcoord a
  simpa [dotProduct] using hsum

private lemma tendsto_mulVec_zero {n : Type*} [Fintype n] (M : Matrix n n ℝ) {f : ℕ → n → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ M *ᵥ f t) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro a
  have hcoord : ∀ b : n, Tendsto (fun t : ℕ ↦ M a b * f t b) atTop (𝓝 0) := fun b ↦ by
    simpa using tendsto_const_nhds.mul (tendsto_pi_nhds.mp hf b)
  have hsum := tendsto_finset_sum_atTop Finset.univ (fun b t ↦ M a b * f t b) (fun _ ↦ (0 : ℝ))
    fun b _ ↦ hcoord b
  simpa [Matrix.mulVec, dotProduct] using hsum

private lemma exists_gelfand_transpose_bound_zero {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) :
    ∃ c : ℝ, 1 < c ∧ ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖(Fᵀ) ^ k‖ ≤ c * lam ^ k := by
  have hρ : F.realSpectralRadius < 1 := (realSpectralRadius_lt_one_iff_isSchurStable F).mpr hF
  obtain ⟨c, hc, hbound⟩ := exists_gelfand_pow_bound hρ
  refine ⟨c, hc, (1 + F.realSpectralRadius) / 2, gelfand_decay_rate_mem_Ioo hρ, fun k ↦ ?_⟩
  cases k with
  | zero =>
    simp only [pow_zero, mul_one]
    exact l2_opNorm_one_le.trans hc.le
  | succ k =>
    rw [← Matrix.transpose_pow, l2_opNorm_transpose]
    exact hbound (k + 1) (by omega)

private lemma mulVec_tsum_eq {n : Type*} [Fintype n] (M : Matrix n n ℝ) {v : ℕ → n → ℝ}
    (hv : Summable v) :
    M *ᵥ (∑' j : ℕ, v j) = ∑' j : ℕ, M *ᵥ v j := by
  have hcoord : ∀ b : n, (∑' j : ℕ, v j) b = ∑' j : ℕ, v j b := fun b ↦ by
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) b) (∑' j : ℕ, v j) = _
    rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) b).map_tsum hv]
    rfl
  have hsumM : Summable (fun j : ℕ ↦ M *ᵥ v j) := by
    rw [Pi.summable]
    intro a
    simp only [Matrix.mulVec, dotProduct]
    exact summable_sum fun b _ ↦ (Pi.summable.mp hv b).mul_left (M a b)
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

private lemma summable_double_tail_geom {ew : ℕ → ℝ} (hew : Summable ew)
    (hew_nn : ∀ t : ℕ, 0 ≤ ew t) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) :
    Summable (fun j : ℕ ↦ ∑' k : ℕ, lam ^ k * ew (i + j + k)) := by
  have hgeom : Summable (fun k : ℕ ↦ lam ^ k) := summable_geometric_of_lt_one hlam.1.le hlam.2
  let gSwap : ℕ × ℕ → ℝ := fun p ↦ lam ^ p.1 * ew (i + p.2 + p.1)
  have hg_nn : ∀ p : ℕ × ℕ, 0 ≤ gSwap p := fun p ↦ mul_nonneg (pow_nonneg hlam.1.le _) (hew_nn _)
  have hrow : ∀ k : ℕ, Summable (fun j : ℕ ↦ gSwap (k, j)) := fun k ↦ by
    have hsub : Summable (fun j : ℕ ↦ ew (i + j + k)) :=
      ((summable_nat_add_iff (i + k)).mpr hew).congr fun j ↦ by
        rw [show j + (i + k) = i + j + k by omega]
    exact hsub.mul_left (lam ^ k)
  have hcol : Summable (fun k : ℕ ↦ ∑' j : ℕ, gSwap (k, j)) := by
    have hle : ∀ k : ℕ, (∑' j : ℕ, gSwap (k, j)) ≤ (∑' t : ℕ, ew t) * lam ^ k := fun k ↦ by
      dsimp only [gSwap]
      rw [tsum_mul_left, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam.1.le _)
      have hsub : Summable (fun j : ℕ ↦ ew (i + j + k)) :=
        ((summable_nat_add_iff (i + k)).mpr hew).congr fun j ↦ by
          rw [show j + (i + k) = i + j + k by omega]
      exact hsub.tsum_le_tsum_of_inj (fun j ↦ i + j + k)
        (fun a b hab ↦ by dsimp at hab; omega) (fun t _ ↦ hew_nn t) (fun _ ↦ le_rfl) hew
    exact (hgeom.mul_left (∑' t : ℕ, ew t)).of_nonneg_of_le
      (fun k ↦ tsum_nonneg fun j ↦ hg_nn (k, j)) hle
  have hprod : Summable (fun p : ℕ × ℕ ↦ lam ^ p.2 * ew (i + p.1 + p.2)) :=
    ((summable_prod_of_nonneg hg_nn).mpr ⟨hrow, hcol⟩).prod_symm
  have hpair := (summable_prod_of_nonneg fun p : ℕ × ℕ ↦
    mul_nonneg (pow_nonneg hlam.1.le _) (hew_nn (i + p.1 + p.2))).mp hprod
  exact hpair.2

private lemma tsum_geom_sqrt_sq_le {ew : ℕ → ℝ} (hew : Summable ew)
    (hew_nn : ∀ t : ℕ, 0 ≤ ew t) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    (∑' k : ℕ, lam ^ k * √(ew (s + k))) ^ 2 ≤
      (1 - lam)⁻¹ * ∑' k : ℕ, lam ^ k * ew (s + k) := by
  have hgeom : Summable (fun k : ℕ ↦ lam ^ k) := summable_geometric_of_lt_one hlam.1.le hlam.2
  have hew_s : Summable (fun k : ℕ ↦ ew (s + k)) :=
    ((summable_nat_add_iff s).mpr hew).congr fun k ↦ by rw [add_comm k s]
  have hs_b : Summable (fun k : ℕ ↦ lam ^ k * ew (s + k)) :=
    hew_s.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg hlam.1.le _) (hew_nn _))
      fun k ↦ mul_le_of_le_one_left (hew_nn _) (pow_le_one₀ hlam.1.le hlam.2.le)
  have hsqrt_le : ∀ k : ℕ, √(ew (s + k)) ≤ √(∑' t : ℕ, ew t) := fun k ↦ by
    refine Real.sqrt_le_sqrt ?_
    calc ew (s + k) ≤ ∑' r : ℕ, ew (s + r) := hew_s.le_tsum k fun _ _ ↦ hew_nn _
      _ ≤ ∑' t : ℕ, ew t :=
          hew_s.tsum_le_tsum_of_inj (fun r ↦ s + r) (add_right_injective s)
            (fun _ _ ↦ hew_nn _) (fun _ ↦ le_rfl) hew
  have hs_a : Summable (fun k : ℕ ↦ lam ^ k * √(ew (s + k))) :=
    (hgeom.mul_right (√(∑' t : ℕ, ew t))).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (pow_nonneg hlam.1.le _) (Real.sqrt_nonneg _))
      fun k ↦ mul_le_mul_of_nonneg_left (hsqrt_le k) (pow_nonneg hlam.1.le _)
  have hfin : ∀ N : ℕ, (∑ k ∈ Finset.range N, lam ^ k * √(ew (s + k))) ^ 2 ≤
      (1 - lam)⁻¹ * ∑' k : ℕ, lam ^ k * ew (s + k) := fun N ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun k ↦ √(lam ^ k)) (fun k ↦ √(lam ^ k) * √(ew (s + k)))
    have hleft : ∑ k ∈ Finset.range N, √(lam ^ k) * (√(lam ^ k) * √(ew (s + k))) =
        ∑ k ∈ Finset.range N, lam ^ k * √(ew (s + k)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hlam.1.le _)]
    have h1 : ∑ k ∈ Finset.range N, √(lam ^ k) ^ 2 ≤ (1 - lam)⁻¹ := by
      have hsq : ∑ k ∈ Finset.range N, √(lam ^ k) ^ 2 = ∑ k ∈ Finset.range N, lam ^ k :=
        Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (pow_nonneg hlam.1.le _)
      rw [hsq, ← tsum_geometric_of_lt_one hlam.1.le hlam.2]
      exact hgeom.sum_le_tsum _ fun _ _ ↦ pow_nonneg hlam.1.le _
    have h2 : ∑ k ∈ Finset.range N, (√(lam ^ k) * √(ew (s + k))) ^ 2 ≤
        ∑' k : ℕ, lam ^ k * ew (s + k) := by
      have hsq : ∑ k ∈ Finset.range N, (√(lam ^ k) * √(ew (s + k))) ^ 2 =
          ∑ k ∈ Finset.range N, lam ^ k * ew (s + k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_pow, Real.sq_sqrt (pow_nonneg hlam.1.le _), Real.sq_sqrt (hew_nn _)]
      rw [hsq]
      exact hs_b.sum_le_tsum _ fun _ _ ↦ mul_nonneg (pow_nonneg hlam.1.le _) (hew_nn _)
    rw [hleft] at hcs
    exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (inv_nonneg.mpr (by linarith [hlam.2])))
  exact le_of_tendsto' (hs_a.hasSum.tendsto_sum_nat.pow 2) hfin

end PrivateHelpers

/-! ### Infinite-horizon offline optimal LQR controller and cost-to-go -/

section InfiniteOfflineLQR

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Infinite-horizon auxiliary disturbance-preview vector
$G_i = \sum_{j=0}^\infty (F^\top)^j P w_{i+j}$, where $F = A - B K$ and
$K = (R + B^\top P B)^{-1} B^\top P A$ (`main.tex:326`). -/
noncomputable def offlineGInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (w : ℕ → n → ℝ) (i : ℕ) : n → ℝ :=
  ∑' j : ℕ, ((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (i + j))

/-- Definitional formula for `offlineGInf`. -/
theorem offlineGInf_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (w : ℕ → n → ℝ) (i : ℕ) :
    offlineGInf A B R P w i =
      ∑' j : ℕ, ((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (i + j)) := by
  unfold offlineGInf
  rfl

/-- Infinite-horizon offline optimal LQR state-disturbance feedback law
(`eq:optimal_offline_infinite`, `main.tex:316`):
$u_t^\star(x) = -K x - (R + B^\top P B)^{-1} B^\top G_t(w)$. -/
noncomputable def offlineOptimalFeedbackInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (w : ℕ → n → ℝ) (t : ℕ) (x : n → ℝ) : m → ℝ :=
  -(Matrix.lqrGain A B R P *ᵥ x +
    (Matrix.lqrControlHessian B R P)⁻¹ *ᵥ (Bᵀ *ᵥ offlineGInf A B R P w t))

/-- Definitional formula for `offlineOptimalFeedbackInf`. -/
theorem offlineOptimalFeedbackInf_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (w : ℕ → n → ℝ) (t : ℕ) (x : n → ℝ) :
    offlineOptimalFeedbackInf A B R P w t x =
      -(Matrix.lqrGain A B R P *ᵥ x +
        (Matrix.lqrControlHessian B R P)⁻¹ *ᵥ (Bᵀ *ᵥ offlineGInf A B R P w t)) := by
  unfold offlineOptimalFeedbackInf
  rfl

/-- Infinite-horizon offline optimal LQR state trajectory $x_t^\star$ (`main.tex:316`). -/
noncomputable def offlineOptimalTrajectoryInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) : ℕ → n → ℝ :=
  feedbackTrajectoryFrom A B (offlineOptimalFeedbackInf A B R P w) 0 x₀ w

/-- Definitional formula for `offlineOptimalTrajectoryInf`. -/
theorem offlineOptimalTrajectoryInf_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    offlineOptimalTrajectoryInf A B R P x₀ w =
      feedbackTrajectoryFrom A B (offlineOptimalFeedbackInf A B R P w) 0 x₀ w := by
  unfold offlineOptimalTrajectoryInf
  rfl

/-- Infinite-horizon offline optimal LQR control sequence $u_t^\star$ (`main.tex:316`). -/
noncomputable def offlineOptimalControlInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) : ℕ → m → ℝ :=
  feedbackControl A B (offlineOptimalFeedbackInf A B R P w) 0 x₀ w

/-- Definitional formula for `offlineOptimalControlInf`. -/
theorem offlineOptimalControlInf_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    offlineOptimalControlInf A B R P x₀ w =
      feedbackControl A B (offlineOptimalFeedbackInf A B R P w) 0 x₀ w := by
  unfold offlineOptimalControlInf
  rfl

/-- Infinite-horizon constant cost-to-go scalar $q_i$ for the offline optimal LQR controller
(`main.tex:324`):
$q_i = \sum_{j=0}^\infty (w_{i+j}^\top v_{i+j+1} + w_{i+j}^\top P w_{i+j} -
G_{i+j}^\top H G_{i+j})$. -/
noncomputable def offlineCostToGoConstInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (w : ℕ → n → ℝ) (i : ℕ) : ℝ :=
  ∑' j : ℕ,
    (w (i + j) ⬝ᵥ costToGoLinearInf A B P (Matrix.lqrGain A B R P) w (i + j + 1) +
      w (i + j) ⬝ᵥ (P *ᵥ w (i + j)) -
      offlineGInf A B R P w (i + j) ⬝ᵥ
        (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w (i + j)))

/-- Definitional formula for `offlineCostToGoConstInf`. -/
theorem offlineCostToGoConstInf_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (w : ℕ → n → ℝ) (i : ℕ) :
    offlineCostToGoConstInf A B R P w i =
      ∑' j : ℕ,
        (w (i + j) ⬝ᵥ costToGoLinearInf A B P (Matrix.lqrGain A B R P) w (i + j + 1) +
          w (i + j) ⬝ᵥ (P *ᵥ w (i + j)) -
          offlineGInf A B R P w (i + j) ⬝ᵥ
            (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w (i + j))) := by
  unfold offlineCostToGoConstInf
  rfl

omit [DecidableEq n] [DecidableEq m] in
/-- One-step finite-horizon cost recurrence expressing `finiteHorizonCost` at $T + 1$ in terms of
horizon $T$ plus the new stage cost and terminal cost adjustment. -/
theorem finiteHorizonCost_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    finiteHorizonCost A B Q R QT (T + 1) x₀ u w =
      finiteHorizonCost A B Q R QT T x₀ u w -
        disturbedTrajectory A B x₀ u w T ⬝ᵥ (QT *ᵥ disturbedTrajectory A B x₀ u w T) +
        disturbedTrajectory A B x₀ u w T ⬝ᵥ (Q *ᵥ disturbedTrajectory A B x₀ u w T) +
        u T ⬝ᵥ (R *ᵥ u T) +
        disturbedTrajectory A B x₀ u w (T + 1) ⬝ᵥ
          (QT *ᵥ disturbedTrajectory A B x₀ u w (T + 1)) := by
  rw [finiteHorizonCost_def, finiteHorizonCost_def, Finset.sum_range_succ]
  ring

/-- Summability of the series defining `offlineGInf`. -/
theorem summable_offlineGInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (i : ℕ) :
    Summable (fun j : ℕ ↦ ((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (i + j))) := by
  obtain ⟨c, hc, lam, hlam, hbound⟩ := exists_gelfand_transpose_bound_zero hF
  obtain ⟨normP, hnormP⟩ : ∃ r : ℝ, r = ‖P‖ := ⟨‖P‖, rfl⟩
  have hnormP_nn : 0 ≤ normP := hnormP ▸ norm_nonneg P
  have hgeom : Summable (fun j : ℕ ↦ (c * normP * infL2Norm w) * lam ^ j) :=
    (summable_geometric_of_lt_one hlam.1.le hlam.2).mul_left _
  refine Summable.of_norm_bounded hgeom fun j ↦ ?_
  have h1 : ‖((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (i + j))‖ ≤
      ‖WithLp.toLp 2 (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (i + j)))‖ :=
    pi_norm_le_toLp_norm _
  have h2 := (mulVec_norm_le (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j) (P *ᵥ w (i + j))).trans
    (mul_le_mul_of_nonneg_left (mulVec_norm_le P (w (i + j))) (norm_nonneg _))
  have h3 : ‖WithLp.toLp 2 (w (i + j))‖ ≤ infL2Norm w := by
    rw [norm_toLp_eq_sqrt_dotProduct]
    exact sqrt_dotProduct_le_infL2Norm hw (i + j)
  calc ‖((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (i + j))‖
      ≤ ‖((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j‖ * (‖P‖ * ‖WithLp.toLp 2 (w (i + j))‖) :=
        h1.trans h2
    _ ≤ (c * lam ^ j) * (normP * infL2Norm w) := by
        refine mul_le_mul (hbound j)
          (mul_le_mul (hnormP.symm.le) h3 (norm_nonneg _) hnormP_nn)
          (mul_nonneg (norm_nonneg P) (norm_nonneg _))
          (mul_nonneg (by linarith) (pow_nonneg hlam.1.le _))
    _ = (c * normP * infL2Norm w) * lam ^ j := by ring

/-- One-step recursion `G_i = P w_i + Fᵀ G_{i+1}` (`main.tex:326`). -/
theorem offlineGInf_eq_add_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (i : ℕ) :
    offlineGInf A B R P w i =
      P *ᵥ w i + (A - B * Matrix.lqrGain A B R P)ᵀ *ᵥ offlineGInf A B R P w (i + 1) := by
  let F := A - B * Matrix.lqrGain A B R P
  have hsum := summable_offlineGInf A B R P hF hw i
  have hsum1 := summable_offlineGInf A B R P hF hw (i + 1)
  have hshift :
      (∑' j : ℕ, ((Fᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + (j + 1)))) =
        Fᵀ *ᵥ offlineGInf A B R P w (i + 1) := by
    have hterm :
        (fun j : ℕ ↦ ((Fᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (i + (j + 1)))) =
          fun j : ℕ ↦ Fᵀ *ᵥ (((Fᵀ) ^ j) *ᵥ (P *ᵥ w (i + 1 + j))) := by
      funext j
      have hidx : i + (j + 1) = i + 1 + j := by omega
      rw [pow_succ', ← mulVec_mulVec, hidx]
    rw [hterm]
    exact (mulVec_tsum_eq Fᵀ hsum1).symm
  dsimp only [offlineGInf]
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.add_zero, pow_zero, Matrix.one_mulVec]
  rw [hshift]
  dsimp only [F, offlineGInf]

/-- Identity `2 G_i = 2 P w_i + v_{i+1}` relating `offlineGInf` and `costToGoLinearInf`. -/
theorem two_smul_offlineGInf_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (i : ℕ) :
    (2 : ℝ) • offlineGInf A B R P w i =
      (2 : ℝ) • (P *ᵥ w i) +
        costToGoLinearInf A B P (Matrix.lqrGain A B R P) w (i + 1) := by
  rw [offlineGInf_eq_add_succ A B R P hF hw i, smul_add, costToGoLinearInf_def, offlineGInf]
  congr 1
  rw [mulVec_tsum_eq _ (summable_offlineGInf A B R P hF hw (i + 1))]
  congr 1
  congr 1
  funext j
  rw [pow_succ', ← mulVec_mulVec]

/-- Identity `v_i = 2 Fᵀ G_i` (`main.tex:323, 326`). -/
theorem costToGoLinearInf_lqr_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (i : ℕ) :
    costToGoLinearInf A B P (Matrix.lqrGain A B R P) w i =
      (2 : ℝ) • ((A - B * Matrix.lqrGain A B R P)ᵀ *ᵥ offlineGInf A B R P w i) := by
  rw [costToGoLinearInf_def, offlineGInf,
    mulVec_tsum_eq _ (summable_offlineGInf A B R P hF hw i)]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [pow_succ', ← mulVec_mulVec]

/-- Decay `G_t(w) → 0` as `t → ∞` when $w \in \mathcal{L}_2$. -/
theorem tendsto_offlineGInf_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    Tendsto (fun t : ℕ ↦ offlineGInf A B R P w t) atTop (𝓝 0) := by
  obtain ⟨c, hc, lam, hlam, hbound⟩ := exists_gelfand_transpose_bound_zero hF
  obtain ⟨normP, hnormP⟩ : ∃ r : ℝ, r = ‖P‖ := ⟨‖P‖, rfl⟩
  have hnormP_nn : 0 ≤ normP := hnormP ▸ norm_nonneg P
  have hw_lim : Tendsto (fun s : ℕ ↦ √(w s ⬝ᵥ w s)) atTop (𝓝 0) := by
    have h := (tendsto_dotProduct_self_zero_of_isL2Signal hw).sqrt
    rwa [Real.sqrt_zero] at h
  rw [tendsto_pi_nhds]
  intro a
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hgeom : Summable (fun j : ℕ ↦ c * normP * lam ^ j) :=
    (summable_geometric_of_lt_one hlam.1.le hlam.2).mul_left _
  have hC_pos : 0 < ∑' j : ℕ, c * normP * lam ^ j + 1 := by
    have hnn : 0 ≤ ∑' j : ℕ, c * normP * lam ^ j :=
      tsum_nonneg fun j ↦ mul_nonneg (mul_nonneg (by linarith) hnormP_nn) (pow_nonneg hlam.1.le _)
    linarith
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hw_lim) (ε / (∑' j : ℕ, c * normP * lam ^ j + 1))
    (div_pos hε hC_pos)
  refine ⟨T₀, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, Pi.zero_apply, sub_zero]
  have hsum := summable_offlineGInf A B R P hF hw t
  have hcoord_sum : Summable (fun j : ℕ ↦
      (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (t + j))) a) :=
    Pi.summable.mp hsum a
  have hproj : offlineGInf A B R P w t a =
      ∑' j : ℕ, (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (t + j))) a := by
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a)
      (∑' j : ℕ, ((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (t + j))) = _
    rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a).map_tsum hsum]
    rfl
  rw [hproj]
  set δ := ε / (∑' j : ℕ, c * normP * lam ^ j + 1)
  have hterm_le : ∀ j : ℕ,
      |(((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (t + j))) a| ≤
        (c * normP * lam ^ j) * δ := by
    intro j
    have hw_j : √(w (t + j) ⬝ᵥ w (t + j)) ≤ δ := by
      have h0 := hT₀ (t + j) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h0
      exact h0.le
    have h1 : ‖(((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (t + j))) a‖ ≤
        ‖WithLp.toLp 2 (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (t + j)))‖ :=
      PiLp.norm_apply_le
        (WithLp.toLp 2 (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (t + j)))) a
    have h2 := (mulVec_norm_le (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j) (P *ᵥ w (t + j))).trans
      (mul_le_mul_of_nonneg_left (mulVec_norm_le P (w (t + j))) (norm_nonneg _))
    rw [Real.norm_eq_abs] at h1
    rw [norm_toLp_eq_sqrt_dotProduct (w (t + j))] at h2
    calc |(((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (t + j))) a|
        ≤ ‖((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j‖ * (‖P‖ * √(w (t + j) ⬝ᵥ w (t + j))) :=
          h1.trans h2
      _ ≤ (c * lam ^ j) * (normP * δ) := by
          refine mul_le_mul (hbound j)
            (mul_le_mul hnormP.symm.le hw_j (Real.sqrt_nonneg _) hnormP_nn)
            (mul_nonneg (norm_nonneg P) (Real.sqrt_nonneg _))
            (mul_nonneg (by linarith) (pow_nonneg hlam.1.le _))
      _ = (c * normP * lam ^ j) * δ := by ring
  have hnorm_tsum := norm_tsum_le_tsum_norm hcoord_sum.norm
  simp only [Real.norm_eq_abs] at hnorm_tsum
  have hle_sum : |∑' j : ℕ, (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (t + j))) a| ≤
      (∑' j : ℕ, c * normP * lam ^ j) * δ := by
    calc |∑' j : ℕ, (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (t + j))) a|
        ≤ ∑' j : ℕ, |(((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (t + j))) a| :=
          hnorm_tsum
      _ ≤ ∑' j : ℕ, (c * normP * lam ^ j) * δ :=
          hcoord_sum.abs.tsum_le_tsum hterm_le (hgeom.mul_right δ)
      _ = (∑' j : ℕ, c * normP * lam ^ j) * δ := tsum_mul_right
  have hlt : (∑' j : ℕ, c * normP * lam ^ j) * δ < ε := by
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_iff₀ hC_pos]
    nlinarith [div_pos hε hC_pos]
  exact hle_sum.trans_lt hlt

omit [DecidableEq m] in
/-- Decay `costToGoLinearInf A B P K w t → 0` as `t → ∞` when $F = A - B K$ is Schur stable and
$w \in \mathcal{L}_2$. -/
theorem tendsto_costToGoLinearInf_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) {K : Matrix m n ℝ} (hF : (A - B * K).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    Tendsto (fun t : ℕ ↦ costToGoLinearInf A B P K w t) atTop (𝓝 0) := by
  have hρ : (A - B * K).realSpectralRadius < 1 :=
    (realSpectralRadius_lt_one_iff_isSchurStable _).mpr hF
  obtain ⟨c, hc, hbound⟩ := exists_gelfand_pow_bound hρ
  set lam := (1 + (A - B * K).realSpectralRadius) / 2
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := gelfand_decay_rate_mem_Ioo hρ
  obtain ⟨normP, hnormP⟩ : ∃ r : ℝ, r = ‖P‖ := ⟨‖P‖, rfl⟩
  have hnormP_nn : 0 ≤ normP := hnormP ▸ norm_nonneg P
  have hw_lim : Tendsto (fun s : ℕ ↦ √(w s ⬝ᵥ w s)) atTop (𝓝 0) := by
    have h := (tendsto_dotProduct_self_zero_of_isL2Signal hw).sqrt
    rwa [Real.sqrt_zero] at h
  rw [tendsto_pi_nhds]
  intro a
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hgeom : Summable (fun j : ℕ ↦ 2 * c * normP * lam ^ (j + 1)) :=
    ((summable_geometric_of_lt_one hlam.1.le hlam.2).comp_injective
      (add_left_injective 1)).mul_left _
  have hC_pos : 0 < ∑' j : ℕ, 2 * c * normP * lam ^ (j + 1) + 1 := by
    have hnn : 0 ≤ ∑' j : ℕ, 2 * c * normP * lam ^ (j + 1) :=
      tsum_nonneg fun j ↦
        mul_nonneg (mul_nonneg (by linarith) hnormP_nn) (pow_nonneg hlam.1.le _)
    linarith
  obtain ⟨T₀, hT₀⟩ :=
    (Metric.tendsto_atTop.mp hw_lim) (ε / (∑' j : ℕ, 2 * c * normP * lam ^ (j + 1) + 1))
      (div_pos hε hC_pos)
  refine ⟨T₀, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, Pi.zero_apply, sub_zero]
  have hsum := summable_costToGoLinearInf A B P hF hw t
  have hcoord_sum : Summable (fun j : ℕ ↦
      (((A - B * K)ᵀ) ^ (j + 1) *ᵥ (P *ᵥ w (t + j))) a) :=
    Pi.summable.mp hsum a
  have hproj : costToGoLinearInf A B P K w t a =
      2 * ∑' j : ℕ, (((A - B * K)ᵀ) ^ (j + 1) *ᵥ (P *ᵥ w (t + j))) a := by
    rw [costToGoLinearInf_def, Pi.smul_apply, smul_eq_mul]
    congr 1
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a)
      (∑' j : ℕ, (((A - B * K)ᵀ) ^ (j + 1)) *ᵥ (P *ᵥ w (t + j))) = _
    rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a).map_tsum hsum]
    rfl
  rw [hproj, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  set δ := ε / (∑' j : ℕ, 2 * c * normP * lam ^ (j + 1) + 1)
  have hterm_le : ∀ j : ℕ,
      2 * |(((A - B * K)ᵀ) ^ (j + 1) *ᵥ (P *ᵥ w (t + j))) a| ≤
        (2 * c * normP * lam ^ (j + 1)) * δ := by
    intro j
    have hw_j : √(w (t + j) ⬝ᵥ w (t + j)) ≤ δ := by
      have h0 := hT₀ (t + j) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h0
      exact h0.le
    have h1 : ‖(((A - B * K)ᵀ) ^ (j + 1) *ᵥ (P *ᵥ w (t + j))) a‖ ≤
        ‖WithLp.toLp 2 (((A - B * K)ᵀ) ^ (j + 1) *ᵥ (P *ᵥ w (t + j)))‖ :=
      PiLp.norm_apply_le
        (WithLp.toLp 2 (((A - B * K)ᵀ) ^ (j + 1) *ᵥ (P *ᵥ w (t + j)))) a
    have h2 := (mulVec_norm_le (((A - B * K)ᵀ) ^ (j + 1)) (P *ᵥ w (t + j))).trans
      (mul_le_mul_of_nonneg_left (mulVec_norm_le P (w (t + j))) (norm_nonneg _))
    have hnormF : ‖((A - B * K)ᵀ) ^ (j + 1)‖ = ‖(A - B * K) ^ (j + 1)‖ := by
      rw [← Matrix.transpose_pow, l2_opNorm_transpose]
    rw [hnormF] at h2
    rw [Real.norm_eq_abs] at h1
    rw [norm_toLp_eq_sqrt_dotProduct (w (t + j))] at h2
    calc 2 * |(((A - B * K)ᵀ) ^ (j + 1) *ᵥ (P *ᵥ w (t + j))) a|
        ≤ 2 * (‖(A - B * K) ^ (j + 1)‖ * (‖P‖ * √(w (t + j) ⬝ᵥ w (t + j)))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
      _ ≤ 2 * ((c * lam ^ (j + 1)) * (normP * δ)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul (hbound (j + 1) (by omega))
              (mul_le_mul hnormP.symm.le hw_j (Real.sqrt_nonneg _) hnormP_nn)
              (mul_nonneg (norm_nonneg P) (Real.sqrt_nonneg _))
              (mul_nonneg (by linarith) (pow_nonneg hlam.1.le _)))
            (by norm_num)
      _ = (2 * c * normP * lam ^ (j + 1)) * δ := by ring
  have hnorm_tsum := norm_tsum_le_tsum_norm hcoord_sum.norm
  simp only [Real.norm_eq_abs] at hnorm_tsum
  have hle_sum : 2 * |∑' j : ℕ, (((A - B * K)ᵀ) ^ (j + 1) *ᵥ (P *ᵥ w (t + j))) a| ≤
      (∑' j : ℕ, 2 * c * normP * lam ^ (j + 1)) * δ := by
    calc 2 * |∑' j : ℕ, (((A - B * K)ᵀ) ^ (j + 1) *ᵥ (P *ᵥ w (t + j))) a|
        ≤ 2 * ∑' j : ℕ, |(((A - B * K)ᵀ) ^ (j + 1) *ᵥ (P *ᵥ w (t + j))) a| :=
          mul_le_mul_of_nonneg_left hnorm_tsum (by norm_num)
      _ = ∑' j : ℕ, 2 * |(((A - B * K)ᵀ) ^ (j + 1) *ᵥ (P *ᵥ w (t + j))) a| :=
          tsum_mul_left.symm
      _ ≤ ∑' j : ℕ, (2 * c * normP * lam ^ (j + 1)) * δ :=
          hcoord_sum.abs.mul_left 2 |>.tsum_le_tsum hterm_le (hgeom.mul_right δ)
      _ = (∑' j : ℕ, 2 * c * normP * lam ^ (j + 1)) * δ := tsum_mul_right
  have hlt : (∑' j : ℕ, 2 * c * normP * lam ^ (j + 1)) * δ < ε := by
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_iff₀ hC_pos]
    nlinarith [div_pos hε hC_pos]
  exact hle_sum.trans_lt hlt

/-- Decay of the offline optimal state trajectory $x_t^\star \to 0$ as $t \to \infty$ when
$F = A - B K$ is Schur stable and $w \in \mathcal{L}_2$. -/
theorem tendsto_offlineOptimalTrajectoryInf_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    (x₀ : n → ℝ) {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    Tendsto (offlineOptimalTrajectoryInf A B R P x₀ w) atTop (𝓝 0) := by
  let F := A - B * Matrix.lqrGain A B R P
  let H := lqrQuadCoupling B R P
  let d : ℕ → n → ℝ := fun t ↦ w t - H *ᵥ offlineGInf A B R P w t
  have hx_step : ∀ t : ℕ,
      offlineOptimalTrajectoryInf A B R P x₀ w (t + 1) =
        F *ᵥ offlineOptimalTrajectoryInf A B R P x₀ w t + d t := by
    intro t
    dsimp only [offlineOptimalTrajectoryInf, F, H, d]
    rw [feedbackTrajectoryFrom_succ, Nat.zero_add, offlineOptimalFeedbackInf_def, mulVec_neg,
      mulVec_add, lqrQuadCoupling_def, Matrix.mul_assoc B, ← mulVec_mulVec, ← mulVec_mulVec,
      sub_mulVec, mulVec_mulVec]
    abel
  have hx_closed : ∀ t : ℕ,
      offlineOptimalTrajectoryInf A B R P x₀ w t =
        (F ^ t) *ᵥ x₀ + ∑ k ∈ Finset.range t, (F ^ (t - 1 - k)) *ᵥ d k := by
    intro t
    induction t with
    | zero => simp [offlineOptimalTrajectoryInf]
    | succ t ih =>
      rw [hx_step t, ih, mulVec_add, mulVec_mulVec, ← pow_succ', Finset.sum_range_succ,
        mulVec_sum]
      simp only [Nat.succ_sub_one, Nat.sub_self, pow_zero, Matrix.one_mulVec]
      rw [add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < t := Finset.mem_range.mp hk
      have hidx : t - k = (t - 1 - k) + 1 := by omega
      rw [mulVec_mulVec, ← pow_succ', hidx]
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    have hw_lim := tendsto_vec_zero_of_isL2Signal hw
    have hHG_lim := tendsto_mulVec_zero H (tendsto_offlineGInf_zero A B R P hF hw)
    simpa [d] using hw_lim.sub hHG_lim
  have hρ : F.realSpectralRadius < 1 := (realSpectralRadius_lt_one_iff_isSchurStable F).mpr hF
  obtain ⟨c, hc, hbound⟩ := exists_gelfand_pow_bound hρ
  set lam := (1 + F.realSpectralRadius) / 2
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := gelfand_decay_rate_mem_Ioo hρ
  have hbound0 : ∀ k : ℕ, ‖F ^ k‖ ≤ c * lam ^ k := by
    intro k
    cases k with
    | zero =>
      simp only [pow_zero, mul_one]
      exact l2_opNorm_one_le.trans hc.le
    | succ k => exact hbound (k + 1) (by omega)
  have h1_lim : Tendsto (fun t : ℕ ↦ (F ^ t) *ᵥ x₀) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro a
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdom : Tendsto (fun t : ℕ ↦ (c * ‖WithLp.toLp 2 x₀‖) * lam ^ t) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).const_mul
        (c * ‖WithLp.toLp 2 x₀‖)
      rwa [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
      (fun _ ↦ norm_nonneg _) fun t ↦ ?_
    have hpa : ‖((F ^ t) *ᵥ x₀) a‖ ≤ ‖WithLp.toLp 2 ((F ^ t) *ᵥ x₀)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 ((F ^ t) *ᵥ x₀)) a
    calc ‖((F ^ t) *ᵥ x₀) a‖
        ≤ ‖F ^ t‖ * ‖WithLp.toLp 2 x₀‖ := hpa.trans (mulVec_norm_le (F ^ t) x₀)
      _ ≤ (c * lam ^ t) * ‖WithLp.toLp 2 x₀‖ :=
          mul_le_mul_of_nonneg_right (hbound0 t) (norm_nonneg _)
      _ = (c * ‖WithLp.toLp 2 x₀‖) * lam ^ t := by ring
  have hd_lp : Tendsto (fun k : ℕ ↦ ‖WithLp.toLp 2 (d k)‖) atTop (𝓝 0) := by
    have h := tendsto_pi_nhds.mp hd_lim
    have hsum_coord : Tendsto (fun k : ℕ ↦ ∑ b : n, ‖d k b‖ ^ 2) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _b : n, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finset_sum_atTop Finset.univ (fun b k ↦ ‖d k b‖ ^ 2) (fun _ ↦ (0 : ℝ))
        fun b _ ↦ ((tendsto_zero_iff_norm_tendsto_zero.mp (h b)).pow 2).trans_eq (by norm_num)
    have hsqrt := hsum_coord.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [EuclideanSpace.norm_eq]
  have h2_lim : Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range t, (F ^ (t - 1 - k)) *ᵥ d k)
      atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro a
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Md, hMd_pos, hMd⟩ : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖WithLp.toLp 2 (d k)‖ ≤ M := by
      obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hd_lp) 1 zero_lt_one
      refine ⟨max 1 (∑ r ∈ Finset.range K₁, ‖WithLp.toLp 2 (d r)‖) + 1, by positivity, fun k ↦ ?_⟩
      by_cases hk : K₁ ≤ k
      · have h0 := hK₁ k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
        have hm : (1 : ℝ) ≤ max 1 (∑ r ∈ Finset.range K₁, ‖WithLp.toLp 2 (d r)‖) := le_max_left _ _
        linarith
      · push Not at hk
        have hle : ‖WithLp.toLp 2 (d k)‖ ≤ ∑ r ∈ Finset.range K₁, ‖WithLp.toLp 2 (d r)‖ :=
          Finset.single_le_sum (fun r _ ↦ norm_nonneg (WithLp.toLp 2 (d r)))
            (Finset.mem_range.mpr hk)
        have hm : ∑ r ∈ Finset.range K₁, ‖WithLp.toLp 2 (d r)‖ ≤
            max 1 (∑ r ∈ Finset.range K₁, ‖WithLp.toLp 2 (d r)‖) := le_max_right _ _
        linarith
    have h1_lam : 0 < 1 - lam := by linarith [hlam.2]
    have hC1 : 0 < c / (1 - lam) + 1 := by positivity
    obtain ⟨K₀, hK₀⟩ :=
      (Metric.tendsto_atTop.mp hd_lp) ((ε / 2) / (c / (1 - lam) + 1)) (div_pos (half_pos hε) hC1)
    have hpow_lim : Tendsto (fun t : ℕ ↦ (K₀ : ℝ) * (c * Md) * lam ^ (t - K₀)) atTop (𝓝 0) := by
      have ht_idx : Tendsto (fun t : ℕ ↦ t - K₀) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + K₀, fun t ht ↦ by omega⟩
      have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).comp ht_idx).const_mul
        ((K₀ : ℝ) * (c * Md))
      rwa [mul_zero] at h
    obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hpow_lim) (ε / 2) (half_pos hε)
    refine ⟨max K₀ T₁, fun t ht ↦ ?_⟩
    have htK : K₀ ≤ t := le_trans (le_max_left _ _) ht
    have htT : T₁ ≤ t := le_trans (le_max_right _ _) ht
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    have hpa : |(∑ k ∈ Finset.range t, (F ^ (t - 1 - k)) *ᵥ d k) a| ≤
        ∑ k ∈ Finset.range K₀, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖ +
          ∑ k ∈ Finset.Ico K₀ t, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖ := by
      calc |(∑ k ∈ Finset.range t, (F ^ (t - 1 - k)) *ᵥ d k) a|
          = |∑ k ∈ Finset.range t, ((F ^ (t - 1 - k)) *ᵥ d k) a| := by simp
        _ ≤ ∑ k ∈ Finset.range t, |((F ^ (t - 1 - k)) *ᵥ d k) a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range t, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖ :=
            Finset.sum_le_sum fun k _ ↦
              PiLp.norm_apply_le (WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)) a
        _ = ∑ k ∈ Finset.range K₀, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖ +
              ∑ k ∈ Finset.Ico K₀ t, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖ :=
            (Finset.sum_range_add_sum_Ico
              (fun k ↦ ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖) htK).symm
    have hhead : ∑ k ∈ Finset.range K₀, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖ < ε / 2 := by
      have hle : ∑ k ∈ Finset.range K₀, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖ ≤
          (K₀ : ℝ) * (c * Md) * lam ^ (t - K₀) := by
        calc ∑ k ∈ Finset.range K₀, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖
            ≤ ∑ _k ∈ Finset.range K₀, (c * Md) * lam ^ (t - K₀) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hklt : k < K₀ := Finset.mem_range.mp hk
              have hexp : t - K₀ ≤ t - 1 - k := by omega
              calc ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖
                  ≤ ‖F ^ (t - 1 - k)‖ * ‖WithLp.toLp 2 (d k)‖ := mulVec_norm_le _ _
                _ ≤ (c * lam ^ (t - 1 - k)) * Md :=
                    mul_le_mul (hbound0 _) (hMd k) (norm_nonneg _)
                      (mul_nonneg (by linarith) (pow_nonneg hlam.1.le _))
                _ ≤ (c * lam ^ (t - K₀)) * Md :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left
                        (pow_le_pow_of_le_one hlam.1.le hlam.2.le hexp) (by linarith))
                      hMd_pos.le
                _ = (c * Md) * lam ^ (t - K₀) := by ring
          _ = (K₀ : ℝ) * (c * Md) * lam ^ (t - K₀) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have h0 := hT₁ t htT
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg K₀)
          (mul_nonneg (by linarith) hMd_pos.le)) (pow_nonneg hlam.1.le _))] at h0
      exact hle.trans_lt h0
    have htail : ∑ k ∈ Finset.Ico K₀ t, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖ < ε / 2 := by
      set δ := (ε / 2) / (c / (1 - lam) + 1)
      have hle : ∑ k ∈ Finset.Ico K₀ t, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖ ≤
          (c / (1 - lam)) * δ := by
        calc ∑ k ∈ Finset.Ico K₀ t, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖
            ≤ ∑ k ∈ Finset.Ico K₀ t, (c * δ) * lam ^ (t - 1 - k) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkge : K₀ ≤ k := (Finset.mem_Ico.mp hk).1
              have hdk : ‖WithLp.toLp 2 (d k)‖ ≤ δ := by
                have h0 := hK₀ k hkge
                rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
                exact h0.le
              calc ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖
                  ≤ ‖F ^ (t - 1 - k)‖ * ‖WithLp.toLp 2 (d k)‖ := mulVec_norm_le _ _
                _ ≤ (c * lam ^ (t - 1 - k)) * δ :=
                    mul_le_mul (hbound0 _) hdk (norm_nonneg _)
                      (mul_nonneg (by linarith) (pow_nonneg hlam.1.le _))
                _ = (c * δ) * lam ^ (t - 1 - k) := by ring
          _ = (c * δ) * ∑ k ∈ Finset.Ico K₀ t, lam ^ (t - 1 - k) := by rw [← Finset.mul_sum]
          _ ≤ (c * δ) * ∑ r ∈ Finset.range (t - K₀), lam ^ r := by
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (by linarith) (div_nonneg (half_pos hε).le hC1.le))
              have hbij : ∑ k ∈ Finset.Ico K₀ t, lam ^ (t - 1 - k) =
                  ∑ r ∈ Finset.range (t - K₀), lam ^ r := by
                refine Finset.sum_bij (fun k _ ↦ t - 1 - k)
                  (fun k hk ↦ Finset.mem_range.mpr (by
                    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩; omega))
                  (fun k₁ hk₁ k₂ hk₂ h ↦ by
                    rcases Finset.mem_Ico.mp hk₁ with ⟨_, h1⟩
                    rcases Finset.mem_Ico.mp hk₂ with ⟨_, h2⟩
                    omega)
                  (fun r hr ↦ by
                    have hrr : r < t - K₀ := Finset.mem_range.mp hr
                    exact ⟨t - 1 - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
                  (fun _ _ ↦ rfl)
              rw [hbij]
          _ ≤ (c * δ) * (1 - lam)⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (by linarith) (div_nonneg (half_pos hε).le hC1.le))
              exact ((summable_geometric_of_lt_one hlam.1.le hlam.2).sum_le_tsum
                (Finset.range (t - K₀)) fun _ _ ↦ pow_nonneg hlam.1.le _).trans_eq
                (tsum_geometric_of_lt_one hlam.1.le hlam.2)
          _ = (c / (1 - lam)) * δ := by ring
      have hlt : (c / (1 - lam)) * δ < ε / 2 := by
        dsimp only [δ]
        rw [mul_div_assoc', div_lt_iff₀ hC1]
        nlinarith [div_pos (half_pos hε) hC1]
      exact hle.trans_lt hlt
    linarith
  have hsum_lim := h1_lim.add h2_lim
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr fun t ↦ (hx_closed t).symm

private lemma toLp_norm_offlineGInf_le
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) {c lam normP : ℝ} (hc : 1 < c)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hnormP : normP = ‖P‖)
    (hbound : ∀ k : ℕ, ‖((A - B * Matrix.lqrGain A B R P)ᵀ) ^ k‖ ≤ c * lam ^ k) (s : ℕ) :
    ‖WithLp.toLp 2 (offlineGInf A B R P w s)‖ ≤
      (c * normP) * ∑' k : ℕ, lam ^ k * √(w (s + k) ⬝ᵥ w (s + k)) := by
  have hnormP_nn : 0 ≤ normP := hnormP ▸ norm_nonneg P
  have hgeom : Summable (fun k : ℕ ↦ lam ^ k) := summable_geometric_of_lt_one hlam.1.le hlam.2
  have hsum_s := summable_offlineGInf A B R P hF hw s
  have hproj_s : ∀ a : n, offlineGInf A B R P w s a =
      ∑' k : ℕ, (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ k *ᵥ (P *ᵥ w (s + k))) a := by
    intro a
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a)
      (∑' k : ℕ, ((A - B * Matrix.lqrGain A B R P)ᵀ) ^ k *ᵥ (P *ᵥ w (s + k))) = _
    rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a).map_tsum hsum_s]
    rfl
  have hdom_k : Summable (fun k : ℕ ↦
      (c * normP) * (lam ^ k * √(w (s + k) ⬝ᵥ w (s + k)))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg (by linarith) hnormP_nn)
      (mul_nonneg (pow_nonneg hlam.1.le _) (Real.sqrt_nonneg _))) (fun k ↦ ?_)
      ((hgeom.mul_right (infL2Norm w)).mul_left (c * normP))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sqrt_dotProduct_le_infL2Norm hw (s + k))
        (pow_nonneg hlam.1.le _))
      (mul_nonneg (by linarith) hnormP_nn)
  have hterm_le : ∀ k : ℕ,
      ‖WithLp.toLp 2 (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ k *ᵥ (P *ᵥ w (s + k)))‖ ≤
        (c * normP) * (lam ^ k * √(w (s + k) ⬝ᵥ w (s + k))) := by
    intro k
    have h1 := (mulVec_norm_le (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ k) (P *ᵥ w (s + k))).trans
      (mul_le_mul_of_nonneg_left (mulVec_norm_le P (w (s + k))) (norm_nonneg _))
    rw [norm_toLp_eq_sqrt_dotProduct (w (s + k))] at h1
    calc ‖WithLp.toLp 2 (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ k *ᵥ (P *ᵥ w (s + k)))‖
        ≤ ‖((A - B * Matrix.lqrGain A B R P)ᵀ) ^ k‖ *
            (‖P‖ * √(w (s + k) ⬝ᵥ w (s + k))) := h1
      _ ≤ (c * lam ^ k) * (normP * √(w (s + k) ⬝ᵥ w (s + k))) :=
          mul_le_mul (hbound k)
            (mul_le_mul_of_nonneg_right hnormP.symm.le (Real.sqrt_nonneg _))
            (mul_nonneg (norm_nonneg P) (Real.sqrt_nonneg _))
            (mul_nonneg (by linarith) (pow_nonneg hlam.1.le _))
      _ = (c * normP) * (lam ^ k * √(w (s + k) ⬝ᵥ w (s + k))) := by ring
  have hlp_sum : Summable (fun k : ℕ ↦
      WithLp.toLp 2 (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ k *ᵥ (P *ᵥ w (s + k)))) :=
    Summable.of_norm_bounded hdom_k hterm_le
  have hlp_eq : WithLp.toLp 2 (offlineGInf A B R P w s) =
      ∑' k : ℕ, WithLp.toLp 2 (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ k *ᵥ (P *ᵥ w (s + k))) := by
    ext a
    rw [WithLp.ofLp_toLp, hproj_s a]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) a).comp
      (EuclideanSpace.equiv n ℝ).toContinuousLinearMap).map_tsum hlp_sum |>.symm
  rw [hlp_eq]
  calc ‖∑' k : ℕ,
          WithLp.toLp 2 (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ k *ᵥ (P *ᵥ w (s + k)))‖
      ≤ ∑' k : ℕ,
          ‖WithLp.toLp 2 (((A - B * Matrix.lqrGain A B R P)ᵀ) ^ k *ᵥ (P *ᵥ w (s + k)))‖ :=
        norm_tsum_le_tsum_norm hlp_sum.norm
    _ ≤ ∑' k : ℕ, (c * normP) * (lam ^ k * √(w (s + k) ⬝ᵥ w (s + k))) :=
        hlp_sum.norm.tsum_le_tsum hterm_le hdom_k
    _ = (c * normP) * ∑' k : ℕ, lam ^ k * √(w (s + k) ⬝ᵥ w (s + k)) := tsum_mul_left

/-- Summability of `offlineCostToGoConstInf` when $F = A - B K$ is Schur stable and
$w \in \mathcal{L}_2$. -/
theorem summable_offlineCostToGoConstInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (i : ℕ) :
    Summable (fun j : ℕ ↦
      w (i + j) ⬝ᵥ costToGoLinearInf A B P (Matrix.lqrGain A B R P) w (i + j + 1) +
        w (i + j) ⬝ᵥ (P *ᵥ w (i + j)) -
        offlineGInf A B R P w (i + j) ⬝ᵥ
          (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w (i + j))) := by
  have hs1 := summable_costToGoConstInf A B P hF hw i
  obtain ⟨c, hc, lam, hlam, hbound⟩ := exists_gelfand_transpose_bound_zero hF
  obtain ⟨normP, hnormP⟩ : ∃ r : ℝ, r = ‖P‖ := ⟨‖P‖, rfl⟩
  obtain ⟨normH, hnormH⟩ : ∃ r : ℝ, r = ‖lqrQuadCoupling B R P‖ := ⟨_, rfl⟩
  obtain ⟨ew, hew⟩ : ∃ f : ℕ → ℝ, f = fun t ↦ w t ⬝ᵥ w t := ⟨_, rfl⟩
  have hnormH_nn : 0 ≤ normH := hnormH ▸ norm_nonneg _
  have hew_nn : ∀ t : ℕ, 0 ≤ ew t := fun t ↦ by rw [hew]; exact dotProduct_self_star_nonneg _
  have hw_sum : Summable ew := by rw [hew]; exact summable_dotProduct_of_isL2Signal hw
  have h1_lam : 0 < 1 - lam := by linarith [hlam.2]
  have hG_sq_le : ∀ j : ℕ,
      |offlineGInf A B R P w (i + j) ⬝ᵥ
        (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w (i + j))| ≤
        normH * (c * normP) ^ 2 * (1 - lam)⁻¹ * ∑' k : ℕ, lam ^ k * ew (i + j + k) := by
    intro j
    have habs :
        |offlineGInf A B R P w (i + j) ⬝ᵥ
          (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w (i + j))| ≤
          normH * ‖WithLp.toLp 2 (offlineGInf A B R P w (i + j))‖ ^ 2 := by
      rw [hnormH, sq, ← mul_assoc, norm_toLp_eq_sqrt_dotProduct]
      exact abs_dotProduct_mulVec_le _ _ _
    have hbase := toLp_norm_offlineGInf_le A B R P hF hw hc hlam hnormP hbound (i + j)
    have hbase' : ‖WithLp.toLp 2 (offlineGInf A B R P w (i + j))‖ ^ 2 ≤
        (c * normP) ^ 2 * (∑' k : ℕ, lam ^ k * √(ew (i + j + k))) ^ 2 := by
      have h1 : (∑' k : ℕ, lam ^ k * √(w (i + j + k) ⬝ᵥ w (i + j + k))) =
          ∑' k : ℕ, lam ^ k * √(ew (i + j + k)) := by simp [hew]
      rw [h1] at hbase
      exact (pow_le_pow_left₀ (norm_nonneg _) hbase 2).trans_eq (by ring)
    have hcs := tsum_geom_sqrt_sq_le hw_sum hew_nn hlam (i + j)
    calc |offlineGInf A B R P w (i + j) ⬝ᵥ
            (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w (i + j))|
        ≤ normH * ‖WithLp.toLp 2 (offlineGInf A B R P w (i + j))‖ ^ 2 := habs
      _ ≤ normH * ((c * normP) ^ 2 * (∑' k : ℕ, lam ^ k * √(ew (i + j + k))) ^ 2) :=
          mul_le_mul_of_nonneg_left hbase' hnormH_nn
      _ ≤ normH * ((c * normP) ^ 2 * ((1 - lam)⁻¹ * ∑' k : ℕ, lam ^ k * ew (i + j + k))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)) hnormH_nn
      _ = normH * (c * normP) ^ 2 * (1 - lam)⁻¹ * ∑' k : ℕ, lam ^ k * ew (i + j + k) := by ring
  have houter : Summable (fun j : ℕ ↦ ∑' k : ℕ, lam ^ k * ew (i + j + k)) :=
    summable_double_tail_geom hw_sum hew_nn hlam i
  have hG_quad_sum : Summable (fun j : ℕ ↦
      offlineGInf A B R P w (i + j) ⬝ᵥ
        (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w (i + j))) :=
    Summable.of_abs ((houter.mul_left
      (normH * (c * normP) ^ 2 * (1 - lam)⁻¹)).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) hG_sq_le)
  exact hs1.sub hG_quad_sum

/-- **Infinite-horizon offline optimal quadratic cost (`main.tex:320-326`)**:
for a stabilizing DARE solution $P$ and $w \in \mathcal{L}_2$,
$J(u^\star, w; x_0) = x_0^\top P x_0 + x_0^\top v_0 + q_0$. -/
theorem infHorizonCost_offlineOptimalControl_eq_quadratic (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT P : Matrix n n ℝ} {R : Matrix m m ℝ} (hR : R.PosDef)
    (hP : Matrix.IsStabilizingDARE A B Q R P)
    (x₀ : n → ℝ) {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    infHorizonCost A B Q R QT x₀ (offlineOptimalControlInf A B R P x₀ w) w =
      x₀ ⬝ᵥ (P *ᵥ x₀) +
        x₀ ⬝ᵥ costToGoLinearInf A B P (Matrix.lqrGain A B R P) w 0 +
        offlineCostToGoConstInf A B R P w 0 := by
  rcases Matrix.isStabilizingDARE_iff.mp hP with ⟨hP_psd, hdare, hF⟩
  let K := Matrix.lqrGain A B R P
  let xStar := offlineOptimalTrajectoryInf A B R P x₀ w
  let uStar := offlineOptimalControlInf A B R P x₀ w
  have htraj : ∀ t : ℕ, disturbedTrajectory A B x₀ uStar w t = xStar t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [disturbedTrajectory_succ, ih]
      simp only [xStar, uStar, offlineOptimalControlInf_def, offlineOptimalTrajectoryInf_def,
        feedbackControl_apply, feedbackTrajectoryFrom_succ, Nat.zero_add, Nat.sub_zero]
  have hstep_T : ∀ T : ℕ,
      finiteHorizonCost A B Q R QT T x₀ uStar w =
        x₀ ⬝ᵥ (P *ᵥ x₀) +
          x₀ ⬝ᵥ costToGoLinearInf A B P K w 0 +
          (∑ j ∈ Finset.range T,
            (w j ⬝ᵥ costToGoLinearInf A B P K w (j + 1) +
              w j ⬝ᵥ (P *ᵥ w j) -
              offlineGInf A B R P w j ⬝ᵥ (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w j))) +
          (xStar T ⬝ᵥ ((QT - P) *ᵥ xStar T) -
            xStar T ⬝ᵥ costToGoLinearInf A B P K w T) := by
    intro T
    induction T with
    | zero =>
      rw [finiteHorizonCost_def]
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, disturbedTrajectory_zero]
      have hx0 : xStar 0 = x₀ := by
        simp only [xStar, offlineOptimalTrajectoryInf_def, feedbackTrajectoryFrom_zero]
      rw [hx0, sub_mulVec, dotProduct_sub]
      ring
    | succ T ih =>
      rw [finiteHorizonCost_succ, ih, Finset.sum_range_succ, htraj T, htraj (T + 1)]
      have hxT1 : xStar (T + 1) = A *ᵥ xStar T + B *ᵥ uStar T + w T := by
        simp only [xStar, uStar, offlineOptimalTrajectoryInf_def, offlineOptimalControlInf_def,
          feedbackTrajectoryFrom_succ, feedbackControl_apply, Nat.zero_add, Nat.sub_zero]
      have huT_eq : uStar T = offlineOptimalFeedbackInf A B R P w T (xStar T) := by
        simp only [uStar, xStar, offlineOptimalControlInf_def, offlineOptimalTrajectoryInf_def,
          feedbackControl_apply, Nat.sub_zero]
      have hsingle := offline_single_step_completion A B Q hR hP_psd (xStar T) (w T)
        (costToGoLinearInf A B P K w (T + 1)) (offlineGInf A B R P w T) (uStar T) 0
        (two_smul_offlineGInf_eq A B R P hF hw T)
      dsimp only at hsingle
      rw [hdare, ← costToGoLinearInf_lqr_eq A B R P hF hw T, ← hxT1] at hsingle
      have hu_vanish :
          (uStar T - -(K *ᵥ xStar T + (Matrix.lqrControlHessian B R P)⁻¹ *ᵥ
              (Bᵀ *ᵥ offlineGInf A B R P w T))) ⬝ᵥ
            (Matrix.lqrControlHessian B R P *ᵥ
              (uStar T - -(K *ᵥ xStar T + (Matrix.lqrControlHessian B R P)⁻¹ *ᵥ
                (Bᵀ *ᵥ offlineGInf A B R P w T)))) = 0 := by
        have heq : -(K *ᵥ xStar T + (Matrix.lqrControlHessian B R P)⁻¹ *ᵥ
            (Bᵀ *ᵥ offlineGInf A B R P w T)) =
            offlineOptimalFeedbackInf A B R P w T (xStar T) := by
          rw [offlineOptimalFeedbackInf_def]
        rw [heq, huT_eq, sub_self, zero_dotProduct]
      rw [hu_vanish, add_zero, zero_add] at hsingle
      dsimp only [K] at ih ⊢
      simp only [sub_mulVec, dotProduct_sub] at hsingle ⊢
      linarith
  have hsum_q := summable_offlineCostToGoConstInf A B R P hF hw 0
  have h1 : Tendsto (fun T : ℕ ↦
      ∑ j ∈ Finset.range T,
        (w j ⬝ᵥ costToGoLinearInf A B P K w (j + 1) +
          w j ⬝ᵥ (P *ᵥ w j) -
          offlineGInf A B R P w j ⬝ᵥ (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w j)))
      atTop (𝓝 (offlineCostToGoConstInf A B R P w 0)) := by
    have h0 := hsum_q.hasSum.tendsto_sum_nat
    rw [offlineCostToGoConstInf_def]
    simp only [zero_add] at h0 ⊢
    exact h0
  have hx_lim : Tendsto xStar atTop (𝓝 0) :=
    tendsto_offlineOptimalTrajectoryInf_zero A B R P hF x₀ hw
  have hv_lim : Tendsto (costToGoLinearInf A B P K w) atTop (𝓝 0) :=
    tendsto_costToGoLinearInf_zero A B P hF hw
  have h2 : Tendsto (fun T : ℕ ↦
      xStar T ⬝ᵥ ((QT - P) *ᵥ xStar T) - xStar T ⬝ᵥ costToGoLinearInf A B P K w T)
      atTop (𝓝 0) := by
    have ha := tendsto_dotProduct_zero hx_lim (tendsto_mulVec_zero (QT - P) hx_lim)
    have hb := tendsto_dotProduct_zero hx_lim hv_lim
    simpa only [sub_zero] using ha.sub hb
  have hlim : Tendsto (fun T : ℕ ↦ finiteHorizonCost A B Q R QT T x₀ uStar w) atTop
      (𝓝 (x₀ ⬝ᵥ (P *ᵥ x₀) + x₀ ⬝ᵥ costToGoLinearInf A B P K w 0 +
        offlineCostToGoConstInf A B R P w 0)) := by
    have hfun : (fun T : ℕ ↦ finiteHorizonCost A B Q R QT T x₀ uStar w) = fun T : ℕ ↦
        x₀ ⬝ᵥ (P *ᵥ x₀) + x₀ ⬝ᵥ costToGoLinearInf A B P K w 0 +
          (∑ j ∈ Finset.range T,
            (w j ⬝ᵥ costToGoLinearInf A B P K w (j + 1) + w j ⬝ᵥ (P *ᵥ w j) -
              offlineGInf A B R P w j ⬝ᵥ (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w j))) +
          (xStar T ⬝ᵥ ((QT - P) *ᵥ xStar T) - xStar T ⬝ᵥ costToGoLinearInf A B P K w T) :=
      funext hstep_T
    rw [hfun]
    have hconst : Tendsto (fun _ : ℕ ↦
        x₀ ⬝ᵥ (P *ᵥ x₀) + x₀ ⬝ᵥ costToGoLinearInf A B P K w 0) atTop
        (𝓝 (x₀ ⬝ᵥ (P *ᵥ x₀) + x₀ ⬝ᵥ costToGoLinearInf A B P K w 0)) := tendsto_const_nhds
    have htot := (hconst.add h1).add h2
    rwa [add_zero] at htot
  exact hlim.limUnder_eq

end InfiniteOfflineLQR

end Papers.arxiv_2203_16237

end
