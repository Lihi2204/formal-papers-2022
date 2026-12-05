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

public import Papers.arxiv_2203_16237.HInftyInfiniteGame
public import Papers.arxiv_2203_16237.InfiniteOfflineLQR

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Infinite-Horizon Regret Cost Limits and Static-Feedback Regret Formula

Establishes the convergence $J_T^\star \to J(u^\star, w; x_0)$ under stabilizability and
detectability, along with the infinite-horizon regret identity
$\mathcal{R}(\mathcal{A}, w) = J(u^\mathcal{A}, w; x_0) - J(u^\star, w; x_0)$ for stabilizing
static feedback policies (`main.tex:327-334`), for Aren Karapetyan, Andrea Iannelli, and John
Lygeros, *On the Regret of $\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`).

## Source correspondence

- `main.tex:327-334`: infinite-horizon dynamic regret
  $\mathcal{R}(u, w) = J(u, w; x_0) - J(u^\star, w; x_0)$ via convergence of finite-horizon
  optimal offline cost to $J(u^\star, w; x_0)$.
-/

public section

namespace Papers.arxiv_2203_16237

open Filter Matrix
open scoped Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Private algebraic, stability, and $\ell_2$ convergence helpers -/

section PrivateHelpers

private lemma dotProduct_self_nonneg' {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa only [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma dotProduct_mulVec_left {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_mulVec, vecMul_transpose]

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma norm_toLp_eq_sqrt_dotProduct {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ = √(x ⬝ᵥ x) := by
  rw [EuclideanSpace.norm_eq]; congr 1; simp [dotProduct, sq]

private lemma mulVec_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
  have h := ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℝ) M) (WithLp.toLp 2 x)
  rwa [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] at h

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

private lemma summable_dotProduct_of_isL2Signal {n : Type*} [Fintype n] {w : ℕ → n → ℝ}
    (hw : IsL2Signal w) : Summable (fun t : ℕ ↦ w t ⬝ᵥ w t) := by
  rw [isL2Signal_def, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hw
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, EuclideanSpace.real_norm_sq_eq] at hw
  exact hw.congr fun t ↦ by simp [dotProduct, sq]

private lemma isSymm_add_dotProduct_mulVec_add {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (x y : n → ℝ) :
    (x + y) ⬝ᵥ (M *ᵥ (x + y)) =
      x ⬝ᵥ (M *ᵥ x) + 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y) := by
  have hsymm : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
    rw [dotProduct_mulVec]; conv_lhs => rw [← hM.eq]; rw [vecMul_transpose, dotProduct_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]; ring

private lemma isL2Signal_of_summable_dotProduct {n : Type*} [Fintype n] {w : ℕ → n → ℝ}
    (hw : Summable (fun t : ℕ ↦ w t ⬝ᵥ w t)) : IsL2Signal w := by
  rw [isL2Signal_def, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, EuclideanSpace.real_norm_sq_eq]
  exact hw.congr fun t ↦ by simp [dotProduct, sq]

private lemma isL2Signal_affine_rollout {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (x₀ : n → ℝ) {d x : ℕ → n → ℝ}
    (hd : IsL2Signal d) (hx0 : x 0 = x₀) (hx_step : ∀ t : ℕ, x (t + 1) = F *ᵥ x t + d t) :
    IsL2Signal x := by
  let y : ℕ → n → ℝ := fun t ↦ ∑ k ∈ Finset.range t, (F ^ (t - 1 - k)) *ᵥ d k
  have hx_closed : ∀ t : ℕ, x t = (F ^ t) *ᵥ x₀ + y t := fun t ↦ by
    induction t with
    | zero => simp [hx0, y]
    | succ t ih =>
      have hy : y (t + 1) = F *ᵥ y t + d t := by
        dsimp only [y]
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec,
          mulVec_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt := Finset.mem_range.mp hk
        rw [mulVec_mulVec, ← pow_succ', show t - k = (t - 1 - k) + 1 by omega]
      rw [hx_step t, ih, mulVec_add, mulVec_mulVec, ← pow_succ', hy]; abel
  have hρ := (realSpectralRadius_lt_one_iff_isSchurStable F).mpr hF
  obtain ⟨c, hc, hbound⟩ := exists_gelfand_pow_bound hρ
  set lam := (1 + F.realSpectralRadius) / 2
  have hlam := gelfand_decay_rate_mem_Ioo hρ
  have hlam0 : 0 < lam := hlam.1
  have hlam1 : lam < 1 := hlam.2
  have h1lam : 0 < 1 - lam := by linarith
  have hbound0 : ∀ k : ℕ, ‖F ^ k‖ ≤ c * lam ^ k := fun k ↦ by
    cases k with
    | zero => simpa using l2_opNorm_one_le.trans hc.le
    | succ k => exact hbound (k + 1) (by omega)
  have h1_l2 : IsL2Signal (fun t : ℕ ↦ (F ^ t) *ᵥ x₀) := by
    refine isL2Signal_of_summable_dotProduct ((summable_geometric_of_lt_one (sq_nonneg lam)
      (by nlinarith)).mul_left ((c * ‖WithLp.toLp 2 x₀‖) ^ 2) |>.of_nonneg_of_le
      (fun _ ↦ dotProduct_self_nonneg' _) fun t ↦ ?_)
    have h := pow_le_pow_left₀ (norm_nonneg _)
      ((mulVec_norm_le (F ^ t) x₀).trans (mul_le_mul_of_nonneg_right (hbound0 t) (norm_nonneg _))) 2
    rw [norm_toLp_eq_sqrt_dotProduct, Real.sq_sqrt (dotProduct_self_nonneg' _)] at h
    exact h.trans_eq (by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm t 2]; ring)
  have hy_l2 : IsL2Signal y := by
    refine isL2Signal_of_summable_dotProduct (summable_of_sum_range_le
      (c := (c ^ 2 / (1 - lam) ^ 2) * infL2Norm d ^ 2)
      (fun _ ↦ dotProduct_self_nonneg' _) fun T ↦ ?_)
    have hy_pt : ∀ t : ℕ, y t ⬝ᵥ y t ≤
        (c ^ 2 / (1 - lam)) * ∑ k ∈ Finset.range t, lam ^ (t - 1 - k) * (d k ⬝ᵥ d k) := fun t ↦ by
      have hlp : WithLp.toLp 2 (y t) = ∑ k ∈ Finset.range t,
          WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k) := by ext a; simp [y]
      have hnorm : ‖WithLp.toLp 2 (y t)‖ ≤
          c * ∑ k ∈ Finset.range t, lam ^ (t - 1 - k) * √(d k ⬝ᵥ d k) := by
        rw [hlp, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [← norm_toLp_eq_sqrt_dotProduct (d k)]
        exact (mulVec_norm_le _ _).trans
          ((mul_le_mul_of_nonneg_right (hbound0 _) (norm_nonneg _)).trans_eq (by ring))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
        (fun k ↦ √(lam ^ (t - 1 - k))) (fun k ↦ √(lam ^ (t - 1 - k)) * √(d k ⬝ᵥ d k))
      have hm : ∀ k, √(lam ^ (t - 1 - k)) * (√(lam ^ (t - 1 - k)) * √(d k ⬝ᵥ d k)) =
          lam ^ (t - 1 - k) * √(d k ⬝ᵥ d k) := fun k ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hlam0.le _)]
      have hs1 : ∑ k ∈ Finset.range t, √(lam ^ (t - 1 - k)) ^ 2 ≤ (1 - lam)⁻¹ := by
        rw [Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (pow_nonneg hlam0.le _),
          Finset.sum_range_reflect (fun r ↦ lam ^ r) t]
        exact ((summable_geometric_of_lt_one hlam0.le hlam1).sum_le_tsum (Finset.range t)
          fun _ _ ↦ pow_nonneg hlam0.le _).trans_eq (tsum_geometric_of_lt_one hlam0.le hlam1)
      have hs2 : ∑ k ∈ Finset.range t, (√(lam ^ (t - 1 - k)) * √(d k ⬝ᵥ d k)) ^ 2 =
          ∑ k ∈ Finset.range t, lam ^ (t - 1 - k) * (d k ⬝ᵥ d k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_pow, Real.sq_sqrt (pow_nonneg hlam0.le _),
            Real.sq_sqrt (dotProduct_self_nonneg' _)]
      simp only [hm, hs2] at hcs
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rw [norm_toLp_eq_sqrt_dotProduct, Real.sq_sqrt (dotProduct_self_nonneg' _), mul_pow] at hsq
      calc y t ⬝ᵥ y t ≤ c ^ 2 * ((∑ k ∈ Finset.range t, √(lam ^ (t - 1 - k)) ^ 2) *
            ∑ k ∈ Finset.range t, lam ^ (t - 1 - k) * (d k ⬝ᵥ d k)) :=
          hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg c))
        _ ≤ c ^ 2 * ((1 - lam)⁻¹ * ∑ k ∈ Finset.range t, lam ^ (t - 1 - k) * (d k ⬝ᵥ d k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs1 (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (pow_nonneg hlam0.le _) (dotProduct_self_nonneg' _))) (sq_nonneg c)
        _ = (c ^ 2 / (1 - lam)) * ∑ k ∈ Finset.range t, lam ^ (t - 1 - k) * (d k ⬝ᵥ d k) := by ring
    have hswap : ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, lam ^ (t - 1 - k) * (d k ⬝ᵥ d k) ≤
        (1 - lam)⁻¹ * infL2Norm d ^ 2 := by
      have heq1 : ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, lam ^ (t - 1 - k) * (d k ⬝ᵥ d k) =
          ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range T,
            if k < t then lam ^ (t - 1 - k) * (d k ⬝ᵥ d k) else 0 :=
        Finset.sum_congr rfl fun t ht ↦ by
          have htT := Finset.mem_range.mp ht
          have hflt : Finset.filter (fun k ↦ k < t) (Finset.range T) = Finset.range t := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [← Finset.sum_filter, hflt]
      rw [heq1, Finset.sum_comm]
      have hcol : ∀ k ∈ Finset.range T,
          (∑ t ∈ Finset.range T, if k < t then lam ^ (t - 1 - k) * (d k ⬝ᵥ d k) else 0) ≤
            (1 - lam)⁻¹ * (d k ⬝ᵥ d k) := fun k _ ↦ by
        have hfgt : Finset.filter (fun t ↦ k < t) (Finset.range T) = Finset.Ico (k + 1) T := by
          ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [← Finset.sum_filter, hfgt]
        have heq2 : ∑ t ∈ Finset.Ico (k + 1) T, lam ^ (t - 1 - k) * (d k ⬝ᵥ d k) =
            (∑ r ∈ Finset.range (T - (k + 1)), lam ^ r) * (d k ⬝ᵥ d k) := by
          rw [Finset.sum_mul]; exact Finset.sum_bij (fun t _ ↦ t - (k + 1))
            (fun t ht ↦ Finset.mem_range.mpr (by rcases Finset.mem_Ico.mp ht with ⟨_, _⟩; omega))
            (fun _ h1 _ h2 _ ↦ by
              rcases Finset.mem_Ico.mp h1 with ⟨_, _⟩; rcases Finset.mem_Ico.mp h2 with ⟨_, _⟩
              omega)
            (fun r hr ↦ ⟨k + 1 + r, Finset.mem_Ico.mpr
              ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
            (fun t ht ↦ by
              rcases Finset.mem_Ico.mp ht with ⟨_, _⟩
              rw [show t - 1 - k = t - (k + 1) by omega])
        rw [heq2]
        exact mul_le_mul_of_nonneg_right (((summable_geometric_of_lt_one hlam0.le
          hlam1).sum_le_tsum (Finset.range (T - (k + 1))) fun _ _ ↦ pow_nonneg hlam0.le
          _).trans_eq (tsum_geometric_of_lt_one hlam0.le hlam1)) (dotProduct_self_nonneg' _)
      calc
        (∑ k ∈ Finset.range T,
            ∑ t ∈ Finset.range T, if k < t then lam ^ (t - 1 - k) * (d k ⬝ᵥ d k) else 0)
            ≤ ∑ k ∈ Finset.range T, (1 - lam)⁻¹ * (d k ⬝ᵥ d k) := Finset.sum_le_sum hcol
        _ = (1 - lam)⁻¹ * finL2Norm T d ^ 2 := by rw [← Finset.mul_sum, finL2Norm_sq]
        _ ≤ (1 - lam)⁻¹ * infL2Norm d ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (finL2Norm_nonneg _ _) (finL2Norm_le_infL2Norm_of_isL2Signal hd T) 2)
            (inv_nonneg.mpr h1lam.le)
    calc
      (∑ t ∈ Finset.range T, y t ⬝ᵥ y t)
          ≤ (c ^ 2 / (1 - lam)) * ∑ t ∈ Finset.range T,
              ∑ k ∈ Finset.range t, lam ^ (t - 1 - k) * (d k ⬝ᵥ d k) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ hy_pt t
      _ ≤ (c ^ 2 / (1 - lam)) * ((1 - lam)⁻¹ * infL2Norm d ^ 2) :=
          mul_le_mul_of_nonneg_left hswap (div_nonneg (sq_nonneg c) h1lam.le)
      _ = (c ^ 2 / (1 - lam) ^ 2) * infL2Norm d ^ 2 := by
          field_simp [h1lam.ne']
  convert h1_l2.add hy_l2 using 1; funext t; exact hx_closed t

private lemma tendsto_finiteHorizonCost_of_quad_summable {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QT : Matrix n n ℝ)
    (R : Matrix m m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ)
    (hx : IsL2Signal (disturbedTrajectory A B x₀ u w))
    (hu : Summable (fun t : ℕ ↦ u t ⬝ᵥ (R *ᵥ u t))) :
    Tendsto (fun T : ℕ ↦ finiteHorizonCost A B Q R QT T x₀ u w) atTop
      (𝓝 (infHorizonCost A B Q R QT x₀ u w)) := by
  classical
  let x := disturbedTrajectory A B x₀ u w
  have hx_sum := summable_dotProduct_of_isL2Signal hx
  have hQ_sum : Summable (fun t : ℕ ↦ x t ⬝ᵥ (Q *ᵥ x t)) :=
    Summable.of_abs ((hx_sum.mul_left ‖Q‖).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun t ↦
      (abs_dotProduct_mulVec_le Q (x t) (x t)).trans_eq (by
        rw [mul_assoc, Real.mul_self_sqrt (dotProduct_self_nonneg' _)]))
  have hQT_lim : Tendsto (fun T : ℕ ↦ x T ⬝ᵥ (QT *ᵥ x T)) atTop (𝓝 0) := by
    have h0 := hx_sum.tendsto_atTop_zero.const_mul ‖QT‖
    rw [mul_zero] at h0
    have h0neg := h0.neg
    rw [neg_zero] at h0neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0neg h0 (fun T ↦ ?_) (fun T ↦ ?_) <;>
      have h := abs_dotProduct_mulVec_le QT (x T) (x T) <;>
      rw [mul_assoc, Real.mul_self_sqrt (dotProduct_self_nonneg' _)] at h
    · exact neg_le_of_abs_le h
    · exact le_of_abs_le h
  have hlim : Tendsto (fun T : ℕ ↦ finiteHorizonCost A B Q R QT T x₀ u w) atTop
      (𝓝 (∑' t : ℕ, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)))) := by
    have hsum := hQT_lim.add ((hQ_sum.add hu).hasSum.tendsto_sum_nat)
    rw [zero_add] at hsum
    simpa only [finiteHorizonCost_def] using hsum
  have hinf : infHorizonCost A B Q R QT x₀ u w =
      ∑' t : ℕ, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) := hlim.limUnder_eq
  rwa [hinf]

private lemma tendsto_finiteHorizonCost_staticFeedback {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QT : Matrix n n ℝ)
    (R : Matrix m m ℝ) {K : Matrix m n ℝ} (hF : (A - B * K).IsSchurStable)
    (x₀ : n → ℝ) {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    Tendsto (fun T : ℕ ↦
        finiteHorizonCost A B Q R QT T x₀ (policyControl A B x₀ (staticFeedbackPolicy K) w) w)
      atTop (𝓝 (infHorizonCost A B Q R QT x₀
        (policyControl A B x₀ (staticFeedbackPolicy K) w) w)) := by
  let u := policyControl A B x₀ (staticFeedbackPolicy K) w
  let x := disturbedTrajectory A B x₀ u w
  have hx0 : x 0 = x₀ := by dsimp only [x]; rw [disturbedTrajectory_zero]
  have hu_eq : ∀ t : ℕ, u t = -(K *ᵥ x t) := fun t ↦ by
    have hp : ∀ s : ℕ, policyTrajectory A B x₀ (staticFeedbackPolicy K) w s = x s := fun s ↦ by
      induction s with
      | zero => rw [policyTrajectory_zero, hx0]
      | succ s ih =>
        dsimp only [x]
        rw [policyTrajectory_succ, disturbedTrajectory_succ, staticFeedbackPolicy_apply, ih]
        dsimp only [u]
        rw [policyControl_apply, staticFeedbackPolicy_apply]
        simp only [ih]
        rfl
    simp [u, policyControl_apply, staticFeedbackPolicy_apply, hp t]
  have hx_l2 := isL2Signal_affine_rollout hF x₀ hw hx0 fun t ↦ by
    rw [show x (t + 1) = A *ᵥ x t + B *ᵥ u t + w t from disturbedTrajectory_succ _ _ _ _ _ t,
      hu_eq t, mulVec_neg, sub_mulVec, mulVec_mulVec]; abel
  have hu_sum : Summable (fun t : ℕ ↦ u t ⬝ᵥ (R *ᵥ u t)) := by
    have heq : ∀ t : ℕ, u t ⬝ᵥ (R *ᵥ u t) = x t ⬝ᵥ ((Kᵀ * R * K) *ᵥ x t) := fun t ↦ by
      rw [hu_eq t, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, Matrix.mul_assoc,
        ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (x t) Kᵀ, vecMul_transpose]
    simp_rw [heq]
    exact Summable.of_abs (((summable_dotProduct_of_isL2Signal hx_l2).mul_left
      ‖Kᵀ * R * K‖).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun t ↦
      (abs_dotProduct_mulVec_le _ (x t) (x t)).trans_eq (by
        rw [mul_assoc, Real.mul_self_sqrt (dotProduct_self_nonneg' _)]))
  exact tendsto_finiteHorizonCost_of_quad_summable A B Q QT R x₀ u w hx_l2 hu_sum

private lemma exists_detectable_dx_norm_sq_const {n m p : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {C : Matrix p n ℝ} (hQ : Q = Cᵀ * C) (hR : R.PosDef)
    (hdet : Matrix.IsDetectable A C) :
    ∃ cQuad : ℝ, 0 ≤ cQuad ∧ ∀ (dx : ℕ → n → ℝ) (du : ℕ → m → ℝ),
      dx 0 = 0 → (∀ t : ℕ, dx (t + 1) = A *ᵥ dx t + B *ᵥ du t) →
      ∀ T : ℕ, ‖WithLp.toLp 2 (dx T)‖ ^ 2 ≤
        cQuad * ∑ t ∈ Finset.range T, (dx t ⬝ᵥ (Q *ᵥ dx t) + du t ⬝ᵥ (R *ᵥ du t)) := by
  classical
  obtain ⟨Ld, hLd⟩ := Matrix.isDetectable_iff.mp hdet
  obtain ⟨CL, _, ρL, hρL, hboundL⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hLd
  obtain ⟨Gmat, hGmat⟩ := hR.exists_generalLinearGroup_mul_transpose_eq
  let Gm : Matrix m m ℝ := (Gmat : Matrix m m ℝ)
  let Ginv : Matrix m m ℝ := ((Gmat⁻¹ : Matrix.GeneralLinearGroup m ℝ) : Matrix m m ℝ)
  let cLC : ℝ := ‖Ld.toEuclideanLin.toContinuousLinearMap‖
  let cBG : ℝ := ‖(B * Ginvᵀ).toEuclideanLin.toContinuousLinearMap‖
  let cQuad : ℝ := (CL ^ 2 * (1 - ρL ^ 2)⁻¹) * (2 * max (cLC ^ 2) (cBG ^ 2))
  have h1ρ : 0 < 1 - ρL ^ 2 := by nlinarith [hρL.1, hρL.2]
  have hQpsd : Q.PosSemidef := by
    rw [hQ]; simpa only [Matrix.mul_one] using posSemidef_transpose_mul_mul C PosSemidef.one
  refine ⟨cQuad, by positivity, fun dx du hdx0 hdx_step T ↦ ?_⟩
  let f : ℕ → n → ℝ := fun t ↦ Ld *ᵥ (C *ᵥ dx t) + B *ᵥ du t
  have hdx_duh : ∀ k : ℕ, dx k = ∑ t ∈ Finset.range k, ((A - Ld * C) ^ (k - 1 - t)) *ᵥ f t :=
    fun k ↦ by
    induction k with
    | zero => simp [hdx0]
    | succ k ih =>
      rw [hdx_step k, ih, show A *ᵥ (∑ t ∈ Finset.range k, ((A - Ld * C) ^ (k - 1 - t)) *ᵥ f t) +
          B *ᵥ du k = (A - Ld * C) *ᵥ (∑ t ∈ Finset.range k, ((A - Ld * C) ^ (k - 1 - t)) *ᵥ f t) +
          f k from by dsimp only [f]; rw [sub_mulVec, ← mulVec_mulVec, ih]; abel,
        Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec,
        mulVec_sum]
      congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk := Finset.mem_range.mp ht
      rw [show k - t = (k - 1 - t) + 1 by omega, pow_succ', mulVec_mulVec]
  have hf_sq : ∀ t : ℕ, ‖WithLp.toLp 2 (f t)‖ ^ 2 ≤
      2 * max (cLC ^ 2) (cBG ^ 2) * (dx t ⬝ᵥ (Q *ᵥ dx t) + du t ⬝ᵥ (R *ᵥ du t)) := fun t ↦ by
    have hCn : ‖WithLp.toLp 2 (C *ᵥ dx t)‖ ^ 2 = dx t ⬝ᵥ (Q *ᵥ dx t) := by
      rw [EuclideanSpace.norm_sq_eq, hQ, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp [dotProduct, sq]
    have hGn : ‖WithLp.toLp 2 (Gmᵀ *ᵥ du t)‖ ^ 2 = du t ⬝ᵥ (R *ᵥ du t) := by
      have hR' : (Gmᵀ)ᵀ * Gmᵀ = R := by rw [transpose_transpose]; exact hGmat
      rw [EuclideanSpace.norm_sq_eq, ← hR', ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp [dotProduct, sq]
    have hBu : B *ᵥ du t = (B * Ginvᵀ) *ᵥ (Gmᵀ *ᵥ du t) := by
      have h1 : Gm * Ginv = 1 :=
        congrArg (fun g : Matrix.GeneralLinearGroup m ℝ ↦ (g : Matrix m m ℝ)) (mul_inv_cancel Gmat)
      rw [mulVec_mulVec, Matrix.mul_assoc B, ← transpose_mul, h1, transpose_one, Matrix.mul_one]
    have h1 : ‖WithLp.toLp 2 (Ld *ᵥ (C *ᵥ dx t))‖ ^ 2 ≤ cLC ^ 2 * (dx t ⬝ᵥ (Q *ᵥ dx t)) := by
      rw [← hCn]
      have hle : ‖Ld.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (C *ᵥ dx t))‖ ≤
          cLC * ‖WithLp.toLp 2 (C *ᵥ dx t)‖ := ContinuousLinearMap.le_opNorm _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by ring)
    have h2 : ‖WithLp.toLp 2 (B *ᵥ du t)‖ ^ 2 ≤ cBG ^ 2 * (du t ⬝ᵥ (R *ᵥ du t)) := by
      rw [hBu, ← hGn]
      have hle : ‖(B * Ginvᵀ).toEuclideanLin.toContinuousLinearMap
          (WithLp.toLp 2 (Gmᵀ *ᵥ du t))‖ ≤ cBG * ‖WithLp.toLp 2 (Gmᵀ *ᵥ du t)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by ring)
    have hadd : WithLp.toLp 2 (f t) =
        WithLp.toLp 2 (Ld *ᵥ (C *ᵥ dx t)) + WithLp.toLp 2 (B *ᵥ du t) := rfl
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hadd ▸ norm_add_le _ _) 2
    have hq := posSemidef_quad_nonneg hQpsd (dx t)
    have hr := posSemidef_quad_nonneg hR.posSemidef (du t)
    nlinarith [le_max_left (cLC ^ 2) (cBG ^ 2), le_max_right (cLC ^ 2) (cBG ^ 2),
      sq_nonneg (‖WithLp.toLp 2 (Ld *ᵥ (C *ᵥ dx t))‖ - ‖WithLp.toLp 2 (B *ᵥ du t)‖)]
  have hlp : WithLp.toLp 2 (dx T) =
      ∑ t ∈ Finset.range T, WithLp.toLp 2 (((A - Ld * C) ^ (T - 1 - t)) *ᵥ f t) := by
    ext a; simp [hdx_duh T]
  have hsum_le : ‖WithLp.toLp 2 (dx T)‖ ≤
      ∑ t ∈ Finset.range T, (CL * ρL ^ (T - 1 - t)) * ‖WithLp.toLp 2 (f t)‖ := by
    rw [hlp]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ hboundL (T - 1 - t) (f t))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
    (fun t ↦ CL * ρL ^ (T - 1 - t)) (fun t ↦ ‖WithLp.toLp 2 (f t)‖)
  have hgeom_le : ∑ t ∈ Finset.range T, (CL * ρL ^ (T - 1 - t)) ^ 2 ≤ CL ^ 2 * (1 - ρL ^ 2)⁻¹ := by
    have heq : ∑ t ∈ Finset.range T, (CL * ρL ^ (T - 1 - t)) ^ 2 =
        CL ^ 2 * ∑ r ∈ Finset.range T, (ρL ^ 2) ^ r := by
      rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun r ↦ CL ^ 2 * (ρL ^ 2) ^ r) T]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left (((summable_geometric_of_lt_one (sq_nonneg ρL)
      (by nlinarith [hρL.1, hρL.2])).sum_le_tsum (Finset.range T) fun _ _ ↦
      by positivity).trans_eq (tsum_geometric_of_lt_one (sq_nonneg ρL)
      (by nlinarith [hρL.1, hρL.2]))) (sq_nonneg _)
  have hf_sum : ∑ t ∈ Finset.range T, ‖WithLp.toLp 2 (f t)‖ ^ 2 ≤
      2 * max (cLC ^ 2) (cBG ^ 2) * ∑ t ∈ Finset.range T,
        (dx t ⬝ᵥ (Q *ᵥ dx t) + du t ⬝ᵥ (R *ᵥ du t)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ hf_sq t
  calc ‖WithLp.toLp 2 (dx T)‖ ^ 2
      ≤ (∑ t ∈ Finset.range T, (CL * ρL ^ (T - 1 - t)) * ‖WithLp.toLp 2 (f t)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    _ ≤ (∑ t ∈ Finset.range T, (CL * ρL ^ (T - 1 - t)) ^ 2) *
          ∑ t ∈ Finset.range T, ‖WithLp.toLp 2 (f t)‖ ^ 2 := hcs
    _ ≤ (CL ^ 2 * (1 - ρL ^ 2)⁻¹) * (2 * max (cLC ^ 2) (cBG ^ 2) *
          ∑ t ∈ Finset.range T, (dx t ⬝ᵥ (Q *ᵥ dx t) + du t ⬝ᵥ (R *ᵥ du t))) :=
        mul_le_mul hgeom_le hf_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr h1ρ.le))
    _ = cQuad * ∑ t ∈ Finset.range T, (dx t ⬝ᵥ (Q *ᵥ dx t) + du t ⬝ᵥ (R *ᵥ du t)) := by
        dsimp only [cQuad]; ring

private lemma offline_adjoint_step {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : Matrix.IsStabilizingDARE A B Q R P)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) (hR : R.PosDef)
    (xStar : ℕ → n → ℝ) (uStar : ℕ → m → ℝ)
    (hxStar : ∀ t : ℕ, xStar (t + 1) = A *ᵥ xStar t + B *ᵥ uStar t + w t)
    (huStar : ∀ t : ℕ, uStar t = -(Matrix.lqrGain A B R P *ᵥ xStar t +
      (Matrix.lqrControlHessian B R P)⁻¹ *ᵥ (Bᵀ *ᵥ offlineGInf A B R P w t)))
    (dx : ℕ → n → ℝ) (du : ℕ → m → ℝ)
    (hdx : ∀ t : ℕ, dx (t + 1) = A *ᵥ dx t + B *ᵥ du t) (t : ℕ) :
    let F := A - B * Matrix.lqrGain A B R P
    let p : ℕ → n → ℝ := fun s ↦ P *ᵥ xStar s + Fᵀ *ᵥ offlineGInf A B R P w s
    dx (t + 1) ⬝ᵥ p (t + 1) - dx t ⬝ᵥ p t + dx t ⬝ᵥ (Q *ᵥ xStar t) + du t ⬝ᵥ (R *ᵥ uStar t) =
      0 := by
  intro F p
  rcases Matrix.isStabilizingDARE_iff.mp hP with ⟨hP_psd, hdare, hF⟩
  let K := Matrix.lqrGain A B R P; let S := Matrix.lqrControlHessian B R P
  let G := offlineGInf A B R P w
  have hS_unit := Matrix.isUnit_lqrControlHessian B hR hP_psd
  have hS_det := (isUnit_iff_isUnit_det S).mp hS_unit
  have hSK : S * K = Bᵀ * P * A := Matrix.lqrControlHessian_mul_lqrGain A B hS_unit
  have hKS : Kᵀ * S = Aᵀ * P * B := Matrix.transpose_lqrGain_mul_lqrControlHessian A B
    hR.isHermitian.isSymm hP_psd.isHermitian.isSymm hS_unit
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hKT_eq : Kᵀ = Aᵀ * P * B * S⁻¹ := by rw [← hKS, Matrix.mul_assoc, hSSinv, Matrix.mul_one]
  have hK_eq : K = S⁻¹ * (Bᵀ * P * A) := by
    rw [← hSK, ← Matrix.mul_assoc, hSinvS, Matrix.one_mul]
  have hricc : Aᵀ * P * A + Q - P = Aᵀ * P * B * S⁻¹ * (Bᵀ * P * A) := by
    have h0 := hdare
    rw [Matrix.riccatiStep_def] at h0
    change Q + Aᵀ * P * A - Aᵀ * P * B * S⁻¹ * (Bᵀ * P * A) = P at h0
    calc Aᵀ * P * A + Q - P
        = Q + Aᵀ * P * A - (Q + Aᵀ * P * A - Aᵀ * P * B * S⁻¹ * (Bᵀ * P * A)) := by
            rw [h0]; abel
      _ = Aᵀ * P * B * S⁻¹ * (Bᵀ * P * A) := by abel
  have hp1 : p (t + 1) = P *ᵥ (A *ᵥ xStar t + B *ᵥ uStar t) + G t := by
    dsimp only [p, G]; rw [hxStar t, mulVec_add, offlineGInf_eq_add_succ A B R P hF hw t]; abel
  have hAx : Aᵀ *ᵥ p (t + 1) + Q *ᵥ xStar t - p t = 0 := by
    have hP_vec : (Aᵀ * P * A + Q - P) *ᵥ xStar t = (Aᵀ * P * B * S⁻¹ * (Bᵀ * P * A)) *ᵥ xStar t :=
      congrArg (· *ᵥ xStar t) hricc
    have hB_vec : Aᵀ *ᵥ (P *ᵥ (B *ᵥ uStar t)) =
        -((Aᵀ * P * B * K) *ᵥ xStar t + (Aᵀ * P * B * S⁻¹ * Bᵀ) *ᵥ G t) := by
      rw [huStar t]
      change Aᵀ *ᵥ (P *ᵥ (B *ᵥ -(K *ᵥ xStar t + S⁻¹ *ᵥ (Bᵀ *ᵥ G t)))) = _
      simp only [mulVec_neg, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
    have hF_vec : Fᵀ *ᵥ G t = Aᵀ *ᵥ G t - (Aᵀ * P * B * S⁻¹ * Bᵀ) *ᵥ G t := by
      dsimp only [F]
      rw [transpose_sub, transpose_mul, sub_mulVec]
      change Aᵀ *ᵥ G t - (Kᵀ * Bᵀ) *ᵥ G t = _
      rw [hKT_eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have hBK_eq : Aᵀ * P * B * K = Aᵀ * P * B * S⁻¹ * (Bᵀ * P * A) := by
      calc Aᵀ * P * B * K = Aᵀ * P * B * (S⁻¹ * (Bᵀ * P * A)) := by rw [← hK_eq]
        _ = Aᵀ * P * B * S⁻¹ * (Bᵀ * P * A) := by simp only [Matrix.mul_assoc]
    rw [hp1]
    dsimp only [p]
    simp only [mulVec_add]
    rw [hB_vec, hF_vec, mulVec_mulVec, mulVec_mulVec]
    simp only [add_mulVec, sub_mulVec] at hP_vec
    rw [hBK_eq, ← hP_vec]
    abel
  have hBu : Bᵀ *ᵥ p (t + 1) + R *ᵥ uStar t = 0 := by
    have hS_add : R + Bᵀ * P * B = S := rfl
    have hSu : S *ᵥ uStar t = -((Bᵀ * P * A) *ᵥ xStar t + Bᵀ *ᵥ G t) := by
      rw [huStar t]
      change S *ᵥ -(K *ᵥ xStar t + S⁻¹ *ᵥ (Bᵀ *ᵥ G t)) = _
      rw [mulVec_neg, mulVec_add, mulVec_mulVec, mulVec_mulVec, hSK, hSSinv, Matrix.one_mulVec]
    rw [hp1]
    simp only [mulVec_add]
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
    have hR_eq : (Bᵀ * P * B) *ᵥ uStar t + R *ᵥ uStar t = S *ᵥ uStar t := by
      rw [← hS_add, add_mulVec]; abel
    calc (Bᵀ * P * A) *ᵥ xStar t + (Bᵀ * P * B) *ᵥ uStar t + Bᵀ *ᵥ G t + R *ᵥ uStar t
        = (Bᵀ * P * A) *ᵥ xStar t + ((Bᵀ * P * B) *ᵥ uStar t + R *ᵥ uStar t) + Bᵀ *ᵥ G t := by
          abel
      _ = (Bᵀ * P * A) *ᵥ xStar t + S *ᵥ uStar t + Bᵀ *ᵥ G t := by rw [hR_eq]
      _ = 0 := by rw [hSu]; abel
  have hAdx : (A *ᵥ dx t) ⬝ᵥ p (t + 1) = dx t ⬝ᵥ (Aᵀ *ᵥ p (t + 1)) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hBdu : (B *ᵥ du t) ⬝ᵥ p (t + 1) = du t ⬝ᵥ (Bᵀ *ᵥ p (t + 1)) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [hdx t, add_dotProduct, hAdx, hBdu]
  have h1 : dx t ⬝ᵥ (Aᵀ *ᵥ p (t + 1)) - dx t ⬝ᵥ p t + dx t ⬝ᵥ (Q *ᵥ xStar t) =
      dx t ⬝ᵥ (Aᵀ *ᵥ p (t + 1) + Q *ᵥ xStar t - p t) := by
    rw [dotProduct_sub (dx t), dotProduct_add (dx t) (Aᵀ *ᵥ p (t + 1))]; ring
  have h2 : du t ⬝ᵥ (Bᵀ *ᵥ p (t + 1)) + du t ⬝ᵥ (R *ᵥ uStar t) =
      du t ⬝ᵥ (Bᵀ *ᵥ p (t + 1) + R *ᵥ uStar t) := by rw [dotProduct_add]
  linarith [show dx t ⬝ᵥ (Aᵀ *ᵥ p (t + 1) + Q *ᵥ xStar t - p t) = 0 by rw [hAx, dotProduct_zero],
    show du t ⬝ᵥ (Bᵀ *ᵥ p (t + 1) + R *ᵥ uStar t) = 0 by rw [hBu, dotProduct_zero]]

private lemma sum_range_add_eq_sum_Ico {α : Type*} [AddCommMonoid α] (f : ℕ → α) {i N : ℕ}
    (hiN : i ≤ N) : ∑ k ∈ Finset.range (N - i), f (i + k) = ∑ j ∈ Finset.Ico i N, f j :=
  Finset.sum_bij (fun k _ ↦ i + k)
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right i k, by
      have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
    (fun j hj ↦ ⟨j - i, Finset.mem_range.mpr (by rcases Finset.mem_Ico.mp hj with ⟨_, _⟩; omega),
      Nat.add_sub_of_le (Finset.mem_Ico.mp hj).1⟩)
    (fun _ _ ↦ rfl)

private lemma finL2Norm_offlineGInf_le_aux {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    {u : ℕ → n → ℝ} (hu : IsL2Signal u) {c lam : ℝ} (hc : 1 < c)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hbound : ∀ k ≥ 1, ‖(A - B * Matrix.lqrGain A B R P) ^ k‖ ≤ c * lam ^ k) (T : ℕ) :
    finL2Norm T (offlineGInf A B R P u) ≤ (c * ‖P‖ / (1 - lam)) * infL2Norm u := by
  let F := A - B * Matrix.lqrGain A B R P
  have hFT : ∀ k : ℕ, ‖(Fᵀ) ^ k‖ ≤ c * lam ^ k := fun k ↦ by
    cases k with
    | zero => simp only [pow_zero, mul_one]; exact l2_opNorm_one_le.trans hc.le
    | succ k =>
      rw [← Matrix.transpose_pow, l2_opNorm_transpose]; exact hbound (k + 1) (by omega)
  let M : ℕ → Matrix n n ℝ := fun k ↦ (Fᵀ) ^ k * P
  let Gtrunc : ℕ → ℕ → n → ℝ := fun N i ↦ ∑ j ∈ Finset.Ico i N, M (j - i) *ᵥ u j
  have htrunc_lim : ∀ i : ℕ,
      Tendsto (fun N : ℕ ↦ Gtrunc N i) atTop (𝓝 (offlineGInf A B R P u i)) := fun i ↦ by
    rw [offlineGInf_def]
    have hlim := (summable_offlineGInf A B R P hF hu i).hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun N : ℕ ↦ N - i) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + i, fun N hN ↦ by omega⟩
    refine (hlim.comp hsub).congr' ?_
    filter_upwards [eventually_ge_atTop i] with N hNi
    dsimp only [Function.comp_apply, Gtrunc, M, F]
    have hsum_eq := sum_range_add_eq_sum_Ico
      (fun j ↦ ((A - B * Matrix.lqrGain A B R P)ᵀ ^ (j - i)) *ᵥ (P *ᵥ u j)) hNi
    simp only [mulVec_mulVec, Nat.add_sub_cancel_left] at hsum_eq ⊢
    exact hsum_eq
  have hfin_lim : Tendsto (fun N : ℕ ↦ finL2Norm T (Gtrunc N)) atTop
      (𝓝 (finL2Norm T (offlineGInf A B R P u))) := by
    have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range T, Gtrunc N i ⬝ᵥ Gtrunc N i) atTop
        (𝓝 (∑ i ∈ Finset.range T, offlineGInf A B R P u i ⬝ᵥ offlineGInf A B R P u i)) :=
      tendsto_finset_sum_atTop (Finset.range T) (fun i N ↦ Gtrunc N i ⬝ᵥ Gtrunc N i)
        (fun i ↦ offlineGInf A B R P u i ⬝ᵥ offlineGInf A B R P u i) fun i _ ↦
        ((continuous_id.dotProduct continuous_id).tendsto _).comp (htrunc_lim i)
    exact (Continuous.tendsto Real.continuous_sqrt _).comp hsum_lim
  refine le_of_tendsto hfin_lim (eventually_atTop.mpr ⟨T, fun N hNT ↦ ?_⟩)
  have hMN : ∑ k ∈ Finset.range N, ‖M k‖ ≤ (c * ‖P‖) / (1 - lam) := by
    have h1 : ∑ k ∈ Finset.range N, ‖M k‖ ≤ (c * ‖P‖) * ∑ k ∈ Finset.range N, lam ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hFT k) (norm_nonneg _)).trans_eq
        (by ring))
    have h2 : ∑ k ∈ Finset.range N, lam ^ k ≤ (1 - lam)⁻¹ :=
      ((summable_geometric_of_lt_one hlam.1.le hlam.2).sum_le_tsum (Finset.range N)
        fun _ _ ↦ pow_nonneg hlam.1.le _).trans_eq (tsum_geometric_of_lt_one hlam.1.le hlam.2)
    calc ∑ k ∈ Finset.range N, ‖M k‖ ≤ (c * ‖P‖) * ∑ k ∈ Finset.range N, lam ^ k := h1
      _ ≤ (c * ‖P‖) * (1 - lam)⁻¹ :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) (norm_nonneg _))
      _ = (c * ‖P‖) / (1 - lam) := (div_eq_mul_inv _ _).symm
  calc finL2Norm T (Gtrunc N) ≤ finL2Norm N (Gtrunc N) := finL2Norm_mono hNT (Gtrunc N)
    _ ≤ (∑ k ∈ Finset.range N, ‖M k‖) * finL2Norm N u := finL2Norm_upperBlockToeplitz_le N M u
    _ ≤ ((c * ‖P‖) / (1 - lam)) * infL2Norm u :=
        mul_le_mul hMN (finL2Norm_le_infL2Norm_of_isL2Signal hu N) (finL2Norm_nonneg _ _)
          (div_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) (by linarith [hlam.2]))

private lemma isL2Signal_offlineGInf_aux {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable) {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    IsL2Signal (offlineGInf A B R P w) := by
  have hρ := (realSpectralRadius_lt_one_iff_isSchurStable _).mpr hF
  obtain ⟨c, hc, hbound⟩ := exists_gelfand_pow_bound hρ
  have hlam := gelfand_decay_rate_mem_Ioo hρ
  refine isL2Signal_of_summable_dotProduct (summable_of_sum_range_le
    (c := ((c * ‖P‖ /
        (1 - (1 + (A - B * Matrix.lqrGain A B R P).realSpectralRadius) / 2)) *
      infL2Norm w) ^ 2)
    (fun _ ↦ dotProduct_self_star_nonneg _) fun T ↦ ?_)
  rw [← finL2Norm_sq]
  exact pow_le_pow_left₀ (finL2Norm_nonneg _ _) (finL2Norm_offlineGInf_le_aux A B R P hF hw hc hlam
    hbound T) 2

end PrivateHelpers

/-! ### Convergence of finite-horizon optimal offline costs -/

/-- Convergence of finite-horizon offline optimal LQR cost $J_T^\star$ to the infinite-horizon
offline optimal cost $J(u^\star, w; x_0)$ under stabilizability/DARE and detectability
(`main.tex:327-334`). -/
theorem tendsto_finOfflineOptimalCost_infHorizonCost {n m p : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QT P : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hQ : Q = Cᵀ * C) (hR : R.PosDef) (hQT : QT.PosSemidef) (hdet : Matrix.IsDetectable A C)
    (hP : Matrix.IsStabilizingDARE A B Q R P) (x₀ : n → ℝ) {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    Tendsto (fun T : ℕ ↦ finOfflineOptimalCost A B Q R QT T x₀ w) atTop
      (𝓝 (infHorizonCost A B Q R QT x₀ (offlineOptimalControlInf A B R P x₀ w) w)) := by
  classical
  rcases Matrix.isStabilizingDARE_iff.mp hP with ⟨hP_psd, _, hF⟩
  have hQpsd : Q.PosSemidef := by
    rw [hQ]; simpa only [Matrix.mul_one] using posSemidef_transpose_mul_mul C PosSemidef.one
  let K := Matrix.lqrGain A B R P; let F := A - B * K
  let xStar := offlineOptimalTrajectoryInf A B R P x₀ w
  let uStar := offlineOptimalControlInf A B R P x₀ w
  have hxStar0 : xStar 0 = x₀ := by
    dsimp only [xStar]; rw [offlineOptimalTrajectoryInf_def, feedbackTrajectoryFrom_zero]
  have hxStar_step : ∀ t : ℕ, xStar (t + 1) = A *ᵥ xStar t + B *ᵥ uStar t + w t := fun t ↦ by
    simp only [xStar, uStar, offlineOptimalTrajectoryInf_def, offlineOptimalControlInf_def,
      feedbackTrajectoryFrom_succ, feedbackControl_apply, Nat.zero_add, Nat.sub_zero]
  have huStar_eq : ∀ t : ℕ, uStar t = -(K *ᵥ xStar t +
      (Matrix.lqrControlHessian B R P)⁻¹ *ᵥ (Bᵀ *ᵥ offlineGInf A B R P w t)) := fun t ↦ by
    simp only [uStar, xStar, offlineOptimalControlInf_def, offlineOptimalTrajectoryInf_def,
      feedbackControl_apply, Nat.sub_zero, offlineOptimalFeedbackInf_def, K]
  have htrajStar : ∀ t : ℕ, disturbedTrajectory A B x₀ uStar w t = xStar t := fun t ↦ by
    induction t with
    | zero => rw [disturbedTrajectory_zero, hxStar0]
    | succ t ih => rw [disturbedTrajectory_succ, ih, hxStar_step t]
  have hG_l2 : IsL2Signal (offlineGInf A B R P w) := isL2Signal_offlineGInf_aux A B R P hF hw
  have hxStar_l2 : IsL2Signal xStar := by
    have hd_l2 : IsL2Signal (fun t ↦ w t - lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w t) := by
      refine isL2Signal_of_summable_dotProduct (summable_of_sum_range_le
        (c := (infL2Norm w + ‖lqrQuadCoupling B R P‖ * infL2Norm (offlineGInf A B R P w)) ^ 2)
        (fun _ ↦ dotProduct_self_nonneg' _) fun T ↦ ?_)
      have h2 : finL2Norm T (fun t ↦ lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w t) ≤
          ‖lqrQuadCoupling B R P‖ * infL2Norm (offlineGInf A B R P w) := by
        rw [finL2Norm_def]
        refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun t _ ↦ ?_)).trans (by
          rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg ‖lqrQuadCoupling B R P‖),
            Real.sqrt_sq (norm_nonneg (lqrQuadCoupling B R P)),
            ← finL2Norm_def T (offlineGInf A B R P w)]
          exact mul_le_mul_of_nonneg_left (finL2Norm_le_infL2Norm_of_isL2Signal hG_l2 T)
            (norm_nonneg _))
        simpa [norm_toLp_eq_sqrt_dotProduct, Real.sq_sqrt (dotProduct_self_nonneg' _), mul_pow]
          using pow_le_pow_left₀ (norm_nonneg _) (mulVec_norm_le (lqrQuadCoupling B R P) _) 2
      rw [← finL2Norm_sq]
      exact pow_le_pow_left₀ (finL2Norm_nonneg _ _) ((finL2Norm_sub_le T w _).trans (add_le_add
        (finL2Norm_le_infL2Norm_of_isL2Signal hw T) h2)) 2
    exact isL2Signal_affine_rollout hF x₀ hd_l2 hxStar0 fun t ↦ by
      rw [hxStar_step t, huStar_eq t, mulVec_neg, mulVec_add, lqrQuadCoupling_def,
        Matrix.mul_assoc B, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, mulVec_mulVec]; abel
  have huStar_sum : Summable (fun t : ℕ ↦ uStar t ⬝ᵥ (R *ᵥ uStar t)) := by
    have hSinv := (Matrix.posDef_inv_lqrControlHessian B hR hP_psd).isHermitian.isSymm
    let M1 := Kᵀ * R * K
    let M2 := B * (Matrix.lqrControlHessian B R P)⁻¹ * R * (Matrix.lqrControlHessian B R P)⁻¹ * Bᵀ
    have hbd : ∀ t : ℕ, uStar t ⬝ᵥ (R *ᵥ uStar t) ≤
        2 * ‖M1‖ * (xStar t ⬝ᵥ xStar t) +
          2 * ‖M2‖ * (offlineGInf A B R P w t ⬝ᵥ offlineGInf A B R P w t) := fun t ↦ by
      let y1 := K *ᵥ xStar t
      let y2 := (Matrix.lqrControlHessian B R P)⁻¹ *ᵥ (Bᵀ *ᵥ offlineGInf A B R P w t)
      have heq : uStar t ⬝ᵥ (R *ᵥ uStar t) = (y1 + y2) ⬝ᵥ (R *ᵥ (y1 + y2)) := by
        rw [huStar_eq t, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      have hsub : 0 ≤ (y1 - y2) ⬝ᵥ (R *ᵥ (y1 - y2)) := posSemidef_quad_nonneg hR.posSemidef _
      have hid : (y1 + y2) ⬝ᵥ (R *ᵥ (y1 + y2)) + (y1 - y2) ⬝ᵥ (R *ᵥ (y1 - y2)) =
          2 * (y1 ⬝ᵥ (R *ᵥ y1)) + 2 * (y2 ⬝ᵥ (R *ᵥ y2)) := by
        have h1 := isSymm_add_dotProduct_mulVec_add hR.isHermitian.isSymm y1 y2
        have h2 := isSymm_add_dotProduct_mulVec_add hR.isHermitian.isSymm y1 (-y2)
        simp only [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, ← sub_eq_add_neg] at h2
        linarith
      have hy1 : y1 ⬝ᵥ (R *ᵥ y1) ≤ ‖M1‖ * (xStar t ⬝ᵥ xStar t) := by
        rw [show y1 ⬝ᵥ (R *ᵥ y1) = xStar t ⬝ᵥ (M1 *ᵥ xStar t) from by
          dsimp only [y1, M1]; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
            dotProduct_mulVec (xStar t) Kᵀ, vecMul_transpose]]
        exact dotProduct_mulVec_le_norm M1 _
      have hy2 : y2 ⬝ᵥ (R *ᵥ y2) ≤
          ‖M2‖ * (offlineGInf A B R P w t ⬝ᵥ offlineGInf A B R P w t) := by
        rw [show y2 ⬝ᵥ (R *ᵥ y2) =
            offlineGInf A B R P w t ⬝ᵥ (M2 *ᵥ offlineGInf A B R P w t) from by
          dsimp only [y2, M2]
          rw [dotProduct_mulVec_left _ (Bᵀ *ᵥ offlineGInf A B R P w t), hSinv.eq,
            dotProduct_mulVec_left Bᵀ (offlineGInf A B R P w t), transpose_transpose]
          simp only [mulVec_mulVec, Matrix.mul_assoc]]
        exact dotProduct_mulVec_le_norm M2 _
      linarith
    exact Summable.of_nonneg_of_le (fun t ↦ posSemidef_quad_nonneg hR.posSemidef _) hbd
      (((summable_dotProduct_of_isL2Signal hxStar_l2).mul_left (2 * ‖M1‖)).add
        ((summable_dotProduct_of_isL2Signal hG_l2).mul_left (2 * ‖M2‖)))
  have hstar_lim := tendsto_finiteHorizonCost_of_quad_summable A B Q QT R x₀ uStar w
    (show IsL2Signal (disturbedTrajectory A B x₀ uStar w) by
      convert hxStar_l2 using 1; funext t; exact htrajStar t) huStar_sum
  let pVec : ℕ → n → ℝ := fun s ↦ P *ᵥ xStar s + Fᵀ *ᵥ offlineGInf A B R P w s
  let err : ℕ → n → ℝ := fun T ↦ QT *ᵥ xStar T - pVec T
  obtain ⟨cQuad, hcQuad, hdx_bd⟩ := exists_detectable_dx_norm_sq_const A B hQ hR hdet
  have herr_lim : Tendsto (fun T : ℕ ↦ cQuad * ‖WithLp.toLp 2 (err T)‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto err atTop (𝓝 0) := by
      have ha :=
        tendsto_mulVec_zero (QT - P) (tendsto_offlineOptimalTrajectoryInf_zero A B R P hF x₀ hw)
      have hb := tendsto_mulVec_zero Fᵀ (tendsto_offlineGInf_zero A B R P hF hw)
      have hsub := ha.sub hb
      rw [sub_zero] at hsub
      exact hsub.congr fun T ↦ by dsimp only [err, pVec]; rw [sub_mulVec]; abel
    have hlp : Tendsto (fun T : ℕ ↦ ‖WithLp.toLp 2 (err T)‖) atTop (𝓝 0) := by
      have hs : Tendsto (fun T : ℕ ↦ ∑ a : n, ‖err T a‖ ^ 2) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _a : n, (0 : ℝ) by simp]
        exact tendsto_finset_sum_atTop Finset.univ (fun a T ↦ ‖err T a‖ ^ 2) (fun _ ↦ (0 : ℝ))
          fun a _ ↦
            ((tendsto_zero_iff_norm_tendsto_zero.mp ((tendsto_pi_nhds.mp h1) a)).pow 2).trans_eq
              (by norm_num)
      have hsqrt := hs.sqrt
      rw [Real.sqrt_zero] at hsqrt
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
        (fun _ ↦ norm_nonneg _) fun T ↦ ?_
      rw [EuclideanSpace.norm_eq]
    have hpow := (hlp.pow 2).const_mul cQuad
    rwa [zero_pow (by decide), mul_zero] at hpow
  have hlower : ∀ T : ℕ, finiteHorizonCost A B Q R QT T x₀ uStar w -
      cQuad * ‖WithLp.toLp 2 (err T)‖ ^ 2 ≤ finOfflineOptimalCost A B Q R QT T x₀ w := fun T ↦ by
    rw [finOfflineOptimalCost_def]; refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    let x := disturbedTrajectory A B x₀ u w
    let dx : ℕ → n → ℝ := fun t ↦ x t - xStar t; let du : ℕ → m → ℝ := fun t ↦ u t - uStar t
    have hdx0 : dx 0 = 0 := by
      dsimp only [dx, x]; rw [disturbedTrajectory_zero, hxStar0, sub_self]
    have hdx_step : ∀ t : ℕ, dx (t + 1) = A *ᵥ dx t + B *ᵥ du t := fun t ↦ by
      dsimp only [dx, du, x]; rw [disturbedTrajectory_succ, hxStar_step t, mulVec_sub, mulVec_sub]
      abel
    have htele : ∀ k : ℕ, dx k ⬝ᵥ pVec k + ∑ t ∈ Finset.range k,
        (dx t ⬝ᵥ (Q *ᵥ xStar t) + du t ⬝ᵥ (R *ᵥ uStar t)) = 0 := fun k ↦ by
      induction k with
      | zero => simp [hdx0]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        linarith [offline_adjoint_step A B hP hw hR xStar uStar hxStar_step huStar_eq
          dx du hdx_step k]
    let Jd := ∑ t ∈ Finset.range T, (dx t ⬝ᵥ (Q *ᵥ dx t) + du t ⬝ᵥ (R *ᵥ du t))
    have hdiff : finiteHorizonCost A B Q R QT T x₀ u w -
        finiteHorizonCost A B Q R QT T x₀ uStar w =
        dx T ⬝ᵥ (QT *ᵥ dx T) + Jd + 2 * (dx T ⬝ᵥ err T) := by
      rw [finiteHorizonCost_def, finiteHorizonCost_def, htrajStar T]
      have hsum_eq : (∑ t ∈ Finset.range T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) -
          (∑ t ∈ Finset.range T, (xStar t ⬝ᵥ (Q *ᵥ xStar t) + uStar t ⬝ᵥ (R *ᵥ uStar t))) =
          Jd + 2 * ∑ t ∈ Finset.range T, (dx t ⬝ᵥ (Q *ᵥ xStar t) + du t ⬝ᵥ (R *ᵥ uStar t)) := by
        dsimp only [Jd]; rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hsq : xStar t ⬝ᵥ (Q *ᵥ dx t) = dx t ⬝ᵥ (Q *ᵥ xStar t) := by
          rw [dotProduct_comm, dotProduct_mulVec]
          conv_rhs => rw [← hQpsd.isHermitian.isSymm.eq, vecMul_transpose]
        have hsr : uStar t ⬝ᵥ (R *ᵥ du t) = du t ⬝ᵥ (R *ᵥ uStar t) := by
          rw [dotProduct_comm, dotProduct_mulVec]
          conv_rhs => rw [← hR.isHermitian.isSymm.eq, vecMul_transpose]
        conv_lhs => rw [show x t = xStar t + dx t from (add_sub_cancel _ _).symm,
          show u t = uStar t + du t from (add_sub_cancel _ _).symm]
        rw [isSymm_add_dotProduct_mulVec_add hQpsd.isHermitian.isSymm,
          isSymm_add_dotProduct_mulVec_add hR.isHermitian.isSymm, hsq, hsr]; linarith
      have hterm : x T ⬝ᵥ (QT *ᵥ x T) - xStar T ⬝ᵥ (QT *ᵥ xStar T) =
          dx T ⬝ᵥ (QT *ᵥ dx T) + 2 * (dx T ⬝ᵥ (QT *ᵥ xStar T)) := by
        have hsq : xStar T ⬝ᵥ (QT *ᵥ dx T) = dx T ⬝ᵥ (QT *ᵥ xStar T) := by
          rw [dotProduct_comm, dotProduct_mulVec]
          conv_rhs => rw [← hQT.isHermitian.isSymm.eq, vecMul_transpose]
        conv_lhs => rw [show x T = xStar T + dx T from (add_sub_cancel _ _).symm]
        rw [isSymm_add_dotProduct_mulVec_add hQT.isHermitian.isSymm, hsq]; ring
      have hsum_star : (∑ t ∈ Finset.range T,
          (disturbedTrajectory A B x₀ uStar w t ⬝ᵥ (Q *ᵥ disturbedTrajectory A B x₀ uStar w t) +
            uStar t ⬝ᵥ (R *ᵥ uStar t))) =
          ∑ t ∈ Finset.range T, (xStar t ⬝ᵥ (Q *ᵥ xStar t) + uStar t ⬝ᵥ (R *ᵥ uStar t)) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [htrajStar t]
      have hcross := htele T
      have herr_dot : dx T ⬝ᵥ err T = dx T ⬝ᵥ (QT *ᵥ xStar T) - dx T ⬝ᵥ pVec T := by
        dsimp only [err]; rw [dotProduct_sub]
      rw [hsum_star]; linarith
    have hJd_nn : 0 ≤ Jd := Finset.sum_nonneg fun t _ ↦
      add_nonneg (posSemidef_quad_nonneg hQpsd _) (posSemidef_quad_nonneg hR.posSemidef _)
    have hdx_sq : ‖WithLp.toLp 2 (dx T)‖ ^ 2 ≤ cQuad * Jd := hdx_bd dx du hdx0 hdx_step T
    have hcross : |dx T ⬝ᵥ err T| ≤ ‖WithLp.toLp 2 (err T)‖ * ‖WithLp.toLp 2 (dx T)‖ := by
      have hi : dx T ⬝ᵥ err T = @inner ℝ (EuclideanSpace ℝ n) _ (WithLp.toLp 2 (err T))
          (WithLp.toLp 2 (dx T)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [hi]; exact abs_real_inner_le_norm _ _
    have hamgm : 2 * (‖WithLp.toLp 2 (err T)‖ * ‖WithLp.toLp 2 (dx T)‖) ≤
        Jd + cQuad * ‖WithLp.toLp 2 (err T)‖ ^ 2 := by
      by_cases hcQ : cQuad = 0
      · have hdx_zero : ‖WithLp.toLp 2 (dx T)‖ = 0 := by
          have h0 : ‖WithLp.toLp 2 (dx T)‖ ^ 2 ≤ 0 := by simpa [hcQ] using hdx_sq
          nlinarith [sq_nonneg ‖WithLp.toLp 2 (dx T)‖]
        rw [hcQ, hdx_zero]; linarith
      · have hcQ_pos : 0 < cQuad := lt_of_le_of_ne hcQuad (Ne.symm hcQ)
        have hsqrt_ne : √cQuad ≠ 0 := (Real.sqrt_pos.mpr hcQ_pos).ne'
        have hdiv : (‖WithLp.toLp 2 (dx T)‖ / √cQuad) ^ 2 ≤ Jd := by
          rw [div_pow, Real.sq_sqrt hcQ_pos.le, div_le_iff₀ hcQ_pos]; linarith
        have hsqe : (‖WithLp.toLp 2 (err T)‖ * √cQuad) ^ 2 =
            cQuad * ‖WithLp.toLp 2 (err T)‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hcQ_pos.le]; ring
        have hmul : (‖WithLp.toLp 2 (err T)‖ * √cQuad) * (‖WithLp.toLp 2 (dx T)‖ / √cQuad) =
            ‖WithLp.toLp 2 (err T)‖ * ‖WithLp.toLp 2 (dx T)‖ := by field_simp [hsqrt_ne]
        nlinarith [sq_nonneg (‖WithLp.toLp 2 (err T)‖ * √cQuad - ‖WithLp.toLp 2 (dx T)‖ / √cQuad)]
    linarith [posSemidef_quad_nonneg hQT (dx T), neg_abs_le (dx T ⬝ᵥ err T)]
  have hupper : ∀ T : ℕ, finOfflineOptimalCost A B Q R QT T x₀ w ≤
      finiteHorizonCost A B Q R QT T x₀ uStar w := fun T ↦ by
    rw [finOfflineOptimalCost_def]
    refine csInf_le ⟨0, ?_⟩ ⟨uStar, rfl⟩
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [finiteHorizonCost_def]
    exact add_nonneg (posSemidef_quad_nonneg hQT _) (Finset.sum_nonneg fun t _ ↦
      add_nonneg (posSemidef_quad_nonneg hQpsd _) (posSemidef_quad_nonneg hR.posSemidef _))
  have hlow_lim := hstar_lim.sub herr_lim
  rw [sub_zero] at hlow_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hstar_lim hlower hupper

/-! ### Public `finL2Norm_offlineGInf_le`, `isL2Signal_offlineGInf`, and regret identity -/

section RegretCostIdentity

variable {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Finite-horizon $\ell_2$ norm bound on `offlineGInf A B R P u` (`main.tex:404`). -/
theorem finL2Norm_offlineGInf_le (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    {u : ℕ → n → ℝ} (hu : IsL2Signal u) {c lam : ℝ} (hc : 1 < c)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hbound : ∀ k ≥ 1, ‖(A - B * Matrix.lqrGain A B R P) ^ k‖ ≤ c * lam ^ k) (T : ℕ) :
    finL2Norm T (offlineGInf A B R P u) ≤ (c * ‖P‖ / (1 - lam)) * infL2Norm u :=
  finL2Norm_offlineGInf_le_aux A B R P hF hu hc hlam hbound T

/-- The preview vector sequence $t \mapsto G_t(w)$ belongs to $\mathcal{L}_2$ whenever
$F = A - B K$ is Schur stable and $w \in \mathcal{L}_2$. -/
theorem isL2Signal_offlineGInf (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    IsL2Signal (offlineGInf A B R P w) :=
  isL2Signal_offlineGInf_aux A B R P hF hw

/-- Infinite-horizon dynamic regret of any stabilizing static feedback policy equals the difference
of infinite-horizon costs $J(u, w; x_0) - J(u^\star, w; x_0)$ (`main.tex:330`). -/
theorem infDynamicRegret_eq_infHorizonCost_sub [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT P : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hQ : Q = Cᵀ * C) (hR : R.PosDef) (hQT : QT.PosSemidef) (hdet : Matrix.IsDetectable A C)
    (hP : Matrix.IsStabilizingDARE A B Q R P) {K : Matrix m n ℝ}
    (hF : (A - B * K).IsSchurStable) (x₀ : n → ℝ) {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    infDynamicRegret A B Q R QT x₀ (policyControl A B x₀ (staticFeedbackPolicy K) w) w =
      infHorizonCost A B Q R QT x₀ (policyControl A B x₀ (staticFeedbackPolicy K) w) w -
        infHorizonCost A B Q R QT x₀ (offlineOptimalControlInf A B R P x₀ w) w := by
  have h1 := tendsto_finiteHorizonCost_staticFeedback A B Q QT R hF x₀ hw
  have h2 := tendsto_finOfflineOptimalCost_infHorizonCost A B hQ hR hQT hdet hP x₀ hw
  have hdiff : Tendsto (fun T : ℕ ↦
      finDynamicRegret A B Q R QT T x₀ (policyControl A B x₀ (staticFeedbackPolicy K) w) w) atTop
      (𝓝 (infHorizonCost A B Q R QT x₀ (policyControl A B x₀ (staticFeedbackPolicy K) w) w -
        infHorizonCost A B Q R QT x₀ (offlineOptimalControlInf A B R P x₀ w) w)) := by
    simp_rw [finDynamicRegret_def]; exact h1.sub h2
  exact hdiff.limUnder_eq

end RegretCostIdentity

end Papers.arxiv_2203_16237

end
