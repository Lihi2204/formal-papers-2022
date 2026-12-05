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

public import Papers.arxiv_2203_16237.InfiniteHorizonRegretCost

import Mathlib.Algebra.Order.Star.Real

/-!
# Certainty-Equivalent Optimistic Controller and Dynamic Regret Bound

Formalizes Section IV (`main.tex:528-570`) of Aren Karapetyan, Andrea Iannelli, and John Lygeros,
*On the Regret of $\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`):

- Infinite-horizon certainty-equivalent (CE) optimistic controller $u_t^{\mathrm{CE}}$
  (`eq:CE_controller`, `main.tex:531`).
- Stability $x_t^{\mathrm{CE}} \to 0$, exact regret identity (`main.tex:563-565`), Proposition 1
  regret bound (`main.tex:535-539`), and strict comparison with $\mathcal{H}_\infty$
  (`main.tex:570`).
-/

public section

namespace Papers.arxiv_2203_16237

open Filter Matrix
open scoped Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

section PrivateHelpers

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x

private lemma norm_toLp_eq_sqrt_dotProduct {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ = √(x ⬝ᵥ x) := by
  rw [EuclideanSpace.norm_eq]; congr 1; simp [dotProduct, sq]

private lemma mulVec_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
  have h := ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℝ) M) (WithLp.toLp 2 x)
  rwa [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] at h

private lemma posSemidef_lqrQuadCoupling {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) :
    (lqrQuadCoupling B R P).PosSemidef := by
  rw [lqrQuadCoupling_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posDef_inv_lqrControlHessian B hR hP).posSemidef.mul_mul_conjTranspose_same B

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

private lemma tendsto_dotProduct_self_zero_of_isL2Signal {n : Type*} [Fintype n]
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    Tendsto (fun t : ℕ ↦ w t ⬝ᵥ w t) atTop (𝓝 0) :=
  (summable_dotProduct_of_isL2Signal hw).tendsto_atTop_zero

private lemma tendsto_linear_forced_zero {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) (x₀ : n → ℝ)
    {d : ℕ → n → ℝ} (hd_lim : Tendsto d atTop (𝓝 0))
    {x : ℕ → n → ℝ} (hx0 : x 0 = x₀) (hx_step : ∀ t : ℕ, x (t + 1) = F *ᵥ x t + d t) :
    Tendsto x atTop (𝓝 0) := by
  have hx_closed : ∀ t : ℕ,
      x t = (F ^ t) *ᵥ x₀ + ∑ k ∈ Finset.range t, (F ^ (t - 1 - k)) *ᵥ d k := fun t ↦ by
    induction t with
    | zero => simp [hx0]
    | succ t ih =>
      rw [hx_step t, ih, mulVec_add, mulVec_mulVec, ← pow_succ', Finset.sum_range_succ, mulVec_sum]
      simp only [Nat.succ_sub_one, Nat.sub_self, pow_zero, Matrix.one_mulVec]; rw [add_assoc]
      congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < t := Finset.mem_range.mp hk
      rw [mulVec_mulVec, ← pow_succ', show t - k = (t - 1 - k) + 1 by omega]
  have hρ : F.realSpectralRadius < 1 := (realSpectralRadius_lt_one_iff_isSchurStable F).mpr hF
  obtain ⟨c, hc, hbound⟩ := exists_gelfand_pow_bound hρ
  set lam := (1 + F.realSpectralRadius) / 2
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := gelfand_decay_rate_mem_Ioo hρ
  have hbound0 : ∀ k : ℕ, ‖F ^ k‖ ≤ c * lam ^ k := fun k ↦ by
    cases k with
    | zero => simpa using l2_opNorm_one_le.trans hc.le
    | succ k => exact hbound (k + 1) (by omega)
  have h1_lim : Tendsto (fun t : ℕ ↦ (F ^ t) *ᵥ x₀) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro a; refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdom := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).const_mul
      (c * ‖WithLp.toLp 2 x₀‖)
    rw [mul_zero] at hdom
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
      (fun _ ↦ norm_nonneg _) fun t ↦ ?_
    calc ‖((F ^ t) *ᵥ x₀) a‖
        ≤ ‖WithLp.toLp 2 ((F ^ t) *ᵥ x₀)‖ := PiLp.norm_apply_le (WithLp.toLp 2 ((F ^ t) *ᵥ x₀)) a
      _ ≤ ‖F ^ t‖ * ‖WithLp.toLp 2 x₀‖ := mulVec_norm_le (F ^ t) x₀
      _ ≤ (c * lam ^ t) * ‖WithLp.toLp 2 x₀‖ := mul_le_mul_of_nonneg_right (hbound0 t)
          (norm_nonneg _)
      _ = (c * ‖WithLp.toLp 2 x₀‖) * lam ^ t := by ring
  have hd_lp : Tendsto (fun k : ℕ ↦ ‖WithLp.toLp 2 (d k)‖) atTop (𝓝 0) := by
    have hsum_coord : Tendsto (fun k : ℕ ↦ ∑ b : n, ‖d k b‖ ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _b : n, (0 : ℝ) by simp]
      exact tendsto_finset_sum_atTop Finset.univ (fun b k ↦ ‖d k b‖ ^ 2) (fun _ ↦ (0 : ℝ))
        fun b _ ↦ ((tendsto_zero_iff_norm_tendsto_zero.mp
          ((tendsto_pi_nhds.mp hd_lim) b)).pow 2).trans_eq (by norm_num)
    have hsqrt := hsum_coord.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [EuclideanSpace.norm_eq]
  have h2_lim : Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range t, (F ^ (t - 1 - k)) *ᵥ d k)
      atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro a; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨Md, hMd_pos, hMd⟩ : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖WithLp.toLp 2 (d k)‖ ≤ M := by
      obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hd_lp) 1 zero_lt_one
      refine ⟨max 1 (∑ r ∈ Finset.range K₁, ‖WithLp.toLp 2 (d r)‖) + 1, by positivity, fun k ↦ ?_⟩
      by_cases hk : K₁ ≤ k
      · have h0 := hK₁ k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
        have hm : (1 : ℝ) ≤ max 1 (∑ r ∈ Finset.range K₁, ‖WithLp.toLp 2 (d r)‖) := le_max_left _ _
        linarith
      · push Not at hk
        have hle := Finset.single_le_sum (fun r _ ↦ norm_nonneg (WithLp.toLp 2 (d r)))
          (Finset.mem_range.mpr hk)
        have hm := le_max_right (1 : ℝ) (∑ r ∈ Finset.range K₁, ‖WithLp.toLp 2 (d r)‖)
        linarith
    have h1_lam : 0 < 1 - lam := by linarith [hlam.2]
    have hC1 : 0 < c / (1 - lam) + 1 := by positivity
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hd_lp)
      ((ε / 2) / (c / (1 - lam) + 1)) (div_pos (half_pos hε) hC1)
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
              calc ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖
                  ≤ ‖F ^ (t - 1 - k)‖ * ‖WithLp.toLp 2 (d k)‖ := mulVec_norm_le _ _
                _ ≤ (c * lam ^ (t - 1 - k)) * Md := mul_le_mul (hbound0 _) (hMd k)
                    (norm_nonneg _) (mul_nonneg (by linarith) (pow_nonneg hlam.1.le _))
                _ ≤ (c * lam ^ (t - K₀)) * Md := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hlam.1.le hlam.2.le (by omega))
                      (by linarith)) hMd_pos.le
                _ = (c * Md) * lam ^ (t - K₀) := by ring
          _ = (K₀ : ℝ) * (c * Md) * lam ^ (t - K₀) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have h0 := hT₁ t htT
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by linarith) hMd_pos.le)) (pow_nonneg hlam.1.le _))] at h0
      exact hle.trans_lt h0
    have htail : ∑ k ∈ Finset.Ico K₀ t, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖ < ε / 2 := by
      set δ := (ε / 2) / (c / (1 - lam) + 1)
      have hle : ∑ k ∈ Finset.Ico K₀ t, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖ ≤
          (c / (1 - lam)) * δ := by
        calc ∑ k ∈ Finset.Ico K₀ t, ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖
            ≤ ∑ k ∈ Finset.Ico K₀ t, (c * δ) * lam ^ (t - 1 - k) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hdk : ‖WithLp.toLp 2 (d k)‖ ≤ δ := by
                have h0 := hK₀ k (Finset.mem_Ico.mp hk).1
                rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0; exact h0.le
              calc ‖WithLp.toLp 2 ((F ^ (t - 1 - k)) *ᵥ d k)‖
                  ≤ ‖F ^ (t - 1 - k)‖ * ‖WithLp.toLp 2 (d k)‖ := mulVec_norm_le _ _
                _ ≤ (c * lam ^ (t - 1 - k)) * δ := mul_le_mul (hbound0 _) hdk
                    (norm_nonneg _) (mul_nonneg (by linarith) (pow_nonneg hlam.1.le _))
                _ = (c * δ) * lam ^ (t - 1 - k) := by ring
          _ = (c * δ) * ∑ k ∈ Finset.Ico K₀ t, lam ^ (t - 1 - k) := by rw [← Finset.mul_sum]
          _ ≤ (c * δ) * ∑ r ∈ Finset.range (t - K₀), lam ^ r := by
              refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
              exact Finset.sum_bij (fun k _ ↦ t - 1 - k)
                (fun _ hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
                (fun _ h1 _ h2 _ ↦ by
                  have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
                (fun r hr ↦ by
                  have := Finset.mem_range.mp hr
                  exact ⟨t - 1 - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
                (fun _ _ ↦ rfl)
          _ ≤ (c * δ) * (1 - lam)⁻¹ := mul_le_mul_of_nonneg_left
              (((summable_geometric_of_lt_one hlam.1.le hlam.2).sum_le_tsum
                (Finset.range (t - K₀)) fun _ _ ↦ pow_nonneg hlam.1.le _).trans_eq
                (tsum_geometric_of_lt_one hlam.1.le hlam.2)) (by positivity)
          _ = (c / (1 - lam)) * δ := by ring
      have hlt : (c / (1 - lam)) * δ < ε / 2 := by
        dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ hC1]; nlinarith [div_pos (half_pos hε) hC1]
      exact hle.trans_lt hlt
    linarith
  have h12 := h1_lim.add h2_lim
  rw [add_zero] at h12
  exact h12.congr fun t ↦ (hx_closed t).symm

end PrivateHelpers

/-! ### Certainty-equivalent optimistic controller and prediction error -/

section CEControllerDefinitions

/-- Prediction error $\Delta \bar{w} := w - \bar{w}$ between true and predicted disturbances
(`main.tex:534`). -/
def predictionErrorInf {n : Type*} (w wBar : ℕ → n → ℝ) (t : ℕ) : n → ℝ := w t - wBar t

/-- Definitional formula for `predictionErrorInf`. -/
theorem predictionErrorInf_def {n : Type*} (w wBar : ℕ → n → ℝ) :
    predictionErrorInf w wBar = fun t ↦ w t - wBar t := by
  unfold predictionErrorInf; rfl

/-- Pointwise evaluation of `predictionErrorInf`. -/
@[simp]
lemma predictionErrorInf_apply {n : Type*} (w wBar : ℕ → n → ℝ) (t : ℕ) :
    predictionErrorInf w wBar t = w t - wBar t := by
  unfold predictionErrorInf; rfl

/-- $\Delta \bar{w} = w - \bar{w} \in \mathcal{L}_2$ when $w, \bar{w} \in \mathcal{L}_2$. -/
theorem isL2Signal_predictionErrorInf {n : Type*} [Fintype n] {w wBar : ℕ → n → ℝ}
    (hw : IsL2Signal w) (hwBar : IsL2Signal wBar) :
    IsL2Signal (predictionErrorInf w wBar) := hw.sub hwBar

/-- Infinite-horizon certainty-equivalent (CE) optimistic feedback law (`eq:CE_controller`,
`main.tex:531`): $u_t^{\mathrm{CE}}(x) = -K x - (R + B^\top P B)^{-1} B^\top G_t(\bar{w})$. -/
noncomputable def ceFeedbackInf {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (wBar : ℕ → n → ℝ) (t : ℕ) (x : n → ℝ) : m → ℝ :=
  -(Matrix.lqrGain A B R P *ᵥ x +
    (Matrix.lqrControlHessian B R P)⁻¹ *ᵥ (Bᵀ *ᵥ offlineGInf A B R P wBar t))

/-- Definitional formula for `ceFeedbackInf`. -/
theorem ceFeedbackInf_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (wBar : ℕ → n → ℝ) (t : ℕ) (x : n → ℝ) :
    ceFeedbackInf A B R P wBar t x =
      -(Matrix.lqrGain A B R P *ᵥ x +
        (Matrix.lqrControlHessian B R P)⁻¹ *ᵥ (Bᵀ *ᵥ offlineGInf A B R P wBar t)) := by
  unfold ceFeedbackInf; rfl

/-- Infinite-horizon certainty-equivalent closed-loop state trajectory $x_t^{\mathrm{CE}}$
(`main.tex:531`). -/
noncomputable def ceTrajectoryInf {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (x₀ : n → ℝ) (wBar w : ℕ → n → ℝ) : ℕ → n → ℝ :=
  feedbackTrajectoryFrom A B (ceFeedbackInf A B R P wBar) 0 x₀ w

/-- At $t = 0$, `ceTrajectoryInf` equals $x_0$. -/
@[simp]
lemma ceTrajectoryInf_zero {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (x₀ : n → ℝ) (wBar w : ℕ → n → ℝ) :
    ceTrajectoryInf A B R P x₀ wBar w 0 = x₀ := by
  unfold ceTrajectoryInf; rfl

/-- Infinite-horizon certainty-equivalent control sequence $u_t^{\mathrm{CE}}$ (`main.tex:531`). -/
noncomputable def ceControlInf {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (x₀ : n → ℝ) (wBar w : ℕ → n → ℝ) : ℕ → m → ℝ :=
  feedbackControl A B (ceFeedbackInf A B R P wBar) 0 x₀ w

/-- Pointwise evaluation of `ceControlInf`. -/
@[simp]
lemma ceControlInf_apply {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (x₀ : n → ℝ) (wBar w : ℕ → n → ℝ) (t : ℕ) :
    ceControlInf A B R P x₀ wBar w t =
      ceFeedbackInf A B R P wBar t (ceTrajectoryInf A B R P x₀ wBar w t) := by
  unfold ceControlInf ceTrajectoryInf; rfl

/-- Quadratic dynamic-regret coefficient $\|H\| \|P\|^2 \frac{c^2}{(1 - \lambda)^2}$ for the
infinite-horizon CE controller (`main.tex:538`). -/
noncomputable def ceRegretK2 {n : Type*} [Fintype n] [DecidableEq n]
    (P H : Matrix n n ℝ) (c lam : ℝ) : ℝ :=
  ‖H‖ * ‖P‖ ^ 2 * (c ^ 2 / (1 - lam) ^ 2)

/-- Definitional formula for `ceRegretK2`. -/
theorem ceRegretK2_def {n : Type*} [Fintype n] [DecidableEq n]
    (P H : Matrix n n ℝ) (c lam : ℝ) :
    ceRegretK2 P H c lam = ‖H‖ * ‖P‖ ^ 2 * (c ^ 2 / (1 - lam) ^ 2) := by
  unfold ceRegretK2; rfl

end CEControllerDefinitions

/-! ### Trajectory stability, exact CE regret identity, and upper bound -/

section CERegretAnalysis

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Decay $x_t^{\mathrm{CE}} \to 0$ as $t \to \infty$ when $F = A - B K$ is Schur stable and
$w, \bar{w} \in \mathcal{L}_2$ (`main.tex:541`). -/
theorem tendsto_ceTrajectoryInf_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    (x₀ : n → ℝ) {wBar w : ℕ → n → ℝ} (hwBar : IsL2Signal wBar) (hw : IsL2Signal w) :
    Tendsto (ceTrajectoryInf A B R P x₀ wBar w) atTop (𝓝 0) := by
  let F := A - B * Matrix.lqrGain A B R P; let H := lqrQuadCoupling B R P
  let d : ℕ → n → ℝ := fun t ↦ w t - H *ᵥ offlineGInf A B R P wBar t
  have hx_step : ∀ t : ℕ, ceTrajectoryInf A B R P x₀ wBar w (t + 1) =
      F *ᵥ ceTrajectoryInf A B R P x₀ wBar w t + d t := fun t ↦ by
    dsimp only [F, H, d]
    unfold ceTrajectoryInf
    rw [feedbackTrajectoryFrom_succ, Nat.zero_add, ceFeedbackInf_def, mulVec_neg, mulVec_add,
      lqrQuadCoupling_def, Matrix.mul_assoc B, ← mulVec_mulVec, ← mulVec_mulVec,
      sub_mulVec, mulVec_mulVec]; abel
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    have hw_lim : Tendsto w atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro a
      have hlim := (tendsto_dotProduct_self_zero_of_isL2Signal hw).sqrt
      rw [Real.sqrt_zero] at hlim
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hlim (fun _ ↦ norm_nonneg _) fun t ↦ ?_)
      have h1 : ‖w t a‖ ≤ ‖WithLp.toLp 2 (w t)‖ := PiLp.norm_apply_le (WithLp.toLp 2 (w t)) a
      rwa [norm_toLp_eq_sqrt_dotProduct] at h1
    have hHG_lim : Tendsto (fun t : ℕ ↦ H *ᵥ offlineGInf A B R P wBar t) atTop (𝓝 0) :=
      tendsto_mulVec_zero H (tendsto_offlineGInf_zero A B R P hF hwBar)
    simpa [d] using hw_lim.sub hHG_lim
  exact tendsto_linear_forced_zero hF x₀ hd_lim (ceTrajectoryInf_zero A B R P x₀ wBar w) hx_step

/-- Linearity $G_t(w - \bar{w}) = G_t(w) - G_t(\bar{w})$ for $w, \bar{w} \in \mathcal{L}_2$. -/
theorem offlineGInf_predictionErrorInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    {w wBar : ℕ → n → ℝ} (hw : IsL2Signal w) (hwBar : IsL2Signal wBar) (t : ℕ) :
    offlineGInf A B R P (predictionErrorInf w wBar) t =
      offlineGInf A B R P w t - offlineGInf A B R P wBar t := by
  rw [offlineGInf_def, offlineGInf_def, offlineGInf_def]
  have hterm : (fun j : ℕ ↦
      ((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ predictionErrorInf w wBar (t + j))) =
      fun j : ℕ ↦ ((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ w (t + j)) -
        ((A - B * Matrix.lqrGain A B R P)ᵀ) ^ j *ᵥ (P *ᵥ wBar (t + j)) := by
    funext j; simp only [predictionErrorInf_apply, Matrix.mulVec_sub]
  rw [hterm]; exact (summable_offlineGInf A B R P hF hw t).tsum_sub
    (summable_offlineGInf A B R P hF hwBar t)

/-- Summability of $\sum_{i=0}^\infty G_i(w)^\top H G_i(w)$ when $F$ is Schur stable and
$w \in \mathcal{L}_2$. -/
theorem summable_dotProduct_lqrQuadCoupling_offlineGInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable)
    {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    Summable (fun i : ℕ ↦
      offlineGInf A B R P w i ⬝ᵥ (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P w i)) := by
  have hsub := (summable_costToGoConstInf A B P hF hw 0).sub
    (summable_offlineCostToGoConstInf A B R P hF hw 0)
  simpa only [zero_add, sub_sub_cancel] using hsub

/-- Convergence of finite-horizon cost of the CE optimistic controller to its infinite-horizon
quadratic representation (`main.tex:541-565`). -/
theorem tendsto_finiteHorizonCost_ceControlInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT P : Matrix n n ℝ} {R : Matrix m m ℝ} (hR : R.PosDef)
    (hP : Matrix.IsStabilizingDARE A B Q R P)
    (x₀ : n → ℝ) {wBar w : ℕ → n → ℝ} (hwBar : IsL2Signal wBar) (hw : IsL2Signal w) :
    Tendsto (fun T : ℕ ↦
        finiteHorizonCost A B Q R QT T x₀ (ceControlInf A B R P x₀ wBar w) w) atTop
      (𝓝 (x₀ ⬝ᵥ (P *ᵥ x₀) +
        x₀ ⬝ᵥ costToGoLinearInf A B P (Matrix.lqrGain A B R P) w 0 +
        offlineCostToGoConstInf A B R P w 0 +
        ∑' i : ℕ,
          offlineGInf A B R P (predictionErrorInf w wBar) i ⬝ᵥ
            (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P (predictionErrorInf w wBar) i))) := by
  rcases Matrix.isStabilizingDARE_iff.mp hP with ⟨hP_psd, hdare, hF⟩
  let K := Matrix.lqrGain A B R P; let S := Matrix.lqrControlHessian B R P
  let H := lqrQuadCoupling B R P; let xCE := ceTrajectoryInf A B R P x₀ wBar w
  let uCE := ceControlInf A B R P x₀ wBar w; let Δw := predictionErrorInf w wBar
  have hS_unit : IsUnit S := Matrix.isUnit_lqrControlHessian B hR hP_psd
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have htraj : ∀ t : ℕ, disturbedTrajectory A B x₀ uCE w t = xCE t := fun t ↦ by
    induction t with
    | zero => simp [xCE]
    | succ t ih =>
      rw [disturbedTrajectory_succ, ih]
      dsimp only [xCE, uCE]
      rw [ceControlInf_apply]
      unfold ceTrajectoryInf
      rw [feedbackTrajectoryFrom_succ, Nat.zero_add]
  have hctrl_quad : ∀ t : ℕ,
      (uCE t - -(K *ᵥ xCE t + S⁻¹ *ᵥ (Bᵀ *ᵥ offlineGInf A B R P w t))) ⬝ᵥ
        (S *ᵥ (uCE t - -(K *ᵥ xCE t + S⁻¹ *ᵥ (Bᵀ *ᵥ offlineGInf A B R P w t)))) =
        offlineGInf A B R P Δw t ⬝ᵥ (H *ᵥ offlineGInf A B R P Δw t) := fun t ↦ by
    have hdiff : uCE t - -(K *ᵥ xCE t + S⁻¹ *ᵥ (Bᵀ *ᵥ offlineGInf A B R P w t)) =
        S⁻¹ *ᵥ (Bᵀ *ᵥ offlineGInf A B R P Δw t) := by
      rw [show uCE t = ceFeedbackInf A B R P wBar t (xCE t) from
          ceControlInf_apply A B R P x₀ wBar w t,
        ceFeedbackInf_def, offlineGInf_predictionErrorInf A B R P hF hw hwBar t]
      dsimp only [K, S, Δw]; rw [mulVec_sub, mulVec_sub]; abel
    have hS_mul : S *ᵥ (S⁻¹ *ᵥ (Bᵀ *ᵥ offlineGInf A B R P Δw t)) =
        Bᵀ *ᵥ offlineGInf A B R P Δw t := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv S hS_det, Matrix.one_mulVec]
    rw [hdiff, hS_mul, dotProduct_comm]
    dsimp only [H]
    rw [lqrQuadCoupling_def, Matrix.mul_assoc B, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec _ B]
    conv_rhs => rw [← transpose_transpose B, vecMul_transpose, transpose_transpose]
  have hstep_T : ∀ T : ℕ,
      finiteHorizonCost A B Q R QT T x₀ uCE w =
        x₀ ⬝ᵥ (P *ᵥ x₀) + x₀ ⬝ᵥ costToGoLinearInf A B P K w 0 +
          (∑ j ∈ Finset.range T,
            (w j ⬝ᵥ costToGoLinearInf A B P K w (j + 1) +
              w j ⬝ᵥ (P *ᵥ w j) -
              offlineGInf A B R P w j ⬝ᵥ (H *ᵥ offlineGInf A B R P w j))) +
          (∑ j ∈ Finset.range T,
            offlineGInf A B R P Δw j ⬝ᵥ (H *ᵥ offlineGInf A B R P Δw j)) +
          (xCE T ⬝ᵥ ((QT - P) *ᵥ xCE T) - xCE T ⬝ᵥ costToGoLinearInf A B P K w T) := fun T ↦ by
    induction T with
    | zero =>
      rw [finiteHorizonCost_def]
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, disturbedTrajectory_zero, xCE,
        ceTrajectoryInf_zero, sub_mulVec, dotProduct_sub]; ring
    | succ T ih =>
      rw [finiteHorizonCost_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
        htraj T, htraj (T + 1)]
      have hxT1 : xCE (T + 1) = A *ᵥ xCE T + B *ᵥ uCE T + w T := by
        dsimp only [xCE, uCE]
        rw [ceControlInf_apply]
        unfold ceTrajectoryInf
        rw [feedbackTrajectoryFrom_succ, Nat.zero_add]
      have hsingle := offline_single_step_completion A B Q hR hP_psd (xCE T) (w T)
        (costToGoLinearInf A B P K w (T + 1)) (offlineGInf A B R P w T) (uCE T) 0
        (two_smul_offlineGInf_eq A B R P hF hw T)
      dsimp only at hsingle
      rw [hdare, ← costToGoLinearInf_lqr_eq A B R P hF hw T, ← hxT1] at hsingle
      rw [hctrl_quad T, zero_add] at hsingle
      dsimp only [K, H] at ih ⊢
      simp only [sub_mulVec, dotProduct_sub] at hsingle ⊢; linarith
  have h1 : Tendsto (fun T : ℕ ↦ ∑ j ∈ Finset.range T,
      (w j ⬝ᵥ costToGoLinearInf A B P K w (j + 1) + w j ⬝ᵥ (P *ᵥ w j) -
        offlineGInf A B R P w j ⬝ᵥ (H *ᵥ offlineGInf A B R P w j)))
      atTop (𝓝 (offlineCostToGoConstInf A B R P w 0)) := by
    have h0 := (summable_offlineCostToGoConstInf A B R P hF hw 0).hasSum.tendsto_sum_nat
    rw [offlineCostToGoConstInf_def]
    simp only [zero_add] at h0 ⊢; exact h0
  have h2 := (summable_dotProduct_lqrQuadCoupling_offlineGInf A B R P hF
    (isL2Signal_predictionErrorInf hw hwBar)).hasSum.tendsto_sum_nat
  have hx_lim : Tendsto xCE atTop (𝓝 0) :=
    tendsto_ceTrajectoryInf_zero A B R P hF x₀ hwBar hw
  have hv_lim : Tendsto (costToGoLinearInf A B P K w) atTop (𝓝 0) :=
    tendsto_costToGoLinearInf_zero A B P hF hw
  have h3 : Tendsto (fun T : ℕ ↦
      xCE T ⬝ᵥ ((QT - P) *ᵥ xCE T) - xCE T ⬝ᵥ costToGoLinearInf A B P K w T) atTop (𝓝 0) := by
    have ha := tendsto_dotProduct_zero hx_lim (tendsto_mulVec_zero (QT - P) hx_lim)
    have hb := tendsto_dotProduct_zero hx_lim hv_lim
    simpa only [sub_zero] using ha.sub hb
  have hfun : (fun T : ℕ ↦ finiteHorizonCost A B Q R QT T x₀ uCE w) = fun T : ℕ ↦
      x₀ ⬝ᵥ (P *ᵥ x₀) + x₀ ⬝ᵥ costToGoLinearInf A B P K w 0 +
        (∑ j ∈ Finset.range T,
          (w j ⬝ᵥ costToGoLinearInf A B P K w (j + 1) +
            w j ⬝ᵥ (P *ᵥ w j) -
            offlineGInf A B R P w j ⬝ᵥ (H *ᵥ offlineGInf A B R P w j))) +
        (∑ j ∈ Finset.range T,
          offlineGInf A B R P Δw j ⬝ᵥ (H *ᵥ offlineGInf A B R P Δw j)) +
        (xCE T ⬝ᵥ ((QT - P) *ᵥ xCE T) - xCE T ⬝ᵥ costToGoLinearInf A B P K w T) :=
    funext hstep_T
  have hlim_sum :
      Tendsto
        (fun T : ℕ ↦
          x₀ ⬝ᵥ (P *ᵥ x₀) + x₀ ⬝ᵥ costToGoLinearInf A B P K w 0 +
            (∑ j ∈ Finset.range T,
              (w j ⬝ᵥ costToGoLinearInf A B P K w (j + 1) +
                w j ⬝ᵥ (P *ᵥ w j) -
                offlineGInf A B R P w j ⬝ᵥ (H *ᵥ offlineGInf A B R P w j))) +
            (∑ j ∈ Finset.range T,
              offlineGInf A B R P Δw j ⬝ᵥ (H *ᵥ offlineGInf A B R P Δw j)) +
            (xCE T ⬝ᵥ ((QT - P) *ᵥ xCE T) - xCE T ⬝ᵥ costToGoLinearInf A B P K w T))
        atTop
        (𝓝 (x₀ ⬝ᵥ (P *ᵥ x₀) + x₀ ⬝ᵥ costToGoLinearInf A B P K w 0 +
          offlineCostToGoConstInf A B R P w 0 +
          ∑' j : ℕ, offlineGInf A B R P Δw j ⬝ᵥ (H *ᵥ offlineGInf A B R P Δw j) + 0)) :=
    ((tendsto_const_nhds.add h1).add h2).add h3
  rw [add_zero] at hlim_sum
  rw [hfun]
  exact hlim_sum

/-- **Infinite-horizon quadratic cost of the CE optimistic controller (`main.tex:541-565`)**. -/
theorem infHorizonCost_ceControlInf_eq_quadratic (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT P : Matrix n n ℝ} {R : Matrix m m ℝ} (hR : R.PosDef)
    (hP : Matrix.IsStabilizingDARE A B Q R P)
    (x₀ : n → ℝ) {wBar w : ℕ → n → ℝ} (hwBar : IsL2Signal wBar) (hw : IsL2Signal w) :
    infHorizonCost A B Q R QT x₀ (ceControlInf A B R P x₀ wBar w) w =
      x₀ ⬝ᵥ (P *ᵥ x₀) +
        x₀ ⬝ᵥ costToGoLinearInf A B P (Matrix.lqrGain A B R P) w 0 +
        offlineCostToGoConstInf A B R P w 0 +
        ∑' i : ℕ,
          offlineGInf A B R P (predictionErrorInf w wBar) i ⬝ᵥ
            (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P (predictionErrorInf w wBar) i) :=
  (tendsto_finiteHorizonCost_ceControlInf A B hR hP x₀ hwBar hw).limUnder_eq

/-- Infinite-horizon cost difference between the CE optimistic controller and the offline optimal
LQR controller (`main.tex:563-565`). -/
theorem ce_infiniteHorizon_cost_diff_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT P : Matrix n n ℝ} {R : Matrix m m ℝ} (hR : R.PosDef)
    (hP : Matrix.IsStabilizingDARE A B Q R P)
    (x₀ : n → ℝ) {wBar w : ℕ → n → ℝ} (hwBar : IsL2Signal wBar) (hw : IsL2Signal w) :
    infHorizonCost A B Q R QT x₀ (ceControlInf A B R P x₀ wBar w) w -
      infHorizonCost A B Q R QT x₀ (offlineOptimalControlInf A B R P x₀ w) w =
      ∑' i : ℕ,
        offlineGInf A B R P (predictionErrorInf w wBar) i ⬝ᵥ
          (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P (predictionErrorInf w wBar) i) := by
  rw [infHorizonCost_ceControlInf_eq_quadratic A B hR hP x₀ hwBar hw,
    infHorizonCost_offlineOptimalControl_eq_quadratic A B hR hP x₀ hw]; ring

/-- Infinite-horizon CE cost-difference upper bound (`main.tex:535-539, 563-565`). -/
theorem ce_infiniteHorizon_cost_diff_bound (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT P : Matrix n n ℝ} {R : Matrix m m ℝ} (hR : R.PosDef)
    (hP : Matrix.IsStabilizingDARE A B Q R P)
    {c lam : ℝ} (hc : 1 < c) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hF_bound : ∀ k ≥ 1, ‖(A - B * Matrix.lqrGain A B R P) ^ k‖ ≤ c * lam ^ k)
    (x₀ : n → ℝ) {wBar w : ℕ → n → ℝ} (hwBar : IsL2Signal wBar) (hw : IsL2Signal w) :
    infHorizonCost A B Q R QT x₀ (ceControlInf A B R P x₀ wBar w) w -
      infHorizonCost A B Q R QT x₀ (offlineOptimalControlInf A B R P x₀ w) w ≤
      ceRegretK2 P (lqrQuadCoupling B R P) c lam *
        infL2Norm (predictionErrorInf w wBar) ^ 2 := by
  rw [ce_infiniteHorizon_cost_diff_eq A B hR hP x₀ hwBar hw, ceRegretK2_def]
  rcases Matrix.isStabilizingDARE_iff.mp hP with ⟨hP_psd, _, hF⟩
  let F := A - B * Matrix.lqrGain A B R P; let H := lqrQuadCoupling B R P
  let Δw := predictionErrorInf w wBar
  have hΔw : IsL2Signal Δw := isL2Signal_predictionErrorInf hw hwBar
  have hH_psd : H.PosSemidef := posSemidef_lqrQuadCoupling B hR hP_psd
  have h1_lam : 0 < 1 - lam := by linarith [hlam.2]
  have hFT_bound : ∀ k : ℕ, ‖(Fᵀ) ^ k‖ ≤ c * lam ^ k := fun k ↦ by
    cases k with
    | zero => simpa using l2_opNorm_one_le.trans hc.le
    | succ k =>
      rw [← Matrix.transpose_pow, l2_opNorm_transpose]; exact hF_bound (k + 1) (by omega)
  let M : ℕ → Matrix n n ℝ := fun k ↦ (Fᵀ) ^ k * P
  have hM_bound : ∀ k : ℕ, ‖M k‖ ≤ (c * ‖P‖) * lam ^ k := fun k ↦
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hFT_bound k) (norm_nonneg _)).trans_eq
      (by ring))
  obtain ⟨normH, hnormH⟩ : ∃ r : ℝ, r = ‖H‖ := ⟨‖H‖, rfl⟩
  obtain ⟨normP, hnormP⟩ : ∃ r : ℝ, r = ‖P‖ := ⟨‖P‖, rfl⟩
  obtain ⟨normΔ, hnormΔ⟩ : ∃ r : ℝ, r = infL2Norm Δw := ⟨infL2Norm Δw, rfl⟩
  have hnormH_nn : 0 ≤ normH := hnormH ▸ norm_nonneg H
  have hnormP_nn : 0 ≤ normP := hnormP ▸ norm_nonneg P
  let Bnd : ℝ := normH * normP ^ 2 * (c ^ 2 / (1 - lam) ^ 2) * normΔ ^ 2
  have hfinite_bound : ∀ T : ℕ,
      ∑ i ∈ Finset.range T, offlineGInf A B R P Δw i ⬝ᵥ (H *ᵥ offlineGInf A B R P Δw i) ≤
        Bnd := fun T ↦ by
    let Gtrunc : ℕ → ℕ → n → ℝ := fun N i ↦ ∑ j ∈ Finset.Ico i N, M (j - i) *ᵥ Δw j
    have htrunc_lim : ∀ i : ℕ,
        Tendsto (fun N : ℕ ↦ Gtrunc N i) atTop (𝓝 (offlineGInf A B R P Δw i)) := fun i ↦ by
      rw [offlineGInf_def]
      have hlim := (summable_offlineGInf A B R P hF hΔw i).hasSum.tendsto_sum_nat
      have hsub : Tendsto (fun N : ℕ ↦ N - i) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + i, fun N hN ↦ by omega⟩
      refine (hlim.comp hsub).congr' ?_
      filter_upwards [eventually_ge_atTop i] with N hNi
      dsimp only [Function.comp_apply, Gtrunc, M, F]
      exact Finset.sum_bij (fun k _ ↦ i + k)
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right i k, by
          have := Finset.mem_range.mp hk; omega⟩)
        (fun k₁ _ k₂ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - i, Finset.mem_range.mpr (by
          rcases Finset.mem_Ico.mp hj with ⟨_, _⟩; omega), by
          rcases Finset.mem_Ico.mp hj with ⟨_, _⟩; omega⟩) (fun k _ ↦ by simp [mulVec_mulVec])
    have hsum_lim : Tendsto
        (fun N : ℕ ↦ ∑ i ∈ Finset.range T, Gtrunc N i ⬝ᵥ (H *ᵥ Gtrunc N i)) atTop
        (𝓝 (∑ i ∈ Finset.range T,
          offlineGInf A B R P Δw i ⬝ᵥ (H *ᵥ offlineGInf A B R P Δw i))) :=
      tendsto_finset_sum_atTop (Finset.range T)
        (fun i N ↦ Gtrunc N i ⬝ᵥ (H *ᵥ Gtrunc N i))
        (fun i ↦ offlineGInf A B R P Δw i ⬝ᵥ (H *ᵥ offlineGInf A B R P Δw i))
        fun i _ ↦
          ((continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).tendsto _).comp
            (htrunc_lim i)
    refine le_of_tendsto' hsum_lim fun N ↦ ?_
    have hN_bound : ∑ i ∈ Finset.range N, Gtrunc N i ⬝ᵥ (H *ᵥ Gtrunc N i) ≤ Bnd := by
      have hH_le : ∑ i ∈ Finset.range N, Gtrunc N i ⬝ᵥ (H *ᵥ Gtrunc N i) ≤
          normH * finL2Norm N (Gtrunc N) ^ 2 := by
        rw [finL2Norm_sq N (Gtrunc N), Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hnormH ▸ dotProduct_mulVec_le_norm H (Gtrunc N i)
      have hM_sum : ∑ k ∈ Finset.range N, ‖M k‖ ≤ (c * normP) / (1 - lam) := by
        calc ∑ k ∈ Finset.range N, ‖M k‖
            ≤ ∑ k ∈ Finset.range N, (c * normP) * lam ^ k :=
              Finset.sum_le_sum fun k _ ↦ hnormP ▸ hM_bound k
          _ = (c * normP) * ∑ k ∈ Finset.range N, lam ^ k := by rw [← Finset.mul_sum]
          _ ≤ (c * normP) * (1 - lam)⁻¹ := mul_le_mul_of_nonneg_left
              (((summable_geometric_of_lt_one hlam.1.le hlam.2).sum_le_tsum (Finset.range N)
                fun _ _ ↦ pow_nonneg hlam.1.le _).trans_eq
                (tsum_geometric_of_lt_one hlam.1.le hlam.2)) (mul_nonneg (by linarith) hnormP_nn)
          _ = (c * normP) / (1 - lam) := by ring
      have hprod_le : finL2Norm N (Gtrunc N) ≤ ((c * normP) / (1 - lam)) * normΔ :=
        (finL2Norm_upperBlockToeplitz_le N M Δw).trans
          (mul_le_mul hM_sum (hnormΔ ▸ finL2Norm_le_infL2Norm_of_isL2Signal hΔw N)
            (finL2Norm_nonneg N Δw) (by positivity))
      have hsq_le := pow_le_pow_left₀ (finL2Norm_nonneg N (Gtrunc N)) hprod_le 2
      calc ∑ i ∈ Finset.range N, Gtrunc N i ⬝ᵥ (H *ᵥ Gtrunc N i)
          ≤ normH * finL2Norm N (Gtrunc N) ^ 2 := hH_le
        _ ≤ normH * (((c * normP) / (1 - lam)) * normΔ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le hnormH_nn
        _ = Bnd := by dsimp only [Bnd]; field_simp [h1_lam.ne']
    by_cases hTN : T ≤ N
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hTN) fun i _ _ ↦
        posSemidef_quad_nonneg hH_psd _).trans hN_bound
    · push Not at hTN
      have hsub : ∑ i ∈ Finset.range T, Gtrunc N i ⬝ᵥ (H *ᵥ Gtrunc N i) =
          ∑ i ∈ Finset.range N, Gtrunc N i ⬝ᵥ (H *ᵥ Gtrunc N i) := by
        rw [← Finset.sum_range_add_sum_Ico _ hTN.le]
        have hzero : ∑ i ∈ Finset.Ico N T, Gtrunc N i ⬝ᵥ (H *ᵥ Gtrunc N i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            simp [Gtrunc, Finset.Ico_eq_empty_of_le (Finset.mem_Ico.mp hi).1]
        linarith
      rwa [hsub]
  have htsum_le := le_of_tendsto'
    (summable_dotProduct_lqrQuadCoupling_offlineGInf A B R P hF hΔw).hasSum.tendsto_sum_nat
    hfinite_bound
  simpa only [Bnd, hnormH, hnormP, hnormΔ] using htsum_le

/-- Infinite-horizon dynamic regret of the CE optimistic controller equals the infinite-horizon
cost difference $J(u^{\mathrm{CE}}, w; x_0) - J(u^\star, w; x_0)$ (`main.tex:329, 563`). -/
theorem ce_infDynamicRegret_eq_infHorizonCost_sub {p : Type*} [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QT P : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hQ : Q = Cᵀ * C) (hR : R.PosDef) (hQT : QT.PosSemidef) (hdet : Matrix.IsDetectable A C)
    (hP : Matrix.IsStabilizingDARE A B Q R P)
    (x₀ : n → ℝ) {wBar w : ℕ → n → ℝ} (hwBar : IsL2Signal wBar) (hw : IsL2Signal w) :
    infDynamicRegret A B Q R QT x₀ (ceControlInf A B R P x₀ wBar w) w =
      infHorizonCost A B Q R QT x₀ (ceControlInf A B R P x₀ wBar w) w -
        infHorizonCost A B Q R QT x₀ (offlineOptimalControlInf A B R P x₀ w) w := by
  have h1 : Tendsto (fun T : ℕ ↦
      finiteHorizonCost A B Q R QT T x₀ (ceControlInf A B R P x₀ wBar w) w) atTop
      (𝓝 (infHorizonCost A B Q R QT x₀ (ceControlInf A B R P x₀ wBar w) w)) := by
    rw [infHorizonCost_ceControlInf_eq_quadratic A B hR hP x₀ hwBar hw]
    exact tendsto_finiteHorizonCost_ceControlInf A B hR hP x₀ hwBar hw
  have h2 := tendsto_finOfflineOptimalCost_infHorizonCost A B hQ hR hQT hdet hP x₀ hw
  have hdiff : Tendsto (fun T : ℕ ↦
      finDynamicRegret A B Q R QT T x₀ (ceControlInf A B R P x₀ wBar w) w) atTop
      (𝓝 (infHorizonCost A B Q R QT x₀ (ceControlInf A B R P x₀ wBar w) w -
        infHorizonCost A B Q R QT x₀ (offlineOptimalControlInf A B R P x₀ w) w)) := by
    simp_rw [finDynamicRegret_def]
    exact h1.sub h2
  exact hdiff.limUnder_eq

/-- **Exact infinite-horizon dynamic regret of the CE optimistic controller**
(`main.tex:563-565`). -/
theorem ce_infiniteHorizon_regret_eq {p : Type*} [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QT P : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hQ : Q = Cᵀ * C) (hR : R.PosDef) (hQT : QT.PosSemidef) (hdet : Matrix.IsDetectable A C)
    (hP : Matrix.IsStabilizingDARE A B Q R P)
    (x₀ : n → ℝ) {wBar w : ℕ → n → ℝ} (hwBar : IsL2Signal wBar) (hw : IsL2Signal w) :
    infDynamicRegret A B Q R QT x₀ (ceControlInf A B R P x₀ wBar w) w =
      ∑' i : ℕ,
        offlineGInf A B R P (predictionErrorInf w wBar) i ⬝ᵥ
          (lqrQuadCoupling B R P *ᵥ offlineGInf A B R P (predictionErrorInf w wBar) i) := by
  rw [ce_infDynamicRegret_eq_infHorizonCost_sub A B hQ hR hQT hdet hP x₀ hwBar hw,
    ce_infiniteHorizon_cost_diff_eq A B hR hP x₀ hwBar hw]

/-- **Proposition 1: Infinite-horizon CE dynamic regret upper bound (`main.tex:535-539`)**:
$\mathcal{R}(\mathrm{CE}, w) \le \|\Delta \bar{w}\|^2 \|H\| \|P\|^2 \frac{c^2}{(1 - \lambda)^2}$. -/
theorem ce_infiniteHorizon_regret_bound {p : Type*} [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QT P : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hQ : Q = Cᵀ * C) (hR : R.PosDef) (hQT : QT.PosSemidef) (hdet : Matrix.IsDetectable A C)
    (hP : Matrix.IsStabilizingDARE A B Q R P)
    {c lam : ℝ} (hc : 1 < c) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hF_bound : ∀ k ≥ 1, ‖(A - B * Matrix.lqrGain A B R P) ^ k‖ ≤ c * lam ^ k)
    (x₀ : n → ℝ) {wBar w : ℕ → n → ℝ} (hwBar : IsL2Signal wBar) (hw : IsL2Signal w) :
    infDynamicRegret A B Q R QT x₀ (ceControlInf A B R P x₀ wBar w) w ≤
      ceRegretK2 P (lqrQuadCoupling B R P) c lam *
        infL2Norm (predictionErrorInf w wBar) ^ 2 := by
  rw [ce_infDynamicRegret_eq_infHorizonCost_sub A B hQ hR hQT hdet hP x₀ hwBar hw]
  exact ce_infiniteHorizon_cost_diff_bound A B hR hP hc hlam hF_bound x₀ hwBar hw

/-- **Strict comparison of infinite-horizon dynamic-regret upper bounds (`main.tex:570`)**:
for equal positive norms $\delta = \|\Delta w\| = \|\Delta \bar{w}\| > 0$ and
$\max(\|P^\infty\|, \|P\|) > 0$, $k_2^{\mathrm{CE}} \delta^2 < k_1 \delta + k_2 \delta^2$. -/
theorem ce_regret_bound_lt_hinf_regret_bound (PInf P H : Matrix n n ℝ)
    {c lamBar lam X δ : ℝ} (hδ : 0 < δ) (hPmax : 0 < max ‖PInf‖ ‖P‖)
    (hc : 1 < c) (hlamBar : lamBar ∈ Set.Ioo (0 : ℝ) 1) (hX : 0 ≤ X) :
    ceRegretK2 P H c lam * δ ^ 2 <
      hinfRegretK1 PInf P H c lamBar lam X * δ + hinfRegretK2 PInf P H c lam * δ ^ 2 := by
  rw [ceRegretK2_def, hinfRegretK1_def, hinfRegretK2_def]
  obtain ⟨α, hα⟩ : ∃ r : ℝ, r = max ‖PInf‖ ‖P‖ := ⟨max ‖PInf‖ ‖P‖, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ r : ℝ, r = ‖H‖ * ‖P‖ ^ 2 * (c ^ 2 / (1 - lam) ^ 2) := ⟨_, rfl⟩
  have h2b : 2 * ‖H‖ * ‖P‖ ^ 2 * (c ^ 2 / (1 - lam) ^ 2) = 2 * β := by rw [hβ]; ring
  rw [← hα, ← hβ, h2b]
  have hα_pos : 0 < α := hα ▸ hPmax
  have hβ_nn : 0 ≤ β := by rw [hβ]; positivity
  have hk1_pos : 0 < 4 * α + 4 * c * α * (2 + X) * (lamBar / (1 - lamBar)) + 2 * β := by
    have hmid : 0 ≤ 4 * c * α * (2 + X) * (lamBar / (1 - lamBar)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
        (div_nonneg hlamBar.1.le (by linarith [hlamBar.2]))
    linarith
  have hk1δ_pos := mul_pos hk1_pos hδ
  have hk2_lt : β * δ ^ 2 < (2 * α + β) * δ ^ 2 := by nlinarith [sq_pos_of_pos hδ]
  linarith

end CERegretAnalysis

end Papers.arxiv_2203_16237

end
