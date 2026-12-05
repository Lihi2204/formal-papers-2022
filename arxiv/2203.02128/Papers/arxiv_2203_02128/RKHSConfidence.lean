module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisham Husain, Vu Nguyen, Anton van den
   Hengel, "Distributionally Robust Bayesian Optimization with $\varphi$-divergences",
   arXiv:2203.02128 (v1), https://arxiv.org/abs/2203.02128. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02128.GaussianProcess

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# RKHS Confidence Bounds, Telescoping Schedules, and Adaptive Radii

This module formalizes the reproducing kernel Hilbert space (RKHS) confidence bounds, telescoping
schedule, and adaptive divergence-radius schedules of Husain, Nguyen, and van den Hengel
(*Distributionally Robust Bayesian Optimization with $\varphi$-divergences*,
`arXiv:2203.02128v1`):

1. **Moore–Aronszajn RKHS norm and confidence bounds**: `IsRKHSBounded`, `MemRKHS`, `rkhsNorm`,
   `betaParam`, ridge-regression noise-free and noisy RKHS error bounds, high-probability confidence
   bounds, and a Rademacher counterexample at $T = 1$, $\delta = e^{-1/10}$.
2. **Telescoping schedule and adaptive DRO radii**: `telescopingStep`, telescoping sum
   $\sum_{t=1}^T (\sqrt{t} + \sqrt{t+1})^{-1} = \sqrt{T + 1} - 1 \le \sqrt{T}$, comparison maps
   (`gammaTV`, `gammaChiSq`, `gammaKL`, `gammaKLRepaired`), `adaptiveEps`, cumulative sum bounds,
   and $\lim_{t \to \infty} \varepsilon_t = 0$.

## Main declarations

* `Papers.arxiv_2203_02128.IsRKHSBounded`, `Papers.arxiv_2203_02128.MemRKHS`,
  `Papers.arxiv_2203_02128.rkhsNorm`, `Papers.arxiv_2203_02128.betaParam`,
  `Papers.arxiv_2203_02128.abs_gpPosteriorMean_sub_le`,
  `Papers.arxiv_2203_02128.abs_gpPosteriorMean_sub_le_sqrt_betaParam`,
  `Papers.arxiv_2203_02128.counterexample_lemma10_small_log_rademacher`,
  `Papers.arxiv_2203_02128.counterexample_lemma10_small_log_rademacher_prob`.
* `Papers.arxiv_2203_02128.telescopingStep`, `Papers.arxiv_2203_02128.sum_telescopingStep_Icc`,
  `Papers.arxiv_2203_02128.gammaTV`, `Papers.arxiv_2203_02128.gammaChiSq`,
  `Papers.arxiv_2203_02128.gammaKL`, `Papers.arxiv_2203_02128.gammaKLRepaired`,
  `Papers.arxiv_2203_02128.adaptiveEps`,
  `Papers.arxiv_2203_02128.tendsto_adaptiveEps_TV`,
  `Papers.arxiv_2203_02128.tendsto_adaptiveEps_ChiSq`,
  `Papers.arxiv_2203_02128.tendsto_adaptiveEps_KL`,
  `Papers.arxiv_2203_02128.tendsto_adaptiveEps_KLRepaired`.

## Source correspondence

* `content/theory.tex:180`, `content/appendix_August.tex:156-162` (,
  compiled Lemma 10 / Theorem 6 of Srinivas et al.): Section 1.
* `content/theory.tex:196`, `content/appendix_August.tex:238-250, 305, 346-358`
  (, compiled Lemma 13, Fig. `fig:adaptive_epsilon`): Section 2.

## Formalization Notes

* `content/appendix_August.tex:156-162` (, `arXiv:2203.02128v1`,
  compiled Lemma 10): the schedule $\beta_t = 2\|f\|_k^2 + 300\gamma_t\ln^3(t/\delta)$ fails at
  $T = 1$, $\delta = e^{-1/10}$ with bounded Rademacher noise $|\eta_0| \le \sigma_f$; see
  `counterexample_lemma10_small_log_rademacher` and
  `counterexample_lemma10_small_log_rademacher_prob`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2203_02128

/-! ### 1. Moore–Aronszajn RKHS Norm and High-Probability Confidence Bounds -/

section RKHSAndConfidence

variable {Z : Type*}

/-- Finite-sample RKHS boundedness predicate `IsRKHSBounded k f B`. -/
def IsRKHSBounded (k : Z → Z → ℝ) (f : Z → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ (m : ℕ) (z : Fin m → Z) (c : Fin m → ℝ),
    (∑ i, c i * f (z i)) ^ 2 ≤ B ^ 2 * ∑ i, ∑ j, c i * c j * k (z i) (z j)

theorem isRKHSBounded_def (k : Z → Z → ℝ) (f : Z → ℝ) (B : ℝ) :
    IsRKHSBounded k f B =
      (0 ≤ B ∧ ∀ (m : ℕ) (z : Fin m → Z) (c : Fin m → ℝ),
        (∑ i, c i * f (z i)) ^ 2 ≤ B ^ 2 * ∑ i, ∑ j, c i * c j * k (z i) (z j)) := by rfl

@[simp, grind =]
theorem isRKHSBounded_iff {k : Z → Z → ℝ} {f : Z → ℝ} {B : ℝ} :
    IsRKHSBounded k f B ↔
      0 ≤ B ∧ ∀ (m : ℕ) (z : Fin m → Z) (c : Fin m → ℝ),
        (∑ i, c i * f (z i)) ^ 2 ≤ B ^ 2 * ∑ i, ∑ j, c i * c j * k (z i) (z j) := by rfl

/-- Pointwise evaluation bound `|f z| ≤ B * √(k z z)` from `IsRKHSBounded k f B`. -/
theorem IsRKHSBounded.abs_apply_le {k : Z → Z → ℝ} {f : Z → ℝ} {B : ℝ}
    (h : IsRKHSBounded k f B) (z : Z) : |f z| ≤ B * Real.sqrt (k z z) := by
  have h1 := h.2 1 (fun _ ↦ z) (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, one_mul] at h1
  rw [← Real.sqrt_sq (abs_nonneg (f z)), sq_abs, ← Real.sqrt_sq h.1,
    ← Real.sqrt_mul (sq_nonneg B)]
  exact Real.sqrt_le_sqrt h1

/-- Membership predicate `MemRKHS k f` stating that `f` admits a finite-sample RKHS bound. -/
def MemRKHS (k : Z → Z → ℝ) (f : Z → ℝ) : Prop := ∃ B, IsRKHSBounded k f B

theorem memRKHS_def (k : Z → Z → ℝ) (f : Z → ℝ) : MemRKHS k f = ∃ B, IsRKHSBounded k f B := by rfl

@[simp, grind =]
theorem memRKHS_iff {k : Z → Z → ℝ} {f : Z → ℝ} :
    MemRKHS k f ↔ ∃ B, IsRKHSBounded k f B := by rfl

/-- Variational Moore–Aronszajn RKHS norm `sInf {B | IsRKHSBounded k f B}`. -/
noncomputable def rkhsNorm (k : Z → Z → ℝ) (f : Z → ℝ) : ℝ := sInf {B | IsRKHSBounded k f B}

theorem rkhsNorm_def (k : Z → Z → ℝ) (f : Z → ℝ) :
    rkhsNorm k f = sInf {B | IsRKHSBounded k f B} := by rfl

/-- Nonnegativity of `rkhsNorm`. -/
theorem rkhsNorm_nonneg (k : Z → Z → ℝ) (f : Z → ℝ) : 0 ≤ rkhsNorm k f := by
  rw [rkhsNorm_def]; exact Real.sInf_nonneg fun _ hB ↦ hB.1

/-- `rkhsNorm k f ≤ B` whenever `IsRKHSBounded k f B`. -/
theorem rkhsNorm_le_of_isRKHSBounded {k : Z → Z → ℝ} {f : Z → ℝ} {B : ℝ}
    (h : IsRKHSBounded k f B) : rkhsNorm k f ≤ B := by
  rw [rkhsNorm_def]; exact csInf_le ⟨0, fun _ hB ↦ hB.1⟩ h

/-- When `IsCovarianceKernel k` and `MemRKHS k f`, `rkhsNorm k f` satisfies `IsRKHSBounded`. -/
theorem isRKHSBounded_rkhsNorm {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {f : Z → ℝ}
    (hf : MemRKHS k f) : IsRKHSBounded k f (rkhsNorm k f) := by
  refine ⟨rkhsNorm_nonneg k f, fun m z c ↦ ?_⟩
  let L : ℝ := (∑ i, c i * f (z i)) ^ 2
  let Q : ℝ := ∑ i : Fin m, ∑ j : Fin m, c i * c j * k (z i) (z j)
  have hQ : 0 ≤ Q := by
    have hquad := (posSemidef_kernelMatrix hk z).dotProduct_mulVec_nonneg c
    have heq : star c ⬝ᵥ (kernelMatrix k z *ᵥ c) = Q := by
      simp only [Q, dotProduct, Matrix.mulVec, kernelMatrix_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [← heq]
  have hne : ({B | IsRKHSBounded k f B}).Nonempty := memRKHS_iff.mp hf
  have hbd : ∀ ε > 0, L ≤ (rkhsNorm k f + ε) ^ 2 * Q := fun ε hε ↦ by
    obtain ⟨B, hB, hBlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    rw [← rkhsNorm_def] at hBlt
    exact (hB.2 m z c).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [hB.1, rkhsNorm_nonneg k f]) hQ)
  have hcont : Continuous (fun ε : ℝ ↦ (rkhsNorm k f + ε) ^ 2 * Q) := by fun_prop
  have htend : Tendsto (fun ε : ℝ ↦ (rkhsNorm k f + ε) ^ 2 * Q) (𝓝[>] 0)
      (𝓝 ((rkhsNorm k f + 0) ^ 2 * Q)) := hcont.continuousWithinAt
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L ≤ (rkhsNorm k f + ε) ^ 2 * Q :=
    eventually_nhdsWithin_of_forall fun ε hε ↦ hbd ε hε
  simpa using le_of_tendsto_of_tendsto tendsto_const_nhds htend hev

/-- GP-UCB confidence parameter `β_t = 2 B_f² + 300 γ_t (log (t / δ))³`. -/
noncomputable def betaParam (B_f γ_t : ℝ) (t : ℕ) (δ : ℝ) : ℝ :=
  2 * B_f ^ 2 + 300 * γ_t * (Real.log ((t : ℝ) / δ)) ^ 3

theorem betaParam_def (B_f γ_t : ℝ) (t : ℕ) (δ : ℝ) :
    betaParam B_f γ_t t δ = 2 * B_f ^ 2 + 300 * γ_t * (Real.log ((t : ℝ) / δ)) ^ 3 := by rfl

/-- Nonnegativity of `betaParam` when `0 ≤ γ_t`, `0 < δ`, and `δ ≤ t` (or `t = 0`). -/
theorem betaParam_nonneg (B_f : ℝ) {γ_t : ℝ} (hγ : 0 ≤ γ_t) (t : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (ht : t = 0 ∨ δ ≤ (t : ℝ)) : 0 ≤ betaParam B_f γ_t t δ := by
  rw [betaParam_def]
  rcases ht with rfl | hδt
  · simp only [CharP.cast_eq_zero, zero_div, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    positivity
  · have hlog : 0 ≤ Real.log ((t : ℝ) / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδt)
    positivity

/-- Monotonicity of `betaParam` when `1 ≤ t₁ ≤ t₂`, `0 ≤ γ₁ ≤ γ₂`, and `0 < δ ≤ 1`. -/
theorem betaParam_mono (B_f : ℝ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    betaParam B_f γ₁ t₁ δ ≤ betaParam B_f γ₂ t₂ δ := by
  rw [betaParam_def, betaParam_def]
  have h1 : 1 ≤ (t₁ : ℝ) / δ := (one_le_div hδ0).mpr (hδ1.trans (Nat.one_le_cast.mpr ht₁))
  have h2 : (t₁ : ℝ) / δ ≤ (t₂ : ℝ) / δ := by gcongr
  have hlog₁ : 0 ≤ Real.log ((t₁ : ℝ) / δ) := Real.log_nonneg h1
  have hlog_le := Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) h2
  have hγ₂ : 0 ≤ γ₂ := hγ₁.trans hγ
  gcongr

/-- Noise-free RKHS ridge-regression error bound:
`(f z - k(z, D)ᵀ (K(D, D) + σ_f² I)⁻¹ (f ∘ D))² ≤ B_f² (σ_t²(z) - σ_f² ‖w‖²)`. -/
theorem sq_sub_gpPosteriorMean_noisefree_le {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    {σ_f : ℝ} (hσ : σ_f ≠ 0) {t : ℕ} (D : Fin t → Z) {f : Z → ℝ} {B_f : ℝ}
    (hf : IsRKHSBounded k f B_f) (z : Z) :
    (f z - dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ (f ∘ D))) ^ 2 ≤
      B_f ^ 2 * (gpPosteriorVar k σ_f D z -
        σ_f ^ 2 * dotProduct ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z)
          ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z)) := by
  set w : Fin t → ℝ := (gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z
  let z' : Fin (t + 1) → Z := Fin.snoc D z
  let c : Fin (t + 1) → ℝ := Fin.snoc (-w) 1
  have hbd := hf.2 (t + 1) z' c
  have hsymm : ((gpNoiseMatrix k σ_f D)⁻¹).IsSymm := (isSymm_gpNoiseMatrix hk.symm σ_f D).inv
  have hmean : dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ (f ∘ D)) =
      dotProduct w (f ∘ D) := by
    dsimp [w]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm]
  have hlin : (∑ i : Fin (t + 1), c i * f (z' i)) =
      f z - dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ (f ∘ D)) := by
    rw [Fin.sum_univ_castSucc, hmean]
    simp only [c, z', Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply, one_mul, dotProduct,
      Function.comp_apply, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [hlin, snoc_kernel_quadForm hk D z w] at hbd
  have hid := gpPosteriorVar_eq_augQuad_add_sigma_sq_dotProduct hk hσ D z
  have hsub : k z z - 2 * dotProduct (kernelVec k D z) w + dotProduct w (kernelMatrix k D *ᵥ w) =
      gpPosteriorVar k σ_f D z - σ_f ^ 2 * dotProduct w w := by linarith [hid]
  rwa [hsub] at hbd

/-- **Deterministic GP-RKHS error bound**: for `IsCovarianceKernel k`, `0 < σ_f`, and
`IsRKHSBounded k f B_f`, noisy observations `y i = f (D i) + η i` satisfy
`|gpPosteriorMean k σ_f D y z - f z| ≤ √(B_f² + σ_f⁻² ‖η‖²) * gpPosteriorStd k σ_f D z`. -/
theorem abs_gpPosteriorMean_sub_le {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    {σ_f : ℝ} (hσ : 0 < σ_f) {t : ℕ} (D : Fin t → Z) {f : Z → ℝ} {B_f : ℝ}
    (hf : IsRKHSBounded k f B_f) (η : Fin t → ℝ) (z : Z) :
    |gpPosteriorMean k σ_f D (fun i ↦ f (D i) + η i) z - f z| ≤
      Real.sqrt (B_f ^ 2 + (σ_f ^ 2)⁻¹ * dotProduct η η) * gpPosteriorStd k σ_f D z := by
  let w : Fin t → ℝ := (gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z
  have hsymm : ((gpNoiseMatrix k σ_f D)⁻¹).IsSymm := (isSymm_gpNoiseMatrix hk.symm σ_f D).inv
  have hmean_split : gpPosteriorMean k σ_f D (fun i ↦ f (D i) + η i) z - f z =
      (dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ (f ∘ D)) - f z) +
        dotProduct w η := by
    change gpPosteriorMean k σ_f D ((f ∘ D) + η) z - f z = _
    rw [gpPosteriorMean_add_obs]
    have hη : gpPosteriorMean k σ_f D η z = dotProduct w η := by
      rw [gpPosteriorMean_def]
      dsimp [w]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm]
    rw [gpPosteriorMean_def, hη]; ring
  let a₁ := dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ (f ∘ D)) - f z
  let a₂ := dotProduct w η
  let P := gpPosteriorVar k σ_f D z - σ_f ^ 2 * dotProduct w w
  let Q := σ_f ^ 2 * dotProduct w w
  let R := (σ_f ^ 2)⁻¹ * dotProduct η η
  have hP_nn : 0 ≤ P := by
    have hid := gpPosteriorVar_eq_augQuad_add_sigma_sq_dotProduct hk hσ.ne' D z
    have haug := augQuad_nonneg hk D z w
    dsimp [P, w]; linarith
  have hQ_nn : 0 ≤ Q := mul_nonneg (sq_nonneg σ_f) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hR_nn : 0 ≤ R :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg σ_f)) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have ha₁_abs : |a₁| ≤ B_f * Real.sqrt P := by
    have h := sq_sub_gpPosteriorMean_noisefree_le hk hσ.ne' D hf z
    rw [← Real.sqrt_sq (abs_nonneg a₁), sq_abs, ← Real.sqrt_sq hf.1,
      ← Real.sqrt_mul (sq_nonneg B_f)]
    refine Real.sqrt_le_sqrt ?_
    have ha₁_sq : a₁ ^ 2 =
        (f z - dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ (f ∘ D))) ^ 2 := by
      dsimp [a₁]; ring
    rw [ha₁_sq]; exact h
  have ha₂_abs : |a₂| ≤ Real.sqrt R * Real.sqrt Q := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin t)) w η
    have hcs' : a₂ ^ 2 ≤ dotProduct w w * dotProduct η η := by simpa [a₂, dotProduct, sq] using hcs
    have hRQ : R * Q = dotProduct w w * dotProduct η η := by
      dsimp [R, Q]; field_simp [pow_ne_zero 2 hσ.ne']
    rw [← Real.sqrt_sq (abs_nonneg a₂), sq_abs, ← Real.sqrt_mul hR_nn]
    exact Real.sqrt_le_sqrt (hRQ ▸ hcs')
  have hsum_sq : (|a₁ + a₂|) ^ 2 ≤ (B_f ^ 2 + R) * gpPosteriorVar k σ_f D z := by
    have htri := (abs_add_le a₁ a₂).trans (add_le_add ha₁_abs ha₂_abs)
    have hcs2 : (B_f * Real.sqrt P + Real.sqrt R * Real.sqrt Q) ^ 2 ≤
        (B_f ^ 2 + (Real.sqrt R) ^ 2) * ((Real.sqrt P) ^ 2 + (Real.sqrt Q) ^ 2) := by
      nlinarith [sq_nonneg (B_f * Real.sqrt Q - Real.sqrt R * Real.sqrt P)]
    rw [Real.sq_sqrt hR_nn, Real.sq_sqrt hP_nn, Real.sq_sqrt hQ_nn,
      show P + Q = gpPosteriorVar k σ_f D z by dsimp [P, Q]; ring] at hcs2
    exact (pow_le_pow_left₀ (abs_nonneg _) htri 2).trans hcs2
  rw [hmean_split, gpPosteriorStd_def, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_sq (abs_nonneg (a₁ + a₂)), sq_abs]
  exact Real.sqrt_le_sqrt (by simpa [sq_abs] using hsum_sq)

/-- **Confidence-bound consequence**: under `σ_f⁻² ‖η‖² ≤ B_f² + 300 γ_t (log (t / δ))³`,
`|gpPosteriorMean k σ_f D y z - f z| ≤ √(betaParam B_f γ_t t δ) * gpPosteriorStd k σ_f D z`. -/
theorem abs_gpPosteriorMean_sub_le_sqrt_betaParam {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    {σ_f : ℝ} (hσ : 0 < σ_f) {t : ℕ} (D : Fin t → Z) {f : Z → ℝ} {B_f : ℝ}
    (hf : IsRKHSBounded k f B_f) (η : Fin t → ℝ) {γ_t δ : ℝ}
    (hη : (σ_f ^ 2)⁻¹ * dotProduct η η ≤ B_f ^ 2 + 300 * γ_t * (Real.log ((t : ℝ) / δ)) ^ 3) :
    ∀ z : Z, |gpPosteriorMean k σ_f D (fun i ↦ f (D i) + η i) z - f z| ≤
      Real.sqrt (betaParam B_f γ_t t δ) * gpPosteriorStd k σ_f D z := fun z ↦ by
  have h1 := abs_gpPosteriorMean_sub_le hk hσ D hf η z
  have hle : B_f ^ 2 + (σ_f ^ 2)⁻¹ * dotProduct η η ≤ betaParam B_f γ_t t δ := by
    rw [betaParam_def]; linarith
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle)
    (gpPosteriorStd_nonneg k σ_f D z))

/-- **Probability-space confidence bound**: on `(Ω, P)`, if the noise energy event has measure
at least `ENNReal.ofReal (1 - δ)`, then so does the uniform GP confidence event over `z : Z`. -/
theorem measure_forall_abs_gpPosteriorMean_sub_le_of_noiseBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {σ_f : ℝ} (hσ : 0 < σ_f)
    {t : ℕ} (D : Fin t → Z) {f : Z → ℝ} {B_f : ℝ} (hf : IsRKHSBounded k f B_f)
    (η : Ω → Fin t → ℝ) (γ_t δ : ℝ)
    (hprob : ENNReal.ofReal (1 - δ) ≤
      P {ω | (σ_f ^ 2)⁻¹ * dotProduct (η ω) (η ω) ≤
        B_f ^ 2 + 300 * γ_t * (Real.log ((t : ℝ) / δ)) ^ 3}) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ∀ z : Z, |gpPosteriorMean k σ_f D (fun i ↦ f (D i) + η ω i) z - f z| ≤
        Real.sqrt (betaParam B_f γ_t t δ) * gpPosteriorStd k σ_f D z} :=
  hprob.trans (measure_mono fun _ hω ↦ abs_gpPosteriorMean_sub_le_sqrt_betaParam hk hσ D hf _ hω)

/-- Counterexample (compiled Lemma 10) showing that at $T = 1$, $\delta = e^{-1/10} \in (0, 1)$,
constant unit kernel $k \equiv 1$ on `Unit`, $f \equiv 0$, $\sigma_f = 1$, and bounded Rademacher
noise $\eta_0 \in \{-1, 1\}$, `√(betaParam 0 (log 2) 1 δ) * gpPosteriorStd k 1 D () < 1/2` while
the actual estimation error equals `1/2`. -/
theorem counterexample_lemma10_small_log_rademacher :
    ∃ (k : Unit → Unit → ℝ) (f : Unit → ℝ) (D : Fin 1 → Unit) (δ : ℝ),
      IsCovarianceKernel k ∧ IsRKHSBounded k f 0 ∧ δ ∈ Set.Ioo 0 1 ∧
      maxInfoGain k 1 1 = Real.log 2 ∧
      gpPosteriorStd k 1 D () = 1 / Real.sqrt 2 ∧
      betaParam 0 (Real.log 2) 1 δ < 1 / 2 ∧
      ∀ η₀ ∈ ({-1, 1} : Set ℝ), |η₀| ≤ 1 ∧
        |gpPosteriorMean k 1 D (fun _ ↦ η₀) () - f ()| = 1 / 2 ∧
        Real.sqrt (betaParam 0 (Real.log 2) 1 δ) * gpPosteriorStd k 1 D () <
          |gpPosteriorMean k 1 D (fun _ ↦ η₀) () - f ()| := by
  let k : Unit → Unit → ℝ := fun _ _ ↦ 1
  let f : Unit → ℝ := fun _ ↦ 0
  let D : Fin 1 → Unit := fun _ ↦ ()
  let δ : ℝ := Real.exp (-1 / 10)
  have hk : IsCovarianceKernel k := isCovarianceKernel_const zero_le_one
  have hf : IsRKHSBounded k f 0 := ⟨le_rfl, fun _ _ _ ↦ by simp [f]⟩
  have hδ : δ ∈ Set.Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hmig : maxInfoGain k 1 1 = Real.log 2 := by
    have hconst : ∀ D' : Fin 1 → Unit, datasetInfoGain k 1 D' = Real.log 2 := fun D' ↦ by
      rw [datasetInfoGain_def]
      have hmat : infoGainMatrix k 1 D' = Matrix.of fun _ _ : Fin 1 ↦ 2 := by
        ext i j; fin_cases i; fin_cases j; simp [infoGainMatrix_apply, k]; norm_num
      rw [hmat, Matrix.det_unique]; norm_num
    simp [maxInfoGain_def, hconst]
  have hinv_mat : (gpNoiseMatrix k 1 D)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ 1 / 2 := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [gpNoiseMatrix_apply, Matrix.mul_apply, k]; norm_num
  have hvar : gpPosteriorVar k 1 D () = 1 / 2 := by
    rw [gpPosteriorVar_def, hinv_mat]
    simp [kernelVec_apply, dotProduct, Matrix.mulVec, k]; norm_num
  have hstd : gpPosteriorStd k 1 D () = 1 / Real.sqrt 2 := by
    rw [gpPosteriorStd_def, hvar, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hlog_delta : Real.log ((1 : ℝ) / δ) = 1 / 10 := by
    simp only [δ, one_div, ← Real.exp_neg, Real.log_exp]; norm_num
  have hbeta_lt : betaParam 0 (Real.log 2) 1 δ < 1 / 2 := by
    rw [betaParam_def, Nat.cast_one, hlog_delta]; linarith [Real.log_two_lt_d9]
  refine ⟨k, f, D, δ, hk, hf, hδ, hmig, hstd, hbeta_lt, fun η₀ hη₀ ↦ ?_⟩
  have hη_abs : |η₀| ≤ 1 := by rcases hη₀ with rfl | rfl <;> norm_num
  have hmean : gpPosteriorMean k 1 D (fun _ ↦ η₀) () = η₀ / 2 := by
    rw [gpPosteriorMean_def, hinv_mat]
    simp [kernelVec_apply, dotProduct, Matrix.mulVec, k]; ring
  have herr : |gpPosteriorMean k 1 D (fun _ ↦ η₀) () - f ()| = 1 / 2 := by
    rw [hmean]; rcases hη₀ with rfl | rfl <;> norm_num [f]
  have hlt : Real.sqrt (betaParam 0 (Real.log 2) 1 δ) * gpPosteriorStd k 1 D () <
      |gpPosteriorMean k 1 D (fun _ ↦ η₀) () - f ()| := by
    rw [herr, hstd, mul_one_div, div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    have hsq := Real.sqrt_lt_sqrt (betaParam_nonneg 0 (Real.log_pos (by norm_num)).le 1 hδ.1
      (Or.inr (by simpa using hδ.2.le))) hbeta_lt
    have hsqrt_beta_lt : Real.sqrt (betaParam 0 (Real.log 2) 1 δ) < 1 / Real.sqrt 2 := by
      simpa [Real.sqrt_div zero_le_one] using hsq
    calc Real.sqrt (betaParam 0 (Real.log 2) 1 δ) < 1 / Real.sqrt 2 := hsqrt_beta_lt
      _ = 1 / 2 * Real.sqrt 2 := by
        rw [one_div_mul_eq_div, div_eq_div_iff (Real.sqrt_pos.mpr zero_lt_two).ne' two_ne_zero]
        nlinarith [Real.sq_sqrt zero_le_two]
  exact ⟨hη_abs, herr, hlt⟩

/-- Probability-space Rademacher witness on `Bool` (compiled Lemma 10) showing that the uniform
`z : Unit` confidence event for `betaParam 0 (maxInfoGain k 1 1) 1 δ` has measure
`0 < ENNReal.ofReal (1 - δ)`. -/
theorem counterexample_lemma10_small_log_rademacher_prob :
    ∃ (k : Unit → Unit → ℝ) (f : Unit → ℝ) (D : Fin 1 → Unit) (δ : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (η : Ω → Fin 1 → ℝ),
      IsCovarianceKernel k ∧ IsRKHSBounded k f 0 ∧ δ ∈ Set.Ioo 0 1 ∧
      (∀ ω i, |η ω i| ≤ 1) ∧ 0 < ENNReal.ofReal (1 - δ) ∧
      P {ω | ∀ z : Unit, |gpPosteriorMean k 1 D (fun i ↦ f (D i) + η ω i) z - f z| ≤
        Real.sqrt (betaParam 0 (maxInfoGain k 1 1) 1 δ) * gpPosteriorStd k 1 D z} = 0 := by
  obtain ⟨k, f, D, δ, hk, hf, hδ, hmig, _, _, hpt⟩ := counterexample_lemma10_small_log_rademacher
  let P : Measure Bool := (2⁻¹ : ENNReal) • Measure.count
  have hP_univ : P Set.univ = 1 := by
    rw [smul_apply, smul_eq_mul, Measure.count_apply_finite _ Set.finite_univ]
    simp only [Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel two_ne_zero (by simp)
  let η : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else -1
  have hemp : {ω : Bool | ∀ z : Unit,
      |gpPosteriorMean k 1 D (fun i ↦ f (D i) + η ω i) z - f z| ≤
        Real.sqrt (betaParam 0 (maxInfoGain k 1 1) 1 δ) * gpPosteriorStd k 1 D z} = ∅ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    refine ⟨(), ?_⟩
    have hlt := (hpt _ (by cases b <;> simp : (if b then (1 : ℝ) else -1) ∈ ({-1, 1} : Set ℝ))).2.2
    have heq_obs : (fun i : Fin 1 ↦ f (D i) + η b i) = fun _ ↦ if b then (1 : ℝ) else -1 := by
      ext i; simp [η, (by simpa using hf.abs_apply_le (D i) : f (D i) = 0)]
    rw [hmig, heq_obs]
    simpa [(by simpa using hf.abs_apply_le () : f () = 0)] using hlt
  refine ⟨k, f, D, δ, Bool, inferInstance, P, ⟨hP_univ⟩, η, hk, hf, hδ,
    (fun b _ ↦ by cases b <;> simp [η]), ENNReal.ofReal_pos.mpr (sub_pos.mpr hδ.2), ?_⟩
  rw [hemp, measure_empty]

end RKHSAndConfidence

/-! ### 2. Telescoping Schedule and Adaptive Radii -/

section AdaptiveRadii

/-- Telescoping step `(√t + √(t + 1))⁻¹`. -/
noncomputable def telescopingStep (t : ℕ) : ℝ :=
  1 / (Real.sqrt (t : ℝ) + Real.sqrt ((t : ℝ) + 1))

theorem telescopingStep_def (t : ℕ) :
    telescopingStep t = 1 / (Real.sqrt (t : ℝ) + Real.sqrt ((t : ℝ) + 1)) := by rfl

/-- Rationalization identity `telescopingStep t = √(t + 1) - √t`. -/
theorem telescopingStep_eq_sub (t : ℕ) :
    telescopingStep t = Real.sqrt ((t : ℝ) + 1) - Real.sqrt (t : ℝ) := by
  rw [telescopingStep_def, div_eq_iff (by positivity : Real.sqrt (t : ℝ) +
    Real.sqrt ((t : ℝ) + 1) ≠ 0)]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (t : ℝ) + 1), Real.sq_sqrt (Nat.cast_nonneg t)]

/-- Strict positivity of `telescopingStep t`. -/
theorem telescopingStep_pos (t : ℕ) : 0 < telescopingStep t := by
  rw [telescopingStep_def]; positivity

/-- Nonnegativity of `telescopingStep t`. -/
theorem telescopingStep_nonneg (t : ℕ) : 0 ≤ telescopingStep t := (telescopingStep_pos t).le

/-- For `1 ≤ t`, `telescopingStep t < 1 / 2`. -/
theorem telescopingStep_lt_half {t : ℕ} (ht : 1 ≤ t) : telescopingStep t < 1 / 2 := by
  rw [telescopingStep_def, div_lt_div_iff₀ (by positivity) two_pos]
  have h1 : 1 ≤ Real.sqrt (t : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr ht)
  have h2 : 1 < Real.sqrt ((t : ℝ) + 1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (by norm_cast; omega)
  linarith

/-- For `1 ≤ t`, `telescopingStep t < 1`. -/
theorem telescopingStep_lt_one {t : ℕ} (ht : 1 ≤ t) : telescopingStep t < 1 :=
  (telescopingStep_lt_half ht).trans (by norm_num)

/-- Convergence `telescopingStep t → 0` as `t → ∞`. -/
theorem tendsto_telescopingStep_atTop : Tendsto telescopingStep atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨max N 1, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_right N 1).trans ht
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht1)
  have hsq : 1 / ε < Real.sqrt (t : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / ε), div_pow, one_pow]
    exact Real.sqrt_lt_sqrt (by positivity)
      (hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans ht)))
  have hlt : telescopingStep t < 1 / Real.sqrt (t : ℝ) := by
    rw [telescopingStep_def, div_lt_div_iff₀ (by positivity) hsqrt_pos]
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < (t : ℝ) + 1)]
  have hinv : 1 / Real.sqrt (t : ℝ) < ε := by
    rw [div_lt_iff₀ hsqrt_pos]; rw [div_lt_iff₀ hε] at hsq; linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (telescopingStep_pos t)]
  exact hlt.trans hinv

/-- Exact telescoping sum over `Finset.Icc 1 T`. -/
theorem sum_telescopingStep_Icc (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, telescopingStep t =
      if T = 0 then 0 else Real.sqrt ((T : ℝ) + 1) - 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, telescopingStep_eq_sub]
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · simp only [hT.ne', ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.cast_add,
        Nat.cast_one]; ring

/-- Exact telescoping sum for positive horizon `0 < T`. -/
theorem sum_telescopingStep_Icc_of_pos {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ Finset.Icc 1 T, telescopingStep t = Real.sqrt ((T : ℝ) + 1) - 1 := by
  simp [sum_telescopingStep_Icc, hT.ne']

/-- Elementary radical bound `√(T + 1) - 1 ≤ √T`. -/
theorem sqrt_add_one_sub_one_le_sqrt (T : ℕ) :
    Real.sqrt ((T : ℝ) + 1) - 1 ≤ Real.sqrt (T : ℝ) := by
  have hsq : Real.sqrt ((T : ℝ) + 1) ≤ Real.sqrt (T : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (T : ℝ) + 1)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [Real.sqrt_nonneg (T : ℝ), Real.sq_sqrt (Nat.cast_nonneg T)]
  linarith

/-- Cumulative telescoping sum bound `∑ t ∈ Finset.Icc 1 T, telescopingStep t ≤ √T`. -/
theorem sum_telescopingStep_Icc_le_sqrt (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, telescopingStep t ≤ Real.sqrt (T : ℝ) := by
  rw [sum_telescopingStep_Icc]
  split_ifs <;> [exact Real.sqrt_nonneg _; exact sqrt_add_one_sub_one_le_sqrt T]

/-- Divergence comparison function for Total Variation: `Γ_TV(b) = b`. -/
def gammaTV (b : ℝ) : ℝ := b

/-- Right inverse of `gammaTV`. -/
def gammaTVInv (y : ℝ) : ℝ := y

/-- Divergence comparison function for $\chi^2$-divergence: `Γ_{χ²}(b) = 2 √(b / (1 + b))`. -/
noncomputable def gammaChiSq (b : ℝ) : ℝ := 2 * Real.sqrt (b / (1 + b))

/-- Right inverse of `gammaChiSq` on `[0, 2)`: `Γ_{χ²}⁻¹(y) = y² / (4 - y²)`. -/
noncomputable def gammaChiSqInv (y : ℝ) : ℝ := y ^ 2 / (4 - y ^ 2)

/-- Paper's stated comparison function for KL-divergence: `Γ_KL(b) = 1 - exp (-b)`. -/
noncomputable def gammaKL (b : ℝ) : ℝ := 1 - Real.exp (-b)

/-- Right inverse of `gammaKL` on `[0, 1)`: `Γ_KL⁻¹(y) = -log (1 - y)`. -/
noncomputable def gammaKLInv (y : ℝ) : ℝ := -Real.log (1 - y)

/-- Bretagnolle–Huber repaired comparison function for KL-divergence:
`Γ_KL^BH(b) = 2 √(1 - exp (-b))`. -/
noncomputable def gammaKLRepaired (b : ℝ) : ℝ := 2 * Real.sqrt (1 - Real.exp (-b))

/-- Right inverse of `gammaKLRepaired` on `[0, 2)`: `Γ_KL^{BH,-1}(y) = -log (1 - y² / 4)`. -/
noncomputable def gammaKLRepairedInv (y : ℝ) : ℝ := -Real.log (1 - y ^ 2 / 4)

/-- Adaptive robustness radius schedule `ε_t = Γ⁻¹ (telescopingStep t)`. -/
noncomputable def adaptiveEps (ΓInv : ℝ → ℝ) (t : ℕ) : ℝ := ΓInv (telescopingStep t)

theorem gammaTV_def (b : ℝ) : gammaTV b = b := by rfl

theorem gammaTVInv_def (y : ℝ) : gammaTVInv y = y := by rfl

theorem gammaChiSq_def (b : ℝ) : gammaChiSq b = 2 * Real.sqrt (b / (1 + b)) := by rfl

theorem gammaChiSqInv_def (y : ℝ) : gammaChiSqInv y = y ^ 2 / (4 - y ^ 2) := by rfl

theorem gammaKL_def (b : ℝ) : gammaKL b = 1 - Real.exp (-b) := by rfl

theorem gammaKLInv_def (y : ℝ) : gammaKLInv y = -Real.log (1 - y) := by rfl

theorem gammaKLRepaired_def (b : ℝ) : gammaKLRepaired b = 2 * Real.sqrt (1 - Real.exp (-b)) := by
  rfl

theorem gammaKLRepairedInv_def (y : ℝ) : gammaKLRepairedInv y = -Real.log (1 - y ^ 2 / 4) := by rfl

theorem adaptiveEps_def (ΓInv : ℝ → ℝ) (t : ℕ) :
    adaptiveEps ΓInv t = ΓInv (telescopingStep t) := by rfl

/-- Strict monotonicity of `gammaTV` on `[0, ∞)`. -/
theorem strictMonoOn_gammaTV : StrictMonoOn gammaTV (Set.Ici 0) := fun _ _ _ _ h ↦ h

/-- Strict monotonicity of `gammaChiSq` on `[0, ∞)`. -/
theorem strictMonoOn_gammaChiSq : StrictMonoOn gammaChiSq (Set.Ici 0) := by
  intro a ha b hb hab
  have h1a : 0 < 1 + a := by linarith [Set.mem_Ici.mp ha]
  have h1b : 0 < 1 + b := by linarith [Set.mem_Ici.mp hb]
  have hfrac : a / (1 + a) < b / (1 + b) := by rw [div_lt_div_iff₀ h1a h1b]; linarith
  rw [gammaChiSq_def, gammaChiSq_def]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (div_nonneg ha h1a.le) hfrac) two_pos

/-- Strict monotonicity of `gammaKL` on `[0, ∞)`. -/
theorem strictMonoOn_gammaKL : StrictMonoOn gammaKL (Set.Ici 0) := fun a _ b _ hab ↦ by
  rw [gammaKL_def, gammaKL_def]; linarith [Real.exp_strictMono (neg_lt_neg hab)]

/-- Strict monotonicity of `gammaKLRepaired` on `[0, ∞)`. -/
theorem strictMonoOn_gammaKLRepaired : StrictMonoOn gammaKLRepaired (Set.Ici 0) := by
  intro a ha b _ hab
  have ha0 : 0 ≤ 1 - Real.exp (-a) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ha]))
  have hlt : 1 - Real.exp (-a) < 1 - Real.exp (-b) := by
    linarith [Real.exp_strictMono (neg_lt_neg hab)]
  rw [gammaKLRepaired_def, gammaKLRepaired_def]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ha0 hlt) two_pos

/-- Right-inverse identity `gammaTV (gammaTVInv y) = y`. -/
@[simp] theorem gammaTV_gammaTVInv (y : ℝ) : gammaTV (gammaTVInv y) = y := by rfl

/-- Right-inverse identity `gammaChiSq (gammaChiSqInv y) = y` for `y ∈ [0, 2)`. -/
theorem gammaChiSq_gammaChiSqInv {y : ℝ} (hy : y ∈ Set.Ico 0 2) :
    gammaChiSq (gammaChiSqInv y) = y := by
  have hden : 0 < 4 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h1 : 1 + y ^ 2 / (4 - y ^ 2) = 4 / (4 - y ^ 2) := by field_simp [hden.ne']; ring
  have hratio : (y ^ 2 / (4 - y ^ 2)) / (1 + y ^ 2 / (4 - y ^ 2)) = (y / 2) ^ 2 := by
    rw [h1]; field_simp [hden.ne']; ring
  rw [gammaChiSq_def, gammaChiSqInv_def, hratio, Real.sqrt_sq (by linarith [hy.1])]; ring

/-- Right-inverse identity `gammaKL (gammaKLInv y) = y` for `y ∈ [0, 1)`. -/
theorem gammaKL_gammaKLInv {y : ℝ} (hy : y ∈ Set.Ico 0 1) : gammaKL (gammaKLInv y) = y := by
  rw [gammaKL_def, gammaKLInv_def, neg_neg, Real.exp_log (sub_pos.mpr hy.2)]; ring

/-- Right-inverse identity `gammaKLRepaired (gammaKLRepairedInv y) = y` for `y ∈ [0, 2)`. -/
theorem gammaKLRepaired_gammaKLRepairedInv {y : ℝ} (hy : y ∈ Set.Ico 0 2) :
    gammaKLRepaired (gammaKLRepairedInv y) = y := by
  have hpos : 0 < 1 - y ^ 2 / 4 := by nlinarith [hy.1, hy.2]
  rw [gammaKLRepaired_def, gammaKLRepairedInv_def, neg_neg, Real.exp_log hpos]
  have heq : 1 - (1 - y ^ 2 / 4) = (y / 2) ^ 2 := by ring
  rw [heq, Real.sqrt_sq (by linarith [hy.1])]; ring

/-- Generic cumulative adaptive radius identity on `[0, 1)`. -/
theorem sum_comp_adaptiveEps_Icc {Γ ΓInv : ℝ → ℝ}
    (hinv : ∀ y ∈ Set.Ico (0 : ℝ) 1, Γ (ΓInv y) = y) {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ Finset.Icc 1 T, Γ (adaptiveEps ΓInv t) = Real.sqrt ((T : ℝ) + 1) - 1 := by
  have heq : ∀ t ∈ Finset.Icc 1 T, Γ (adaptiveEps ΓInv t) = telescopingStep t := fun t ht ↦
    hinv _ ⟨telescopingStep_nonneg t, telescopingStep_lt_one (Finset.mem_Icc.mp ht).1⟩
  rw [Finset.sum_congr rfl heq, sum_telescopingStep_Icc_of_pos hT]

/-- Generic cumulative adaptive radius upper bound
`∑ t ∈ Finset.Icc 1 T, Γ (adaptiveEps ΓInv t) ≤ √T`. -/
theorem sum_comp_adaptiveEps_Icc_le_sqrt {Γ ΓInv : ℝ → ℝ}
    (hinv : ∀ y ∈ Set.Ico (0 : ℝ) 1, Γ (ΓInv y) = y) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, Γ (adaptiveEps ΓInv t) ≤ Real.sqrt (T : ℝ) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [sum_comp_adaptiveEps_Icc hinv hT]; exact sqrt_add_one_sub_one_le_sqrt T

/-- Adaptive schedule sum for Total Variation (`Γ_TV`). -/
theorem sum_gammaTV_adaptiveEps_Icc {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ Finset.Icc 1 T, gammaTV (adaptiveEps gammaTVInv t) = Real.sqrt ((T : ℝ) + 1) - 1 :=
  sum_comp_adaptiveEps_Icc (fun y _ ↦ gammaTV_gammaTVInv y) hT

/-- Adaptive schedule sum for $\chi^2$-divergence (`Γ_{χ²}`). -/
theorem sum_gammaChiSq_adaptiveEps_Icc {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ Finset.Icc 1 T, gammaChiSq (adaptiveEps gammaChiSqInv t) =
      Real.sqrt ((T : ℝ) + 1) - 1 :=
  sum_comp_adaptiveEps_Icc (fun _ hy ↦ gammaChiSq_gammaChiSqInv ⟨hy.1, hy.2.trans one_lt_two⟩) hT

/-- Adaptive schedule sum for KL-divergence (`Γ_KL`). -/
theorem sum_gammaKL_adaptiveEps_Icc {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ Finset.Icc 1 T, gammaKL (adaptiveEps gammaKLInv t) = Real.sqrt ((T : ℝ) + 1) - 1 :=
  sum_comp_adaptiveEps_Icc (fun _ hy ↦ gammaKL_gammaKLInv hy) hT

/-- Adaptive schedule sum for repaired Bretagnolle–Huber KL-divergence (`Γ_KL^BH`). -/
theorem sum_gammaKLRepaired_adaptiveEps_Icc {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ Finset.Icc 1 T, gammaKLRepaired (adaptiveEps gammaKLRepairedInv t) =
      Real.sqrt ((T : ℝ) + 1) - 1 :=
  sum_comp_adaptiveEps_Icc
    (fun _ hy ↦ gammaKLRepaired_gammaKLRepairedInv ⟨hy.1, hy.2.trans one_lt_two⟩) hT

/-- Limit `lim_{t → ∞} ε_t = 0` for the Total Variation adaptive schedule. -/
theorem tendsto_adaptiveEps_TV : Tendsto (adaptiveEps gammaTVInv) atTop (𝓝 0) :=
  tendsto_telescopingStep_atTop

/-- Limit `lim_{t → ∞} ε_t = 0` for the $\chi^2$-divergence adaptive schedule. -/
theorem tendsto_adaptiveEps_ChiSq : Tendsto (adaptiveEps gammaChiSqInv) atTop (𝓝 0) := by
  have hcont : ContinuousAt gammaChiSqInv 0 := by
    change ContinuousAt (fun y : ℝ ↦ y ^ 2 / (4 - y ^ 2)) 0
    fun_prop (disch := norm_num)
  exact (by simp [gammaChiSqInv_def] : gammaChiSqInv 0 = 0) ▸
    hcont.tendsto.comp tendsto_telescopingStep_atTop

/-- Limit `lim_{t → ∞} ε_t = 0` for the KL-divergence adaptive schedule. -/
theorem tendsto_adaptiveEps_KL : Tendsto (adaptiveEps gammaKLInv) atTop (𝓝 0) := by
  have hcont : ContinuousAt gammaKLInv 0 := by
    change ContinuousAt (fun y : ℝ ↦ -Real.log (1 - y)) 0
    fun_prop (disch := norm_num)
  exact (by simp [gammaKLInv_def] : gammaKLInv 0 = 0) ▸
    hcont.tendsto.comp tendsto_telescopingStep_atTop

/-- Limit `lim_{t → ∞} ε_t = 0` for the Bretagnolle–Huber KL-divergence adaptive schedule. -/
theorem tendsto_adaptiveEps_KLRepaired :
    Tendsto (adaptiveEps gammaKLRepairedInv) atTop (𝓝 0) := by
  have hcont : ContinuousAt gammaKLRepairedInv 0 := by
    change ContinuousAt (fun y : ℝ ↦ -Real.log (1 - y ^ 2 / 4)) 0
    fun_prop (disch := norm_num)
  exact (by simp [gammaKLRepairedInv_def] : gammaKLRepairedInv 0 = 0) ▸
    hcont.tendsto.comp tendsto_telescopingStep_atTop

end AdaptiveRadii

end Papers.arxiv_2203_02128
